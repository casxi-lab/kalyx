//! Offline vendoring and verification of the root package's crates.io
//! dependencies, as "Offline dependency sources" in
//! `docs/formal-verification.md` describes.
//!
//! Outside the network-less proof container, `cargo xtask formal vendor` reads
//! `Cargo.lock` and `guard/crates.txt`, fetches each locked registry `.crate`
//! archive (or reads it from `--cache`), verifies its SHA-256 against
//! `Cargo.lock` before decompressing, unpacks it safely into the output
//! directory, and writes `.cargo-checksum.json`. Inside the container, the
//! directory is mounted read-only and named by [`ENV`]; `formal run` verifies
//! that the mount is read-only and matches the snapshot's `Cargo.lock` and
//! `guard/crates.txt` byte for byte, and passes [`cargo_config_args`] to
//! offline Cargo invocations on the root package.

use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, OpenOptions};
use std::io::{self, Read, Write};
use std::path::{Component, Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};

use clap::{Arg, ArgMatches, value_parser};
use serde_json::{Map, Value};
use tar::{Archive, EntryType};

use super::toolchain::{environment, sha256};

/// Environment variable naming the read-only directory of verified vendored
/// crates inside the proof container.
pub const ENV: &str = "KALYX_FORMAL_VENDOR";

/// The sole crates.io registry source string accepted in `Cargo.lock`.
const CRATES_IO_SOURCE: &str = "registry+https://github.com/rust-lang/crates.io-index";

/// The Linux CI host column in `verification/toolchain.json`.
const LINUX_HOST: &str = super::toolchain::HOSTS[0];

/// The Rust host target triple inside the Linux proof-tool container.
const LINUX_HOST_TRIPLE: &str = "aarch64-unknown-linux-gnu";

/// A registry package locked in `Cargo.lock`.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct LockedCrate {
    pub name: String,
    pub version: String,
    pub checksum: String,
}

impl LockedCrate {
    /// Directory name `<name>-<version>` inside the vendor root.
    pub fn dir_name(&self) -> String {
        format!("{}-{}", self.name, self.version)
    }

    /// Archive filename `<name>-<version>.crate`.
    pub fn archive_name(&self) -> String {
        format!("{}-{}.crate", self.name, self.version)
    }

    /// Official crates.io static CDN download URL for this crate archive.
    pub fn download_url(&self) -> String {
        format!(
            "https://static.crates.io/crates/{}/{}",
            self.name,
            self.archive_name()
        )
    }
}

/// Command line of `cargo xtask formal vendor`, with `about`.
pub fn cli(about: &'static str) -> clap::Command {
    clap::Command::new("vendor")
        .about(about)
        .arg(
            Arg::new("out")
                .long("out")
                .value_name("DIR")
                .required(true)
                .help("Empty or new output directory for verified vendored crates")
                .value_parser(value_parser!(PathBuf)),
        )
        .arg(
            Arg::new("cache")
                .long("cache")
                .value_name("DIR")
                .help("Optional local directory holding <name>-<version>.crate archives instead of downloading")
                .value_parser(value_parser!(PathBuf)),
        )
}

/// Entry point of `cargo xtask formal vendor`.
pub fn command(root: &Path, matches: &ArgMatches) -> ExitCode {
    let out = matches.get_one::<PathBuf>("out").expect("out is required");
    let cache = matches.get_one::<PathBuf>("cache").map(PathBuf::as_path);
    match fetch_all(root, out, cache) {
        Ok(crates) => {
            for item in crates {
                println!("{} {} {}", item.name, item.version, item.checksum);
            }
            ExitCode::SUCCESS
        }
        Err(error) => {
            eprintln!("error: {error}");
            ExitCode::FAILURE
        }
    }
}

/// Parses `lock_text` (`Cargo.lock`) and `crates_text` (`guard/crates.txt`),
/// returning every locked registry crate sorted by `(name, version)`.
///
/// Rejects non-registry sources (other than the root package without a source),
/// missing or malformed SHA-256 checksums, duplicate registry package names,
/// registry packages not listed in `guard/crates.txt`, and `guard/crates.txt`
/// entries absent from `Cargo.lock`.
pub fn locked_registry_crates(
    lock_text: &str,
    crates_text: &str,
) -> Result<Vec<LockedCrate>, String> {
    let lock: toml::Table = lock_text
        .parse()
        .map_err(|error| format!("Cargo.lock: not valid TOML: {error}"))?;
    let listed: BTreeSet<String> = crates_text
        .lines()
        .map(str::trim)
        .filter(|line| !line.is_empty() && !line.starts_with('#'))
        .map(str::to_string)
        .collect();
    let crates_path = crate::guard::CRATES;
    for entry in &listed {
        if !is_valid_crate_name(entry) {
            return Err(format!("{crates_path}: invalid crate name `{entry}`"));
        }
    }
    let packages = lock
        .get("package")
        .and_then(toml::Value::as_array)
        .ok_or_else(|| "Cargo.lock: missing [[package]] array".to_string())?;
    let mut found = Vec::new();
    let mut seen_names = BTreeSet::new();
    let mut root_count = 0usize;
    for package in packages {
        let field = |key: &str| package.get(key).and_then(toml::Value::as_str);
        let name = field("name")
            .filter(|value| !value.is_empty())
            .ok_or_else(|| "Cargo.lock: a [[package]] entry has no name".to_string())?;
        if !is_valid_crate_name(name) {
            return Err(format!("Cargo.lock: invalid package name `{name}`"));
        }
        let version = field("version")
            .filter(|value| !value.is_empty())
            .ok_or_else(|| format!("Cargo.lock: package `{name}` has no version"))?;
        if !is_valid_crate_version(version) {
            return Err(format!(
                "Cargo.lock: package `{name}` has invalid version `{version}`"
            ));
        }
        match field("source") {
            None => {
                root_count += 1;
                if root_count > 1 {
                    return Err(format!(
                        "Cargo.lock: multiple packages without a source (found `{name}`)"
                    ));
                }
            }
            Some(source) if source == CRATES_IO_SOURCE => {
                let checksum = field("checksum").ok_or_else(|| {
                    format!("Cargo.lock: registry package `{name}` has no checksum")
                })?;
                if !is_sha256_hex(checksum) {
                    return Err(format!(
                        "Cargo.lock: registry package `{name}` has invalid checksum `{checksum}`"
                    ));
                }
                if !seen_names.insert(name.to_string()) {
                    return Err(format!(
                        "Cargo.lock: registry package `{name}` appears more than once"
                    ));
                }
                found.push(LockedCrate {
                    name: name.to_string(),
                    version: version.to_string(),
                    checksum: checksum.to_string(),
                });
            }
            Some(source) => {
                return Err(format!(
                    "Cargo.lock: package `{name}` comes from `{source}`, not the crates.io registry ({CRATES_IO_SOURCE})"
                ));
            }
        }
    }
    if let Some(name) = seen_names.difference(&listed).next() {
        return Err(format!(
            "Cargo.lock: registry package `{name}` is not in {crates_path}"
        ));
    }
    if let Some(name) = listed.difference(&seen_names).next() {
        return Err(format!(
            "{crates_path}: `{name}` is not a registry package in Cargo.lock"
        ));
    }
    found.sort();
    Ok(found)
}

fn is_valid_crate_name(value: &str) -> bool {
    !value.is_empty()
        && value
            .bytes()
            .all(|byte| byte.is_ascii_alphanumeric() || matches!(byte, b'_' | b'-'))
}

fn is_valid_crate_version(value: &str) -> bool {
    !value.is_empty()
        && !value.contains("..")
        && !value.starts_with('.')
        && !value.ends_with('.')
        && value
            .bytes()
            .all(|byte| byte.is_ascii_alphanumeric() || matches!(byte, b'.' | b'+' | b'-'))
}

fn is_sha256_hex(value: &str) -> bool {
    value.len() == 64
        && value
            .bytes()
            .all(|byte| matches!(byte, b'0'..=b'9' | b'a'..=b'f'))
}

/// Verifies `crate_bytes` against `expected.checksum`, decompresses and unpacks
/// the tar archive safely into `out_dir/<name>-<version>`, and writes
/// `.cargo-checksum.json`.
///
/// Fails before creating any target directory if the SHA-256 does not match,
/// and removes its temporary staging directory on any archive or I/O error.
pub fn unpack_verified_crate(
    crate_bytes: &[u8],
    expected: &LockedCrate,
    out_dir: &Path,
) -> Result<(), String> {
    if !is_valid_crate_name(&expected.name) {
        return Err(format!("invalid crate name `{}`", expected.name));
    }
    if !is_valid_crate_version(&expected.version) {
        return Err(format!(
            "invalid crate version `{}` for `{}`",
            expected.version, expected.name
        ));
    }
    let actual = sha256(crate_bytes);
    if actual != expected.checksum {
        return Err(format!(
            "checksum mismatch for {}: expected {}, got {actual}",
            expected.dir_name(),
            expected.checksum
        ));
    }
    let tar_bytes = gunzip(crate_bytes, &expected.archive_name())?;
    let dir_name = expected.dir_name();
    let staging = out_dir.join(format!(".staging-{dir_name}"));
    let _ = fs::remove_dir_all(&staging);
    fs::create_dir_all(&staging).map_err(|error| {
        format!(
            "cannot create staging directory {}: {error}",
            staging.display()
        )
    })?;
    let result = unpack_tar_checked(&tar_bytes, expected, &staging, out_dir);
    if result.is_err() {
        let _ = fs::remove_dir_all(&staging);
    }
    result
}

fn unpack_tar_checked(
    tar_bytes: &[u8],
    expected: &LockedCrate,
    staging: &Path,
    out_dir: &Path,
) -> Result<(), String> {
    let dir_name = expected.dir_name();
    let crate_root = staging.join(&dir_name);
    fs::create_dir_all(&crate_root)
        .map_err(|error| format!("cannot create {}: {error}", crate_root.display()))?;
    let mut archive = Archive::new(io::Cursor::new(tar_bytes));
    let mut files: BTreeMap<String, String> = BTreeMap::new();
    let entries = archive.entries().map_err(|error| {
        format!(
            "{}: cannot read tar entries: {error}",
            expected.archive_name()
        )
    })?;
    for entry in entries {
        let mut entry = entry
            .map_err(|error| format!("{}: bad tar entry: {error}", expected.archive_name()))?;
        let entry_type = entry.header().entry_type();
        let raw_path = entry
            .path()
            .map_err(|error| format!("{}: invalid tar path: {error}", expected.archive_name()))?
            .into_owned();
        if entry_type == EntryType::XGlobalHeader || entry_type == EntryType::XHeader {
            continue;
        }
        let rel = checked_relative_path(&raw_path, &dir_name, &expected.archive_name())?;
        if rel.as_os_str().is_empty() {
            if entry_type == EntryType::Directory {
                continue;
            }
            return Err(format!(
                "{}: root entry `{}` is not a directory",
                expected.archive_name(),
                raw_path.display()
            ));
        }
        let dest = crate_root.join(&rel);
        match entry_type {
            EntryType::Directory => {
                fs::create_dir_all(&dest)
                    .map_err(|error| format!("cannot create {}: {error}", dest.display()))?;
            }
            EntryType::Regular | EntryType::Continuous => {
                if rel == Path::new(".cargo-checksum.json") {
                    return Err(format!(
                        "{}: archive must not contain .cargo-checksum.json",
                        expected.archive_name()
                    ));
                }
                if let Some(parent) = dest.parent() {
                    fs::create_dir_all(parent)
                        .map_err(|error| format!("cannot create {}: {error}", parent.display()))?;
                }
                let mut content = Vec::new();
                entry.read_to_end(&mut content).map_err(|error| {
                    format!(
                        "{}: cannot read {}: {error}",
                        expected.archive_name(),
                        raw_path.display()
                    )
                })?;
                let digest = sha256(&content);
                fs::write(&dest, &content)
                    .map_err(|error| format!("cannot write {}: {error}", dest.display()))?;
                let key = rel
                    .to_str()
                    .ok_or_else(|| {
                        format!(
                            "{}: non-UTF-8 path {}",
                            expected.archive_name(),
                            rel.display()
                        )
                    })?
                    .to_string();
                if files.insert(key.clone(), digest).is_some() {
                    return Err(format!(
                        "{}: duplicate entry `{key}` in archive",
                        expected.archive_name()
                    ));
                }
            }
            other => {
                return Err(format!(
                    "{}: entry `{}` has disallowed tar type {:?}",
                    expected.archive_name(),
                    raw_path.display(),
                    other
                ));
            }
        }
    }
    let checksum_json = serde_json::json!({
        "files": files,
        "package": expected.checksum,
    });
    let checksum_path = crate_root.join(".cargo-checksum.json");
    let checksum_text = serde_json::to_string(&checksum_json)
        .map_err(|error| format!("cannot serialize checksum json: {error}"))?;
    fs::write(&checksum_path, checksum_text)
        .map_err(|error| format!("cannot write {}: {error}", checksum_path.display()))?;
    let final_dest = out_dir.join(&dir_name);
    fs::rename(&crate_root, &final_dest).map_err(|error| {
        format!(
            "cannot move {} to {}: {error}",
            crate_root.display(),
            final_dest.display()
        )
    })?;
    fs::remove_dir_all(staging)
        .map_err(|error| format!("cannot remove staging {}: {error}", staging.display()))?;
    Ok(())
}

/// Ensures `raw_path` has no absolute/parent components and starts with
/// `<dir_name>/`, returning the normalized path relative to `<dir_name>`.
fn checked_relative_path(
    raw_path: &Path,
    dir_name: &str,
    archive: &str,
) -> Result<PathBuf, String> {
    let mut components = Vec::new();
    for component in raw_path.components() {
        match component {
            Component::CurDir => {}
            Component::Normal(part) => components.push(part),
            Component::ParentDir | Component::RootDir | Component::Prefix(_) => {
                return Err(format!(
                    "{archive}: disallowed path component in `{}`",
                    raw_path.display()
                ));
            }
        }
    }
    let Some((first, rest)) = components.split_first() else {
        return Err(format!("{archive}: empty tar entry path"));
    };
    if *first != std::ffi::OsStr::new(dir_name) {
        return Err(format!(
            "{archive}: entry `{}` lies outside `{dir_name}/`",
            raw_path.display()
        ));
    }
    let mut relative = PathBuf::new();
    for part in rest {
        relative.push(part);
    }
    Ok(relative)
}

fn gunzip(compressed: &[u8], label: &str) -> Result<Vec<u8>, String> {
    let mut child = Command::new("gzip")
        .arg("-dc")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|error| format!("cannot start gzip to decompress {label}: {error}"))?;
    let mut stdin = child
        .stdin
        .take()
        .ok_or_else(|| format!("cannot open gzip stdin for {label}"))?;
    let (write_result, output_result) = std::thread::scope(|scope| {
        let writer = scope.spawn(move || {
            let res = stdin.write_all(compressed);
            drop(stdin);
            res
        });
        let output = child.wait_with_output();
        let write = writer
            .join()
            .unwrap_or_else(|_| Err(io::Error::other("gzip stdin writer thread panicked")));
        (write, output)
    });
    let output =
        output_result.map_err(|error| format!("cannot wait for gzip on {label}: {error}"))?;
    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        return Err(format!(
            "gzip failed to decompress {label} ({}): {}",
            output.status,
            stderr.trim()
        ));
    }
    if let Err(error) = write_result {
        return Err(format!("cannot write {label} to gzip: {error}"));
    }
    Ok(output.stdout)
}

fn download_crate(item: &LockedCrate) -> Result<Vec<u8>, String> {
    let url = item.download_url();
    let output = Command::new("curl")
        .args([
            "--fail",
            "--silent",
            "--show-error",
            "--location",
            "--proto",
            "=https",
            "--proto-redir",
            "=https",
            "--tlsv1.2",
            "--connect-timeout",
            "30",
            "--max-time",
            "120",
            "--retry",
            "3",
            "--retry-delay",
            "2",
            &url,
        ])
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .output()
        .map_err(|error| format!("cannot start curl for {url}: {error}"))?;
    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        return Err(format!(
            "curl failed for {url} ({}): {}",
            output.status,
            stderr.trim()
        ));
    }
    Ok(output.stdout)
}

/// Fetches (from `cache_dir` when given, otherwise from crates.io) and verifies
/// every registry crate in `root/Cargo.lock` against `root/guard/crates.txt`
/// into an empty or new directory `out_dir`.
pub fn fetch_all(
    root: &Path,
    out_dir: &Path,
    cache_dir: Option<&Path>,
) -> Result<Vec<LockedCrate>, String> {
    let lock_path = root.join("Cargo.lock");
    let lock_text = fs::read_to_string(&lock_path)
        .map_err(|error| format!("cannot read {}: {error}", lock_path.display()))?;
    let crates_path = root.join(crate::guard::CRATES);
    let crates_text = fs::read_to_string(&crates_path)
        .map_err(|error| format!("cannot read {}: {error}", crates_path.display()))?;
    let locked = locked_registry_crates(&lock_text, &crates_text)?;
    let existed = out_dir.exists();
    if existed {
        let mut entries = fs::read_dir(out_dir)
            .map_err(|error| format!("cannot read {}: {error}", out_dir.display()))?;
        if entries.next().is_some() {
            return Err(format!(
                "output directory {} is not empty; pass a new or empty directory",
                out_dir.display()
            ));
        }
    } else {
        fs::create_dir_all(out_dir)
            .map_err(|error| format!("cannot create {}: {error}", out_dir.display()))?;
    }
    let result: Result<(), String> = (|| {
        for item in &locked {
            let bytes = match cache_dir {
                Some(cache) => {
                    let archive = cache.join(item.archive_name());
                    fs::read(&archive)
                        .map_err(|error| format!("cannot read {}: {error}", archive.display()))?
                }
                None => download_crate(item)?,
            };
            unpack_verified_crate(&bytes, item, out_dir)?;
        }
        Ok(())
    })();
    if let Err(error) = result {
        if !existed {
            let _ = fs::remove_dir_all(out_dir);
        } else if let Ok(entries) = fs::read_dir(out_dir) {
            for entry in entries.flatten() {
                let path = entry.path();
                if path.is_dir() {
                    let _ = fs::remove_dir_all(&path);
                } else {
                    let _ = fs::remove_file(&path);
                }
            }
        }
        return Err(error);
    }
    Ok(locked)
}

/// Checks a mounted vendor directory `dir` against `lock_text` (`Cargo.lock`)
/// and `crates_text` (`guard/crates.txt`).
///
/// Returns `Ok((writable_problems, integrity_problems))`:
/// - `writable_problems`: operational/mount problems (e.g., writable on Linux
///   container when `require_read_only` is true);
/// - `integrity_problems`: missing or unexpected crate directories, bad
///   `.cargo-checksum.json`, mismatched package or file digests, or injected
///   files.
pub fn check_dir(
    lock_text: &str,
    crates_text: &str,
    dir: &Path,
    require_read_only: bool,
) -> Result<(Vec<String>, Vec<String>), String> {
    if !dir.is_absolute() {
        return Err(format!(
            "vendor path {} must be an absolute path",
            dir.display()
        ));
    }
    let meta = fs::metadata(dir)
        .map_err(|error| format!("cannot read vendor directory {}: {error}", dir.display()))?;
    if !meta.is_dir() {
        return Err(format!("vendor path {} is not a directory", dir.display()));
    }
    let mut mount_problems = Vec::new();
    let mut integrity_problems = Vec::new();
    if require_read_only {
        let probe = dir.join(".kalyx-vendor-probe");
        match OpenOptions::new().write(true).create_new(true).open(&probe) {
            Ok(_) => {
                let _ = fs::remove_file(&probe);
                mount_problems.push(format!(
                    "vendor directory {} is writable; vendored crates must be mounted read-only",
                    dir.display()
                ));
            }
            Err(error)
                if matches!(
                    error.kind(),
                    io::ErrorKind::ReadOnlyFilesystem | io::ErrorKind::PermissionDenied
                ) => {}
            Err(error) => {
                mount_problems.push(format!(
                    "vendor directory {} read-only probe failed unexpectedly ({error}); expected a read-only mount",
                    dir.display()
                ));
            }
        }
    }
    let expected = locked_registry_crates(lock_text, crates_text)?;
    let expected_dirs: BTreeMap<String, &LockedCrate> = expected
        .iter()
        .map(|item| (item.dir_name(), item))
        .collect();
    let mut seen_expected = BTreeSet::new();
    let mut valid_dirs = BTreeSet::new();
    let entries = fs::read_dir(dir)
        .map_err(|error| format!("cannot list vendor directory {}: {error}", dir.display()))?;
    for entry in entries {
        let entry =
            entry.map_err(|error| format!("cannot read entry in {}: {error}", dir.display()))?;
        let name = entry.file_name().to_string_lossy().into_owned();
        if !expected_dirs.contains_key(&name) {
            integrity_problems.push(format!(
                "vendor directory {} contains unexpected entry `{name}`",
                dir.display()
            ));
            continue;
        }
        seen_expected.insert(name.clone());
        let file_type = entry
            .file_type()
            .map_err(|error| format!("cannot stat entry `{name}` in {}: {error}", dir.display()))?;
        if file_type.is_symlink() || !file_type.is_dir() {
            integrity_problems.push(format!(
                "vendor directory {} entry `{name}` must be a real directory (not a symlink or file)",
                dir.display()
            ));
            continue;
        }
        valid_dirs.insert(name);
    }
    for (dir_name, item) in &expected_dirs {
        if !seen_expected.contains(dir_name) {
            integrity_problems.push(format!(
                "vendor directory {} is missing crate `{dir_name}`",
                dir.display()
            ));
            continue;
        }
        if !valid_dirs.contains(dir_name) {
            continue;
        }
        let crate_dir = dir.join(dir_name);
        verify_unpacked_crate(&crate_dir, item, &mut integrity_problems)?;
    }
    Ok((mount_problems, integrity_problems))
}

fn verify_unpacked_crate(
    crate_dir: &Path,
    expected: &LockedCrate,
    problems: &mut Vec<String>,
) -> Result<(), String> {
    let checksum_path = crate_dir.join(".cargo-checksum.json");
    let checksum_meta = match fs::symlink_metadata(&checksum_path) {
        Ok(meta) => meta,
        Err(error) => {
            problems.push(format!(
                "vendored crate {}: cannot read .cargo-checksum.json: {error}",
                expected.dir_name()
            ));
            return Ok(());
        }
    };
    if checksum_meta.file_type().is_symlink() || !checksum_meta.file_type().is_file() {
        problems.push(format!(
            "vendored crate {}: .cargo-checksum.json must be a regular file",
            expected.dir_name()
        ));
        return Ok(());
    }
    let raw = match fs::read_to_string(&checksum_path) {
        Ok(raw) => raw,
        Err(error) => {
            problems.push(format!(
                "vendored crate {}: cannot read .cargo-checksum.json: {error}",
                expected.dir_name()
            ));
            return Ok(());
        }
    };
    let parsed: Value = match serde_json::from_str(&raw) {
        Ok(value) => value,
        Err(error) => {
            problems.push(format!(
                "vendored crate {}: invalid .cargo-checksum.json: {error}",
                expected.dir_name()
            ));
            return Ok(());
        }
    };
    let package = parsed.get("package").and_then(Value::as_str);
    if package != Some(expected.checksum.as_str()) {
        problems.push(format!(
            "vendored crate {}: .cargo-checksum.json package digest {:?} does not match Cargo.lock {}",
            expected.dir_name(),
            package,
            expected.checksum
        ));
        return Ok(());
    }
    let Some(files_map) = parsed.get("files").and_then(Value::as_object) else {
        problems.push(format!(
            "vendored crate {}: .cargo-checksum.json has no files map",
            expected.dir_name()
        ));
        return Ok(());
    };
    verify_crate_files(crate_dir, expected, files_map, problems)
}

fn verify_crate_files(
    crate_dir: &Path,
    expected: &LockedCrate,
    files_map: &Map<String, Value>,
    problems: &mut Vec<String>,
) -> Result<(), String> {
    let mut disk_files: BTreeMap<String, Vec<u8>> = BTreeMap::new();
    for entry in walkdir::WalkDir::new(crate_dir).follow_links(false) {
        let entry = entry.map_err(|error| {
            format!(
                "cannot walk vendored crate {}: {error}",
                expected.dir_name()
            )
        })?;
        let path = entry.path();
        if path == crate_dir {
            continue;
        }
        let rel = path.strip_prefix(crate_dir).map_err(|error| {
            format!(
                "cannot strip prefix in vendored crate {}: {error}",
                expected.dir_name()
            )
        })?;
        let file_type = entry.file_type();
        if file_type.is_symlink() {
            problems.push(format!(
                "vendored crate {}: disallowed symlink `{}`",
                expected.dir_name(),
                rel.display()
            ));
            continue;
        }
        if file_type.is_dir() {
            continue;
        }
        if !file_type.is_file() {
            problems.push(format!(
                "vendored crate {}: disallowed non-regular entry `{}`",
                expected.dir_name(),
                rel.display()
            ));
            continue;
        }
        if rel == Path::new(".cargo-checksum.json") {
            continue;
        }
        let Some(rel_str) = rel.to_str() else {
            problems.push(format!(
                "vendored crate {}: non-UTF-8 path `{}`",
                expected.dir_name(),
                rel.display()
            ));
            continue;
        };
        let bytes = fs::read(path).map_err(|error| {
            format!(
                "cannot read {} in vendored crate {}: {error}",
                rel_str,
                expected.dir_name()
            )
        })?;
        disk_files.insert(rel_str.to_string(), bytes);
    }
    for (rel, expected_val) in files_map {
        let Some(expected_digest) = expected_val.as_str() else {
            problems.push(format!(
                "vendored crate {}: non-string digest for `{rel}` in .cargo-checksum.json",
                expected.dir_name()
            ));
            continue;
        };
        match disk_files.remove(rel) {
            None => problems.push(format!(
                "vendored crate {}: file `{rel}` listed in .cargo-checksum.json is missing",
                expected.dir_name()
            )),
            Some(bytes) => {
                let actual = sha256(&bytes);
                if actual != expected_digest {
                    problems.push(format!(
                        "vendored crate {}: file `{rel}` checksum mismatch (expected {expected_digest}, got {actual})",
                        expected.dir_name()
                    ));
                }
            }
        }
    }
    for extra in disk_files.keys() {
        problems.push(format!(
            "vendored crate {}: unexpected file `{extra}` not listed in .cargo-checksum.json",
            expected.dir_name()
        ));
    }
    Ok(())
}

/// Returns the bundled Lean linker wrapper `<lean_bin>/leanc` when running on
/// `linux-aarch64` with an absolute `lean_bin` directory containing a regular
/// `leanc` file.
///
/// Minimal `linux-aarch64` proof containers ship no system `/usr/bin/cc`, so
/// offline vendored Cargo builds reuse the pinned Lean toolchain's bundled
/// `leanc` wrapper to link host `build.rs` scripts.
pub fn linux_host_linker(host: Option<&str>, lean_bin: &Path) -> Option<PathBuf> {
    if host != Some(LINUX_HOST) || !lean_bin.is_absolute() {
        return None;
    }
    let leanc = lean_bin.join("leanc");
    leanc.is_file().then_some(leanc)
}

/// Cargo `--config` arguments that redirect `crates-io` to the read-only
/// directory source `dir` while keeping `CARGO_NET_OFFLINE=true`, and
/// optionally configure `target.aarch64-unknown-linux-gnu.linker` to
/// `host_linker`.
pub fn cargo_config_args(dir: &Path, host_linker: Option<&Path>) -> Result<Vec<String>, String> {
    if !dir.is_absolute() {
        return Err(format!(
            "vendor path {} must be an absolute path",
            dir.display()
        ));
    }
    let dir_text = environment::text(dir)?;
    let quoted = serde_json::to_string(&dir_text)
        .map_err(|error| format!("cannot quote vendor path {dir_text}: {error}"))?;
    let mut args = vec![
        "--config".to_string(),
        "source.crates-io.replace-with=\"vendored-sources\"".to_string(),
        "--config".to_string(),
        format!("source.vendored-sources.directory={quoted}"),
    ];
    if let Some(linker) = host_linker {
        if !linker.is_absolute() {
            return Err(format!(
                "host linker path {} must be an absolute path",
                linker.display()
            ));
        }
        let linker_text = environment::text(linker)?;
        let quoted_linker = serde_json::to_string(&linker_text)
            .map_err(|error| format!("cannot quote host linker path {linker_text}: {error}"))?;
        args.push("--config".to_string());
        args.push(format!("target.{LINUX_HOST_TRIPLE}.linker={quoted_linker}"));
    }
    Ok(args)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::repo;
    use crate::scratch::Scratch;

    fn gzip_bytes(raw: &[u8]) -> Vec<u8> {
        let mut child = Command::new("gzip")
            .arg("-c")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("spawn gzip");
        let mut stdin = child.stdin.take().expect("stdin");
        let output = std::thread::scope(|scope| {
            let writer = scope.spawn(move || {
                stdin.write_all(raw).expect("write gzip stdin");
                drop(stdin);
            });
            let output = child.wait_with_output().expect("wait gzip");
            writer.join().expect("join writer");
            output
        });
        assert!(output.status.success(), "gzip failed");
        output.stdout
    }

    fn build_crate_archive(dir_name: &str, files: &[(&str, &[u8])]) -> Vec<u8> {
        let mut tar_buf = Vec::new();
        {
            let mut builder = tar::Builder::new(&mut tar_buf);
            for (rel, content) in files {
                let mut header = tar::Header::new_gnu();
                header.set_size(content.len() as u64);
                header.set_mode(0o644);
                header.set_cksum();
                let path = format!("{dir_name}/{rel}");
                builder
                    .append_data(&mut header, path, *content)
                    .expect("append file");
            }
            builder.finish().expect("finish tar");
        }
        gzip_bytes(&tar_buf)
    }

    fn sample_lock(name: &str, version: &str, checksum: &str) -> String {
        format!(
            "version = 4\n\n[[package]]\nname = \"demo\"\nversion = \"0.1.0\"\n\n\
             [[package]]\nname = \"{name}\"\nversion = \"{version}\"\n\
             source = \"registry+https://github.com/rust-lang/crates.io-index\"\n\
             checksum = \"{checksum}\"\n"
        )
    }

    #[test]
    fn fetches_verifies_and_checks_locked_crates_from_cache() {
        let scratch = Scratch::temporary("vendor-ok");
        let archive = build_crate_archive(
            "num-traits-0.2.19",
            &[
                (
                    "Cargo.toml",
                    b"[package]\nname = \"num-traits\"\nversion = \"0.2.19\"\n",
                ),
                ("src/lib.rs", b"pub fn one() -> u32 { 1 }\n"),
            ],
        );
        let checksum = sha256(&archive);
        let lock = sample_lock("num-traits", "0.2.19", &checksum);
        let crates_txt = "num-traits\n";
        scratch.write("Cargo.lock", &lock);
        scratch.write("guard/crates.txt", crates_txt);
        let cache = scratch.0.join("cache");
        fs::create_dir_all(&cache).expect("cache dir");
        fs::write(cache.join("num-traits-0.2.19.crate"), &archive).expect("write archive");

        let out = scratch.0.join("vendor");
        let fetched = fetch_all(&scratch.0, &out, Some(&cache)).expect("fetch_all succeeds");
        assert_eq!(
            fetched,
            [LockedCrate {
                name: "num-traits".to_string(),
                version: "0.2.19".to_string(),
                checksum: checksum.clone(),
            }]
        );
        let checksum_file: Value = serde_json::from_str(
            &fs::read_to_string(out.join("num-traits-0.2.19/.cargo-checksum.json"))
                .expect("checksum json"),
        )
        .expect("parse json");
        assert_eq!(checksum_file["package"], checksum);
        assert!(checksum_file["files"]["Cargo.toml"].is_string());
        assert!(checksum_file["files"]["src/lib.rs"].is_string());

        let (mount_problems, integrity_problems) =
            check_dir(&lock, crates_txt, &out, false).expect("check_dir succeeds");
        assert!(mount_problems.is_empty(), "{mount_problems:?}");
        assert!(integrity_problems.is_empty(), "{integrity_problems:?}");
    }

    #[test]
    fn rejects_a_crate_whose_checksum_does_not_match_cargo_lock() {
        let scratch = Scratch::temporary("vendor-bad-checksum");
        let mut archive = build_crate_archive(
            "num-bigint-0.4.8",
            &[(
                "Cargo.toml",
                b"[package]\nname = \"num-bigint\"\nversion = \"0.4.8\"\n",
            )],
        );
        let expected_checksum = sha256(&archive);
        // Flip one byte in the downloaded archive so its SHA-256 differs from Cargo.lock.
        let last = archive.len() - 1;
        archive[last] ^= 0xff;
        let actual_checksum = sha256(&archive);
        assert_ne!(expected_checksum, actual_checksum);

        let lock = sample_lock("num-bigint", "0.4.8", &expected_checksum);
        scratch.write("Cargo.lock", &lock);
        scratch.write("guard/crates.txt", "num-bigint\n");
        let cache = scratch.0.join("cache");
        fs::create_dir_all(&cache).expect("cache dir");
        fs::write(cache.join("num-bigint-0.4.8.crate"), &archive).expect("write tampered archive");

        let out = scratch.0.join("vendor");
        let error =
            fetch_all(&scratch.0, &out, Some(&cache)).expect_err("checksum mismatch must fail");
        assert!(error.contains("checksum mismatch"), "{error}");
        assert!(error.contains(&expected_checksum), "{error}");
        assert!(error.contains(&actual_checksum), "{error}");
        assert!(
            !out.join("num-bigint-0.4.8").exists(),
            "failed verification must leave no unpacked crate directory"
        );
    }

    #[test]
    fn check_dir_rejects_tampered_file_extra_entry_or_wrong_package_digest() {
        let scratch = Scratch::temporary("vendor-tamper");
        let archive = build_crate_archive(
            "num-integer-0.1.47",
            &[("src/lib.rs", b"pub fn zero() -> u32 { 0 }\n")],
        );
        let checksum = sha256(&archive);
        let lock = sample_lock("num-integer", "0.1.47", &checksum);
        let crates_txt = "num-integer\n";
        scratch.write("Cargo.lock", &lock);
        scratch.write("guard/crates.txt", crates_txt);
        let cache = scratch.0.join("cache");
        fs::create_dir_all(&cache).expect("cache dir");
        fs::write(cache.join("num-integer-0.1.47.crate"), &archive).expect("write archive");
        let out = scratch.0.join("vendor");
        fetch_all(&scratch.0, &out, Some(&cache)).expect("fetch");

        // 1. Writable mount check fails when require_read_only is true,
        // including when `.kalyx-vendor-probe` already exists.
        let (mount_problems, integrity_problems) =
            check_dir(&lock, crates_txt, &out, true).expect("check_dir");
        assert!(
            mount_problems.iter().any(|p| p.contains("is writable")),
            "{mount_problems:?}"
        );
        assert!(integrity_problems.is_empty(), "{integrity_problems:?}");

        fs::write(out.join(".kalyx-vendor-probe"), b"stale").expect("probe file");
        let (mount_problems, _) = check_dir(&lock, crates_txt, &out, true).expect("check_dir");
        assert!(
            mount_problems
                .iter()
                .any(|p| p.contains("read-only probe failed unexpectedly")),
            "{mount_problems:?}"
        );
        fs::remove_file(out.join(".kalyx-vendor-probe")).expect("remove probe");

        // Relative vendor paths are rejected.
        let rel_err =
            check_dir(&lock, crates_txt, Path::new("relative-vendor"), false).expect_err("rel");
        assert!(rel_err.contains("must be an absolute path"), "{rel_err}");
        let cfg_err = cargo_config_args(Path::new("relative-vendor"), None).expect_err("rel cfg");
        assert!(cfg_err.contains("must be an absolute path"), "{cfg_err}");

        // 2. Tamper with an unpacked file, add an extra file inside the crate,
        // add a symlink inside the crate, and add an unexpected top-level dir.
        fs::write(
            out.join("num-integer-0.1.47/src/lib.rs"),
            b"pub fn zero() -> u32 { 1 }\n",
        )
        .expect("tamper file");
        fs::write(out.join("num-integer-0.1.47/extra.rs"), b"// rogue\n").expect("extra file");
        #[cfg(unix)]
        std::os::unix::fs::symlink(
            out.join("num-integer-0.1.47/src/lib.rs"),
            out.join("num-integer-0.1.47/link.rs"),
        )
        .expect("inner symlink");
        fs::create_dir_all(out.join("rogue-0.0.1")).expect("rogue dir");
        let (_, integrity_problems) = check_dir(&lock, crates_txt, &out, false).expect("check_dir");
        assert!(
            integrity_problems
                .iter()
                .any(|p| p.contains("checksum mismatch")),
            "{integrity_problems:?}"
        );
        assert!(
            integrity_problems
                .iter()
                .any(|p| p.contains("unexpected file `extra.rs`")),
            "{integrity_problems:?}"
        );
        #[cfg(unix)]
        assert!(
            integrity_problems
                .iter()
                .any(|p| p.contains("disallowed symlink `link.rs`")),
            "{integrity_problems:?}"
        );
        assert!(
            integrity_problems
                .iter()
                .any(|p| p.contains("unexpected entry `rogue-0.0.1`")),
            "{integrity_problems:?}"
        );

        // 3. Missing file listed in .cargo-checksum.json.
        fs::remove_file(out.join("num-integer-0.1.47/src/lib.rs")).expect("rm lib.rs");
        let (_, integrity_problems) = check_dir(&lock, crates_txt, &out, false).expect("check_dir");
        assert!(
            integrity_problems
                .iter()
                .any(|p| p.contains("file `src/lib.rs` listed in .cargo-checksum.json is missing")),
            "{integrity_problems:?}"
        );

        // 4. Wrong "package" digest in .cargo-checksum.json.
        fs::write(
            out.join("num-integer-0.1.47/.cargo-checksum.json"),
            format!(r#"{{"files":{{}},"package":"{}"}}"#, "0".repeat(64)),
        )
        .expect("bad package digest");
        let (_, integrity_problems) = check_dir(&lock, crates_txt, &out, false).expect("check_dir");
        assert!(
            integrity_problems
                .iter()
                .any(|p| p.contains("package digest")),
            "{integrity_problems:?}"
        );

        // 5. Symlinked .cargo-checksum.json is rejected before reading.
        #[cfg(unix)]
        {
            let target_json = scratch.0.join("elsewhere.json");
            fs::write(
                &target_json,
                format!(r#"{{"files":{{}},"package":"{checksum}"}}"#),
            )
            .expect("target json");
            fs::remove_file(out.join("num-integer-0.1.47/.cargo-checksum.json"))
                .expect("rm checksum");
            std::os::unix::fs::symlink(
                &target_json,
                out.join("num-integer-0.1.47/.cargo-checksum.json"),
            )
            .expect("symlink checksum");
            let (_, integrity_problems) =
                check_dir(&lock, crates_txt, &out, false).expect("check_dir");
            assert!(
                integrity_problems
                    .iter()
                    .any(|p| p.contains(".cargo-checksum.json must be a regular file")),
                "{integrity_problems:?}"
            );
        }

        // 6. Top-level crate directory replaced by a symlink is rejected.
        #[cfg(unix)]
        {
            let real_dir = scratch.0.join("external-crate");
            fs::create_dir_all(&real_dir).expect("external dir");
            fs::write(
                real_dir.join(".cargo-checksum.json"),
                format!(r#"{{"files":{{}},"package":"{checksum}"}}"#),
            )
            .expect("external checksum");
            fs::remove_dir_all(out.join("num-integer-0.1.47")).expect("rm crate dir");
            std::os::unix::fs::symlink(&real_dir, out.join("num-integer-0.1.47"))
                .expect("top-level symlink");
            let (_, integrity_problems) =
                check_dir(&lock, crates_txt, &out, false).expect("check_dir");
            assert!(
                integrity_problems
                    .iter()
                    .any(|p| p.contains("must be a real directory")),
                "{integrity_problems:?}"
            );
            fs::remove_file(out.join("num-integer-0.1.47")).expect("rm symlink");
        }

        // 7. Missing expected crate directory.
        let _ = fs::remove_dir_all(out.join("num-integer-0.1.47"));
        let (_, integrity_problems) = check_dir(&lock, crates_txt, &out, false).expect("check_dir");
        assert!(
            integrity_problems
                .iter()
                .any(|p| p.contains("is missing crate `num-integer-0.1.47`")),
            "{integrity_problems:?}"
        );
    }

    #[test]
    fn rejects_symlink_hardlink_or_path_traversal_in_crate_archive() {
        let scratch = Scratch::temporary("vendor-tar-attacks");
        let out = scratch.0.join("vendor");
        fs::create_dir_all(&out).expect("out dir");

        // 1. Symlink entry.
        let mut tar_buf = Vec::new();
        {
            let mut builder = tar::Builder::new(&mut tar_buf);
            let mut header = tar::Header::new_gnu();
            header.set_entry_type(EntryType::Symlink);
            header.set_size(0);
            header.set_mode(0o777);
            builder
                .append_link(&mut header, "num-rational-0.4.2/evil", "/etc/passwd")
                .expect("append symlink");
            builder.finish().expect("finish tar");
        }
        let compressed = gzip_bytes(&tar_buf);
        let expected = LockedCrate {
            name: "num-rational".to_string(),
            version: "0.4.2".to_string(),
            checksum: sha256(&compressed),
        };
        let error = unpack_verified_crate(&compressed, &expected, &out)
            .expect_err("symlink entry must be rejected");
        assert!(error.contains("disallowed tar type"), "{error}");
        assert!(!out.join("num-rational-0.4.2").exists());

        // 2. Hardlink entry.
        let mut tar_buf = Vec::new();
        {
            let mut builder = tar::Builder::new(&mut tar_buf);
            let mut header = tar::Header::new_gnu();
            header.set_entry_type(EntryType::Link);
            header.set_size(0);
            header.set_mode(0o644);
            builder
                .append_link(
                    &mut header,
                    "num-rational-0.4.2/hard",
                    "num-rational-0.4.2/Cargo.toml",
                )
                .expect("append hardlink");
            builder.finish().expect("finish tar");
        }
        let compressed = gzip_bytes(&tar_buf);
        let expected = LockedCrate {
            name: "num-rational".to_string(),
            version: "0.4.2".to_string(),
            checksum: sha256(&compressed),
        };
        let error = unpack_verified_crate(&compressed, &expected, &out)
            .expect_err("hardlink entry must be rejected");
        assert!(error.contains("disallowed tar type"), "{error}");

        // 3. Outside-root entry (`other-0.1.0/src/lib.rs`).
        let compressed = build_crate_archive("other-0.1.0", &[("src/lib.rs", b"")]);
        let expected = LockedCrate {
            name: "num-rational".to_string(),
            version: "0.4.2".to_string(),
            checksum: sha256(&compressed),
        };
        let error = unpack_verified_crate(&compressed, &expected, &out)
            .expect_err("outside-root path must be rejected");
        assert!(error.contains("outside `num-rational-0.4.2/`"), "{error}");

        // 4. `..` path traversal written directly into a raw GNU tar header.
        let mut raw_tar = vec![0u8; 2048];
        let name_bytes = b"num-rational-0.4.2/../escape.rs";
        raw_tar[..name_bytes.len()].copy_from_slice(name_bytes);
        raw_tar[100..108].copy_from_slice(b"0000644\0");
        raw_tar[108..116].copy_from_slice(b"0000000\0");
        raw_tar[116..124].copy_from_slice(b"0000000\0");
        raw_tar[124..136].copy_from_slice(b"00000000000\0");
        raw_tar[136..148].copy_from_slice(b"00000000000\0");
        raw_tar[148..156].copy_from_slice(b"        ");
        raw_tar[156] = b'0';
        raw_tar[257..263].copy_from_slice(b"ustar\0");
        raw_tar[263..265].copy_from_slice(b"00");
        let cksum: u32 = raw_tar[..512].iter().map(|&b| u32::from(b)).sum();
        let cksum_str = format!("{cksum:06o}\0 ");
        raw_tar[148..156].copy_from_slice(cksum_str.as_bytes());
        let compressed = gzip_bytes(&raw_tar);
        let expected = LockedCrate {
            name: "num-rational".to_string(),
            version: "0.4.2".to_string(),
            checksum: sha256(&compressed),
        };
        let error = unpack_verified_crate(&compressed, &expected, &out)
            .expect_err("parent traversal must be rejected");
        assert!(error.contains("disallowed path"), "{error}");
        assert!(!out.join("escape.rs").exists());
    }

    #[test]
    fn unpacks_large_incompressible_crate_archive_without_pipe_deadlock() {
        let scratch = Scratch::temporary("vendor-large");
        // > 256 KiB incompressible deterministic payload -> > 128 KiB gzipped,
        // exceeding both Linux (64 KiB) and macOS pipe buffer sizes.
        let mut payload = vec![0u8; 300 * 1024];
        let mut state: u64 = 0x9e37_79b9_7f4a_7c15;
        for byte in &mut payload {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
            *byte = (state >> 56) as u8;
        }
        let archive = build_crate_archive("num-bigint-0.4.8", &[("data.bin", &payload)]);
        assert!(
            archive.len() > 128 * 1024,
            "compressed archive {} B should exceed 128 KiB",
            archive.len()
        );
        let expected = LockedCrate {
            name: "num-bigint".to_string(),
            version: "0.4.8".to_string(),
            checksum: sha256(&archive),
        };
        let out = scratch.0.join("vendor");
        fs::create_dir_all(&out).expect("out dir");
        unpack_verified_crate(&archive, &expected, &out)
            .expect("large archive must decompress without pipe deadlock");
        let unpacked = fs::read(out.join("num-bigint-0.4.8/data.bin")).expect("unpacked payload");
        assert_eq!(unpacked, payload);
    }

    #[test]
    fn rejects_non_crates_io_registry_and_traversal_names_or_versions() {
        let checksum = "a".repeat(64);
        // 1. Non-crates.io registry source.
        let bad_registry = format!(
            "version = 4\n\n[[package]]\nname = \"demo\"\nversion = \"0.1.0\"\n\n\
             [[package]]\nname = \"num-traits\"\nversion = \"0.2.19\"\n\
             source = \"registry+https://evil.example/index\"\n\
             checksum = \"{checksum}\"\n"
        );
        let error = locked_registry_crates(&bad_registry, "num-traits\n")
            .expect_err("non-crates.io registry must be rejected");
        assert!(error.contains(CRATES_IO_SOURCE), "{error}");

        // 2. Traversal version in Cargo.lock.
        let bad_version = sample_lock("num-traits", "0.2.19/../../num-traits", &checksum);
        let error = locked_registry_crates(&bad_version, "num-traits\n")
            .expect_err("traversal version must be rejected");
        assert!(error.contains("invalid version"), "{error}");

        // 3. Traversal crate name in Cargo.lock and guard/crates.txt.
        let bad_name = sample_lock("../evil", "0.1.0", &checksum);
        let error = locked_registry_crates(&bad_name, "num-traits\n")
            .expect_err("traversal name in Cargo.lock must be rejected");
        assert!(error.contains("invalid package name"), "{error}");
        let ok_lock = sample_lock("num-traits", "0.2.19", &checksum);
        let error = locked_registry_crates(&ok_lock, "../evil\n")
            .expect_err("traversal name in guard/crates.txt must be rejected");
        assert!(error.contains("invalid crate name"), "{error}");

        // 4. Direct unpack_verified_crate call with traversal version.
        let scratch = Scratch::temporary("vendor-bad-meta");
        let bad_item = LockedCrate {
            name: "num-traits".to_string(),
            version: "../0.2.19".to_string(),
            checksum,
        };
        let error = unpack_verified_crate(b"", &bad_item, &scratch.0)
            .expect_err("direct unpack with traversal version must fail");
        assert!(error.contains("invalid crate version"), "{error}");
    }

    #[test]
    fn locked_registry_crates_reads_the_committed_lock_and_allow_list() {
        let root = repo::root();
        let lock_text = fs::read_to_string(root.join("Cargo.lock")).expect("Cargo.lock");
        let crates_text =
            fs::read_to_string(root.join(crate::guard::CRATES)).expect("guard/crates.txt");
        let locked = locked_registry_crates(&lock_text, &crates_text)
            .expect("committed Cargo.lock and guard/crates.txt match");
        let names: Vec<&str> = locked.iter().map(|item| item.name.as_str()).collect();
        assert_eq!(
            names,
            [
                "autocfg",
                "block-buffer",
                "cfg-if",
                "cpufeatures",
                "crypto-common",
                "digest",
                "hybrid-array",
                "libc",
                "num-bigint",
                "num-integer",
                "num-rational",
                "num-traits",
                "sha2",
                "typenum",
            ]
        );
    }

    #[test]
    fn cargo_config_args_replaces_crates_io_with_vendored_sources() {
        let args = cargo_config_args(Path::new("/kalyx-vendor"), None).expect("args");
        assert_eq!(
            args,
            [
                "--config",
                "source.crates-io.replace-with=\"vendored-sources\"",
                "--config",
                "source.vendored-sources.directory=\"/kalyx-vendor\"",
            ]
        );

        let linker = Path::new("/opt/krepi-formal/lean/bin/leanc");
        let with_linker =
            cargo_config_args(Path::new("/kalyx-vendor"), Some(linker)).expect("args with linker");
        assert_eq!(
            with_linker,
            [
                "--config",
                "source.crates-io.replace-with=\"vendored-sources\"",
                "--config",
                "source.vendored-sources.directory=\"/kalyx-vendor\"",
                "--config",
                "target.aarch64-unknown-linux-gnu.linker=\"/opt/krepi-formal/lean/bin/leanc\"",
            ]
        );

        let rel_err = cargo_config_args(Path::new("/kalyx-vendor"), Some(Path::new("lean/leanc")))
            .expect_err("relative host linker must be rejected");
        assert!(rel_err.contains("must be an absolute path"), "{rel_err}");
    }

    #[test]
    fn linux_host_linker_selects_bundled_leanc_only_on_linux_aarch64() {
        let scratch = Scratch::temporary("vendor-host-linker");
        let lean_bin = scratch.0.join("lean/bin");
        fs::create_dir_all(&lean_bin).expect("create lean/bin");

        // Missing leanc file returns None even on linux-aarch64.
        assert_eq!(linux_host_linker(Some("linux-aarch64"), &lean_bin), None);

        let leanc = lean_bin.join("leanc");
        fs::write(&leanc, b"#!/bin/sh\n").expect("write leanc");

        assert_eq!(linux_host_linker(None, &lean_bin), None);
        assert_eq!(linux_host_linker(Some("darwin-arm64"), &lean_bin), None);
        assert_eq!(
            linux_host_linker(Some("linux-aarch64"), Path::new("lean/bin")),
            None
        );
        assert_eq!(
            linux_host_linker(Some("linux-aarch64"), &lean_bin),
            Some(leanc)
        );
    }
}
