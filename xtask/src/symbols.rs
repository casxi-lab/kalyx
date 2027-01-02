//! The `kalyx-symbols` step: verifies that no compiled library of the
//! dependency closure of `kalyx` calls platform math library (`libm`) or
//! compiler-rt `powi` routines or references library `fma`/`fmaf` symbols, and
//! that those of `kalyx` and `sha2` contain no runtime CPU-probing or hardware
//! SHA-256/SHA-512 backend symbols.
//!
//! The step builds the `kalyx` library target in both the `dev` and `release`
//! profiles (`cargo build --lib --locked` and `cargo build --lib --release
//! --locked`) and inspects every object member inside the `.rlib` archive of
//! every library that Cargo reports for the build, directly in pure Rust by
//! parsing the `ar` container (BSD and GNU long-filename formats) and each
//! object's native symbol table (`LC_SYMTAB` for 64-bit Mach-O on macOS;
//! `SHT_SYMTAB` and `SHT_DYNSYM` for 64-bit ELF on Linux). The library of a
//! build dependency is among them, since the report does not tell it apart.
//!
//! The CPU-probing symbols are looked for in `kalyx` and `sha2` alone: the
//! package `cpufeatures` carries its name in every symbol that it defines, and
//! with the software backend `sha2` refers to none of them.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use serde_json::Value;

use crate::check::{self, Facts};

/// Library fused multiply-add symbols that compiled library artifacts must
/// never reference or export as C symbols.
pub const FORBIDDEN_FMA: &[&str] = &["fma", "fmaf", "fmal", "__fma", "__fmaf", "__fmal"];

/// Compiler-rt floating-point power helpers (`f64::powi` / `f32::powi`) that
/// compiled library artifacts must not call.
pub const FORBIDDEN_COMPILER_RT: &[&str] = &["__powidf2", "__powisf2"];

/// Runtime CPU feature probing symbols and hardware SHA-256/SHA-512 backend
/// symbol markers that compiled `kalyx` and `sha2` library artifacts must
/// never reference or define.
pub const FORBIDDEN_CPU_PROBE_AND_HW_SHA2: &[&str] = &[
    "cpufeatures",
    "getauxval",
    "elf_aux_info",
    "sysctlbyname",
    "aarch64_sha2",
    "aarch64_sha3",
    "x86_sha",
    "x86_avx2",
    "loongarch64_asm",
    "riscv_zknh",
    "hwcap",
];

/// Platform math library (`libm`) transcendental, special, rounding,
/// remainder, min/max, scaling, and library square-root symbols (double,
/// single, long-double, and platform `sincos`/`exp10` helpers).
pub const FORBIDDEN_LIBM: &[&str] = &[
    // Transcendental and special functions.
    "sin",
    "sinf",
    "sinl",
    "cos",
    "cosf",
    "cosl",
    "tan",
    "tanf",
    "tanl",
    "sincos",
    "sincosf",
    "sincosl",
    "__sincos_stret",
    "__sincosf_stret",
    "asin",
    "asinf",
    "asinl",
    "acos",
    "acosf",
    "acosl",
    "atan",
    "atanf",
    "atanl",
    "atan2",
    "atan2f",
    "atan2l",
    "sinh",
    "sinhf",
    "sinhl",
    "cosh",
    "coshf",
    "coshl",
    "tanh",
    "tanhf",
    "tanhl",
    "asinh",
    "asinhf",
    "asinhl",
    "acosh",
    "acoshf",
    "acoshl",
    "atanh",
    "atanhf",
    "atanhl",
    "exp",
    "expf",
    "expl",
    "exp2",
    "exp2f",
    "exp2l",
    "exp10",
    "exp10f",
    "exp10l",
    "__exp10",
    "__exp10f",
    "__exp10l",
    "expm1",
    "expm1f",
    "expm1l",
    "log",
    "logf",
    "logl",
    "log2",
    "log2f",
    "log2l",
    "log10",
    "log10f",
    "log10l",
    "log1p",
    "log1pf",
    "log1pl",
    "pow",
    "powf",
    "powl",
    "cbrt",
    "cbrtf",
    "cbrtl",
    "hypot",
    "hypotf",
    "hypotl",
    "tgamma",
    "tgammaf",
    "tgammal",
    "lgamma",
    "lgammaf",
    "lgammal",
    "lgamma_r",
    "lgammaf_r",
    "lgammal_r",
    "erf",
    "erff",
    "erfl",
    "erfc",
    "erfcf",
    "erfcl",
    // Rounding, remainder, min/max, scaling, and library sqrt routines.
    "fdim",
    "fdimf",
    "fdiml",
    "fmin",
    "fminf",
    "fminl",
    "fmax",
    "fmaxf",
    "fmaxl",
    "fminimum",
    "fminimumf",
    "fminimuml",
    "fmaximum",
    "fmaximumf",
    "fmaximuml",
    "fmod",
    "fmodf",
    "fmodl",
    "remainder",
    "remainderf",
    "remainderl",
    "modf",
    "modff",
    "modfl",
    "frexp",
    "frexpf",
    "frexpl",
    "ldexp",
    "ldexpf",
    "ldexpl",
    "scalbn",
    "scalbnf",
    "scalbnl",
    "nextafter",
    "nextafterf",
    "nextafterl",
    "floor",
    "floorf",
    "floorl",
    "ceil",
    "ceilf",
    "ceill",
    "round",
    "roundf",
    "roundl",
    "roundeven",
    "roundevenf",
    "roundevenl",
    "lround",
    "lroundf",
    "lroundl",
    "llround",
    "llroundf",
    "llroundl",
    "trunc",
    "truncf",
    "truncl",
    "rint",
    "rintf",
    "rintl",
    "lrint",
    "lrintf",
    "lrintl",
    "llrint",
    "llrintf",
    "llrintl",
    "nearbyint",
    "nearbyintf",
    "nearbyintl",
    "sqrt",
    "sqrtf",
    "sqrtl",
];

/// One forbidden symbol finding in a compiled artifact.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Finding {
    pub member: String,
    pub symbol: String,
    pub kind: &'static str,
    pub undefined: bool,
}

/// Summary of scanning one compiled `.rlib` archive or `.o` object file.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct ScanReport {
    pub objects: usize,
    pub undefined_symbols: usize,
    pub findings: Vec<Finding>,
}

/// One symbol read from an ELF64 or Mach-O 64-bit object file.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Symbol {
    name: String,
    undefined: bool,
    external: bool,
}

#[derive(Clone, Copy)]
enum Endian {
    Little,
    Big,
}

impl Endian {
    fn u16(self, bytes: &[u8], at: usize) -> Result<u16, String> {
        let slice: [u8; 2] = bytes
            .get(at..at + 2)
            .ok_or_else(|| format!("unexpected end of object at byte {at}"))?
            .try_into()
            .expect("slice length is 2");
        Ok(match self {
            Endian::Little => u16::from_le_bytes(slice),
            Endian::Big => u16::from_be_bytes(slice),
        })
    }

    fn u32(self, bytes: &[u8], at: usize) -> Result<u32, String> {
        let slice: [u8; 4] = bytes
            .get(at..at + 4)
            .ok_or_else(|| format!("unexpected end of object at byte {at}"))?
            .try_into()
            .expect("slice length is 4");
        Ok(match self {
            Endian::Little => u32::from_le_bytes(slice),
            Endian::Big => u32::from_be_bytes(slice),
        })
    }

    fn u64(self, bytes: &[u8], at: usize) -> Result<u64, String> {
        let slice: [u8; 8] = bytes
            .get(at..at + 8)
            .ok_or_else(|| format!("unexpected end of object at byte {at}"))?
            .try_into()
            .expect("slice length is 8");
        Ok(match self {
            Endian::Little => u64::from_le_bytes(slice),
            Endian::Big => u64::from_be_bytes(slice),
        })
    }
}

/// The kind of a symbol that only `kalyx` and `sha2` may not hold.
const CPU_PROBE: &str = "runtime CPU-probe or hardware SHA-256 backend";

/// Classifies a normalized symbol name as forbidden (`library fma`,
/// `compiler-rt floating-point helper`, `platform math library (libm)`, or
/// `runtime CPU-probe or hardware SHA-256 backend`), or `None` when permitted.
pub fn classify_symbol(normalized: &str) -> Option<&'static str> {
    if FORBIDDEN_FMA.contains(&normalized) || is_mangled_library_fma(normalized) {
        Some("library fma")
    } else if FORBIDDEN_COMPILER_RT.contains(&normalized) {
        Some("compiler-rt floating-point helper")
    } else if FORBIDDEN_LIBM.contains(&normalized) {
        Some("platform math library (libm)")
    } else if is_cpu_probe_or_hw_sha2(normalized) {
        Some(CPU_PROBE)
    } else {
        None
    }
}

/// Detects runtime CPU-probing routines (`cpufeatures`, OS auxv/sysctl probes,
/// `hwcap`) and hardware SHA-256/SHA-512 backend symbols in C or Rust-mangled
/// symbol names.
fn is_cpu_probe_or_hw_sha2(symbol: &str) -> bool {
    FORBIDDEN_CPU_PROBE_AND_HW_SHA2
        .iter()
        .any(|marker| symbol.contains(marker))
}

/// Detects Rust-mangled symbols belonging to external `libm` or
/// `compiler_builtins` FMA implementations without flagging kalyx's own
/// `binary64::primitive::fma` wrapper.
fn is_mangled_library_fma(symbol: &str) -> bool {
    let external_math_crate = symbol.contains("4libm") || symbol.contains("17compiler_builtins");
    let fma_item = symbol.contains("3fma") || symbol.contains("4fmaf") || symbol.contains("4fmal");
    external_math_crate && fma_item
}

/// Reads a NUL-terminated string starting at `offset` inside `strtab`.
fn c_string(strtab: &[u8], offset: usize) -> Result<&str, String> {
    let tail = strtab
        .get(offset..)
        .ok_or_else(|| format!("string table offset {offset} out of bounds"))?;
    let end = tail
        .iter()
        .position(|&b| b == 0)
        .ok_or_else(|| format!("unterminated string at offset {offset}"))?;
    std::str::from_utf8(&tail[..end])
        .map_err(|_| format!("non-UTF-8 symbol name at offset {offset}"))
}

/// Parses symbols from a 64-bit Mach-O object file via `LC_SYMTAB`.
fn parse_macho64_symbols(bytes: &[u8], endian: Endian) -> Result<Vec<Symbol>, String> {
    const MH_HEADER_SIZE: usize = 32;
    const LC_SYMTAB: u32 = 0x2;
    const N_STAB: u8 = 0xe0;
    const N_TYPE: u8 = 0x0e;
    const N_UNDF: u8 = 0x00;
    const N_EXT: u8 = 0x01;
    const NLIST64_SIZE: usize = 16;

    if bytes.len() < MH_HEADER_SIZE {
        return Err("truncated 64-bit Mach-O header".to_string());
    }
    let ncmds = usize::try_from(endian.u32(bytes, 16)?).map_err(|_| "ncmds overflow")?;
    let sizeofcmds = usize::try_from(endian.u32(bytes, 20)?).map_err(|_| "sizeofcmds overflow")?;
    let cmds_end = MH_HEADER_SIZE
        .checked_add(sizeofcmds)
        .ok_or("Mach-O load commands size overflow")?;
    if cmds_end > bytes.len() {
        return Err("Mach-O load commands extend past end of object".to_string());
    }

    let mut symbols = Vec::new();
    let mut off = MH_HEADER_SIZE;
    for _ in 0..ncmds {
        if off + 8 > cmds_end {
            return Err("truncated Mach-O load command".to_string());
        }
        let cmd = endian.u32(bytes, off)?;
        let cmdsize =
            usize::try_from(endian.u32(bytes, off + 4)?).map_err(|_| "cmdsize overflow")?;
        if cmdsize < 8 || off.checked_add(cmdsize).is_none_or(|end| end > cmds_end) {
            return Err(format!("invalid Mach-O load command size {cmdsize}"));
        }
        if cmd == LC_SYMTAB {
            if cmdsize < 24 {
                return Err("truncated Mach-O LC_SYMTAB load command".to_string());
            }
            let symoff =
                usize::try_from(endian.u32(bytes, off + 8)?).map_err(|_| "symoff overflow")?;
            let nsyms =
                usize::try_from(endian.u32(bytes, off + 12)?).map_err(|_| "nsyms overflow")?;
            let stroff =
                usize::try_from(endian.u32(bytes, off + 16)?).map_err(|_| "stroff overflow")?;
            let strsize =
                usize::try_from(endian.u32(bytes, off + 20)?).map_err(|_| "strsize overflow")?;

            let sym_bytes = nsyms
                .checked_mul(NLIST64_SIZE)
                .and_then(|len| symoff.checked_add(len))
                .ok_or("Mach-O symbol table bounds overflow")?;
            let str_end = stroff
                .checked_add(strsize)
                .ok_or("Mach-O string table bounds overflow")?;
            if sym_bytes > bytes.len() || str_end > bytes.len() {
                return Err("Mach-O symbol or string table extends past end of object".to_string());
            }
            let strtab = &bytes[stroff..str_end];
            for i in 0..nsyms {
                let entry = symoff + i * NLIST64_SIZE;
                let n_strx =
                    usize::try_from(endian.u32(bytes, entry)?).map_err(|_| "n_strx overflow")?;
                let n_type = bytes[entry + 4];
                if (n_type & N_STAB) != 0 {
                    continue;
                }
                let n_value = endian.u64(bytes, entry + 8)?;
                let raw = c_string(strtab, n_strx)?;
                if raw.is_empty() {
                    continue;
                }
                // Mach-O prepends one underscore to C symbol names.
                let normalized = raw.strip_prefix('_').unwrap_or(raw).to_string();
                let undefined = (n_type & N_TYPE) == N_UNDF && n_value == 0;
                let external = (n_type & N_EXT) != 0;
                symbols.push(Symbol {
                    name: normalized,
                    undefined,
                    external,
                });
            }
        }
        off += cmdsize;
    }
    Ok(symbols)
}

/// Parses symbols from a 64-bit ELF object file via `SHT_SYMTAB` and
/// `SHT_DYNSYM`.
fn parse_elf64_symbols(bytes: &[u8]) -> Result<Vec<Symbol>, String> {
    const ELF_HEADER_SIZE: usize = 64;
    const SHT_SYMTAB: u32 = 2;
    const SHT_DYNSYM: u32 = 11;
    const SHN_UNDEF: u16 = 0;
    const STB_GLOBAL: u8 = 1;
    const STB_WEAK: u8 = 2;

    if bytes.len() < ELF_HEADER_SIZE {
        return Err("truncated ELF64 header".to_string());
    }
    if bytes[4] != 2 {
        return Err(format!(
            "unsupported ELF class {} (expected 64-bit)",
            bytes[4]
        ));
    }
    let endian = match bytes[5] {
        1 => Endian::Little,
        2 => Endian::Big,
        other => return Err(format!("unsupported ELF data encoding {other}")),
    };
    let e_shoff = usize::try_from(endian.u64(bytes, 40)?).map_err(|_| "e_shoff overflow")?;
    if e_shoff == 0 {
        return Err("ELF64 object has no section header table".to_string());
    }
    let e_shentsize = usize::from(endian.u16(bytes, 58)?);
    if e_shentsize < 64 {
        return Err(format!("invalid ELF64 section header size {e_shentsize}"));
    }
    let raw_shnum = usize::from(endian.u16(bytes, 60)?);
    let shnum = if raw_shnum == 0 {
        if e_shoff
            .checked_add(e_shentsize)
            .is_none_or(|end| end > bytes.len())
        {
            return Err("truncated ELF64 section header 0".to_string());
        }
        usize::try_from(endian.u64(bytes, e_shoff + 32)?).map_err(|_| "shnum overflow")?
    } else {
        raw_shnum
    };
    let sht_end = shnum
        .checked_mul(e_shentsize)
        .and_then(|len| e_shoff.checked_add(len))
        .ok_or("ELF64 section header table bounds overflow")?;
    if sht_end > bytes.len() {
        return Err("ELF64 section header table extends past end of object".to_string());
    }

    let mut symbols = Vec::new();
    for idx in 0..shnum {
        let sh = e_shoff + idx * e_shentsize;
        let sh_type = endian.u32(bytes, sh + 4)?;
        if sh_type != SHT_SYMTAB && sh_type != SHT_DYNSYM {
            continue;
        }
        let sh_offset =
            usize::try_from(endian.u64(bytes, sh + 24)?).map_err(|_| "sh_offset overflow")?;
        let sh_size =
            usize::try_from(endian.u64(bytes, sh + 32)?).map_err(|_| "sh_size overflow")?;
        let sh_link =
            usize::try_from(endian.u32(bytes, sh + 40)?).map_err(|_| "sh_link overflow")?;
        let sh_entsize =
            usize::try_from(endian.u64(bytes, sh + 56)?).map_err(|_| "sh_entsize overflow")?;
        if sh_entsize < 24 {
            return Err(format!("invalid ELF64 symbol entry size {sh_entsize}"));
        }
        if sh_offset
            .checked_add(sh_size)
            .is_none_or(|end| end > bytes.len())
        {
            return Err("ELF64 symbol table extends past end of object".to_string());
        }
        if sh_link >= shnum {
            return Err(format!(
                "ELF64 symbol table sh_link {sh_link} out of bounds"
            ));
        }
        let str_sh = e_shoff + sh_link * e_shentsize;
        let str_off =
            usize::try_from(endian.u64(bytes, str_sh + 24)?).map_err(|_| "str_off overflow")?;
        let str_size =
            usize::try_from(endian.u64(bytes, str_sh + 32)?).map_err(|_| "str_size overflow")?;
        let str_end = str_off
            .checked_add(str_size)
            .ok_or("ELF64 string table bounds overflow")?;
        if str_end > bytes.len() {
            return Err("ELF64 string table extends past end of object".to_string());
        }
        let strtab = &bytes[str_off..str_end];
        let count = sh_size / sh_entsize;
        for i in 0..count {
            let entry = sh_offset + i * sh_entsize;
            let st_name =
                usize::try_from(endian.u32(bytes, entry)?).map_err(|_| "st_name overflow")?;
            if st_name == 0 {
                continue;
            }
            let st_info = bytes[entry + 4];
            let st_bind = st_info >> 4;
            let st_shndx = endian.u16(bytes, entry + 6)?;
            let raw = c_string(strtab, st_name)?;
            if raw.is_empty() {
                continue;
            }
            // Strip optional ELF symbol version suffix (`sym@GLIBC_2.2.5`).
            let normalized = raw
                .split_once('@')
                .map_or(raw, |(base, _)| base)
                .to_string();
            let undefined = st_shndx == SHN_UNDEF;
            let external = matches!(st_bind, STB_GLOBAL | STB_WEAK);
            symbols.push(Symbol {
                name: normalized,
                undefined,
                external,
            });
        }
    }
    Ok(symbols)
}

/// Parses symbols from either a 64-bit ELF or a 64-bit Mach-O object file.
fn parse_object_symbols(bytes: &[u8]) -> Result<Vec<Symbol>, String> {
    let magic = bytes
        .get(..4)
        .ok_or("object file is shorter than 4 bytes")?;
    match magic {
        b"\x7fELF" => parse_elf64_symbols(bytes),
        [0xcf, 0xfa, 0xed, 0xfe] => parse_macho64_symbols(bytes, Endian::Little),
        [0xfe, 0xed, 0xfa, 0xcf] => parse_macho64_symbols(bytes, Endian::Big),
        _ => Err(format!(
            "unrecognized object magic {:02x?}; expected 64-bit ELF or 64-bit Mach-O",
            magic
        )),
    }
}

fn check_object_bytes(member: &str, payload: &[u8], report: &mut ScanReport) -> Result<(), String> {
    let symbols = parse_object_symbols(payload).map_err(|e| format!("{member}: {e}"))?;
    report.objects += 1;
    for sym in symbols {
        if sym.undefined {
            report.undefined_symbols += 1;
        }
        let kind = if sym.undefined || sym.external {
            classify_symbol(&sym.name)
        } else if is_cpu_probe_or_hw_sha2(&sym.name) {
            Some(CPU_PROBE)
        } else {
            None
        };
        if let Some(kind) = kind {
            report.findings.push(Finding {
                member: member.to_string(),
                symbol: sym.name,
                kind,
                undefined: sym.undefined,
            });
        }
    }
    Ok(())
}

/// Scans an `ar` archive (`.rlib` or `.a`) containing ELF64 or Mach-O 64-bit
/// object members. Fails closed when the archive is malformed, contains an
/// unrecognized non-metadata member, or holds zero compiled object members.
pub fn scan_archive(bytes: &[u8]) -> Result<ScanReport, String> {
    const AR_MAGIC: &[u8; 8] = b"!<arch>\n";
    const AR_HEADER_SIZE: usize = 60;

    if bytes.get(..8) != Some(AR_MAGIC.as_slice()) {
        return Err("file does not start with `ar` magic `!<arch>\\n`".to_string());
    }
    let mut pos = 8;
    let mut gnu_strtab: &[u8] = &[];
    let mut report = ScanReport::default();

    while pos < bytes.len() {
        let header = bytes
            .get(pos..pos + AR_HEADER_SIZE)
            .ok_or_else(|| format!("truncated `ar` member header at byte {pos}"))?;
        if &header[58..60] != b"`\n" {
            return Err(format!("invalid `ar` header trailer at byte {pos}"));
        }
        let raw_name = std::str::from_utf8(&header[..16])
            .map_err(|_| format!("non-ASCII `ar` member name at byte {pos}"))?
            .trim_end_matches(' ');
        let size: usize = std::str::from_utf8(&header[48..58])
            .map_err(|_| format!("non-ASCII `ar` member size at byte {pos}"))?
            .trim()
            .parse()
            .map_err(|_| format!("invalid `ar` member size at byte {pos}"))?;

        let body_start = pos + AR_HEADER_SIZE;
        let body_end = body_start
            .checked_add(size)
            .ok_or("`ar` member size overflow")?;
        let body = bytes
            .get(body_start..body_end)
            .ok_or_else(|| format!("truncated `ar` member body for `{raw_name}`"))?;
        pos = body_end + (size & 1);

        if matches!(
            raw_name,
            "/" | "/SYM64/"
                | "__.SYMDEF"
                | "__.SYMDEF SORTED"
                | "__.SYMDEF_64"
                | "__.SYMDEF_64 SORTED"
        ) {
            continue;
        }
        if raw_name == "//" {
            gnu_strtab = body;
            continue;
        }

        let (name, payload): (String, &[u8]) = if let Some(len_str) = raw_name.strip_prefix("#1/") {
            let name_len: usize = len_str
                .parse()
                .map_err(|_| format!("invalid BSD extended filename length `{raw_name}`"))?;
            if name_len > body.len() {
                return Err(format!(
                    "BSD extended filename exceeds member size `{raw_name}`"
                ));
            }
            let name = std::str::from_utf8(&body[..name_len])
                .map_err(|_| "non-UTF-8 BSD extended filename")?
                .trim_end_matches('\0')
                .to_string();
            (name, &body[name_len..])
        } else if let Some(off_str) = raw_name.strip_prefix('/') {
            let off: usize = off_str
                .parse()
                .map_err(|_| format!("invalid GNU extended filename offset `{raw_name}`"))?;
            let tail = gnu_strtab
                .get(off..)
                .ok_or_else(|| format!("GNU filename offset {off} out of bounds"))?;
            let end = tail.iter().position(|&b| b == b'\n').unwrap_or(tail.len());
            let name = std::str::from_utf8(&tail[..end])
                .map_err(|_| "non-UTF-8 GNU extended filename")?
                .trim_end_matches('/')
                .to_string();
            (name, body)
        } else {
            (raw_name.trim_end_matches('/').to_string(), body)
        };

        if matches!(
            name.as_str(),
            "__.SYMDEF"
                | "__.SYMDEF SORTED"
                | "__.SYMDEF_64"
                | "__.SYMDEF_64 SORTED"
                | "lib.rmeta"
                | "lib.rmeta-link"
        ) || name.ends_with(".rmeta")
        {
            continue;
        }
        check_object_bytes(&name, payload, &mut report)?;
    }

    if report.objects == 0 {
        return Err("archive contains no compiled object members".to_string());
    }
    report.findings.sort();
    report.findings.dedup();
    Ok(report)
}

/// Scans a compiled `.rlib` archive or standalone `.o` object file at `path`.
pub fn scan_artifact(path: &Path) -> Result<ScanReport, String> {
    let bytes =
        fs::read(path).map_err(|error| format!("cannot read {}: {error}", path.display()))?;
    if bytes.get(..8) == Some(b"!<arch>\n".as_slice()) {
        scan_archive(&bytes)
    } else {
        let mut report = ScanReport::default();
        let name = path
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or("<object>");
        check_object_bytes(name, &bytes, &mut report)?;
        report.findings.sort();
        report.findings.dedup();
        Ok(report)
    }
}

/// Builds the `kalyx` library target for one Cargo profile (`dev` or `release`)
/// and returns the `.rlib` artifact paths of every library of the build, each
/// with the name of its library target.
fn build_library_artifacts(root: &Path, release: bool) -> Result<Vec<(String, PathBuf)>, String> {
    let mut cmd = Command::new(check::cargo());
    cmd.arg("build")
        .arg("--lib")
        .arg("--locked")
        .arg("--manifest-path")
        .arg(check::PACKAGE_MANIFEST)
        .arg("--message-format=json-render-diagnostics");
    if release {
        cmd.arg("--release");
    }
    let output = cmd
        .current_dir(root)
        .output()
        .map_err(|error| format!("cannot run cargo build --lib: {error}"))?;
    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        let profile = if release { "release" } else { "dev" };
        return Err(format!(
            "`cargo build --lib` ({profile}) failed:\n{}",
            stderr.trim()
        ));
    }
    let stdout = String::from_utf8(output.stdout)
        .map_err(|_| "cargo build --lib JSON output was not UTF-8".to_string())?;
    let mut artifacts = Vec::new();
    for line in stdout.lines() {
        let Ok(value) = serde_json::from_str::<Value>(line) else {
            continue;
        };
        if value.get("reason").and_then(Value::as_str) != Some("compiler-artifact") {
            continue;
        }
        let Some(name) = value["target"]["name"].as_str() else {
            continue;
        };
        for filename in value["filenames"].as_array().into_iter().flatten() {
            if let Some(filename) = filename.as_str().filter(|name| name.ends_with(".rlib")) {
                artifacts.push((name.to_string(), PathBuf::from(filename)));
            }
        }
    }
    artifacts.sort();
    artifacts.dedup();
    let profile = if release { "release" } else { "dev" };
    let found = |name: &str| artifacts.iter().any(|(library, _)| library == name);
    if !found("kalyx") {
        return Err(format!(
            "`cargo build --lib` ({profile}) reported no kalyx .rlib artifact"
        ));
    }
    let expects_sha2 = fs::read_to_string(root.join("Cargo.lock"))
        .is_ok_and(|lock| lock.lines().any(|line| line.trim() == "name = \"sha2\""));
    if expects_sha2 && !found("sha2") {
        return Err(format!(
            "`cargo build --lib` ({profile}) reported no sha2 .rlib artifact"
        ));
    }
    Ok(artifacts)
}

/// Runs the `kalyx-symbols` step of `cargo xtask check` against the `dev` and
/// `release` artifacts of every library of the build.
pub fn run(root: &Path, facts: &mut Facts) -> Result<(), String> {
    let mut problems = Vec::new();
    let mut total_objects = 0usize;

    for (profile, release) in [("dev", false), ("release", true)] {
        let artifacts = build_library_artifacts(root, release)?;
        let mut profile_objects = 0usize;
        for (library, artifact) in &artifacts {
            let report = scan_artifact(artifact)
                .map_err(|error| format!("{}: {error}", artifact.display()))?;
            profile_objects += report.objects;
            let probes = matches!(library.as_str(), "kalyx" | "sha2");
            for finding in report.findings {
                if finding.kind == CPU_PROBE && !probes {
                    continue;
                }
                let role = if finding.undefined {
                    "undefined reference to"
                } else {
                    "defined"
                };
                problems.push(format!(
                    "{profile} ({}) {}: {role} forbidden {} symbol `{}`",
                    artifact.display(),
                    finding.member,
                    finding.kind,
                    finding.symbol
                ));
            }
        }
        total_objects += profile_objects;
        facts.push((format!("{profile}_libraries"), artifacts.len().to_string()));
        facts.push((format!("{profile}_objects"), profile_objects.to_string()));
    }

    println!("kalyx-symbols: scanned {total_objects} compiled object files (dev + release)");
    if problems.is_empty() {
        Ok(())
    } else {
        Err(problems.join("\n"))
    }
}

#[cfg(test)]
mod tests {
    use std::ffi::OsString;

    use super::*;
    use crate::repo;
    use crate::scratch::Scratch;

    fn rustc() -> OsString {
        std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into())
    }

    /// Compiles `source` as an `.rlib` using the repository's pinned `rustc`
    /// with optional `extra_args`, returning the path to the resulting `.rlib`.
    fn compile_rlib_with_args(
        scratch: &Scratch,
        name: &str,
        source: &str,
        extra_args: &[&str],
    ) -> PathBuf {
        let src_name = format!("{name}.rs");
        scratch.write(&src_name, source);
        let src_path = scratch.0.join(&src_name);
        let out_path = scratch.0.join(format!("lib{name}.rlib"));
        let output = Command::new(rustc())
            .args(["--edition", "2024", "--crate-type", "rlib"])
            .args(extra_args)
            .arg(&src_path)
            .arg("-o")
            .arg(&out_path)
            .current_dir(repo::root())
            .output()
            .expect("rustc runs");
        assert!(
            output.status.success(),
            "rustc failed on {name}:\n{}",
            String::from_utf8_lossy(&output.stderr)
        );
        out_path
    }

    fn compile_rlib(scratch: &Scratch, name: &str, source: &str) -> PathBuf {
        compile_rlib_with_args(scratch, name, source, &[])
    }

    /// Builds a minimal valid 64-bit Mach-O object file with the given
    /// `(raw_name, undefined, external)` symbol entries.
    fn synthetic_macho64(symbols: &[(&str, bool, bool)]) -> Vec<u8> {
        let mut strtab = vec![0u8];
        let mut offsets = Vec::new();
        for &(name, _, _) in symbols {
            offsets.push(u32::try_from(strtab.len()).unwrap());
            strtab.extend_from_slice(name.as_bytes());
            strtab.push(0);
        }
        let header_size = 32usize;
        let cmd_size = 24usize;
        let symoff = header_size + cmd_size;
        let nsyms = symbols.len();
        let stroff = symoff + nsyms * 16;

        let mut buf = Vec::new();
        // mach_header_64 (32 bytes)
        buf.extend_from_slice(&0xfeed_facf_u32.to_le_bytes()); // MH_MAGIC_64
        buf.extend_from_slice(&0x0100_000c_u32.to_le_bytes()); // CPU_TYPE_ARM64
        buf.extend_from_slice(&0u32.to_le_bytes()); // cpusubtype
        buf.extend_from_slice(&1u32.to_le_bytes()); // MH_OBJECT
        buf.extend_from_slice(&1u32.to_le_bytes()); // ncmds = 1
        buf.extend_from_slice(&u32::try_from(cmd_size).unwrap().to_le_bytes());
        buf.extend_from_slice(&0u32.to_le_bytes()); // flags
        buf.extend_from_slice(&0u32.to_le_bytes()); // reserved

        // LC_SYMTAB (24 bytes)
        buf.extend_from_slice(&2u32.to_le_bytes()); // LC_SYMTAB
        buf.extend_from_slice(&u32::try_from(cmd_size).unwrap().to_le_bytes());
        buf.extend_from_slice(&u32::try_from(symoff).unwrap().to_le_bytes());
        buf.extend_from_slice(&u32::try_from(nsyms).unwrap().to_le_bytes());
        buf.extend_from_slice(&u32::try_from(stroff).unwrap().to_le_bytes());
        buf.extend_from_slice(&u32::try_from(strtab.len()).unwrap().to_le_bytes());

        // nlist_64 entries (16 bytes each)
        for (&(_, undefined, external), &strx) in symbols.iter().zip(&offsets) {
            let n_type = (if undefined { 0x00 } else { 0x0e }) | u8::from(external);
            let n_sect = u8::from(!undefined);
            buf.extend_from_slice(&strx.to_le_bytes());
            buf.push(n_type);
            buf.push(n_sect);
            buf.extend_from_slice(&0u16.to_le_bytes());
            buf.extend_from_slice(&0u64.to_le_bytes());
        }
        buf.extend_from_slice(&strtab);
        buf
    }

    /// Builds a minimal valid 64-bit little-endian ELF object file with the
    /// given `(raw_name, undefined, external)` symbol entries.
    fn synthetic_elf64(symbols: &[(&str, bool, bool)]) -> Vec<u8> {
        let mut strtab = vec![0u8];
        let mut offsets = Vec::new();
        for &(name, _, _) in symbols {
            offsets.push(u32::try_from(strtab.len()).unwrap());
            strtab.extend_from_slice(name.as_bytes());
            strtab.push(0);
        }
        // Symtab starts with the mandatory null symbol entry (index 0).
        let mut symtab = vec![0u8; 24];
        for (&(_, undefined, external), &st_name) in symbols.iter().zip(&offsets) {
            let bind: u8 = if external { 1 } else { 0 };
            let st_info = bind << 4;
            let st_shndx: u16 = if undefined { 0 } else { 1 };
            symtab.extend_from_slice(&st_name.to_le_bytes());
            symtab.push(st_info);
            symtab.push(0);
            symtab.extend_from_slice(&st_shndx.to_le_bytes());
            symtab.extend_from_slice(&0u64.to_le_bytes()); // st_value
            symtab.extend_from_slice(&0u64.to_le_bytes()); // st_size
        }

        let ehdr_size = 64usize;
        let symtab_off = ehdr_size;
        let strtab_off = symtab_off + symtab.len();
        let shoff = strtab_off + strtab.len();

        let mut buf = Vec::new();
        // Elf64_Ehdr (64 bytes)
        buf.extend_from_slice(b"\x7fELF");
        buf.push(2); // ELFCLASS64
        buf.push(1); // ELFDATA2LSB
        buf.push(1); // EV_CURRENT
        buf.extend_from_slice(&[0u8; 9]); // padding
        buf.extend_from_slice(&1u16.to_le_bytes()); // ET_REL
        buf.extend_from_slice(&183u16.to_le_bytes()); // EM_AARCH64
        buf.extend_from_slice(&1u32.to_le_bytes()); // EV_CURRENT
        buf.extend_from_slice(&0u64.to_le_bytes()); // e_entry
        buf.extend_from_slice(&0u64.to_le_bytes()); // e_phoff
        buf.extend_from_slice(&u64::try_from(shoff).unwrap().to_le_bytes()); // e_shoff
        buf.extend_from_slice(&0u32.to_le_bytes()); // e_flags
        buf.extend_from_slice(&64u16.to_le_bytes()); // e_ehsize
        buf.extend_from_slice(&0u16.to_le_bytes()); // e_phentsize
        buf.extend_from_slice(&0u16.to_le_bytes()); // e_phnum
        buf.extend_from_slice(&64u16.to_le_bytes()); // e_shentsize
        buf.extend_from_slice(&3u16.to_le_bytes()); // e_shnum (null, symtab, strtab)
        buf.extend_from_slice(&0u16.to_le_bytes()); // e_shstrndx
        assert_eq!(buf.len(), ehdr_size);

        buf.extend_from_slice(&symtab);
        buf.extend_from_slice(&strtab);

        // Section 0: SHT_NULL
        buf.extend_from_slice(&[0u8; 64]);
        // Section 1: SHT_SYMTAB (linked to section 2)
        buf.extend_from_slice(&0u32.to_le_bytes()); // sh_name
        buf.extend_from_slice(&2u32.to_le_bytes()); // SHT_SYMTAB
        buf.extend_from_slice(&0u64.to_le_bytes()); // sh_flags
        buf.extend_from_slice(&0u64.to_le_bytes()); // sh_addr
        buf.extend_from_slice(&u64::try_from(symtab_off).unwrap().to_le_bytes());
        buf.extend_from_slice(&u64::try_from(symtab.len()).unwrap().to_le_bytes());
        buf.extend_from_slice(&2u32.to_le_bytes()); // sh_link = section 2 (strtab)
        buf.extend_from_slice(&0u32.to_le_bytes()); // sh_info
        buf.extend_from_slice(&8u64.to_le_bytes()); // sh_addralign
        buf.extend_from_slice(&24u64.to_le_bytes()); // sh_entsize
        // Section 2: SHT_STRTAB
        buf.extend_from_slice(&0u32.to_le_bytes()); // sh_name
        buf.extend_from_slice(&3u32.to_le_bytes()); // SHT_STRTAB
        buf.extend_from_slice(&0u64.to_le_bytes()); // sh_flags
        buf.extend_from_slice(&0u64.to_le_bytes()); // sh_addr
        buf.extend_from_slice(&u64::try_from(strtab_off).unwrap().to_le_bytes());
        buf.extend_from_slice(&u64::try_from(strtab.len()).unwrap().to_le_bytes());
        buf.extend_from_slice(&0u32.to_le_bytes()); // sh_link
        buf.extend_from_slice(&0u32.to_le_bytes()); // sh_info
        buf.extend_from_slice(&1u64.to_le_bytes()); // sh_addralign
        buf.extend_from_slice(&0u64.to_le_bytes()); // sh_entsize
        buf
    }

    fn ar_member(name: &str, body: &[u8]) -> Vec<u8> {
        let mut out = Vec::new();
        let header = format!(
            "{name:<16}0           0     0     100644  {:<10}`\n",
            body.len()
        );
        assert_eq!(header.len(), 60);
        out.extend_from_slice(header.as_bytes());
        out.extend_from_slice(body);
        if body.len() % 2 == 1 {
            out.push(b'\n');
        }
        out
    }

    fn bsd_ar_with_long_name(name: &str, payload: &[u8]) -> Vec<u8> {
        let mut archive = b"!<arch>\n".to_vec();
        let mut body = name.as_bytes().to_vec();
        body.extend_from_slice(payload);
        let tag = format!("#1/{}", name.len());
        archive.extend_from_slice(&ar_member(&tag, &body));
        archive
    }

    fn gnu_ar_with_long_name(name: &str, payload: &[u8]) -> Vec<u8> {
        let mut archive = b"!<arch>\n".to_vec();
        let strtab = format!("{name}/\n");
        archive.extend_from_slice(&ar_member("//", strtab.as_bytes()));
        archive.extend_from_slice(&ar_member("/0", payload));
        archive
    }

    #[test]
    fn negative_calling_libm_transcendental_in_compiled_rlib_fails() {
        let scratch = Scratch::temporary("symbols-libm");
        let rlib = compile_rlib(
            &scratch,
            "calls_libm",
            "pub fn f(x: f64) -> f64 {\n    x.sin() + x.exp()\n}\n",
        );
        let report = scan_artifact(&rlib).expect("rlib scans");
        assert!(report.objects >= 1);
        let symbols: Vec<&str> = report.findings.iter().map(|f| f.symbol.as_str()).collect();
        assert!(
            symbols.contains(&"sin") && symbols.contains(&"exp"),
            "expected sin and exp findings, got {:?}",
            report.findings
        );
        assert!(
            report
                .findings
                .iter()
                .all(|f| f.kind == "platform math library (libm)")
        );
    }

    #[test]
    fn negative_library_fma_and_fmaf_symbols_in_compiled_rlib_fail() {
        let scratch = Scratch::temporary("symbols-fma");
        let rlib = compile_rlib(
            &scratch,
            "calls_fma",
            r#"
unsafe extern "C" {
    fn fma(a: f64, b: f64, c: f64) -> f64;
    fn fmaf(a: f32, b: f32, c: f32) -> f32;
}
pub fn f(a: f64, b: f64, c: f64) -> f64 {
    unsafe { fma(a, b, c) }
}
pub fn g(a: f32, b: f32, c: f32) -> f32 {
    unsafe { fmaf(a, b, c) }
}
"#,
        );
        let report = scan_artifact(&rlib).expect("rlib scans");
        assert!(report.objects >= 1);
        let symbols: Vec<&str> = report.findings.iter().map(|f| f.symbol.as_str()).collect();
        assert!(
            symbols.contains(&"fma") && symbols.contains(&"fmaf"),
            "expected fma and fmaf findings, got {:?}",
            report.findings
        );
        assert!(report.findings.iter().all(|f| f.kind == "library fma"));
    }

    #[test]
    fn negative_calling_abs_sub_emits_fdim_and_fails() {
        let scratch = Scratch::temporary("symbols-fdim");
        let rlib = compile_rlib(
            &scratch,
            "calls_fdim",
            "#[allow(deprecated)]\npub fn f(x: f64, y: f64) -> f64 {\n    x.abs_sub(y)\n}\n",
        );
        let report = scan_artifact(&rlib).expect("rlib scans");
        assert!(report.objects >= 1);
        assert!(
            report
                .findings
                .iter()
                .any(|f| f.symbol == "fdim" && f.kind == "platform math library (libm)"),
            "expected fdim finding, got {:?}",
            report.findings
        );
    }

    #[test]
    fn positive_hardware_mul_add_and_sqrt_emit_no_forbidden_symbols() {
        let scratch = Scratch::temporary("symbols-clean");
        let extra_args: &[&str] = if cfg!(target_arch = "x86_64") {
            &["-C", "target-feature=+fma"]
        } else {
            &[]
        };
        let source = if cfg!(any(target_arch = "aarch64", target_arch = "x86_64")) {
            r#"
pub fn fma(a: f64, b: f64, c: f64) -> f64 {
    a.mul_add(b, c)
}
pub fn sqrt(x: f64) -> f64 {
    x.sqrt()
}
"#
        } else {
            "pub fn add_ints(a: u64, b: u64) -> u64 { a.wrapping_add(b) }\n"
        };
        let rlib = compile_rlib_with_args(&scratch, "clean_hw", source, extra_args);
        let report = scan_artifact(&rlib).expect("rlib scans");
        assert!(report.objects >= 1);
        assert_eq!(report.findings, Vec::<Finding>::new());
    }

    #[test]
    fn classifies_rust_mangled_library_fma_symbols_without_flagging_kalyx_primitive() {
        for forbidden in [
            "_RNvNtCs0_4libm4math3fma",
            "_RNvNtCs0_4libm4math4fmaf",
            "_ZN17compiler_builtins4math4libm3fma17h0123456789abcdefE",
        ] {
            assert_eq!(
                classify_symbol(forbidden),
                Some("library fma"),
                "{forbidden}"
            );
        }
        assert_eq!(
            classify_symbol("_RNvNtNtCs0_5kalyx8binary649primitive3fma"),
            None
        );
        assert_eq!(
            classify_symbol("_ZN5kalyx8binary649primitive3fma17h0123456789abcdefE"),
            None
        );
    }

    #[test]
    fn parses_macho64_bsd_archive_and_strips_leading_underscore() {
        let obj = synthetic_macho64(&[
            ("_sin", true, true),
            ("_fma", true, true),
            ("_fmaf", true, true),
            ("___powidf2", true, true),
            ("_memcpy", true, true),
            ("__RNvNtNtCs0_5kalyx8binary649primitive3fma", false, true),
        ]);
        let archive = bsd_ar_with_long_name("libkalyx.kalyx-cgu.0.rcgu.o", &obj);
        let report = scan_archive(&archive).expect("macho archive scans");
        assert_eq!(report.objects, 1);
        let found: Vec<(&str, &str)> = report
            .findings
            .iter()
            .map(|f| (f.symbol.as_str(), f.kind))
            .collect();
        assert_eq!(
            found,
            [
                ("__powidf2", "compiler-rt floating-point helper"),
                ("fma", "library fma"),
                ("fmaf", "library fma"),
                ("sin", "platform math library (libm)"),
            ]
        );
    }

    #[test]
    fn parses_elf64_gnu_archive_and_strips_version_suffix() {
        let obj = synthetic_elf64(&[
            ("sin@GLIBC_2.17", true, true),
            ("fma@GLIBC_2.2.5", true, true),
            ("fmaf", true, true),
            ("__powidf2", true, true),
            ("memcpy@GLIBC_2.17", true, true),
            ("_RNvNtNtCs0_5kalyx8binary649primitive3fma", false, true),
        ]);
        let archive = gnu_ar_with_long_name("libkalyx.kalyx-cgu.0.rcgu.o", &obj);
        let report = scan_archive(&archive).expect("elf archive scans");
        assert_eq!(report.objects, 1);
        let found: Vec<(&str, &str)> = report
            .findings
            .iter()
            .map(|f| (f.symbol.as_str(), f.kind))
            .collect();
        assert_eq!(
            found,
            [
                ("__powidf2", "compiler-rt floating-point helper"),
                ("fma", "library fma"),
                ("fmaf", "library fma"),
                ("sin", "platform math library (libm)"),
            ]
        );
    }

    #[test]
    fn fails_closed_on_empty_sectionless_elf_or_unrecognized_archive_members() {
        let mut empty = b"!<arch>\n".to_vec();
        empty.extend_from_slice(&ar_member("lib.rmeta", b"metadata"));
        assert!(scan_archive(&empty).is_err());

        let bad_obj = bsd_ar_with_long_name("bad.rcgu.o", b"BC\xc0\xdebitcode");
        assert!(scan_archive(&bad_obj).is_err());

        // ELF64 header with e_shoff == 0 must fail closed rather than pass silently.
        let mut sectionless_elf = vec![0u8; 64];
        sectionless_elf[..4].copy_from_slice(b"\x7fELF");
        sectionless_elf[4] = 2; // ELFCLASS64
        sectionless_elf[5] = 1; // ELFDATA2LSB
        let archive = gnu_ar_with_long_name("stripped.rcgu.o", &sectionless_elf);
        let err = scan_archive(&archive).expect_err("sectionless ELF must fail closed");
        assert!(
            err.contains("no section header table"),
            "unexpected error: {err}"
        );
    }

    #[test]
    fn run_fails_end_to_end_when_kalyx_library_calls_libm_or_library_fma() {
        let scratch = Scratch::temporary("symbols-run-e2e");
        scratch.write(
            "Cargo.toml",
            "[package]\nname = \"kalyx\"\nversion = \"0.0.0\"\nedition = \"2024\"\n",
        );
        scratch.write(
            "rust-toolchain.toml",
            &fs::read_to_string(repo::root().join("rust-toolchain.toml")).unwrap(),
        );
        scratch.write(
            "src/lib.rs",
            r#"
unsafe extern "C" {
    fn fma(a: f64, b: f64, c: f64) -> f64;
}
pub fn bad(x: f64, y: f64, z: f64) -> f64 {
    x.sin() + unsafe { fma(x, y, z) }
}
"#,
        );
        scratch.lock();
        let mut facts = Facts::new();
        let err = run(&scratch.0, &mut facts).expect_err("run must reject libm and fma");
        assert!(err.contains("`sin`"), "{err}");
        assert!(err.contains("`fma`"), "{err}");
        assert!(err.contains("dev (") && err.contains("release ("), "{err}");
    }

    /// The step reads the libraries of the dependencies too: with the feature
    /// `std` of `num-bigint` on, which also turns on that of `num-integer` and
    /// `num-traits`, both call the platform math library. The package is an
    /// empty one with the manifest and the lock file of `kalyx`.
    #[test]
    fn run_fails_when_a_dependency_calls_libm() {
        let scratch = Scratch::temporary("symbols-dependency");
        let copy = |name: &str| {
            fs::read_to_string(repo::root().join(name)).expect("read a file of the package")
        };
        let manifest = copy("Cargo.toml");
        let pinned = "num-bigint = { version = \"=0.4.8\", default-features = false }";
        assert_eq!(manifest.matches(pinned).count(), 1);
        let with_std = pinned.replace(", default-features = false", "");
        scratch.write("Cargo.toml", &manifest.replace(pinned, &with_std));
        for name in ["Cargo.lock", "rust-toolchain.toml", ".cargo/config.toml"] {
            scratch.write(name, &copy(name));
        }
        scratch.write("src/lib.rs", "");
        let problem = run(&scratch.0, &mut Facts::new()).expect_err("a dependency calls libm");
        for (library, symbol) in [("num_bigint", "log2"), ("num_integer", "cbrt")] {
            for profile in ["dev", "release"] {
                let named = |line: &str| {
                    line.starts_with(&format!("{profile} ("))
                        && line.contains(&format!("lib{library}-"))
                        && line.contains(&format!("symbol `{symbol}`"))
                };
                assert!(problem.lines().any(named), "{profile} {library}: {problem}");
            }
        }
        // `cpufeatures` is built and holds its own name in its symbols.
        assert!(!problem.contains("libcpufeatures-"), "{problem}");
    }

    #[test]
    fn classifies_cpu_probe_and_hardware_sha2_symbols_without_flagging_soft_backend() {
        for forbidden in [
            "getauxval",
            "elf_aux_info",
            "sysctlbyname",
            "_RNvNtCs0_11cpufeatures7aarch6415getauxval_hwcap",
            "_RNvNtNtCs0_4sha26sha25610sha2_hwcap3get",
            "_RNvNtNtCs0_4sha26sha25612aarch64_sha28compress",
            "_RNvNtNtCs0_4sha26sha51212aarch64_sha38compress",
            "_RNvNtNtCs0_4sha26sha2567x86_sha8compress",
            "_RNvNtNtCs0_4sha26sha5128x86_avx28compress",
            "_RNvNtNtCs0_4sha26sha25615loongarch64_asm8compress",
            "_RNvNtNtCs0_4sha26sha25610riscv_zknh8compress",
        ] {
            assert_eq!(
                classify_symbol(forbidden),
                Some("runtime CPU-probe or hardware SHA-256 backend"),
                "{forbidden}"
            );
        }
        for allowed in [
            "_RNvNtNtCs0_4sha26sha2564soft8compress",
            "_RNvNtNtCs0_4sha26sha5124soft8compress",
            "_RNvNtCs0_5kalyx6digest6sha256",
        ] {
            assert_eq!(classify_symbol(allowed), None, "{allowed}");
        }
    }

    #[test]
    fn negative_runtime_cpu_probe_symbols_in_compiled_rlib_fail() {
        let scratch = Scratch::temporary("symbols-cpu-probe");
        let rlib = compile_rlib(
            &scratch,
            "calls_cpu_probe",
            r#"
unsafe extern "C" {
    fn getauxval(kind: u64) -> u64;
    fn elf_aux_info(aux: i32, buf: *mut u8, buflen: i32) -> i32;
    fn sysctlbyname(name: *const u8, oldp: *mut u8, oldlenp: *mut usize, newp: *const u8, newlen: usize) -> i32;
}
pub fn probe_all(buf: *mut u8, len: *mut usize) -> u64 {
    unsafe {
        let a = getauxval(16);
        let b = elf_aux_info(25, buf, 8) as u64;
        let c = sysctlbyname(b"hw.optional.armv8_2_sha3\0".as_ptr(), buf, len, core::ptr::null(), 0) as u64;
        a ^ b ^ c
    }
}
"#,
        );
        let report = scan_artifact(&rlib).expect("rlib scans");
        assert!(report.objects >= 1);
        let symbols: Vec<&str> = report.findings.iter().map(|f| f.symbol.as_str()).collect();
        assert!(
            symbols.contains(&"getauxval")
                && symbols.contains(&"elf_aux_info")
                && symbols.contains(&"sysctlbyname"),
            "expected CPU-probe findings, got {:?}",
            report.findings
        );
        assert!(
            report
                .findings
                .iter()
                .all(|f| f.kind == "runtime CPU-probe or hardware SHA-256 backend")
        );
    }

    #[test]
    fn negative_macho64_and_elf64_archives_with_hw_sha2_and_local_probe_symbols_fail() {
        let macho = synthetic_macho64(&[
            ("_sysctlbyname", true, true),
            ("__RNvNtNtCs0_4sha26sha25610sha2_hwcap3get", false, false),
            (
                "__RNvNtNtCs0_4sha26sha25612aarch64_sha28compress",
                false,
                false,
            ),
            (
                "__RNvNtNtCs0_4sha26sha51212aarch64_sha38compress",
                false,
                false,
            ),
            ("__RNvNtNtCs0_4sha26sha2564soft8compress", false, false),
        ]);
        let macho_archive = bsd_ar_with_long_name("libsha2.sha2-cgu.0.rcgu.o", &macho);
        let macho_report = scan_archive(&macho_archive).expect("macho archive scans");
        let macho_syms: Vec<&str> = macho_report
            .findings
            .iter()
            .map(|f| f.symbol.as_str())
            .collect();
        assert_eq!(
            macho_syms,
            [
                "_RNvNtNtCs0_4sha26sha25610sha2_hwcap3get",
                "_RNvNtNtCs0_4sha26sha25612aarch64_sha28compress",
                "_RNvNtNtCs0_4sha26sha51212aarch64_sha38compress",
                "sysctlbyname",
            ]
        );
        assert!(
            macho_report
                .findings
                .iter()
                .all(|f| f.kind == "runtime CPU-probe or hardware SHA-256 backend")
        );

        let elf = synthetic_elf64(&[
            ("getauxval@GLIBC_2.17", true, true),
            ("elf_aux_info", true, true),
            (
                "_RNvNtCs0_11cpufeatures7aarch6415getauxval_hwcap",
                false,
                true,
            ),
            ("_RNvNtNtCs0_4sha26sha2567x86_sha8compress", false, false),
            ("_RNvNtNtCs0_4sha26sha5128x86_avx28compress", false, false),
            (
                "_RNvNtNtCs0_4sha26sha25615loongarch64_asm8compress",
                false,
                false,
            ),
            (
                "_RNvNtNtCs0_4sha26sha25610riscv_zknh8compress",
                false,
                false,
            ),
            ("_RNvNtNtCs0_4sha26sha2564soft8compress", false, false),
        ]);
        let elf_archive = gnu_ar_with_long_name("libsha2.sha2-cgu.0.rcgu.o", &elf);
        let elf_report = scan_archive(&elf_archive).expect("elf archive scans");
        let elf_syms: Vec<&str> = elf_report
            .findings
            .iter()
            .map(|f| f.symbol.as_str())
            .collect();
        assert_eq!(
            elf_syms,
            [
                "_RNvNtCs0_11cpufeatures7aarch6415getauxval_hwcap",
                "_RNvNtNtCs0_4sha26sha25610riscv_zknh8compress",
                "_RNvNtNtCs0_4sha26sha25615loongarch64_asm8compress",
                "_RNvNtNtCs0_4sha26sha2567x86_sha8compress",
                "_RNvNtNtCs0_4sha26sha5128x86_avx28compress",
                "elf_aux_info",
                "getauxval",
            ]
        );
        assert!(
            elf_report
                .findings
                .iter()
                .all(|f| f.kind == "runtime CPU-probe or hardware SHA-256 backend")
        );
    }
}
