//! The block function of ChaCha20 with 20 rounds, as RFC 8439 defines it.
//!
//! The function works on `u32` words with additions modulo $2^{32}$, exclusive
//! ors and rotations, and reads and writes bytes in little-endian order, so its
//! output is the same on every platform.

/// The bytes of a key.
pub(super) const KEY_BYTES: usize = 32;

/// The bytes of a nonce.
pub(super) const NONCE_BYTES: usize = 12;

/// The bytes of a block.
pub(super) const BLOCK_BYTES: usize = 64;

/// The constants of the first row of the state, `expand 32-byte k` in ASCII.
const CONSTANTS: [u32; 4] = [0x6170_7865, 0x3320_646E, 0x7962_2D32, 0x6B20_6574];

/// The pairs of a column round and a diagonal round in 20 rounds.
const DOUBLE_ROUNDS: usize = 10;

/// The places of the four words that each quarter round of a double round
/// takes, the four columns and then the four diagonals (section 2.3).
const QUARTERS: [[usize; 4]; 8] = [
    [0, 4, 8, 12],
    [1, 5, 9, 13],
    [2, 6, 10, 14],
    [3, 7, 11, 15],
    [0, 5, 10, 15],
    [1, 6, 11, 12],
    [2, 7, 8, 13],
    [3, 4, 9, 14],
];

/// The quarter round of section 2.1 on the words $a$, $b$, $c$ and $d$.
pub(super) const fn quarter_round(words: [u32; 4]) -> [u32; 4] {
    let [mut a, mut b, mut c, mut d] = words;
    a = a.wrapping_add(b);
    d = (d ^ a).rotate_left(16);
    c = c.wrapping_add(d);
    b = (b ^ c).rotate_left(12);
    a = a.wrapping_add(b);
    d = (d ^ a).rotate_left(8);
    c = c.wrapping_add(d);
    b = (b ^ c).rotate_left(7);
    [a, b, c, d]
}

/// The quarter round on the words of `state` at `places` (section 2.2).
pub(super) const fn quarter_round_at(state: &mut [u32; 16], places: [usize; 4]) {
    let [a, b, c, d] = places;
    let words = quarter_round([state[a], state[b], state[c], state[d]]);
    state[a] = words[0];
    state[b] = words[1];
    state[c] = words[2];
    state[d] = words[3];
}

/// The word of the four bytes of `bytes` from `start` on.
const fn word(bytes: &[u8], start: usize) -> u32 {
    u32::from_le_bytes([
        bytes[start],
        bytes[start + 1],
        bytes[start + 2],
        bytes[start + 3],
    ])
}

/// The state before the rounds: the constants, the key, the counter and the
/// nonce.
const fn initial_state(
    key: &[u8; KEY_BYTES],
    counter: u32,
    nonce: &[u8; NONCE_BYTES],
) -> [u32; 16] {
    [
        CONSTANTS[0],
        CONSTANTS[1],
        CONSTANTS[2],
        CONSTANTS[3],
        word(key, 0),
        word(key, 4),
        word(key, 8),
        word(key, 12),
        word(key, 16),
        word(key, 20),
        word(key, 24),
        word(key, 28),
        counter,
        word(nonce, 0),
        word(nonce, 4),
        word(nonce, 8),
    ]
}

/// One double round: the eight quarter rounds of [`QUARTERS`].
const fn double_round(state: &mut [u32; 16]) {
    let mut index = 0;
    while index < QUARTERS.len() {
        quarter_round_at(state, QUARTERS[index]);
        index += 1;
    }
}

/// The 64 bytes of the block `counter` under `key` and `nonce` (section 2.3).
pub(super) fn chacha20_block(
    key: &[u8; KEY_BYTES],
    counter: u32,
    nonce: &[u8; NONCE_BYTES],
) -> [u8; BLOCK_BYTES] {
    let initial = initial_state(key, counter, nonce);
    let mut state = initial;
    let mut round = 0;
    while round < DOUBLE_ROUNDS {
        double_round(&mut state);
        round += 1;
    }
    let mut block = [0; BLOCK_BYTES];
    let mut index = 0;
    while index < initial.len() {
        let sum = state[index].wrapping_add(initial[index]);
        block[4 * index..4 * index + 4].copy_from_slice(&sum.to_le_bytes());
        index += 1;
    }
    block
}
