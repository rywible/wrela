//! Zstandard compression/decompression helpers re-exported from `wrela_admit::cas`.

pub use wrela_admit::cas::{
    DEFAULT_ZSTD_TIMEOUT, MAX_ZSTD_OUTPUT_BYTES, ZSTD_MAGIC, find_zstd_bin, is_zstd_bytes,
    maybe_decompress_zstd, zstd_compress, zstd_decompress, zstd_decompress_bounded,
};
