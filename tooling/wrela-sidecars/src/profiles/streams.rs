//! Tier 2A OS-isolated sidecar consumers and non-blocking wire publishers for AU-I3
//! (`Supersedable` public frames and `BestEffort` observation sample streams).
//!
//! Strictly separates presentation and observation consumers from verified command
//! generation and durable state: communication flows unidirectionally over bounded OS
//! loopback TCP or Unix domain sockets with real kernel backpressure (`WouldBlock`),
//! pause/freeze controls, abrupt termination handling, and SHA-256 frame integrity checks.

use std::io::{ErrorKind, Read, Write};
use std::net::{SocketAddr, TcpListener, TcpStream};
#[cfg(unix)]
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::Path;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

use wrela_admit::json::{JsonValue, parse_json};
use wrela_admit::sha256::{Digest, Hasher, sha256};
use wrela_serve_core::profiles::best_effort::PublicSample;
use wrela_serve_core::profiles::supersedable::{PublishedFrame, SUPERSEDABLE_FRAME_DOMAIN};

pub const SUPERSEDABLE_WIRE_SCHEMA_VERSION: u64 = 1;
pub const BEST_EFFORT_WIRE_SCHEMA_VERSION: u64 = 1;
pub const MAX_STREAM_WIRE_LINE_BYTES: usize = 512 * 1024;
pub const MAX_RAW_WIRE_TRANSCRIPT_BYTES: usize = 8 * 1024 * 1024;
const STREAM_CONNECT_TIMEOUT: Duration = Duration::from_secs(2);
const CONSUMER_POLL_SLEEP: Duration = Duration::from_millis(2);

// ---------------------------------------------------------------------------
// Public-Only Wire Codecs & Strict Integrity Verification
// ---------------------------------------------------------------------------

fn encode_hex(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len().saturating_mul(2));
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

fn decode_hex(raw: &str) -> Result<Vec<u8>, String> {
    if !raw.len().is_multiple_of(2) {
        return Err("odd hex payload length".into());
    }
    let bytes = raw.as_bytes();
    let mut out = Vec::with_capacity(bytes.len() / 2);
    let nib = |c: u8| -> Result<u8, String> {
        match c {
            b'0'..=b'9' => Ok(c - b'0'),
            b'a'..=b'f' => Ok(c - b'a' + 10),
            b'A'..=b'F' => Ok(c - b'A' + 10),
            _ => Err(format!("invalid hex byte 0x{c:02x}")),
        }
    };
    for pair in bytes.as_chunks::<2>().0 {
        out.push((nib(pair[0])? << 4) | nib(pair[1])?);
    }
    Ok(out)
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SupersedableWireFrame {
    pub generation: u64,
    pub port_name: String,
    pub lifetime_epoch: u64,
    pub payload: Vec<u8>,
    pub payload_sha256: Digest,
    pub frame_digest: Digest,
}

pub fn encode_supersedable_wire_line(frame: &PublishedFrame) -> String {
    let obj = JsonValue::object(vec![
        (
            "schema_version",
            JsonValue::Uint(SUPERSEDABLE_WIRE_SCHEMA_VERSION),
        ),
        ("kind", JsonValue::from("supersedable_frame")),
        ("port_name", JsonValue::from(frame.port_name.as_str())),
        ("generation", JsonValue::Uint(frame.generation)),
        ("lifetime_epoch", JsonValue::Uint(frame.lifetime_epoch)),
        ("payload_len", JsonValue::from(frame.payload.len())),
        (
            "payload_sha256",
            JsonValue::Str(frame.payload_sha256.to_hex()),
        ),
        ("frame_digest", JsonValue::Str(frame.frame_digest.to_hex())),
        ("payload_hex", JsonValue::Str(encode_hex(&frame.payload))),
    ]);
    format!("{}\n", obj.to_canonical_string())
}

pub fn decode_and_verify_supersedable_wire_line(
    line: &str,
) -> Result<SupersedableWireFrame, String> {
    if line.len() > MAX_STREAM_WIRE_LINE_BYTES {
        return Err("supersedable frame wire line exceeds max size".into());
    }
    let v = parse_json(line.trim()).map_err(|e| format!("malformed frame JSON: {e}"))?;
    let sv = v.req_u64("schema_version")?;
    if sv != SUPERSEDABLE_WIRE_SCHEMA_VERSION {
        return Err(format!("unsupported frame schema_version {sv}"));
    }
    if v.req_str("kind")? != "supersedable_frame" {
        return Err("unexpected wire frame kind".into());
    }
    let port_name = v.req_str("port_name")?.to_string();
    let generation = v.req_u64("generation")?;
    let lifetime_epoch = v.req_u64("lifetime_epoch")?;
    let payload_len = usize::try_from(v.req_u64("payload_len")?).map_err(|_| "length overflow")?;
    let payload_sha256: Digest = v
        .req_str("payload_sha256")?
        .parse()
        .map_err(|e| format!("invalid payload_sha256: {e}"))?;
    let frame_digest: Digest = v
        .req_str("frame_digest")?
        .parse()
        .map_err(|e| format!("invalid frame_digest: {e}"))?;
    let payload_hex = v.req_str("payload_hex")?;
    if payload_len == 0 || payload_hex.len() != payload_len.saturating_mul(2) {
        return Err("partial or mismatched payload length".into());
    }
    let payload = decode_hex(payload_hex)?;
    if payload.len() != payload_len || payload.is_empty() {
        return Err("partial or mismatched payload length".into());
    }
    if sha256(&payload) != payload_sha256 {
        return Err("frame payload SHA-256 verification failed".into());
    }
    let mut h = Hasher::new();
    h.update_domain(SUPERSEDABLE_FRAME_DOMAIN);
    for p in [
        port_name.as_bytes(),
        &generation.to_be_bytes(),
        &lifetime_epoch.to_be_bytes(),
        payload_sha256.as_bytes(),
    ] {
        h.update_len_prefixed(p);
    }
    if h.finalize() != frame_digest {
        return Err("frame_digest verification failed".into());
    }
    Ok(SupersedableWireFrame {
        generation,
        port_name,
        lifetime_epoch,
        payload,
        payload_sha256,
        frame_digest,
    })
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BestEffortWireSample {
    pub sample_seq: u64,
    pub port_name: String,
    pub event_seq: u64,
    pub handler_cmd: u64,
    pub public_words: Vec<u64>,
    pub redacted_indices: Vec<usize>,
    pub latency_us: u64,
}

pub fn encode_best_effort_wire_line(sample: &PublicSample) -> String {
    let obj = JsonValue::object(vec![
        (
            "schema_version",
            JsonValue::Uint(BEST_EFFORT_WIRE_SCHEMA_VERSION),
        ),
        ("kind", JsonValue::from("best_effort_sample")),
        ("port_name", JsonValue::from(sample.port_name.as_str())),
        ("sample_seq", JsonValue::Uint(sample.sample_seq)),
        ("event_seq", JsonValue::Uint(sample.event_seq)),
        ("handler_cmd", JsonValue::Uint(sample.handler_cmd)),
        (
            "public_words",
            JsonValue::Array(
                sample
                    .public_words
                    .iter()
                    .copied()
                    .map(JsonValue::Uint)
                    .collect(),
            ),
        ),
        (
            "redacted_indices",
            JsonValue::Array(
                sample
                    .redacted_indices
                    .iter()
                    .copied()
                    .map(JsonValue::from)
                    .collect(),
            ),
        ),
        ("latency_us", JsonValue::Uint(sample.latency_us)),
    ]);
    format!("{}\n", obj.to_canonical_string())
}

pub fn decode_best_effort_wire_line(line: &str) -> Result<BestEffortWireSample, String> {
    if line.len() > MAX_STREAM_WIRE_LINE_BYTES {
        return Err("best-effort sample wire line exceeds max size".into());
    }
    let v = parse_json(line.trim()).map_err(|e| format!("malformed sample JSON: {e}"))?;
    let sv = v.req_u64("schema_version")?;
    if sv != BEST_EFFORT_WIRE_SCHEMA_VERSION {
        return Err(format!("unsupported sample schema_version {sv}"));
    }
    if v.req_str("kind")? != "best_effort_sample" {
        return Err("unexpected wire sample kind".into());
    }
    let public_words = v
        .req_array("public_words")?
        .iter()
        .map(|x| x.as_u64().ok_or_else(|| "public_words must be u64".into()))
        .collect::<Result<Vec<_>, String>>()?;
    let redacted_indices = v
        .req_array("redacted_indices")?
        .iter()
        .map(|x| {
            let n = x
                .as_u64()
                .ok_or_else(|| "redacted_indices must be u64".to_string())?;
            usize::try_from(n).map_err(|_| "redacted index overflow".to_string())
        })
        .collect::<Result<Vec<_>, String>>()?;
    Ok(BestEffortWireSample {
        sample_seq: v.req_u64("sample_seq")?,
        port_name: v.req_str("port_name")?.to_string(),
        event_seq: v.req_u64("event_seq")?,
        handler_cmd: v.req_u64("handler_cmd")?,
        public_words,
        redacted_indices,
        latency_us: v.req_u64("latency_us")?,
    })
}

/// Scans arbitrary wire/buffer bytes for any leak of secret canaries (LE bytes, BE bytes,
/// decimal ASCII, lowercase hex ASCII, or uppercase hex ASCII).
pub fn find_secret_canary_leak(bytes: &[u8], secret_canaries: &[u64]) -> Option<String> {
    for &canary in secret_canaries {
        if canary == 0 {
            continue;
        }
        let le = canary.to_le_bytes();
        let be = canary.to_be_bytes();
        if bytes.windows(8).any(|w| w == le) {
            return Some(format!("le_bytes({canary:#x})"));
        }
        if bytes.windows(8).any(|w| w == be) {
            return Some(format!("be_bytes({canary:#x})"));
        }
        let dec = canary.to_string();
        if bytes.windows(dec.len()).any(|w| w == dec.as_bytes()) {
            return Some(format!("decimal({dec})"));
        }
        let le_hex = encode_hex(&le);
        if bytes.windows(le_hex.len()).any(|w| w == le_hex.as_bytes()) {
            return Some(format!("le_hex({le_hex})"));
        }
        let hex_lo = format!("{canary:016x}");
        if bytes.windows(hex_lo.len()).any(|w| w == hex_lo.as_bytes()) {
            return Some(format!("hex_lo({hex_lo})"));
        }
        let hex_hi = format!("{canary:016X}");
        if bytes.windows(hex_hi.len()).any(|w| w == hex_hi.as_bytes()) {
            return Some(format!("hex_hi({hex_hi})"));
        }
    }
    None
}

// ---------------------------------------------------------------------------
// Non-Blocking OS-Socket Publishers (Zero Primary Backpressure)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FramePublishOutcome {
    SentImmediate,
    QueuedLatest,
    SupersededQueued,
    DroppedDisconnected,
    DroppedOversized,
    DroppedStaleGeneration,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct SupersedablePublisherStats {
    pub frames_sent: u64,
    pub frames_superseded_on_wire: u64,
    pub frames_dropped_disconnected: u64,
    pub frames_dropped_oversized: u64,
    pub frames_ignored_stale: u64,
    pub would_block_events: u64,
    pub wire_bytes_written: u64,
    pub disconnected: bool,
    pub has_queued_latest: bool,
}

/// Unidirectional non-blocking publisher for complete `PublishedFrame` generations.
/// Never blocks on kernel backpressure: if a previous frame is mid-write (`WouldBlock`),
/// newer complete generations atomically supersede any unqueued frame waiting in the
/// single-slot `latest_queued` buffer without interleaving partial frames on the wire.
pub struct NonBlockingSupersedablePublisher<W: Write + Send> {
    writer: W,
    in_flight: Vec<u8>,
    in_flight_offset: usize,
    latest_queued: Option<(u64, Vec<u8>)>,
    highest_queued_or_sent_gen: u64,
    stats: SupersedablePublisherStats,
}

impl<W: Write + Send> NonBlockingSupersedablePublisher<W> {
    pub fn new(writer: W) -> Self {
        Self {
            writer,
            in_flight: Vec::new(),
            in_flight_offset: 0,
            latest_queued: None,
            highest_queued_or_sent_gen: 0,
            stats: SupersedablePublisherStats::default(),
        }
    }

    fn mark_disconnected(&mut self) {
        self.stats.disconnected = true;
        if !self.in_flight.is_empty() {
            self.in_flight.clear();
            self.in_flight_offset = 0;
            self.stats.frames_dropped_disconnected =
                self.stats.frames_dropped_disconnected.saturating_add(1);
        }
        if self.latest_queued.take().is_some() {
            self.stats.has_queued_latest = false;
            self.stats.frames_dropped_disconnected =
                self.stats.frames_dropped_disconnected.saturating_add(1);
        }
    }

    fn flush_in_flight(&mut self) -> bool {
        while self.in_flight_offset < self.in_flight.len() {
            match self.writer.write(&self.in_flight[self.in_flight_offset..]) {
                Ok(0) => {
                    self.mark_disconnected();
                    return false;
                }
                Ok(n) => {
                    self.in_flight_offset += n;
                    self.stats.wire_bytes_written =
                        self.stats.wire_bytes_written.saturating_add(n as u64);
                }
                Err(e) if matches!(e.kind(), ErrorKind::WouldBlock | ErrorKind::Interrupted) => {
                    self.stats.would_block_events = self.stats.would_block_events.saturating_add(1);
                    return false;
                }
                Err(_) => {
                    self.mark_disconnected();
                    return false;
                }
            }
        }
        if !self.in_flight.is_empty() {
            self.in_flight.clear();
            self.in_flight_offset = 0;
            self.stats.frames_sent = self.stats.frames_sent.saturating_add(1);
        }
        true
    }

    /// Opportunistically flushes in-flight bytes and any latest-queued frame without blocking.
    pub fn try_flush(&mut self) -> bool {
        if self.stats.disconnected {
            return false;
        }
        if !self.flush_in_flight() {
            return false;
        }
        if let Some((_, bytes)) = self.latest_queued.take() {
            self.stats.has_queued_latest = false;
            self.in_flight = bytes;
            self.in_flight_offset = 0;
            return self.flush_in_flight();
        }
        true
    }

    pub fn try_publish_frame(&mut self, frame: &PublishedFrame) -> FramePublishOutcome {
        if self.stats.disconnected {
            self.stats.frames_dropped_disconnected =
                self.stats.frames_dropped_disconnected.saturating_add(1);
            return FramePublishOutcome::DroppedDisconnected;
        }
        if frame.generation == 0 || frame.generation <= self.highest_queued_or_sent_gen {
            self.stats.frames_ignored_stale = self.stats.frames_ignored_stale.saturating_add(1);
            return FramePublishOutcome::DroppedStaleGeneration;
        }
        if frame.payload.len() > MAX_STREAM_WIRE_LINE_BYTES / 2 {
            self.stats.frames_dropped_oversized =
                self.stats.frames_dropped_oversized.saturating_add(1);
            return FramePublishOutcome::DroppedOversized;
        }
        let wire = encode_supersedable_wire_line(frame).into_bytes();
        if wire.len() > MAX_STREAM_WIRE_LINE_BYTES {
            self.stats.frames_dropped_oversized =
                self.stats.frames_dropped_oversized.saturating_add(1);
            return FramePublishOutcome::DroppedOversized;
        }
        let _ = self.try_flush();
        if self.stats.disconnected {
            self.stats.frames_dropped_disconnected =
                self.stats.frames_dropped_disconnected.saturating_add(1);
            return FramePublishOutcome::DroppedDisconnected;
        }
        if self.in_flight.is_empty() {
            self.highest_queued_or_sent_gen = frame.generation;
            self.in_flight = wire;
            self.in_flight_offset = 0;
            if self.flush_in_flight() {
                return FramePublishOutcome::SentImmediate;
            }
            if self.stats.disconnected {
                return FramePublishOutcome::DroppedDisconnected;
            }
            return FramePublishOutcome::QueuedLatest;
        }
        if let Some((existing_gen, _)) = self.latest_queued.as_ref()
            && frame.generation <= *existing_gen
        {
            self.stats.frames_ignored_stale = self.stats.frames_ignored_stale.saturating_add(1);
            return FramePublishOutcome::DroppedStaleGeneration;
        }
        self.highest_queued_or_sent_gen = frame.generation;
        let superseded = self
            .latest_queued
            .replace((frame.generation, wire))
            .is_some();
        self.stats.has_queued_latest = true;
        if superseded {
            self.stats.frames_superseded_on_wire =
                self.stats.frames_superseded_on_wire.saturating_add(1);
            FramePublishOutcome::SupersededQueued
        } else {
            FramePublishOutcome::QueuedLatest
        }
    }

    pub fn stats(&self) -> SupersedablePublisherStats {
        self.stats
    }
}

impl NonBlockingSupersedablePublisher<TcpStream> {
    pub fn connect_loopback(addr: SocketAddr) -> Result<Self, String> {
        if !addr.ip().is_loopback() {
            return Err(format!("refusing non-loopback presenter address '{addr}'"));
        }
        let s = TcpStream::connect_timeout(&addr, STREAM_CONNECT_TIMEOUT)
            .map_err(|e| format!("failed to connect presenter TCP {addr}: {e}"))?;
        let _ = s.set_nodelay(true);
        s.set_nonblocking(true)
            .map_err(|e| format!("failed to set presenter TCP nonblocking: {e}"))?;
        Ok(Self::new(s))
    }
}

#[cfg(unix)]
impl NonBlockingSupersedablePublisher<UnixStream> {
    pub fn connect_unix(path: &Path) -> Result<Self, String> {
        let s = UnixStream::connect(path)
            .map_err(|e| format!("failed to connect presenter unix {}: {e}", path.display()))?;
        s.set_nonblocking(true)
            .map_err(|e| format!("failed to set presenter unix nonblocking: {e}"))?;
        Ok(Self::new(s))
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SamplePublishOutcome {
    SentImmediate,
    DroppedBackpressure,
    DroppedDisconnected,
    DroppedOversized,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct SamplePublisherStats {
    pub samples_sent: u64,
    pub samples_dropped_backpressure: u64,
    pub samples_dropped_disconnected: u64,
    pub samples_dropped_oversized: u64,
    pub would_block_events: u64,
    pub wire_bytes_written: u64,
    pub disconnected: bool,
}
impl SamplePublisherStats {
    pub const fn total_dropped(&self) -> u64 {
        self.samples_dropped_backpressure
            .saturating_add(self.samples_dropped_disconnected)
            .saturating_add(self.samples_dropped_oversized)
    }
}

/// Unidirectional non-blocking publisher for `PublicSample` observation records.
/// Drops explicitly whenever OS kernel buffers fill (`WouldBlock`) or the consumer disconnects.
pub struct NonBlockingSamplePublisher<W: Write + Send> {
    writer: W,
    in_flight: Vec<u8>,
    in_flight_offset: usize,
    stats: SamplePublisherStats,
}

impl<W: Write + Send> NonBlockingSamplePublisher<W> {
    pub fn new(writer: W) -> Self {
        Self {
            writer,
            in_flight: Vec::new(),
            in_flight_offset: 0,
            stats: SamplePublisherStats::default(),
        }
    }

    fn mark_disconnected(&mut self) {
        self.stats.disconnected = true;
        if !self.in_flight.is_empty() {
            self.in_flight.clear();
            self.in_flight_offset = 0;
            self.stats.samples_dropped_disconnected =
                self.stats.samples_dropped_disconnected.saturating_add(1);
        }
    }

    fn flush_in_flight(&mut self) -> bool {
        while self.in_flight_offset < self.in_flight.len() {
            match self.writer.write(&self.in_flight[self.in_flight_offset..]) {
                Ok(0) => {
                    self.mark_disconnected();
                    return false;
                }
                Ok(n) => {
                    self.in_flight_offset += n;
                    self.stats.wire_bytes_written =
                        self.stats.wire_bytes_written.saturating_add(n as u64);
                }
                Err(e) if matches!(e.kind(), ErrorKind::WouldBlock | ErrorKind::Interrupted) => {
                    self.stats.would_block_events = self.stats.would_block_events.saturating_add(1);
                    return false;
                }
                Err(_) => {
                    self.mark_disconnected();
                    return false;
                }
            }
        }
        if !self.in_flight.is_empty() {
            self.in_flight.clear();
            self.in_flight_offset = 0;
            self.stats.samples_sent = self.stats.samples_sent.saturating_add(1);
        }
        true
    }

    pub fn try_flush(&mut self) -> bool {
        if self.stats.disconnected {
            return false;
        }
        self.flush_in_flight()
    }

    pub fn try_publish_sample(&mut self, sample: &PublicSample) -> SamplePublishOutcome {
        if self.stats.disconnected {
            self.stats.samples_dropped_disconnected =
                self.stats.samples_dropped_disconnected.saturating_add(1);
            return SamplePublishOutcome::DroppedDisconnected;
        }
        if !self.flush_in_flight() {
            if self.stats.disconnected {
                self.stats.samples_dropped_disconnected =
                    self.stats.samples_dropped_disconnected.saturating_add(1);
                return SamplePublishOutcome::DroppedDisconnected;
            }
            self.stats.samples_dropped_backpressure =
                self.stats.samples_dropped_backpressure.saturating_add(1);
            return SamplePublishOutcome::DroppedBackpressure;
        }
        let wire = encode_best_effort_wire_line(sample).into_bytes();
        if wire.len() > MAX_STREAM_WIRE_LINE_BYTES {
            self.stats.samples_dropped_oversized =
                self.stats.samples_dropped_oversized.saturating_add(1);
            return SamplePublishOutcome::DroppedOversized;
        }
        match self.writer.write(&wire) {
            Ok(n) if n == wire.len() => {
                self.stats.wire_bytes_written =
                    self.stats.wire_bytes_written.saturating_add(n as u64);
                self.stats.samples_sent = self.stats.samples_sent.saturating_add(1);
                SamplePublishOutcome::SentImmediate
            }
            Ok(n) if n > 0 => {
                self.stats.wire_bytes_written =
                    self.stats.wire_bytes_written.saturating_add(n as u64);
                self.in_flight = wire;
                self.in_flight_offset = n;
                SamplePublishOutcome::SentImmediate
            }
            Ok(_) => {
                self.mark_disconnected();
                self.stats.samples_dropped_disconnected =
                    self.stats.samples_dropped_disconnected.saturating_add(1);
                SamplePublishOutcome::DroppedDisconnected
            }
            Err(e) if matches!(e.kind(), ErrorKind::WouldBlock | ErrorKind::Interrupted) => {
                self.stats.would_block_events = self.stats.would_block_events.saturating_add(1);
                self.stats.samples_dropped_backpressure =
                    self.stats.samples_dropped_backpressure.saturating_add(1);
                SamplePublishOutcome::DroppedBackpressure
            }
            Err(_) => {
                self.mark_disconnected();
                self.stats.samples_dropped_disconnected =
                    self.stats.samples_dropped_disconnected.saturating_add(1);
                SamplePublishOutcome::DroppedDisconnected
            }
        }
    }

    pub fn stats(&self) -> SamplePublisherStats {
        self.stats
    }
}

impl NonBlockingSamplePublisher<TcpStream> {
    pub fn connect_loopback(addr: SocketAddr) -> Result<Self, String> {
        if !addr.ip().is_loopback() {
            return Err(format!(
                "refusing non-loopback sample consumer address '{addr}'"
            ));
        }
        let s = TcpStream::connect_timeout(&addr, STREAM_CONNECT_TIMEOUT)
            .map_err(|e| format!("failed to connect sample TCP {addr}: {e}"))?;
        let _ = s.set_nodelay(true);
        s.set_nonblocking(true)
            .map_err(|e| format!("failed to set sample TCP nonblocking: {e}"))?;
        Ok(Self::new(s))
    }
}

#[cfg(unix)]
impl NonBlockingSamplePublisher<UnixStream> {
    pub fn connect_unix(path: &Path) -> Result<Self, String> {
        let s = UnixStream::connect(path)
            .map_err(|e| format!("failed to connect sample unix {}: {e}", path.display()))?;
        s.set_nonblocking(true)
            .map_err(|e| format!("failed to set sample unix nonblocking: {e}"))?;
        Ok(Self::new(s))
    }
}

// ---------------------------------------------------------------------------
// Real OS-Isolated Sidecar Consumers (Loopback TCP & Unix Domain Sockets)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Default)]
pub struct FramePresenterReport {
    pub presented_frames: Vec<SupersedableWireFrame>,
    pub presented_generations: Vec<u64>,
    pub rejected_corrupt_lines: u64,
    pub non_monotonic_ignored: u64,
    pub total_wire_bytes: u64,
    pub raw_wire_transcript: Vec<u8>,
}

/// Isolated presentation sidecar consumer listening on a real OS loopback TCP or Unix socket.
/// Supports real `pause()`/`resume()` (halts kernel socket reads so OS buffers saturate),
/// graceful stop, and abrupt termination (`terminate_abruptly()` drops the OS socket immediately).
pub struct IsolatedFramePresenter {
    tcp_addr: Option<SocketAddr>,
    paused: Arc<AtomicBool>,
    stop: Arc<AtomicBool>,
    abrupt_kill: Arc<AtomicBool>,
    report: Arc<Mutex<FramePresenterReport>>,
    handle: Option<JoinHandle<()>>,
}

fn process_presenter_line(raw_line: &[u8], report: &Arc<Mutex<FramePresenterReport>>) {
    let line_str = String::from_utf8_lossy(raw_line);
    let mut guard = report.lock().expect("presenter report lock");
    if guard
        .raw_wire_transcript
        .len()
        .saturating_add(raw_line.len())
        <= MAX_RAW_WIRE_TRANSCRIPT_BYTES
    {
        guard.raw_wire_transcript.extend_from_slice(raw_line);
    }
    guard.total_wire_bytes = guard.total_wire_bytes.saturating_add(raw_line.len() as u64);
    match decode_and_verify_supersedable_wire_line(&line_str) {
        Ok(frame) => {
            let last_gen = guard.presented_generations.last().copied().unwrap_or(0);
            if frame.generation > last_gen {
                guard.presented_generations.push(frame.generation);
                guard.presented_frames.push(frame);
            } else {
                guard.non_monotonic_ignored = guard.non_monotonic_ignored.saturating_add(1);
            }
        }
        Err(_) => {
            guard.rejected_corrupt_lines = guard.rejected_corrupt_lines.saturating_add(1);
        }
    }
}

fn run_stream_reader_loop<R: Read>(
    mut stream: R,
    paused: &Arc<AtomicBool>,
    stop: &Arc<AtomicBool>,
    abrupt_kill: &Arc<AtomicBool>,
    mut on_line: impl FnMut(&[u8]),
    mut on_oversized: impl FnMut(u64),
    mut on_discarded_bytes: impl FnMut(u64),
) {
    let mut line_buf = Vec::with_capacity(8192);
    let mut tmp = [0u8; 4096];
    let mut discarding_oversized = false;
    let mut stop_deadline: Option<Instant> = None;
    loop {
        if abrupt_kill.load(Ordering::Acquire) {
            break;
        }
        if paused.load(Ordering::Acquire) {
            if stop.load(Ordering::Acquire) {
                break;
            }
            thread::sleep(CONSUMER_POLL_SLEEP);
            continue;
        }
        match stream.read(&mut tmp) {
            Ok(0) => break,
            Ok(n) => {
                let mut slice = &tmp[..n];
                while !slice.is_empty() {
                    if discarding_oversized {
                        if let Some(nl_pos) = slice.iter().position(|&b| b == b'\n') {
                            on_discarded_bytes((nl_pos + 1) as u64);
                            slice = &slice[nl_pos + 1..];
                            discarding_oversized = false;
                        } else {
                            on_discarded_bytes(slice.len() as u64);
                            break;
                        }
                    } else if let Some(nl_pos) = slice.iter().position(|&b| b == b'\n') {
                        let seg_len = nl_pos + 1;
                        if line_buf.len().saturating_add(seg_len) > MAX_STREAM_WIRE_LINE_BYTES {
                            let discarded = (line_buf.len() as u64).saturating_add(seg_len as u64);
                            line_buf.clear();
                            line_buf.shrink_to(8192);
                            on_oversized(discarded);
                        } else {
                            line_buf.extend_from_slice(&slice[..seg_len]);
                            on_line(&line_buf);
                            line_buf.clear();
                        }
                        slice = &slice[seg_len..];
                    } else {
                        if line_buf.len().saturating_add(slice.len()) > MAX_STREAM_WIRE_LINE_BYTES {
                            let discarded =
                                (line_buf.len() as u64).saturating_add(slice.len() as u64);
                            line_buf.clear();
                            line_buf.shrink_to(8192);
                            discarding_oversized = true;
                            on_oversized(discarded);
                        } else {
                            line_buf.extend_from_slice(slice);
                        }
                        break;
                    }
                }
                if stop.load(Ordering::Acquire) {
                    stop_deadline = Some(Instant::now() + Duration::from_millis(50));
                }
            }
            Err(e) if matches!(e.kind(), ErrorKind::WouldBlock | ErrorKind::Interrupted) => {
                if stop.load(Ordering::Acquire) {
                    let dl = stop_deadline
                        .get_or_insert_with(|| Instant::now() + Duration::from_millis(50));
                    if Instant::now() >= *dl {
                        break;
                    }
                }
                thread::sleep(CONSUMER_POLL_SLEEP);
            }
            Err(_) => break,
        }
    }
}

fn run_presenter_stream<R: Read>(
    stream: R,
    paused: &Arc<AtomicBool>,
    stop: &Arc<AtomicBool>,
    abrupt_kill: &Arc<AtomicBool>,
    report: &Arc<Mutex<FramePresenterReport>>,
) {
    run_stream_reader_loop(
        stream,
        paused,
        stop,
        abrupt_kill,
        |line| process_presenter_line(line, report),
        |bytes| {
            let mut guard = report.lock().expect("presenter report lock");
            guard.rejected_corrupt_lines = guard.rejected_corrupt_lines.saturating_add(1);
            guard.total_wire_bytes = guard.total_wire_bytes.saturating_add(bytes);
        },
        |bytes| {
            let mut guard = report.lock().expect("presenter report lock");
            guard.total_wire_bytes = guard.total_wire_bytes.saturating_add(bytes);
        },
    );
}

impl IsolatedFramePresenter {
    pub fn spawn_tcp() -> Result<Self, String> {
        let listener = TcpListener::bind("127.0.0.1:0")
            .map_err(|e| format!("failed to bind presenter TCP listener: {e}"))?;
        let addr = listener
            .local_addr()
            .map_err(|e| format!("failed to inspect presenter TCP addr: {e}"))?;
        listener
            .set_nonblocking(true)
            .map_err(|e| format!("failed to set presenter listener nonblocking: {e}"))?;
        let paused = Arc::new(AtomicBool::new(false));
        let stop = Arc::new(AtomicBool::new(false));
        let abrupt_kill = Arc::new(AtomicBool::new(false));
        let report = Arc::new(Mutex::new(FramePresenterReport::default()));
        let (p, st, ak, rep) = (
            Arc::clone(&paused),
            Arc::clone(&stop),
            Arc::clone(&abrupt_kill),
            Arc::clone(&report),
        );
        let handle = thread::spawn(move || {
            while !ak.load(Ordering::Acquire) && !st.load(Ordering::Acquire) {
                match listener.accept() {
                    Ok((stream, _)) => {
                        let _ = stream.set_nonblocking(true);
                        run_presenter_stream(stream, &p, &st, &ak, &rep);
                    }
                    Err(e) if e.kind() == ErrorKind::WouldBlock => {
                        thread::sleep(CONSUMER_POLL_SLEEP);
                    }
                    Err(_) => break,
                }
            }
        });
        Ok(Self {
            tcp_addr: Some(addr),
            paused,
            stop,
            abrupt_kill,
            report,
            handle: Some(handle),
        })
    }

    #[cfg(unix)]
    pub fn spawn_unix(path: &Path) -> Result<Self, String> {
        let _ = std::fs::remove_file(path);
        let listener = UnixListener::bind(path)
            .map_err(|e| format!("failed to bind presenter unix {}: {e}", path.display()))?;
        listener
            .set_nonblocking(true)
            .map_err(|e| format!("failed to set presenter unix listener nonblocking: {e}"))?;
        let paused = Arc::new(AtomicBool::new(false));
        let stop = Arc::new(AtomicBool::new(false));
        let abrupt_kill = Arc::new(AtomicBool::new(false));
        let report = Arc::new(Mutex::new(FramePresenterReport::default()));
        let (p, st, ak, rep) = (
            Arc::clone(&paused),
            Arc::clone(&stop),
            Arc::clone(&abrupt_kill),
            Arc::clone(&report),
        );
        let handle = thread::spawn(move || {
            while !ak.load(Ordering::Acquire) && !st.load(Ordering::Acquire) {
                match listener.accept() {
                    Ok((stream, _)) => {
                        let _ = stream.set_nonblocking(true);
                        run_presenter_stream(stream, &p, &st, &ak, &rep);
                    }
                    Err(e) if e.kind() == ErrorKind::WouldBlock => {
                        thread::sleep(CONSUMER_POLL_SLEEP);
                    }
                    Err(_) => break,
                }
            }
        });
        Ok(Self {
            tcp_addr: None,
            paused,
            stop,
            abrupt_kill,
            report,
            handle: Some(handle),
        })
    }

    pub fn tcp_addr(&self) -> Option<SocketAddr> {
        self.tcp_addr
    }
    pub fn pause(&self) {
        self.paused.store(true, Ordering::Release);
    }
    pub fn resume(&self) {
        self.paused.store(false, Ordering::Release);
    }
    pub fn snapshot_report(&self) -> FramePresenterReport {
        self.report.lock().expect("presenter report lock").clone()
    }
    pub fn stop_graceful(mut self) -> FramePresenterReport {
        self.paused.store(false, Ordering::Release);
        self.stop.store(true, Ordering::Release);
        if let Some(h) = self.handle.take() {
            let _ = h.join();
        }
        self.report.lock().expect("presenter report lock").clone()
    }
    pub fn terminate_abruptly(mut self) -> FramePresenterReport {
        self.abrupt_kill.store(true, Ordering::Release);
        self.stop.store(true, Ordering::Release);
        if let Some(h) = self.handle.take() {
            let _ = h.join();
        }
        self.report.lock().expect("presenter report lock").clone()
    }
}

impl Drop for IsolatedFramePresenter {
    fn drop(&mut self) {
        self.abrupt_kill.store(true, Ordering::Release);
        self.stop.store(true, Ordering::Release);
        if let Some(h) = self.handle.take() {
            let _ = h.join();
        }
    }
}

#[derive(Debug, Clone, Default)]
pub struct SampleConsumerReport {
    pub received_samples: Vec<BestEffortWireSample>,
    pub rejected_malformed_lines: u64,
    pub total_wire_bytes: u64,
    pub raw_wire_transcript: Vec<u8>,
}

/// Isolated best-effort observation sample consumer listening on a real OS socket.
pub struct IsolatedSampleConsumer {
    tcp_addr: Option<SocketAddr>,
    paused: Arc<AtomicBool>,
    stop: Arc<AtomicBool>,
    abrupt_kill: Arc<AtomicBool>,
    report: Arc<Mutex<SampleConsumerReport>>,
    handle: Option<JoinHandle<()>>,
}

fn process_sample_line(raw_line: &[u8], report: &Arc<Mutex<SampleConsumerReport>>) {
    let line_str = String::from_utf8_lossy(raw_line);
    let mut guard = report.lock().expect("sample consumer report lock");
    if guard
        .raw_wire_transcript
        .len()
        .saturating_add(raw_line.len())
        <= MAX_RAW_WIRE_TRANSCRIPT_BYTES
    {
        guard.raw_wire_transcript.extend_from_slice(raw_line);
    }
    guard.total_wire_bytes = guard.total_wire_bytes.saturating_add(raw_line.len() as u64);
    match decode_best_effort_wire_line(&line_str) {
        Ok(sample) => guard.received_samples.push(sample),
        Err(_) => {
            guard.rejected_malformed_lines = guard.rejected_malformed_lines.saturating_add(1);
        }
    }
}

fn run_sample_stream<R: Read>(
    stream: R,
    paused: &Arc<AtomicBool>,
    stop: &Arc<AtomicBool>,
    abrupt_kill: &Arc<AtomicBool>,
    report: &Arc<Mutex<SampleConsumerReport>>,
) {
    run_stream_reader_loop(
        stream,
        paused,
        stop,
        abrupt_kill,
        |line| process_sample_line(line, report),
        |bytes| {
            let mut guard = report.lock().expect("sample consumer report lock");
            guard.rejected_malformed_lines = guard.rejected_malformed_lines.saturating_add(1);
            guard.total_wire_bytes = guard.total_wire_bytes.saturating_add(bytes);
        },
        |bytes| {
            let mut guard = report.lock().expect("sample consumer report lock");
            guard.total_wire_bytes = guard.total_wire_bytes.saturating_add(bytes);
        },
    );
}

impl IsolatedSampleConsumer {
    pub fn spawn_tcp() -> Result<Self, String> {
        let listener = TcpListener::bind("127.0.0.1:0")
            .map_err(|e| format!("failed to bind sample TCP listener: {e}"))?;
        let addr = listener
            .local_addr()
            .map_err(|e| format!("failed to inspect sample TCP addr: {e}"))?;
        listener
            .set_nonblocking(true)
            .map_err(|e| format!("failed to set sample listener nonblocking: {e}"))?;
        let paused = Arc::new(AtomicBool::new(false));
        let stop = Arc::new(AtomicBool::new(false));
        let abrupt_kill = Arc::new(AtomicBool::new(false));
        let report = Arc::new(Mutex::new(SampleConsumerReport::default()));
        let (p, st, ak, rep) = (
            Arc::clone(&paused),
            Arc::clone(&stop),
            Arc::clone(&abrupt_kill),
            Arc::clone(&report),
        );
        let handle = thread::spawn(move || {
            while !ak.load(Ordering::Acquire) && !st.load(Ordering::Acquire) {
                match listener.accept() {
                    Ok((stream, _)) => {
                        let _ = stream.set_nonblocking(true);
                        run_sample_stream(stream, &p, &st, &ak, &rep);
                    }
                    Err(e) if e.kind() == ErrorKind::WouldBlock => {
                        thread::sleep(CONSUMER_POLL_SLEEP);
                    }
                    Err(_) => break,
                }
            }
        });
        Ok(Self {
            tcp_addr: Some(addr),
            paused,
            stop,
            abrupt_kill,
            report,
            handle: Some(handle),
        })
    }

    #[cfg(unix)]
    pub fn spawn_unix(path: &Path) -> Result<Self, String> {
        let _ = std::fs::remove_file(path);
        let listener = UnixListener::bind(path)
            .map_err(|e| format!("failed to bind sample unix {}: {e}", path.display()))?;
        listener
            .set_nonblocking(true)
            .map_err(|e| format!("failed to set sample unix listener nonblocking: {e}"))?;
        let paused = Arc::new(AtomicBool::new(false));
        let stop = Arc::new(AtomicBool::new(false));
        let abrupt_kill = Arc::new(AtomicBool::new(false));
        let report = Arc::new(Mutex::new(SampleConsumerReport::default()));
        let (p, st, ak, rep) = (
            Arc::clone(&paused),
            Arc::clone(&stop),
            Arc::clone(&abrupt_kill),
            Arc::clone(&report),
        );
        let handle = thread::spawn(move || {
            while !ak.load(Ordering::Acquire) && !st.load(Ordering::Acquire) {
                match listener.accept() {
                    Ok((stream, _)) => {
                        let _ = stream.set_nonblocking(true);
                        run_sample_stream(stream, &p, &st, &ak, &rep);
                    }
                    Err(e) if e.kind() == ErrorKind::WouldBlock => {
                        thread::sleep(CONSUMER_POLL_SLEEP);
                    }
                    Err(_) => break,
                }
            }
        });
        Ok(Self {
            tcp_addr: None,
            paused,
            stop,
            abrupt_kill,
            report,
            handle: Some(handle),
        })
    }

    pub fn tcp_addr(&self) -> Option<SocketAddr> {
        self.tcp_addr
    }
    pub fn pause(&self) {
        self.paused.store(true, Ordering::Release);
    }
    pub fn resume(&self) {
        self.paused.store(false, Ordering::Release);
    }
    pub fn snapshot_report(&self) -> SampleConsumerReport {
        self.report
            .lock()
            .expect("sample consumer report lock")
            .clone()
    }
    pub fn stop_graceful(mut self) -> SampleConsumerReport {
        self.paused.store(false, Ordering::Release);
        self.stop.store(true, Ordering::Release);
        if let Some(h) = self.handle.take() {
            let _ = h.join();
        }
        self.report
            .lock()
            .expect("sample consumer report lock")
            .clone()
    }
    pub fn terminate_abruptly(mut self) -> SampleConsumerReport {
        self.abrupt_kill.store(true, Ordering::Release);
        self.stop.store(true, Ordering::Release);
        if let Some(h) = self.handle.take() {
            let _ = h.join();
        }
        self.report
            .lock()
            .expect("sample consumer report lock")
            .clone()
    }
}

impl Drop for IsolatedSampleConsumer {
    fn drop(&mut self) {
        self.abrupt_kill.store(true, Ordering::Release);
        self.stop.store(true, Ordering::Release);
        if let Some(h) = self.handle.take() {
            let _ = h.join();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io;

    struct ScriptedWriter {
        actions: std::collections::VecDeque<io::Result<usize>>,
        written: Vec<u8>,
    }

    impl ScriptedWriter {
        fn new(actions: Vec<io::Result<usize>>) -> Self {
            Self {
                actions: actions.into(),
                written: Vec::new(),
            }
        }
    }

    impl Write for ScriptedWriter {
        fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
            match self.actions.pop_front() {
                Some(Ok(n)) => {
                    let k = n.min(buf.len());
                    self.written.extend_from_slice(&buf[..k]);
                    Ok(k)
                }
                Some(Err(e)) => Err(e),
                None => {
                    self.written.extend_from_slice(buf);
                    Ok(buf.len())
                }
            }
        }
        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }

    fn mk_published_frame(gen_id: u64, payload: Vec<u8>) -> PublishedFrame {
        let payload_sha256 = sha256(&payload);
        let mut h = Hasher::new();
        h.update_domain(SUPERSEDABLE_FRAME_DOMAIN);
        h.update_len_prefixed(b"test_port");
        h.update_len_prefixed(&gen_id.to_be_bytes());
        h.update_len_prefixed(&1u64.to_be_bytes());
        h.update_len_prefixed(payload_sha256.as_bytes());
        PublishedFrame {
            generation: gen_id,
            port_name: "test_port".into(),
            payload,
            payload_sha256,
            frame_digest: h.finalize(),
            lifetime_epoch: 1,
            copy_bytes: 0,
        }
    }

    #[test]
    fn sidecar_publisher_and_report_counters_saturate_at_u64_max() {
        let w = ScriptedWriter::new(vec![
            Ok(4),
            Err(io::Error::new(ErrorKind::WouldBlock, "full")),
            Err(io::Error::new(ErrorKind::WouldBlock, "full")),
            Err(io::Error::new(ErrorKind::WouldBlock, "full")),
            Err(io::Error::new(ErrorKind::BrokenPipe, "closed")),
        ]);
        let mut fp = NonBlockingSupersedablePublisher::new(w);
        fp.stats = SupersedablePublisherStats {
            frames_sent: u64::MAX,
            frames_superseded_on_wire: u64::MAX,
            frames_dropped_disconnected: u64::MAX,
            frames_dropped_oversized: u64::MAX,
            frames_ignored_stale: u64::MAX,
            would_block_events: u64::MAX,
            wire_bytes_written: u64::MAX,
            disconnected: false,
            has_queued_latest: false,
        };
        let f1 = mk_published_frame(1, vec![1u8; 8]);
        let f2 = mk_published_frame(2, vec![2u8; 8]);
        let f3 = mk_published_frame(3, vec![3u8; 8]);
        let f_big = mk_published_frame(4, vec![4u8; MAX_STREAM_WIRE_LINE_BYTES / 2 + 1]);
        assert_eq!(fp.try_publish_frame(&f1), FramePublishOutcome::QueuedLatest);
        assert_eq!(
            fp.try_publish_frame(&f1),
            FramePublishOutcome::DroppedStaleGeneration
        );
        assert_eq!(fp.try_publish_frame(&f2), FramePublishOutcome::QueuedLatest);
        assert_eq!(
            fp.try_publish_frame(&f3),
            FramePublishOutcome::SupersededQueued
        );
        assert_eq!(
            fp.try_publish_frame(&f_big),
            FramePublishOutcome::DroppedOversized
        );
        assert!(!fp.try_flush());
        assert!(fp.stats().disconnected);
        let st = fp.stats();
        assert_eq!(st.frames_sent, u64::MAX);
        assert_eq!(st.frames_superseded_on_wire, u64::MAX);
        assert_eq!(st.frames_dropped_disconnected, u64::MAX);
        assert_eq!(st.frames_dropped_oversized, u64::MAX);
        assert_eq!(st.frames_ignored_stale, u64::MAX);
        assert_eq!(st.would_block_events, u64::MAX);
        assert_eq!(st.wire_bytes_written, u64::MAX);

        let sw = ScriptedWriter::new(vec![
            Ok(4),
            Err(io::Error::new(ErrorKind::WouldBlock, "full")),
            Err(io::Error::new(ErrorKind::BrokenPipe, "closed")),
        ]);
        let mut sp = NonBlockingSamplePublisher::new(sw);
        sp.stats = SamplePublisherStats {
            samples_sent: u64::MAX,
            samples_dropped_backpressure: u64::MAX,
            samples_dropped_disconnected: u64::MAX,
            samples_dropped_oversized: u64::MAX,
            would_block_events: u64::MAX,
            wire_bytes_written: u64::MAX,
            disconnected: false,
        };
        let sample = PublicSample {
            sample_seq: 1,
            port_name: "p".into(),
            event_seq: 1,
            handler_cmd: 1,
            public_words: vec![7],
            redacted_indices: vec![],
            latency_us: 1,
        };
        assert_eq!(
            sp.try_publish_sample(&sample),
            SamplePublishOutcome::SentImmediate
        );
        assert_eq!(
            sp.try_publish_sample(&sample),
            SamplePublishOutcome::DroppedBackpressure
        );
        assert_eq!(
            sp.try_publish_sample(&sample),
            SamplePublishOutcome::DroppedDisconnected
        );
        assert_eq!(sp.stats().total_dropped(), u64::MAX);
        assert_eq!(sp.stats().samples_dropped_disconnected, u64::MAX);
        assert_eq!(sp.stats().samples_dropped_backpressure, u64::MAX);
        assert_eq!(sp.stats().would_block_events, u64::MAX);

        // Report saturation checks
        let p_rep = Arc::new(Mutex::new(FramePresenterReport {
            presented_frames: vec![],
            presented_generations: vec![10],
            rejected_corrupt_lines: u64::MAX,
            non_monotonic_ignored: u64::MAX,
            total_wire_bytes: u64::MAX,
            raw_wire_transcript: vec![],
        }));
        process_presenter_line(b"corrupt\n", &p_rep);
        process_presenter_line(encode_supersedable_wire_line(&f1).as_bytes(), &p_rep);
        let pg = p_rep.lock().unwrap();
        assert_eq!(pg.rejected_corrupt_lines, u64::MAX);
        assert_eq!(pg.non_monotonic_ignored, u64::MAX);
        assert_eq!(pg.total_wire_bytes, u64::MAX);
        drop(pg);

        let s_rep = Arc::new(Mutex::new(SampleConsumerReport {
            received_samples: vec![],
            rejected_malformed_lines: u64::MAX,
            total_wire_bytes: u64::MAX,
            raw_wire_transcript: vec![],
        }));
        process_sample_line(b"malformed\n", &s_rep);
        let sg = s_rep.lock().unwrap();
        assert_eq!(sg.rejected_malformed_lines, u64::MAX);
        assert_eq!(sg.total_wire_bytes, u64::MAX);
    }
}
