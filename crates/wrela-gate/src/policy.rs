//! Non-TCB float-free anti-Goodharting statistical promotion gates (`deploy optimize` / `critic`):
//! Wilson Score CI, Hoeffding CI, Empirical-Bernstein CI, and Wald Sequential Probability
//! Ratio Test (SPRT) using exact integer arithmetic.
//!
//! Explicitly excluded from `kernel_id` (`kernel_id.rs`) so tuning statistical promotion
//! heuristics does not invalidate verified proofs. All TCB-used archive, niche classification,
//! monotone cost-bound dominance, and MDL distillation definitions live in TCB-included
//! `crate::tcb_policy` and are re-exported here for 100% API compatibility.

use std::fmt;

use wrela_spec::Digest;

use crate::json::JsonValue;

pub use crate::tcb_policy::*;

// ---------------------------------------------------------------------------
// Exact Float-Free Statistical Promotion Gates (`deploy optimize` / `critic`)
// Anti-Goodharting: Wilson Score CI, Hoeffding CI, Empirical-Bernstein CI,
// and Wald Sequential Probability Ratio Test (SPRT) using exact integer math.
// ---------------------------------------------------------------------------

/// Fixed-point parts-per-million scale (`1_000_000` == 1.000000) for float-free probabilities.
pub const STAT_SCALE_PPM: u64 = 1_000_000;

/// Maximum binomial trial count guaranteed overflow-free in `u128` Wilson score arithmetic.
pub const MAX_STAT_TRIALS: u64 = 100_000_000;

/// Conservative float-free confidence tiers matching `.wrela` `confidence >= p / q`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ConfidenceLevel {
    /// 95% confidence (`alpha = 0.05`).
    Confidence95,
    /// 99% confidence (`alpha = 0.01`).
    Confidence99,
    /// 99.9% confidence (`alpha = 0.001`).
    Confidence999,
}

impl ConfidenceLevel {
    /// Selects the tightest conservative tier satisfying `tier >= num / den`.
    pub fn from_rational(num: u64, den: u64) -> Result<Self, StatisticalGateError> {
        if den == 0 || num == 0 || num >= den {
            return Err(StatisticalGateError::InvalidConfig(format!(
                "confidence rational {num}/{den} must lie strictly in (0, 1)"
            )));
        }
        let n = num as u128;
        let d = den as u128;
        if n * 100 <= 95 * d {
            Ok(Self::Confidence95)
        } else if n * 100 <= 99 * d {
            Ok(Self::Confidence99)
        } else if n * 1000 <= 999 * d {
            Ok(Self::Confidence999)
        } else {
            Err(StatisticalGateError::InvalidConfig(format!(
                "requested confidence {num}/{den} exceeds maximum supported tier 999/1000"
            )))
        }
    }

    /// Type-I error rate `alpha` scaled by `STAT_SCALE_PPM`.
    pub const fn alpha_ppm(self) -> u64 {
        match self {
            Self::Confidence95 => 50_000,
            Self::Confidence99 => 10_000,
            Self::Confidence999 => 1_000,
        }
    }

    /// Conservative ceiling of two-sided normal critical value squared `z_{1 - alpha/2}^2 * 10^6`.
    pub const fn z_squared_ppm(self) -> u64 {
        match self {
            Self::Confidence95 => 3_841_460,  // 1.959964^2 = 3.841459
            Self::Confidence99 => 6_634_900,  // 2.575829^2 = 6.634897
            Self::Confidence999 => 10_827_570, // 3.290527^2 = 10.827568
        }
    }

    /// Conservative ceiling of `ln(2 / alpha) * 10^6` for two-sided Hoeffding intervals.
    pub const fn ln_two_over_alpha_ppm(self) -> u64 {
        match self {
            Self::Confidence95 => 3_688_880, // ln(40) = 3.6888795
            Self::Confidence99 => 5_298_318, // ln(200) = 5.2983174
            Self::Confidence999 => 7_600_903, // ln(2000) = 7.6009025
        }
    }

    /// Conservative ceiling of `ln(4 / alpha) * 10^6` for Maurer-Pontil Empirical-Bernstein CIs.
    pub const fn ln_four_over_alpha_ppm(self) -> u64 {
        match self {
            Self::Confidence95 => 4_382_027, // ln(80) = 4.3820266
            Self::Confidence99 => 5_991_465, // ln(400) = 5.9914645
            Self::Confidence999 => 8_294_050, // ln(4000) = 8.2940496
        }
    }
}

/// Optimization direction for empirical `deploy optimize` objectives.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OptimizationDirection {
    Maximize,
    Minimize,
}

/// Error returned when statistical gate inputs are malformed or out of domain.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StatisticalGateError {
    InvalidSample(String),
    InvalidConfig(String),
}

impl fmt::Display for StatisticalGateError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidSample(msg) => write!(f, "invalid statistical sample: {msg}"),
            Self::InvalidConfig(msg) => write!(f, "invalid statistical gate config: {msg}"),
        }
    }
}

impl std::error::Error for StatisticalGateError {}

/// Exact integer floor square root `floor(sqrt(n))` in `u128` (zero floats).
pub const fn isqrt_floor_u128(n: u128) -> u128 {
    if n < 2 {
        return n;
    }
    let shift = (128 - n.leading_zeros()).div_ceil(2);
    let mut x0 = 1u128 << shift;
    loop {
        let x1 = (x0 + n / x0) >> 1;
        if x1 >= x0 {
            return x0;
        }
        x0 = x1;
    }
}

/// Exact integer ceiling square root `ceil(sqrt(n))` in `u128` (zero floats).
pub const fn isqrt_ceil_u128(n: u128) -> u128 {
    let r = isqrt_floor_u128(n);
    if r * r < n { r + 1 } else { r }
}

/// Exact float-free natural logarithm `ln(num / den)` scaled by `1_000_000_000` (nanoscale, `10^9`).
///
/// Uses binary argument reduction into `[1, 2)` and the rapidly convergent odd Taylor series
/// `ln((1 + u) / (1 - u)) = 2 * sum_{m >= 0} u^{2m+1} / (2m+1)` for `u = (r - 1) / (r + 1) in [0, 1/3)`.
/// Accurate to within `<= 2` units in the 9th decimal place with zero floating-point operations.
pub fn ln_ratio_nano(num: u128, den: u128) -> Result<i128, StatisticalGateError> {
    const INTERNAL_SCALE: u128 = 1_000_000_000_000; // 10^12
    const LN2_INTERNAL: u128 = 693_147_180_560; // ln(2) * 10^12 = 693147180559.9453

    if num == 0 || den == 0 {
        return Err(StatisticalGateError::InvalidSample(
            "ln_ratio_nano requires strictly positive numerator and denominator".to_string(),
        ));
    }
    if num == den {
        return Ok(0);
    }
    if num < den {
        return ln_ratio_nano(den, num).map(|v| -v);
    }

    // Reduce `(num, den)` so both fit cleanly below 2^60 before scaling by 10^12.
    let mut a = num;
    let mut b = den;
    while a > (1u128 << 60) && b > (1u128 << 60) {
        a >>= 1;
        b >>= 1;
    }

    // Compute `k = floor(log2(a / b))` and bring `a / b'` into `[1, 2)`.
    let mut k: u128 = 0;
    while b <= (u128::MAX >> 1) && (b << 1) <= a {
        b <<= 1;
        k += 1;
    }
    // If `a` is still >= 2*b because `b` approached `u128::MAX / 2`, right-shift `a`
    // using overflow-free `(a >> 1) >= b` (equivalent to `a >= 2*b` for all `u128`).
    while (a >> 1) >= b {
        a >>= 1;
        k += 1;
    }
    // Keep `a + b` safely below 2^62 so `(a - b) * 10^12` never overflows `u128`.
    while a > (1u128 << 60) {
        a >>= 1;
        b >>= 1;
        if b == 0 {
            b = 1;
        }
    }

    // `u = (a - b) / (a + b) in [0, 1/3)`.
    let diff = a.saturating_sub(b);
    let sum_ab = a + b;
    let u = (diff * INTERNAL_SCALE) / sum_ab;
    let u2 = (u * u) / INTERNAL_SCALE;

    let mut term = u;
    let mut series: u128 = 0;
    for m in 0u128..20 {
        if term == 0 {
            break;
        }
        series = series.saturating_add(term / (2 * m + 1));
        term = (term * u2) / INTERNAL_SCALE;
    }

    let total_internal = k
        .saturating_mul(LN2_INTERNAL)
        .saturating_add(series.saturating_mul(2));
    let total_nano = (total_internal + 500) / 1_000;
    i128::try_from(total_nano).map_err(|_| {
        StatisticalGateError::InvalidSample("ln_ratio_nano result overflowed i128".to_string())
    })
}

/// Provably sound lower bound on `ln(a / b) * 10^12` (picoscale) for `a >= b >= 1`.
fn ln_ge1_pico_floor(mut a: u128, mut b: u128) -> u128 {
    const PICO_SCALE: u128 = 1_000_000_000_000; // 10^12
    const LN2_PICO_FLOOR: u128 = 693_147_180_559; // floor(ln(2) * 10^12)

    while a > (1u128 << 60) && b > (1u128 << 60) {
        a >>= 1;
        b = b.div_ceil(2);
    }
    if a <= b {
        return 0;
    }
    let mut k: u128 = 0;
    while b <= (u128::MAX >> 1) && (b << 1) <= a {
        b <<= 1;
        k += 1;
    }
    while (a >> 1) >= b {
        a >>= 1;
        k += 1;
    }
    while a > (1u128 << 60) {
        a >>= 1;
        b = b.div_ceil(2);
    }
    if a <= b {
        return k.saturating_mul(LN2_PICO_FLOOR);
    }

    let diff = a - b;
    let sum_ab = a + b;
    let u = (diff * PICO_SCALE) / sum_ab;
    let u2 = (u * u) / PICO_SCALE;

    let mut term = u;
    let mut series: u128 = 0;
    for m in 0u128..20 {
        if term == 0 {
            break;
        }
        series = series.saturating_add(term / (2 * m + 1));
        term = (term * u2) / PICO_SCALE;
    }
    k.saturating_mul(LN2_PICO_FLOOR)
        .saturating_add(series.saturating_mul(2))
}

/// Provably sound upper bound on `ln(a / b) * 10^12` (picoscale) for `a >= b >= 1`.
fn ln_ge1_pico_ceil(mut a: u128, mut b: u128) -> u128 {
    const PICO_SCALE: u128 = 1_000_000_000_000; // 10^12
    const LN2_PICO_CEIL: u128 = 693_147_180_560; // ceil(ln(2) * 10^12)

    while a > (1u128 << 60) && b > (1u128 << 60) {
        a = a.div_ceil(2);
        b >>= 1;
        if b == 0 {
            b = 1;
        }
    }
    let mut k: u128 = 0;
    while b <= (u128::MAX >> 1) && (b << 1) <= a {
        b <<= 1;
        k += 1;
    }
    while (a >> 1) >= b {
        a = a.div_ceil(2);
        k += 1;
    }
    while a > (1u128 << 60) {
        a = a.div_ceil(2);
        b >>= 1;
        if b == 0 {
            b = 1;
        }
    }
    while (a >> 1) >= b {
        a = a.div_ceil(2);
        k += 1;
    }
    if a <= b {
        return k.saturating_mul(LN2_PICO_CEIL);
    }

    let diff = a - b;
    let sum_ab = a + b;
    let u = (diff * PICO_SCALE).div_ceil(sum_ab);
    let u2 = (u * u).div_ceil(PICO_SCALE);

    let mut term = u;
    let mut series: u128 = 0;
    let mut bounded_early = false;
    for m in 0u128..20 {
        series = series.saturating_add(term.div_ceil(2 * m + 1));
        let prod = term.saturating_mul(u2);
        if prod <= PICO_SCALE {
            // Next term <= 1 pico and ratio < 1/8, so entire remaining tail
            // sum_{j >= m+1} u^{2j+1}/(2j+1) * 10^12 <= (1 / (2m+3)) * (8/7) <= 8/21 < 1 pico.
            series = series.saturating_add(1);
            bounded_early = true;
            break;
        }
        term = prod.div_ceil(PICO_SCALE);
    }
    if !bounded_early {
        series = series.saturating_add(term.saturating_mul(8).div_ceil(7 * 41));
    }
    k.saturating_mul(LN2_PICO_CEIL)
        .saturating_add(series.saturating_mul(2))
}

/// Returns mathematically sound directional bounds `(lo_pico, hi_pico)` at `10^12` precision
/// such that `lo_pico / 10^12 <= ln(num / den) <= hi_pico / 10^12` for all positive `(num, den)`.
fn ln_ratio_pico_bounds(num: u128, den: u128) -> Result<(i128, i128), StatisticalGateError> {
    if num == 0 || den == 0 {
        return Err(StatisticalGateError::InvalidSample(
            "ln_ratio_pico_bounds requires strictly positive numerator and denominator".to_string(),
        ));
    }
    if num == den {
        return Ok((0, 0));
    }
    if num < den {
        let (lo, hi) = ln_ratio_pico_bounds(den, num)?;
        return Ok((-hi, -lo));
    }
    let lo_u = ln_ge1_pico_floor(num, den);
    let hi_u = ln_ge1_pico_ceil(num, den);
    let lo = i128::try_from(lo_u).map_err(|_| {
        StatisticalGateError::InvalidSample("ln_ratio_pico_bounds lower overflowed i128".to_string())
    })?;
    let hi = i128::try_from(hi_u).map_err(|_| {
        StatisticalGateError::InvalidSample("ln_ratio_pico_bounds upper overflowed i128".to_string())
    })?;
    Ok((lo, hi))
}

/// Exact integer ceiling division `ceil(n / d)` for signed `n` and strictly positive `d`.
const fn div_ceil_pos_i128(n: i128, d: i128) -> i128 {
    -((-n).div_euclid(d))
}

/// Exact widening 128x128 -> 256-bit unsigned product `(hi, lo)`.
const fn mul_u128_wide(a: u128, b: u128) -> (u128, u128) {
    let mask = (1u128 << 64) - 1;
    let a_lo = a & mask;
    let a_hi = a >> 64;
    let b_lo = b & mask;
    let b_hi = b >> 64;

    let p0 = a_lo * b_lo;
    let p1 = a_lo * b_hi;
    let p2 = a_hi * b_lo;
    let p3 = a_hi * b_hi;

    let (mid1, c1) = p1.overflowing_add(p2);
    let (mid2, c2) = mid1.overflowing_add(p0 >> 64);
    let lo = (p0 & mask) | (mid2 << 64);
    let hi = p3 + (mid2 >> 64) + ((c1 as u128 + c2 as u128) << 64);
    (hi, lo)
}

/// Computes exact `ceil(w * sqrt(l2 / den))` without squaring `w` into `u128` overflow
/// for any `w: u64`, `l2 < 4 * den` (`l2 <= 7_600_903`, `den = 2 * trials * 10^6`).
const fn hoeffding_half_width_exact_u128(w: u128, l2: u128, den: u128) -> u128 {
    // Fast exact path when `w^2 * l2` fits in `u128`.
    if let Some(w2) = w.checked_mul(w)
        && let Some(num) = w2.checked_mul(l2)
    {
        return isqrt_ceil_u128(num.div_ceil(den));
    }
    // Exact 256-bit binary search for smallest `h in [0, 2*w]` with `h^2 * den >= w^2 * l2`.
    // Guaranteed `h <= 2*w < 2^65` because `l2 / den <= 7_600_903 / 2_000_000 < 4`.
    let w2 = w * w; // `w <= u64::MAX => w^2 < 2^128`
    let rhs = mul_u128_wide(w2, l2);
    let mut lo: u128 = 0;
    let mut hi: u128 = w * 2;
    while lo < hi {
        let mid = lo + ((hi - lo) >> 1);
        let (m2_hi, m2_lo) = mul_u128_wide(mid, mid);
        let (p_hi, p_lo) = mul_u128_wide(m2_lo, den);
        // `mid < 2^65 => m2_hi <= 3`, `den < 2^86 => m2_hi * den + p_hi < 2^88` (overflow-free).
        let lhs = (m2_hi * den + p_hi, p_lo);
        if lhs.0 > rhs.0 || (lhs.0 == rhs.0 && lhs.1 >= rhs.1) {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    lo
}

/// Computes conservative `(half_width_scaled, lower_scaled, upper_scaled)` in full `i128`
/// arithmetic so `half_u128 > i64::MAX` NEVER clamps `half` in the unsafe direction.
const fn scalar_ci_bounds(mean_scaled: i64, half_u128: u128) -> (u64, i64, i64) {
    if half_u128 > u64::MAX as u128 {
        return (u64::MAX, i64::MIN, i64::MAX);
    }
    let half_width_scaled = half_u128 as u64;
    let half_i128 = half_u128 as i128;
    let mean_i128 = mean_scaled as i128;
    let lo_i128 = mean_i128.saturating_sub(half_i128);
    let hi_i128 = mean_i128.saturating_add(half_i128);
    let lower_scaled = if lo_i128 < i64::MIN as i128 {
        i64::MIN
    } else if lo_i128 > i64::MAX as i128 {
        i64::MAX
    } else {
        lo_i128 as i64
    };
    let upper_scaled = if hi_i128 < i64::MIN as i128 {
        i64::MIN
    } else if hi_i128 > i64::MAX as i128 {
        i64::MAX
    } else {
        hi_i128 as i64
    };
    (half_width_scaled, lower_scaled, upper_scaled)
}

/// Conservative integer-scaled Wilson confidence interval over `[0, 1_000_000]` (ppm).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ConfidenceIntervalPpm {
    pub successes: u64,
    pub trials: u64,
    pub point_ppm: u64,
    pub lower_ppm: u64,
    pub upper_ppm: u64,
    pub confidence: ConfidenceLevel,
}

impl ConfidenceIntervalPpm {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("successes", JsonValue::Uint(self.successes)),
            ("trials", JsonValue::Uint(self.trials)),
            ("point_ppm", JsonValue::Uint(self.point_ppm)),
            ("lower_ppm", JsonValue::Uint(self.lower_ppm)),
            ("upper_ppm", JsonValue::Uint(self.upper_ppm)),
            ("alpha_ppm", JsonValue::Uint(self.confidence.alpha_ppm())),
        ])
    }
}

/// Computes an exact float-free **Wilson score confidence interval** in parts-per-million (`[0, 1_000_000]`).
///
/// The lower bound rounds strictly **down** (floor) and the upper bound rounds strictly **up** (ceil),
/// guaranteeing the integer interval is a mathematically conservative superset of the real Wilson CI.
pub fn wilson_interval_ppm(
    successes: u64,
    trials: u64,
    confidence: ConfidenceLevel,
) -> Result<ConfidenceIntervalPpm, StatisticalGateError> {
    if trials == 0 {
        return Err(StatisticalGateError::InvalidSample(
            "Wilson interval requires trials >= 1".to_string(),
        ));
    }
    if trials > MAX_STAT_TRIALS {
        return Err(StatisticalGateError::InvalidSample(format!(
            "trial count {trials} exceeds MAX_STAT_TRIALS ({MAX_STAT_TRIALS})"
        )));
    }
    if successes > trials {
        return Err(StatisticalGateError::InvalidSample(format!(
            "successes ({successes}) cannot exceed trials ({trials})"
        )));
    }

    let s = STAT_SCALE_PPM as u128;
    let n = trials as u128;
    let k = successes as u128;
    let z2 = confidence.z_squared_ppm() as u128;

    // Exact Wilson score formula with z^2 = z2 / S:
    //   center = (2*n*k*S + n*z2) / (2*n*(n*S + z2))
    //   radius = sqrt(4*n*S*z2*k*(n - k) + n^2*z2^2) / (2*n*(n*S + z2))
    let denom = 2u128
        .checked_mul(n)
        .and_then(|v| v.checked_mul(n * s + z2))
        .ok_or_else(|| StatisticalGateError::InvalidSample("Wilson denominator overflow".to_string()))?;

    let center_num = 2u128
        .checked_mul(n)
        .and_then(|v| v.checked_mul(k))
        .and_then(|v| v.checked_mul(s))
        .and_then(|v| v.checked_add(n * z2))
        .ok_or_else(|| StatisticalGateError::InvalidSample("Wilson center overflow".to_string()))?;

    let var_term = 4u128
        .checked_mul(n)
        .and_then(|v| v.checked_mul(s))
        .and_then(|v| v.checked_mul(z2))
        .and_then(|v| v.checked_mul(k))
        .and_then(|v| v.checked_mul(n - k))
        .ok_or_else(|| StatisticalGateError::InvalidSample("Wilson variance term overflow".to_string()))?;

    let z_term = (n * z2)
        .checked_mul(n * z2)
        .ok_or_else(|| StatisticalGateError::InvalidSample("Wilson z^4 term overflow".to_string()))?;

    let radicand = var_term
        .checked_add(z_term)
        .ok_or_else(|| StatisticalGateError::InvalidSample("Wilson radicand overflow".to_string()))?;

    // Ceiling sqrt ensures conservative outward expansion on both ends.
    let rad_num = isqrt_ceil_u128(radicand);

    let lower_ppm = (center_num.saturating_sub(rad_num) * s) / denom;
    let upper_ppm = ((center_num + rad_num) * s).div_ceil(denom).min(s);
    let point_ppm = (k * s) / n;

    Ok(ConfidenceIntervalPpm {
        successes,
        trials,
        point_ppm: point_ppm as u64,
        lower_ppm: lower_ppm as u64,
        upper_ppm: upper_ppm as u64,
        confidence,
    })
}

/// Conservative integer-scaled confidence interval for a bounded continuous/fixed-point metric
/// (e.g., cross-entropy in milli-bits, regret in fixed-point units, or latency in microseconds).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ScalarConfidenceInterval {
    pub trials: u64,
    pub mean_scaled: i64,
    pub half_width_scaled: u64,
    pub lower_scaled: i64,
    pub upper_scaled: i64,
    pub confidence: ConfidenceLevel,
}

impl ScalarConfidenceInterval {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("trials", JsonValue::Uint(self.trials)),
            ("mean_scaled", JsonValue::Int(self.mean_scaled)),
            ("half_width_scaled", JsonValue::Uint(self.half_width_scaled)),
            ("lower_scaled", JsonValue::Int(self.lower_scaled)),
            ("upper_scaled", JsonValue::Int(self.upper_scaled)),
            ("alpha_ppm", JsonValue::Uint(self.confidence.alpha_ppm())),
        ])
    }
}

/// Computes an exact float-free **Hoeffding confidence interval** for an empirical mean of `trials`
/// independent observations bounded in an interval of width `range_width` (`b - a`).
///
/// Half-width: `ceil(range_width * sqrt(ln(2 / alpha) / (2 * trials)))`.
pub fn hoeffding_interval(
    mean_scaled: i64,
    trials: u64,
    range_width: u64,
    confidence: ConfidenceLevel,
) -> Result<ScalarConfidenceInterval, StatisticalGateError> {
    if trials == 0 {
        return Err(StatisticalGateError::InvalidSample(
            "Hoeffding interval requires trials >= 1".to_string(),
        ));
    }
    if range_width == 0 {
        return Err(StatisticalGateError::InvalidSample(
            "Hoeffding interval requires range_width >= 1".to_string(),
        ));
    }
    let w = range_width as u128;
    let l2 = confidence.ln_two_over_alpha_ppm() as u128;
    let den = 2u128
        .checked_mul(trials as u128)
        .and_then(|v| v.checked_mul(STAT_SCALE_PPM as u128))
        .ok_or_else(|| StatisticalGateError::InvalidSample("Hoeffding denominator overflow".to_string()))?;

    let half_u128 = hoeffding_half_width_exact_u128(w, l2, den);
    let (half_width_scaled, lower_scaled, upper_scaled) = scalar_ci_bounds(mean_scaled, half_u128);

    Ok(ScalarConfidenceInterval {
        trials,
        mean_scaled,
        half_width_scaled,
        lower_scaled,
        upper_scaled,
        confidence,
    })
}

/// Computes an exact float-free **Maurer-Pontil Empirical-Bernstein confidence interval**
/// for `trials >= 2` independent observations bounded in an interval of width `range_width`,
/// with sample variance `sample_variance_scaled` (in squared fixed-point units).
///
/// Half-width:
/// `ceil(sqrt(2 * sample_variance * ln(4 / alpha) / n)) + ceil(7 * range_width * ln(4 / alpha) / (3 * (n - 1)))`.
///
/// Tight low-variance metrics achieve narrow intervals, while high-variance noisy metrics
/// expand aggressively and block Goodharted promotions!
pub fn empirical_bernstein_interval(
    mean_scaled: i64,
    sample_variance_scaled: u64,
    trials: u64,
    range_width: u64,
    confidence: ConfidenceLevel,
) -> Result<ScalarConfidenceInterval, StatisticalGateError> {
    if trials < 2 {
        return Err(StatisticalGateError::InvalidSample(
            "Empirical-Bernstein interval requires trials >= 2".to_string(),
        ));
    }
    if range_width == 0 {
        return Err(StatisticalGateError::InvalidSample(
            "Empirical-Bernstein interval requires range_width >= 1".to_string(),
        ));
    }

    // Popoviciu upper bound on Bessel-corrected sample variance for `trials` samples bounded
    // in an interval of width `W = range_width`:
    //   s^2 <= ((floor(n/2) * ceil(n/2)) / (n * (n - 1))) * W^2
    // Checked via exact 256-bit multiplication so `range_width == u64::MAX` never overflows.
    let n = trials as u128;
    let half_lo = (trials / 2) as u128;
    let half_hi = (trials - trials / 2) as u128;
    let w = range_width as u128;
    let lhs = mul_u128_wide(sample_variance_scaled as u128, n * (n - 1));
    let rhs = mul_u128_wide(half_lo * half_hi, w * w);
    if lhs.0 > rhs.0 || (lhs.0 == rhs.0 && lhs.1 > rhs.1) {
        return Err(StatisticalGateError::InvalidSample(format!(
            "sample_variance_scaled ({sample_variance_scaled}) exceeds Popoviciu upper bound for range_width={range_width}, trials={trials}"
        )));
    }

    let s = STAT_SCALE_PPM as u128;
    let l4 = confidence.ln_four_over_alpha_ppm() as u128;

    let var_num = 2u128
        .checked_mul(sample_variance_scaled as u128)
        .and_then(|v| v.checked_mul(l4))
        .ok_or_else(|| {
            StatisticalGateError::InvalidSample(
                "Empirical-Bernstein variance term overflow".to_string(),
            )
        })?;
    let var_den = n.checked_mul(s).ok_or_else(|| {
        StatisticalGateError::InvalidSample(
            "Empirical-Bernstein variance denominator overflow".to_string(),
        )
    })?;
    let var_rad = isqrt_ceil_u128(var_num.div_ceil(var_den));

    let tail_num = 7u128
        .checked_mul(range_width as u128)
        .and_then(|v| v.checked_mul(l4))
        .ok_or_else(|| {
            StatisticalGateError::InvalidSample("Empirical-Bernstein tail term overflow".to_string())
        })?;
    let tail_den = 3u128
        .checked_mul(n - 1)
        .and_then(|v| v.checked_mul(s))
        .ok_or_else(|| {
            StatisticalGateError::InvalidSample(
                "Empirical-Bernstein tail denominator overflow".to_string(),
            )
        })?;
    let tail_rad = tail_num.div_ceil(tail_den);

    let half_u128 = var_rad.saturating_add(tail_rad);
    let (half_width_scaled, lower_scaled, upper_scaled) = scalar_ci_bounds(mean_scaled, half_u128);

    Ok(ScalarConfidenceInterval {
        trials,
        mean_scaled,
        half_width_scaled,
        lower_scaled,
        upper_scaled,
        confidence,
    })
}

/// Decision of a float-free Wald Sequential Probability Ratio Test (SPRT).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SprtVerdict {
    /// Log-likelihood ratio reached upper boundary `A = ln((1 - beta) / alpha)`: accept `H1`.
    AcceptH1,
    /// Log-likelihood ratio reached lower boundary `B = ln(beta / (1 - alpha))`: accept `H0` (reject `H1`).
    RejectH1,
    /// Evidence remains between `(B, A)`: insufficient evidence to promote; keep sampling.
    ContinueSampling,
}

/// Full report of a float-free Bernoulli Wald SPRT evaluation (nanoscale `10^9` log-likelihood ratio).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SprtReport {
    pub verdict: SprtVerdict,
    pub llr_nano: i128,
    pub upper_boundary_nano: i128,
    pub lower_boundary_nano: i128,
    pub successes: u64,
    pub trials: u64,
}

/// Runs an exact float-free **Wald Sequential Probability Ratio Test (SPRT)** testing
/// `H0: p = p0_ppm / 10^6` against `H1: p = p1_ppm / 10^6` with Type-I error `alpha_ppm`
/// and Type-II error `beta_ppm`.
pub fn wald_sprt_bernoulli(
    successes: u64,
    trials: u64,
    p0_ppm: u64,
    p1_ppm: u64,
    alpha_ppm: u64,
    beta_ppm: u64,
) -> Result<SprtReport, StatisticalGateError> {
    if trials == 0 || successes > trials {
        return Err(StatisticalGateError::InvalidSample(format!(
            "invalid SPRT sample: successes={successes}, trials={trials}"
        )));
    }
    if p0_ppm == 0
        || p0_ppm >= STAT_SCALE_PPM
        || p1_ppm == 0
        || p1_ppm >= STAT_SCALE_PPM
        || p0_ppm == p1_ppm
    {
        return Err(StatisticalGateError::InvalidConfig(format!(
            "SPRT hypotheses p0_ppm={p0_ppm} and p1_ppm={p1_ppm} must be distinct and strictly in (0, {STAT_SCALE_PPM})"
        )));
    }
    if alpha_ppm == 0
        || beta_ppm == 0
        || alpha_ppm >= STAT_SCALE_PPM / 2
        || beta_ppm >= STAT_SCALE_PPM / 2
    {
        return Err(StatisticalGateError::InvalidConfig(format!(
            "SPRT error rates alpha_ppm={alpha_ppm}, beta_ppm={beta_ppm} must lie in (0, 500_000)"
        )));
    }

    let s = STAT_SCALE_PPM as u128;
    let (ln_p1_p0_lo, ln_p1_p0_hi) = ln_ratio_pico_bounds(p1_ppm as u128, p0_ppm as u128)?;
    let (ln_q1_q0_lo, ln_q1_q0_hi) =
        ln_ratio_pico_bounds(s - p1_ppm as u128, s - p0_ppm as u128)?;

    let k = successes as i128;
    let f = (trials - successes) as i128;
    // Directionally conservative picoscale (10^12) interval arithmetic:
    // `llr_lo_pico <= true LLR * 10^12 <= llr_hi_pico` for ALL trial counts (zero rounding drift!).
    let llr_lo_pico = k
        .checked_mul(ln_p1_p0_lo)
        .and_then(|a| f.checked_mul(ln_q1_q0_lo).and_then(|b| a.checked_add(b)))
        .ok_or_else(|| StatisticalGateError::InvalidSample("SPRT LLR overflow".to_string()))?;
    let llr_hi_pico = k
        .checked_mul(ln_p1_p0_hi)
        .and_then(|a| f.checked_mul(ln_q1_q0_hi).and_then(|b| a.checked_add(b)))
        .ok_or_else(|| StatisticalGateError::InvalidSample("SPRT LLR overflow".to_string()))?;

    let (_, upper_hi_pico) = ln_ratio_pico_bounds(s - beta_ppm as u128, alpha_ppm as u128)?;
    let (lower_lo_pico, _) = ln_ratio_pico_bounds(beta_ppm as u128, s - alpha_ppm as u128)?;

    let upper_boundary_nano = div_ceil_pos_i128(upper_hi_pico, 1_000);
    let lower_boundary_nano = lower_lo_pico.div_euclid(1_000);

    // AcceptH1 requires provable `true LLR >= upper_boundary_nano >= true A`;
    // RejectH1 requires provable `true LLR <= lower_boundary_nano <= true B`.
    let upper_thresh_pico = upper_boundary_nano.saturating_mul(1_000);
    let lower_thresh_pico = lower_boundary_nano.saturating_mul(1_000);
    let (verdict, llr_nano) = if llr_lo_pico >= upper_thresh_pico {
        (SprtVerdict::AcceptH1, llr_lo_pico.div_euclid(1_000))
    } else if llr_hi_pico <= lower_thresh_pico {
        (SprtVerdict::RejectH1, div_ceil_pos_i128(llr_hi_pico, 1_000))
    } else {
        (SprtVerdict::ContinueSampling, llr_lo_pico.div_euclid(1_000))
    };

    Ok(SprtReport {
        verdict,
        llr_nano,
        upper_boundary_nano,
        lower_boundary_nano,
        successes,
        trials,
    })
}

/// Configuration for a float-free anti-Goodharting statistical promotion gate (`deploy optimize`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct StatisticalGateConfig {
    pub direction: OptimizationDirection,
    pub confidence: ConfidenceLevel,
    pub min_held_out_samples: u64,
    /// Minimum required gap between disjoint confidence intervals (`ppm` for binomial, fixed-point units for scalar).
    pub min_effect_margin: u64,
    /// Optional absolute threshold (`require metric >= T` for Maximize or `<= T` for Minimize with confidence).
    pub required_threshold: Option<i64>,
    /// When `true` on binomial gates, additionally requires Wald SPRT `AcceptH1` above baseline.
    pub require_sprt: bool,
    /// Type-II error rate `beta` in ppm for SPRT (defaults to matching `confidence.alpha_ppm()`).
    pub sprt_beta_ppm: u64,
}

impl StatisticalGateConfig {
    pub const fn new(
        direction: OptimizationDirection,
        confidence: ConfidenceLevel,
        min_held_out_samples: u64,
    ) -> Self {
        Self {
            direction,
            confidence,
            min_held_out_samples,
            min_effect_margin: 0,
            required_threshold: None,
            require_sprt: true,
            sprt_beta_ppm: confidence.alpha_ppm(),
        }
    }
}

/// Binomial empirical evaluation sample (held-out split required; optional training split for Goodharting audit).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BinomialEvalSample {
    pub held_out_successes: u64,
    pub held_out_trials: u64,
    pub held_out_dataset_digest: Option<Digest>,
    pub train_successes: Option<u64>,
    pub train_trials: Option<u64>,
    pub train_dataset_digest: Option<Digest>,
}

impl BinomialEvalSample {
    pub const fn held_out_only(successes: u64, trials: u64) -> Self {
        Self {
            held_out_successes: successes,
            held_out_trials: trials,
            held_out_dataset_digest: None,
            train_successes: None,
            train_trials: None,
            train_dataset_digest: None,
        }
    }
}

/// Bounded continuous/fixed-point empirical evaluation sample (e.g. cross-entropy in milli-bits).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ScalarMetricSample {
    pub held_out_mean_scaled: i64,
    /// Optional sample variance in squared fixed-point units (enables variance-aware Empirical-Bernstein CI).
    pub held_out_variance_scaled: Option<u64>,
    pub held_out_trials: u64,
    pub range_width_scaled: u64,
    pub held_out_dataset_digest: Option<Digest>,
    pub train_mean_scaled: Option<i64>,
    pub train_dataset_digest: Option<Digest>,
}

/// Specific anti-Goodharting rejection reason returned by statistical promotion gates.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StatisticalRejectionReason {
    TrainHeldOutLeakage,
    HeldOutDatasetMismatch {
        candidate: Option<Digest>,
        baseline: Option<Digest>,
    },
    RangeWidthMismatch {
        candidate_range_width: u64,
        baseline_range_width: u64,
    },
    InsufficientHeldOutSamples {
        candidate_trials: u64,
        baseline_trials: u64,
        required: u64,
    },
    TrainOnlyGoodharting {
        detail: String,
    },
    OverlappingConfidenceIntervals {
        detail: String,
    },
    EffectMarginTooSmall {
        observed_gap: i64,
        required_margin: u64,
    },
    ThresholdNotMet {
        bound_value: i64,
        required_threshold: i64,
    },
    SprtNotAccepted {
        verdict: SprtVerdict,
        llr_nano: i128,
        upper_boundary_nano: i128,
    },
}

/// Outcome of a binomial (`wilson` + `SPRT`) held-out statistical promotion gate.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BinomialPromotionDecision {
    pub accepted: bool,
    pub candidate_ci: ConfidenceIntervalPpm,
    pub baseline_ci: ConfidenceIntervalPpm,
    pub sprt: Option<SprtReport>,
    pub rejection: Option<StatisticalRejectionReason>,
}

/// Outcome of a scalar metric (`Empirical-Bernstein` / `Hoeffding`) held-out statistical promotion gate.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ScalarPromotionDecision {
    pub accepted: bool,
    pub candidate_ci: ScalarConfidenceInterval,
    pub baseline_ci: ScalarConfidenceInterval,
    pub rejection: Option<StatisticalRejectionReason>,
}

fn check_dataset_leakage(
    cand_held: Option<Digest>,
    cand_train: Option<Digest>,
    base_held: Option<Digest>,
    base_train: Option<Digest>,
) -> bool {
    let helds = [cand_held, base_held];
    let trains = [cand_train, base_train];
    for h in helds.into_iter().flatten() {
        for t in trains.into_iter().flatten() {
            if h == t {
                return true;
            }
        }
    }
    false
}

fn held_out_datasets_mismatch(cand_held: Option<Digest>, base_held: Option<Digest>) -> bool {
    match (cand_held, base_held) {
        (None, None) => false,
        (Some(c), Some(b)) => c != b,
        (Some(_), None) | (None, Some(_)) => true,
    }
}

/// Evaluates an anti-Goodharting binomial held-out promotion gate (Wilson score CI + Wald SPRT).
///
/// Accepts ONLY when:
/// 1. Held-out and training datasets are disjoint (no dataset-digest leakage).
/// 2. Both candidate and baseline have `>= config.min_held_out_samples` held-out samples.
/// 3. Candidate's conservative Wilson CI is strictly disjoint from and improves upon baseline's
///    Wilson CI by at least `config.min_effect_margin` ppm (rejecting noisy small-`n` lucky seeds
///    and training-only Goodharting).
/// 4. Optional absolute `required_threshold` is met by the conservative worst-case bound.
/// 5. When `config.require_sprt` is enabled, Wald SPRT reaches `SprtVerdict::AcceptH1`.
pub fn evaluate_binomial_promotion(
    candidate: &BinomialEvalSample,
    baseline: &BinomialEvalSample,
    config: &StatisticalGateConfig,
) -> Result<BinomialPromotionDecision, StatisticalGateError> {
    let cand_ci = wilson_interval_ppm(
        candidate.held_out_successes,
        candidate.held_out_trials,
        config.confidence,
    )?;
    let base_ci = wilson_interval_ppm(
        baseline.held_out_successes,
        baseline.held_out_trials,
        config.confidence,
    )?;

    if check_dataset_leakage(
        candidate.held_out_dataset_digest,
        candidate.train_dataset_digest,
        baseline.held_out_dataset_digest,
        baseline.train_dataset_digest,
    ) {
        return Ok(BinomialPromotionDecision {
            accepted: false,
            candidate_ci: cand_ci,
            baseline_ci: base_ci,
            sprt: None,
            rejection: Some(StatisticalRejectionReason::TrainHeldOutLeakage),
        });
    }

    if held_out_datasets_mismatch(
        candidate.held_out_dataset_digest,
        baseline.held_out_dataset_digest,
    ) {
        return Ok(BinomialPromotionDecision {
            accepted: false,
            candidate_ci: cand_ci,
            baseline_ci: base_ci,
            sprt: None,
            rejection: Some(StatisticalRejectionReason::HeldOutDatasetMismatch {
                candidate: candidate.held_out_dataset_digest,
                baseline: baseline.held_out_dataset_digest,
            }),
        });
    }

    if candidate.held_out_trials < config.min_held_out_samples
        || baseline.held_out_trials < config.min_held_out_samples
    {
        return Ok(BinomialPromotionDecision {
            accepted: false,
            candidate_ci: cand_ci,
            baseline_ci: base_ci,
            sprt: None,
            rejection: Some(StatisticalRejectionReason::InsufficientHeldOutSamples {
                candidate_trials: candidate.held_out_trials,
                baseline_trials: baseline.held_out_trials,
                required: config.min_held_out_samples,
            }),
        });
    }

    let train_improved = match (
        candidate.train_successes,
        candidate.train_trials,
        baseline.train_successes,
        baseline.train_trials,
    ) {
        (Some(cs), Some(ct), Some(bs), Some(bt)) if ct > 0 && bt > 0 => match config.direction {
            OptimizationDirection::Maximize => (cs as u128) * (bt as u128) > (bs as u128) * (ct as u128),
            OptimizationDirection::Minimize => (cs as u128) * (bt as u128) < (bs as u128) * (ct as u128),
        },
        _ => false,
    };

    let (strictly_disjoint, observed_gap, worst_bound_for_threshold) = match config.direction {
        OptimizationDirection::Maximize => (
            cand_ci.lower_ppm > base_ci.upper_ppm,
            cand_ci.lower_ppm as i64 - base_ci.upper_ppm as i64,
            cand_ci.lower_ppm as i64,
        ),
        OptimizationDirection::Minimize => (
            cand_ci.upper_ppm < base_ci.lower_ppm,
            base_ci.lower_ppm as i64 - cand_ci.upper_ppm as i64,
            cand_ci.upper_ppm as i64,
        ),
    };

    if !strictly_disjoint {
        let reason = if train_improved {
            StatisticalRejectionReason::TrainOnlyGoodharting {
                detail: format!(
                    "training split improved but held-out Wilson CIs overlap: candidate=[{}, {}] ppm vs baseline=[{}, {}] ppm",
                    cand_ci.lower_ppm, cand_ci.upper_ppm, base_ci.lower_ppm, base_ci.upper_ppm
                ),
            }
        } else {
            StatisticalRejectionReason::OverlappingConfidenceIntervals {
                detail: format!(
                    "held-out Wilson CIs overlap or fail direction: candidate=[{}, {}] ppm vs baseline=[{}, {}] ppm",
                    cand_ci.lower_ppm, cand_ci.upper_ppm, base_ci.lower_ppm, base_ci.upper_ppm
                ),
            }
        };
        return Ok(BinomialPromotionDecision {
            accepted: false,
            candidate_ci: cand_ci,
            baseline_ci: base_ci,
            sprt: None,
            rejection: Some(reason),
        });
    }

    if (observed_gap as u64) < config.min_effect_margin {
        return Ok(BinomialPromotionDecision {
            accepted: false,
            candidate_ci: cand_ci,
            baseline_ci: base_ci,
            sprt: None,
            rejection: Some(StatisticalRejectionReason::EffectMarginTooSmall {
                observed_gap,
                required_margin: config.min_effect_margin,
            }),
        });
    }

    if let Some(req_thresh) = config.required_threshold {
        let meets = match config.direction {
            OptimizationDirection::Maximize => worst_bound_for_threshold >= req_thresh,
            OptimizationDirection::Minimize => worst_bound_for_threshold <= req_thresh,
        };
        if !meets {
            return Ok(BinomialPromotionDecision {
                accepted: false,
                candidate_ci: cand_ci,
                baseline_ci: base_ci,
                sprt: None,
                rejection: Some(StatisticalRejectionReason::ThresholdNotMet {
                    bound_value: worst_bound_for_threshold,
                    required_threshold: req_thresh,
                }),
            });
        }
    }

    let sprt_report = if config.require_sprt {
        // Test H0 = baseline conservative bound vs pre-specified H1 = p0 +/- delta
        // strictly independent of candidate sample data (prevents data-peeking inflation).
        const DEFAULT_SPRT_EFFECT_DELTA_PPM: u64 = 50_000;
        let raw_delta = if config.min_effect_margin > 0 {
            config.min_effect_margin
        } else {
            DEFAULT_SPRT_EFFECT_DELTA_PPM
        };
        let (p0, p1) = match config.direction {
            OptimizationDirection::Maximize => {
                let p0 = base_ci.upper_ppm.clamp(1, STAT_SCALE_PPM - 2);
                let max_step = ((STAT_SCALE_PPM - p0) / 2).max(1);
                let p1 = p0
                    .saturating_add(raw_delta.min(max_step))
                    .min(STAT_SCALE_PPM - 1);
                (p0, p1)
            }
            OptimizationDirection::Minimize => {
                let p0 = base_ci.lower_ppm.clamp(2, STAT_SCALE_PPM - 1);
                let max_step = (p0 / 2).max(1);
                let p1 = p0.saturating_sub(raw_delta.min(max_step)).max(1);
                (p0, p1)
            }
        };
        if p0 == p1 {
            return Ok(BinomialPromotionDecision {
                accepted: false,
                candidate_ci: cand_ci,
                baseline_ci: base_ci,
                sprt: None,
                rejection: Some(StatisticalRejectionReason::OverlappingConfidenceIntervals {
                    detail: "SPRT boundary probabilities collapsed to equal values".to_string(),
                }),
            });
        }
        let rep = wald_sprt_bernoulli(
            candidate.held_out_successes,
            candidate.held_out_trials,
            p0,
            p1,
            config.confidence.alpha_ppm(),
            config.sprt_beta_ppm,
        )?;
        if rep.verdict != SprtVerdict::AcceptH1 {
            return Ok(BinomialPromotionDecision {
                accepted: false,
                candidate_ci: cand_ci,
                baseline_ci: base_ci,
                sprt: Some(rep),
                rejection: Some(StatisticalRejectionReason::SprtNotAccepted {
                    verdict: rep.verdict,
                    llr_nano: rep.llr_nano,
                    upper_boundary_nano: rep.upper_boundary_nano,
                }),
            });
        }
        Some(rep)
    } else {
        None
    };

    Ok(BinomialPromotionDecision {
        accepted: true,
        candidate_ci: cand_ci,
        baseline_ci: base_ci,
        sprt: sprt_report,
        rejection: None,
    })
}

/// Evaluates an anti-Goodharting scalar-metric held-out promotion gate (e.g. cross-entropy,
/// regret, or fixed-point score) using Empirical-Bernstein CIs when sample variance is supplied
/// or Hoeffding CIs otherwise.
pub fn evaluate_metric_promotion(
    candidate: &ScalarMetricSample,
    baseline: &ScalarMetricSample,
    config: &StatisticalGateConfig,
) -> Result<ScalarPromotionDecision, StatisticalGateError> {
    let cand_ci = match candidate.held_out_variance_scaled {
        Some(var) => empirical_bernstein_interval(
            candidate.held_out_mean_scaled,
            var,
            candidate.held_out_trials,
            candidate.range_width_scaled,
            config.confidence,
        )?,
        None => hoeffding_interval(
            candidate.held_out_mean_scaled,
            candidate.held_out_trials,
            candidate.range_width_scaled,
            config.confidence,
        )?,
    };
    let base_ci = match baseline.held_out_variance_scaled {
        Some(var) => empirical_bernstein_interval(
            baseline.held_out_mean_scaled,
            var,
            baseline.held_out_trials,
            baseline.range_width_scaled,
            config.confidence,
        )?,
        None => hoeffding_interval(
            baseline.held_out_mean_scaled,
            baseline.held_out_trials,
            baseline.range_width_scaled,
            config.confidence,
        )?,
    };

    if check_dataset_leakage(
        candidate.held_out_dataset_digest,
        candidate.train_dataset_digest,
        baseline.held_out_dataset_digest,
        baseline.train_dataset_digest,
    ) {
        return Ok(ScalarPromotionDecision {
            accepted: false,
            candidate_ci: cand_ci,
            baseline_ci: base_ci,
            rejection: Some(StatisticalRejectionReason::TrainHeldOutLeakage),
        });
    }

    if held_out_datasets_mismatch(
        candidate.held_out_dataset_digest,
        baseline.held_out_dataset_digest,
    ) {
        return Ok(ScalarPromotionDecision {
            accepted: false,
            candidate_ci: cand_ci,
            baseline_ci: base_ci,
            rejection: Some(StatisticalRejectionReason::HeldOutDatasetMismatch {
                candidate: candidate.held_out_dataset_digest,
                baseline: baseline.held_out_dataset_digest,
            }),
        });
    }

    if candidate.range_width_scaled != baseline.range_width_scaled {
        return Ok(ScalarPromotionDecision {
            accepted: false,
            candidate_ci: cand_ci,
            baseline_ci: base_ci,
            rejection: Some(StatisticalRejectionReason::RangeWidthMismatch {
                candidate_range_width: candidate.range_width_scaled,
                baseline_range_width: baseline.range_width_scaled,
            }),
        });
    }

    if candidate.held_out_trials < config.min_held_out_samples
        || baseline.held_out_trials < config.min_held_out_samples
    {
        return Ok(ScalarPromotionDecision {
            accepted: false,
            candidate_ci: cand_ci,
            baseline_ci: base_ci,
            rejection: Some(StatisticalRejectionReason::InsufficientHeldOutSamples {
                candidate_trials: candidate.held_out_trials,
                baseline_trials: baseline.held_out_trials,
                required: config.min_held_out_samples,
            }),
        });
    }

    let train_improved = match (candidate.train_mean_scaled, baseline.train_mean_scaled) {
        (Some(cm), Some(bm)) => match config.direction {
            OptimizationDirection::Maximize => cm > bm,
            OptimizationDirection::Minimize => cm < bm,
        },
        _ => false,
    };

    let (strictly_disjoint, observed_gap_i128, worst_bound_for_threshold) = match config.direction {
        OptimizationDirection::Maximize => (
            cand_ci.lower_scaled > base_ci.upper_scaled,
            i128::from(cand_ci.lower_scaled) - i128::from(base_ci.upper_scaled),
            cand_ci.lower_scaled,
        ),
        OptimizationDirection::Minimize => (
            cand_ci.upper_scaled < base_ci.lower_scaled,
            i128::from(base_ci.lower_scaled) - i128::from(cand_ci.upper_scaled),
            cand_ci.upper_scaled,
        ),
    };

    if !strictly_disjoint {
        let reason = if train_improved {
            StatisticalRejectionReason::TrainOnlyGoodharting {
                detail: format!(
                    "training metric improved but held-out CIs overlap: candidate=[{}, {}] vs baseline=[{}, {}]",
                    cand_ci.lower_scaled, cand_ci.upper_scaled, base_ci.lower_scaled, base_ci.upper_scaled
                ),
            }
        } else {
            StatisticalRejectionReason::OverlappingConfidenceIntervals {
                detail: format!(
                    "held-out metric CIs overlap or fail direction: candidate=[{}, {}] vs baseline=[{}, {}]",
                    cand_ci.lower_scaled, cand_ci.upper_scaled, base_ci.lower_scaled, base_ci.upper_scaled
                ),
            }
        };
        return Ok(ScalarPromotionDecision {
            accepted: false,
            candidate_ci: cand_ci,
            baseline_ci: base_ci,
            rejection: Some(reason),
        });
    }

    let gap_u128 = u128::try_from(observed_gap_i128).unwrap_or(0);
    if gap_u128 < u128::from(config.min_effect_margin) {
        let clamped_gap = i64::try_from(observed_gap_i128).unwrap_or(i64::MAX);
        return Ok(ScalarPromotionDecision {
            accepted: false,
            candidate_ci: cand_ci,
            baseline_ci: base_ci,
            rejection: Some(StatisticalRejectionReason::EffectMarginTooSmall {
                observed_gap: clamped_gap,
                required_margin: config.min_effect_margin,
            }),
        });
    }

    if let Some(req_thresh) = config.required_threshold {
        let meets = match config.direction {
            OptimizationDirection::Maximize => worst_bound_for_threshold >= req_thresh,
            OptimizationDirection::Minimize => worst_bound_for_threshold <= req_thresh,
        };
        if !meets {
            return Ok(ScalarPromotionDecision {
                accepted: false,
                candidate_ci: cand_ci,
                baseline_ci: base_ci,
                rejection: Some(StatisticalRejectionReason::ThresholdNotMet {
                    bound_value: worst_bound_for_threshold,
                    required_threshold: req_thresh,
                }),
            });
        }
    }

    Ok(ScalarPromotionDecision {
        accepted: true,
        candidate_ci: cand_ci,
        baseline_ci: base_ci,
        rejection: None,
    })
}

/// Result of evaluating a JSON critic evaluation document (`wrela promote --critic-eval`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CriticEvalReport {
    pub kind: String,
    pub accepted: bool,
    pub rejection_reason: Option<String>,
    pub detail_json: JsonValue,
}

fn parse_optional_digest(obj: &JsonValue, key: &str) -> Result<Option<Digest>, String> {
    match obj.get(key) {
        None | Some(JsonValue::Null) => Ok(None),
        Some(v) => {
            let s = v
                .as_str()
                .ok_or_else(|| format!("critic eval field '{key}' must be a hex string or null"))?;
            Digest::from_hex(s)
                .map(Some)
                .map_err(|e| format!("invalid hex digest in critic eval field '{key}': {e}"))
        }
    }
}

fn parse_confidence_json(val: &JsonValue) -> Result<ConfidenceLevel, String> {
    match val {
        JsonValue::Str(s) => match s.trim() {
            "95" | "0.95" | "95%" => Ok(ConfidenceLevel::Confidence95),
            "99" | "0.99" | "99%" => Ok(ConfidenceLevel::Confidence99),
            "99.9" | "0.999" | "99.9%" => Ok(ConfidenceLevel::Confidence999),
            other => Err(format!(
                "invalid confidence '{other}' (expected '95', '99', '99.9', or {{\"num\":p,\"den\":q}})"
            )),
        },
        JsonValue::Object(_) => {
            let num = val.req_u64("num")?;
            let den = val.req_u64("den")?;
            ConfidenceLevel::from_rational(num, den).map_err(|e| e.to_string())
        }
        _ => Err("critic eval field 'confidence' must be string or {num,den} object".to_string()),
    }
}

fn parse_direction_json(s: &str) -> Result<OptimizationDirection, String> {
    match s.trim() {
        "maximize" | "max" => Ok(OptimizationDirection::Maximize),
        "minimize" | "min" => Ok(OptimizationDirection::Minimize),
        other => Err(format!(
            "invalid critic eval direction '{other}' (expected 'maximize' or 'minimize')"
        )),
    }
}

fn parse_optional_i64(obj: &JsonValue, key: &str) -> Result<Option<i64>, String> {
    match obj.get(key) {
        None | Some(JsonValue::Null) => Ok(None),
        Some(v) => v
            .as_i64()
            .map(Some)
            .ok_or_else(|| format!("critic eval field '{key}' must be an i64 or null")),
    }
}

fn parse_optional_u64(obj: &JsonValue, key: &str) -> Result<Option<u64>, String> {
    match obj.get(key) {
        None | Some(JsonValue::Null) => Ok(None),
        Some(v) => v
            .as_u64()
            .map(Some)
            .ok_or_else(|| format!("critic eval field '{key}' must be a u64 or null")),
    }
}

/// Evaluates a structured JSON critic evaluation file (`--critic-eval <eval.json>`) using
/// Wrela's exact float-free statistical promotion gates (Wilson CI + Wald SPRT for `"binomial"`,
/// or Empirical-Bernstein / Hoeffding CI for `"scalar"`).
pub fn evaluate_critic_eval_json(val: &JsonValue) -> Result<CriticEvalReport, String> {
    let kind = val.req_str("kind")?.trim().to_string();
    let direction = parse_direction_json(val.req_str("direction")?)?;
    let conf_val = val
        .get("confidence")
        .ok_or_else(|| "missing required field 'confidence' in critic eval JSON".to_string())?;
    let confidence = parse_confidence_json(conf_val)?;
    let min_held_out_samples = val.req_u64("min_held_out_samples")?;
    let min_effect_margin = parse_optional_u64(val, "min_effect_margin")?.unwrap_or(0);
    let required_threshold = parse_optional_i64(val, "required_threshold")?;
    let require_sprt = match val.get("require_sprt") {
        None | Some(JsonValue::Null) => true,
        Some(v) => v
            .as_bool()
            .ok_or_else(|| "critic eval field 'require_sprt' must be a bool".to_string())?,
    };
    let sprt_beta_ppm =
        parse_optional_u64(val, "sprt_beta_ppm")?.unwrap_or(confidence.alpha_ppm());

    let mut cfg = StatisticalGateConfig::new(direction, confidence, min_held_out_samples);
    cfg.min_effect_margin = min_effect_margin;
    cfg.required_threshold = required_threshold;
    cfg.require_sprt = require_sprt;
    cfg.sprt_beta_ppm = sprt_beta_ppm;

    let cand_obj = val.req_object("candidate")?;
    let base_obj = val.req_object("baseline")?;

    match kind.as_str() {
        "binomial" => {
            let parse_bin = |o: &JsonValue| -> Result<BinomialEvalSample, String> {
                Ok(BinomialEvalSample {
                    held_out_successes: o.req_u64("held_out_successes")?,
                    held_out_trials: o.req_u64("held_out_trials")?,
                    held_out_dataset_digest: parse_optional_digest(o, "held_out_dataset_digest")?,
                    train_successes: parse_optional_u64(o, "train_successes")?,
                    train_trials: parse_optional_u64(o, "train_trials")?,
                    train_dataset_digest: parse_optional_digest(o, "train_dataset_digest")?,
                })
            };
            let cand = parse_bin(cand_obj)?;
            let base = parse_bin(base_obj)?;
            let dec = evaluate_binomial_promotion(&cand, &base, &cfg).map_err(|e| e.to_string())?;
            let rejection_reason = dec.rejection.as_ref().map(|r| format!("{r:?}"));
            let detail_json = JsonValue::object(vec![
                ("kind", JsonValue::from("binomial")),
                ("accepted", JsonValue::Bool(dec.accepted)),
                ("candidate_ci", dec.candidate_ci.to_json()),
                ("baseline_ci", dec.baseline_ci.to_json()),
                (
                    "sprt",
                    match dec.sprt {
                        Some(s) => JsonValue::object(vec![
                            ("verdict", JsonValue::from(format!("{:?}", s.verdict))),
                            ("successes", JsonValue::Uint(s.successes)),
                            ("trials", JsonValue::Uint(s.trials)),
                        ]),
                        None => JsonValue::Null,
                    },
                ),
                (
                    "rejection",
                    match &rejection_reason {
                        Some(r) => JsonValue::Str(r.clone()),
                        None => JsonValue::Null,
                    },
                ),
            ]);
            Ok(CriticEvalReport {
                kind,
                accepted: dec.accepted,
                rejection_reason,
                detail_json,
            })
        }
        "scalar" => {
            let parse_scalar = |o: &JsonValue| -> Result<ScalarMetricSample, String> {
                let held_out_mean_scaled = o
                    .get("held_out_mean_scaled")
                    .and_then(JsonValue::as_i64)
                    .ok_or_else(|| "missing or non-i64 field 'held_out_mean_scaled'".to_string())?;
                Ok(ScalarMetricSample {
                    held_out_mean_scaled,
                    held_out_variance_scaled: parse_optional_u64(o, "held_out_variance_scaled")?,
                    held_out_trials: o.req_u64("held_out_trials")?,
                    range_width_scaled: o.req_u64("range_width_scaled")?,
                    held_out_dataset_digest: parse_optional_digest(o, "held_out_dataset_digest")?,
                    train_mean_scaled: parse_optional_i64(o, "train_mean_scaled")?,
                    train_dataset_digest: parse_optional_digest(o, "train_dataset_digest")?,
                })
            };
            let cand = parse_scalar(cand_obj)?;
            let base = parse_scalar(base_obj)?;
            let dec = evaluate_metric_promotion(&cand, &base, &cfg).map_err(|e| e.to_string())?;
            let rejection_reason = dec.rejection.as_ref().map(|r| format!("{r:?}"));
            let detail_json = JsonValue::object(vec![
                ("kind", JsonValue::from("scalar")),
                ("accepted", JsonValue::Bool(dec.accepted)),
                ("candidate_ci", dec.candidate_ci.to_json()),
                ("baseline_ci", dec.baseline_ci.to_json()),
                (
                    "rejection",
                    match &rejection_reason {
                        Some(r) => JsonValue::Str(r.clone()),
                        None => JsonValue::Null,
                    },
                ),
            ]);
            Ok(CriticEvalReport {
                kind,
                accepted: dec.accepted,
                rejection_reason,
                detail_json,
            })
        }
        other => Err(format!(
            "unsupported critic eval kind '{other}' (expected 'binomial' or 'scalar')"
        )),
    }
}


