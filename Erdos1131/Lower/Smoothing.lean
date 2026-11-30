module

public import Erdos1131.Lower.SineDeficit
import Erdos1131.Upper.HilbertTransform
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import all Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Data.Nat.Dist

/-!
# Smoothing, the cancellation identity and the positive-kernel bound (lower bound, §11)

For an admissible envelope `A` (with `B = (1 - z²)/F ∈ H²` and `𝓔 < ∞`):

* `B f_j ∈ H²` with `∑_j ‖B f_j‖² < ∞` (S1), so the energy density of the dilations `A(rz)`,
  integrated against a cutoff `β`, converges to that of `A` as `r ↑ 1` (S2);
* for a dilation, which is analytic across the circle, an exact identity (S3) writes the energy
  density as `s Re(zF'/F) + ½ Re(F²/|F|²) - (Λp - cot θ 𝓗p)/(4|F|²)` with `p = |A|²` on the
  circle, `Λ` and `𝓗` the circular multipliers `|k|` and `-i sgn k`;
* in the variable `x = cos θ`, with `G(x) = |F(e^{i arccos x})|²` and
  `b(x) = β(arccos x) √(1 - x²)`, the subtracted term pairs to the symmetric form
  `(4π)⁻¹ ∬ (v(x) - v(y))(G(x) - G(y))/(x - y)²` with `v = b/G` (S4), which AM–GM bounds by
  `c[β] = (4π)⁻¹ [√b]²` (S5);
* letting `r ↑ 1`, `𝓔 ≥ ∫_0^π H Λ(βs) + ½ ∫_0^π β Re(F*²/|F*|²) - c[β]` (S6).

Here `[g]² = ∬ (g(x) - g(y))²/(x - y)² dx dy` is the homogeneous `H^{1/2}` seminorm, defined as a
lower integral so that it is meaningful for every `g`.

The principal-value calculation uses the arcsine-weighted Chebyshev modes. The hypotheses on
the cutoff keep the symmetric pairing away from the singular endpoints. The derivative term
pairs against `Λ(βs)` through Fourier coefficients.
-/

@[expose] public section

open Complex Filter MeasureTheory Real Set Topology
open scoped ContDiff Interval NNReal

namespace Erdos1131

/-- The power series `A(z) = ∑ a_k z^k`. -/
noncomputable def powerSeries (a : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑' k, ((a k : ℝ) : ℂ) * z ^ k

/-- The derivative `A'(z) = ∑ (k + 1) a_{k+1} z^k`. -/
noncomputable def powerSeriesDeriv (a : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑' k, (((k + 1) * a (k + 1) : ℝ) : ℂ) * z ^ k

/-- The Fourier coefficient `p̂(k) = ∑_q a_{q+k} a_q` of `p = |A|²` on the circle. -/
noncomputable def autocorr (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑' q, a (q + k) * a q

/-- `Λp(θ) = 2 ∑_{k ≥ 1} k p̂(k) cos kθ` for `p = |A|²`. -/
noncomputable def lambdaModSq (a : ℕ → ℝ) (θ : ℝ) : ℝ :=
  2 * ∑' k : ℕ, (k + 1 : ℝ) * autocorr a (k + 1) * Real.cos ((k + 1) * θ)

/-- `𝓗p(θ) = 2 ∑_{k ≥ 1} p̂(k) sin kθ` for `p = |A|²`. -/
noncomputable def hilbertModSq (a : ℕ → ℝ) (θ : ℝ) : ℝ :=
  2 * ∑' k : ℕ, autocorr a (k + 1) * Real.sin ((k + 1) * θ)

/-- `G(x) = |F(e^{i arccos x})|²` for `|x| < 1`, `0` otherwise, with `F = A/(1 - z²)^{1/2}`. -/
noncomputable def circleModSq (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  if |x| < 1 then
    ‖powerSeries a (circlePoint (arccos x)) / sqrtOneSubSq (circlePoint (arccos x))‖ ^ 2
  else 0

/-- `b(x) = β(arccos x) √(1 - x²)` for `|x| < 1`, `0` otherwise. -/
noncomputable def cutoffProfile (β : ℝ → ℝ) (x : ℝ) : ℝ :=
  if |x| < 1 then β (arccos x) * √(1 - x ^ 2) else 0

/-- The homogeneous `H^{1/2}` seminorm `[g]² = ∬ (g(x) - g(y))² / (x - y)² dx dy`. -/
noncomputable def hHalfSq (g : ℝ → ℝ) : ENNReal :=
  ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((g p.1 - g p.2) ^ 2 / (p.1 - p.2) ^ 2)

/-- `c[β] = (4π)⁻¹ [√b]²` with `b = cutoffProfile β`. -/
noncomputable def cutoffEnergy (β : ℝ → ℝ) : ℝ :=
  (hHalfSq fun x => √(cutoffProfile β x)).toReal / (4 * π)

namespace Smoothing

theorem norm_circlePoint (θ : ℝ) : ‖circlePoint θ‖ = 1 := by
  rw [circlePoint, Complex.norm_exp_ofReal_mul_I]

theorem circlePoint_sq (θ : ℝ) : circlePoint θ ^ 2 = circlePoint (2 * θ) := by
  rw [circlePoint, circlePoint, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

/-- `Re(1 - e^{2iθ}) = 2 sin² θ > 0` on `(0, π)`. -/
theorem re_one_sub_circlePoint_sq_pos {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    0 < (1 - circlePoint θ ^ 2).re := by
  rw [circlePoint_sq, circlePoint, Complex.sub_re, Complex.one_re,
    Complex.exp_ofReal_mul_I_re]
  nlinarith [Real.cos_two_mul θ, Real.sin_sq_add_cos_sq θ, Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2]

theorem one_sub_circlePoint_sq_mem_slitPlane {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    1 - circlePoint θ ^ 2 ∈ slitPlane :=
  Or.inl (re_one_sub_circlePoint_sq_pos hθ)

theorem sqrtOneSubSq_circlePoint_ne_zero {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    sqrtOneSubSq (circlePoint θ) ≠ 0 := by
  rw [sqrtOneSubSq, Ne, Complex.cpow_eq_zero_iff]
  exact fun h => (slitPlane_ne_zero (one_sub_circlePoint_sq_mem_slitPlane hθ)) h.1

theorem continuousAt_sqrtOneSubSq_circlePoint {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    ContinuousAt (fun θ => sqrtOneSubSq (circlePoint θ)) θ := by
  have hc : Continuous fun θ : ℝ => 1 - circlePoint θ ^ 2 := by
    unfold circlePoint
    fun_prop
  exact ContinuousAt.comp (g := fun z : ℂ => z ^ (1 / 2 : ℂ))
    (continuousAt_cpow_const (one_sub_circlePoint_sq_mem_slitPlane hθ)) hc.continuousAt

/-- A single square is at most the sum of all squares. -/
theorem abs_coeff_le_sqrt (A : HardyFn) (k : ℕ) : |A.coeff k| ≤ √(∑' j, A.coeff j ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (A.summable_sq.le_tsum k fun j _ => sq_nonneg _)

/-- The dilation `A(r z)` is the power series with coefficients `r^k a_k`. -/
theorem powerSeries_dilate (A : HardyFn) (r : ℝ) (w : ℂ) :
    powerSeries (fun k => r ^ k * A.coeff k) w = A.eval (r * w) := by
  rw [powerSeries, HardyFn.eval]
  congr 1
  ext k
  push_cast
  ring

/-- A series `∑ c_k e^{ikθ}` with summable `|c_k|` is continuous in `θ`. -/
theorem continuous_tsum_circlePoint {c : ℕ → ℂ} (hc : Summable fun k => ‖c k‖) :
    Continuous fun θ => ∑' k, c k * circlePoint θ ^ k := by
  refine continuous_tsum (fun k => ?_) hc fun k θ => ?_
  · unfold circlePoint
    fun_prop
  · rw [norm_mul, norm_pow, norm_circlePoint, one_pow, mul_one]

theorem summable_geometric_bound {a : ℕ → ℝ} {C ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ : ρ < 1)
    (ha : ∀ p, |a p| ≤ C * ρ ^ p) (m : ℕ) : Summable fun k : ℕ => (k : ℝ) ^ m * |a k| := by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (by positivity) (abs_nonneg _)) (fun k => ?_)
    ((summable_pow_mul_geometric_of_norm_lt_one m (r := ρ)
      (by rwa [Real.norm_eq_abs, abs_of_nonneg hρ₀])).mul_left C)
  calc (k : ℝ) ^ m * |a k| ≤ (k : ℝ) ^ m * (C * ρ ^ k) := by gcongr; exact ha k
    _ = C * ((k : ℝ) ^ m * ρ ^ k) := by ring

theorem continuous_powerSeries_circlePoint {a : ℕ → ℝ} {C ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ : ρ < 1)
    (ha : ∀ p, |a p| ≤ C * ρ ^ p) : Continuous fun θ => powerSeries a (circlePoint θ) := by
  refine continuous_tsum_circlePoint ?_
  simpa using summable_geometric_bound hρ₀ hρ ha 0

theorem continuous_powerSeriesDeriv_circlePoint {a : ℕ → ℝ} {C ρ : ℝ} (hρ₀ : 0 ≤ ρ)
    (hρ : ρ < 1) (ha : ∀ p, |a p| ≤ C * ρ ^ p) :
    Continuous fun θ => powerSeriesDeriv a (circlePoint θ) := by
  refine continuous_tsum_circlePoint ?_
  have h := (summable_nat_add_iff 1).mpr (summable_geometric_bound hρ₀ hρ ha 1)
  refine h.congr fun k => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ k + 1)]
  push_cast
  ring

theorem abs_autocorr_le {a : ℕ → ℝ} {C ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ : ρ < 1)
    (ha : ∀ p, |a p| ≤ C * ρ ^ p) (k : ℕ) : |autocorr a k| ≤ C ^ 2 / (1 - ρ ^ 2) * ρ ^ k := by
  have hρ2 : ρ ^ 2 < 1 := by nlinarith
  have hb : ∀ q, ‖a (q + k) * a q‖ ≤ C ^ 2 * ρ ^ k * (ρ ^ 2) ^ q := by
    intro q
    rw [Real.norm_eq_abs, abs_mul]
    calc |a (q + k)| * |a q| ≤ (C * ρ ^ (q + k)) * (C * ρ ^ q) :=
          mul_le_mul (ha _) (ha _) (abs_nonneg _) ((abs_nonneg _).trans (ha _))
      _ = C ^ 2 * ρ ^ k * (ρ ^ 2) ^ q := by ring
  have hg : Summable fun q : ℕ => C ^ 2 * ρ ^ k * (ρ ^ 2) ^ q :=
    (summable_geometric_of_lt_one (by positivity) hρ2).mul_left _
  have hs : Summable fun q => ‖a (q + k) * a q‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hg
  calc |autocorr a k| = ‖∑' q, a (q + k) * a q‖ := rfl
    _ ≤ ∑' q, ‖a (q + k) * a q‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' q : ℕ, C ^ 2 * ρ ^ k * (ρ ^ 2) ^ q := hs.tsum_le_tsum hb hg
    _ = C ^ 2 / (1 - ρ ^ 2) * ρ ^ k := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hρ2]
      ring

theorem continuous_lambdaModSq {a : ℕ → ℝ} {C ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ : ρ < 1)
    (ha : ∀ p, |a p| ≤ C * ρ ^ p) : Continuous (lambdaModSq a) := by
  have hsum : Summable fun k : ℕ => C ^ 2 / (1 - ρ ^ 2) * ((k + 1 : ℕ) : ℝ) ^ 1 * ρ ^ (k + 1) :=
    ((summable_nat_add_iff 1).mpr (summable_pow_mul_geometric_of_norm_lt_one 1 (r := ρ)
      (by rwa [Real.norm_eq_abs, abs_of_nonneg hρ₀]))).mul_left (C ^ 2 / (1 - ρ ^ 2))
      |>.congr fun k => by ring
  have hd : 0 ≤ C ^ 2 / (1 - ρ ^ 2) := div_nonneg (sq_nonneg _) (by nlinarith)
  refine continuous_const.mul (continuous_tsum (fun k => by fun_prop) hsum fun k θ => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have h1 := abs_autocorr_le hρ₀ hρ ha (k + 1)
  have h2 := Real.abs_cos_le_one ((k + 1) * θ)
  have h3 : |(k : ℝ) + 1| = ((k + 1 : ℕ) : ℝ) ^ 1 := by
    push_cast
    rw [pow_one]
    exact abs_of_nonneg (by positivity)
  rw [h3]
  calc ((k + 1 : ℕ) : ℝ) ^ 1 * |autocorr a (k + 1)| * |Real.cos ((k + 1) * θ)|
      ≤ ((k + 1 : ℕ) : ℝ) ^ 1 * (C ^ 2 / (1 - ρ ^ 2) * ρ ^ (k + 1)) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (abs_nonneg _)
          (mul_nonneg (by positivity) (mul_nonneg hd (by positivity)))
    _ = _ := by ring

theorem continuous_hilbertModSq {a : ℕ → ℝ} {C ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ : ρ < 1)
    (ha : ∀ p, |a p| ≤ C * ρ ^ p) : Continuous (hilbertModSq a) := by
  have hsum : Summable fun k : ℕ => C ^ 2 / (1 - ρ ^ 2) * ρ ^ (k + 1) :=
    ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hρ₀ hρ)).mul_left _
  have hd : 0 ≤ C ^ 2 / (1 - ρ ^ 2) := div_nonneg (sq_nonneg _) (by nlinarith)
  refine continuous_const.mul (continuous_tsum (fun k => by fun_prop) hsum fun k θ => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have h1 := abs_autocorr_le hρ₀ hρ ha (k + 1)
  have h2 := Real.abs_sin_le_one ((k + 1) * θ)
  calc |autocorr a (k + 1)| * |Real.sin ((k + 1) * θ)|
      ≤ (C ^ 2 / (1 - ρ ^ 2) * ρ ^ (k + 1)) * 1 :=
        mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hd (by positivity))
    _ = _ := by ring

/-- `|Re(z²/|z|²)| ≤ 1`, also at `z = 0`, where the quotient is `0`. -/
theorem norm_sq_div_ofReal_norm_sq_le_one (z : ℂ) : ‖z ^ 2 / ((‖z‖ ^ 2 : ℝ) : ℂ)‖ ≤ 1 := by
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact div_self_le_one _

theorem abs_phase_le_one (z : ℂ) : |(z ^ 2 / ((‖z‖ ^ 2 : ℝ) : ℂ)).re| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans (norm_sq_div_ofReal_norm_sq_le_one z)

/-- The phase `Re(z²/|z|²)` depends only on `z/|z|`, and `|z/|z| - w/|w|| ≤ 2|z - w|/|w|`. -/
theorem abs_phase_sub_le (z : ℂ) {w : ℂ} (hw : w ≠ 0) :
    |(z ^ 2 / ((‖z‖ ^ 2 : ℝ) : ℂ)).re - (w ^ 2 / ((‖w‖ ^ 2 : ℝ) : ℂ)).re| ≤
      4 * ‖z - w‖ / ‖w‖ := by
  have hw' : 0 < ‖w‖ := norm_pos_iff.mpr hw
  rcases eq_or_ne z 0 with rfl | hz
  · rw [zero_sub, norm_neg, mul_div_assoc, div_self hw'.ne', mul_one]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      Complex.zero_re, zero_sub, abs_neg]
    linarith [abs_phase_le_one w]
  have hz' : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hunit : ∀ x : ℂ, x ≠ 0 → x ^ 2 / ((‖x‖ ^ 2 : ℝ) : ℂ) = (x / (‖x‖ : ℂ)) ^ 2 := by
    intro x _
    rw [div_pow]
    push_cast
    rfl
  have hnorm : ∀ x : ℂ, x ≠ 0 → ‖x / (‖x‖ : ℂ)‖ = 1 := by
    intro x hx
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hx)]
  rw [hunit z hz, hunit w hw, ← Complex.sub_re]
  set u := z / (‖z‖ : ℂ)
  set v := w / (‖w‖ : ℂ)
  have huv : ‖u - v‖ ≤ 2 * ‖z - w‖ / ‖w‖ := by
    have e : u - v = (z - w) / (‖w‖ : ℂ) + z * ((‖w‖ - ‖z‖ : ℝ) / ((‖z‖ * ‖w‖ : ℝ) : ℂ)) := by
      have hz'' : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz'.ne'
      have hw'' : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw'.ne'
      simp only [u, v]
      push_cast
      field_simp
      ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ‖z‖ * ‖w‖)]
    have h1 : |‖w‖ - ‖z‖| ≤ ‖z - w‖ := by
      rw [abs_sub_comm]
      exact abs_norm_sub_norm_le z w
    have h2 : ‖z‖ * (|‖w‖ - ‖z‖| / (‖z‖ * ‖w‖)) = |‖w‖ - ‖z‖| / ‖w‖ := by
      field_simp
    rw [h2]
    have h3 : |‖w‖ - ‖z‖| / ‖w‖ ≤ ‖z - w‖ / ‖w‖ := div_le_div_of_nonneg_right h1 hw'.le
    linarith [show ‖z - w‖ / ‖w‖ + ‖z - w‖ / ‖w‖ = 2 * ‖z - w‖ / ‖w‖ by ring]
  calc |(u ^ 2 - v ^ 2).re| ≤ ‖u ^ 2 - v ^ 2‖ := Complex.abs_re_le_norm _
    _ = ‖u - v‖ * ‖u + v‖ := by rw [sq_sub_sq, norm_mul, mul_comm]
    _ ≤ (2 * ‖z - w‖ / ‖w‖) * 2 := by
      refine mul_le_mul huv ((norm_add_le _ _).trans ?_) (norm_nonneg _) (by positivity)
      rw [hnorm z hz, hnorm w hw]
      norm_num
    _ = 4 * ‖z - w‖ / ‖w‖ := by ring

/-- The pointwise bound behind the convergence of the phase term: near zeros of `W` use
`|Δ| ≤ 2`, elsewhere `|Δ| ≤ 8|Z - W|/η ≤ ε + 64|Z - W|²/(η²ε)`. -/
theorem abs_phase_div_sub_le (Z : ℂ) {W S : ℂ} (hS : S ≠ 0) (hW : W ≠ 0) {η ε : ℝ}
    (hη : 0 < η) (hε : 0 < ε) :
    |((Z / S) ^ 2 / ((‖Z / S‖ ^ 2 : ℝ) : ℂ)).re - ((W / S) ^ 2 / ((‖W / S‖ ^ 2 : ℝ) : ℂ)).re| ≤
      4 * max 0 (1 - ‖W‖ / η) + ε + 64 * ‖Z - W‖ ^ 2 / (η ^ 2 * ε) := by
  have hm := le_max_left 0 (1 - ‖W‖ / η)
  have hq : 0 ≤ 64 * ‖Z - W‖ ^ 2 / (η ^ 2 * ε) := by positivity
  by_cases h : ‖W‖ < η / 2
  · have h1 : 1 / 2 ≤ max 0 (1 - ‖W‖ / η) := by
      refine le_max_of_le_right ?_
      have : ‖W‖ / η < 1 / 2 := by
        rw [div_lt_iff₀ hη]
        linarith
      linarith
    have := abs_sub (((Z / S) ^ 2 / ((‖Z / S‖ ^ 2 : ℝ) : ℂ)).re)
      ((W / S) ^ 2 / ((‖W / S‖ ^ 2 : ℝ) : ℂ)).re
    linarith [abs_phase_le_one (Z / S), abs_phase_le_one (W / S)]
  · push Not at h
    have hW' : 0 < ‖W‖ := norm_pos_iff.mpr hW
    have hS' : 0 < ‖S‖ := norm_pos_iff.mpr hS
    have h1 := abs_phase_sub_le (Z / S) (div_ne_zero hW hS)
    have e : 4 * ‖Z / S - W / S‖ / ‖W / S‖ = 4 * ‖Z - W‖ / ‖W‖ := by
      rw [← sub_div, norm_div, norm_div]
      field_simp
    rw [e] at h1
    set t := 8 * ‖Z - W‖ / η
    have h2 : 4 * ‖Z - W‖ / ‖W‖ ≤ t := by
      rw [div_le_div_iff₀ hW' hη]
      nlinarith [norm_nonneg (Z - W)]
    have h3 : t ≤ ε + 64 * ‖Z - W‖ ^ 2 / (η ^ 2 * ε) := by
      have : 64 * ‖Z - W‖ ^ 2 / (η ^ 2 * ε) = t ^ 2 / ε := by
        simp only [t]
        field_simp
        ring
      rw [this, ← sub_nonneg]
      have : ε + t ^ 2 / ε - t = ((t - ε / 2) ^ 2 + 3 * ε ^ 2 / 4) / ε := by
        field_simp
        ring
      rw [this]
      positivity
    linarith

/-- Continuity of the dilations `θ ↦ A(r e^{iθ})` for `0 ≤ r < 1`. -/
theorem continuous_eval_dilate (A : HardyFn) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    Continuous fun θ => A.eval (r * circlePoint θ) := by
  have h := continuous_powerSeries_circlePoint (a := fun k => r ^ k * A.coeff k)
    (C := √(∑' j, A.coeff j ^ 2)) hr.1 hr.2 fun p => by
      rw [abs_mul, abs_pow, abs_of_nonneg hr.1, mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_coeff_le_sqrt A p) (by positivity [hr.1])
  simpa only [powerSeries_dilate] using h

theorem memLp_eval_dilate_sub (A : HardyFn) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    MemLp (fun θ => A.eval (r * circlePoint θ) - A.boundary θ) 2
      (volume.restrict (Ioc (-π) π)) := by
  have hc := continuous_eval_dilate A hr
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-π) π)
    hc.continuousOn
  refine MemLp.sub (MemLp.of_bound hc.aestronglyMeasurable C ?_) A.memLp
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun θ hθ => ?_)
  exact hC θ (Ioc_subset_Icc_self hθ)

/-- `∫_0^π max(0, 1 - |A*|/η) → 0` as `η → 0`, since `A* ≠ 0` a.e. -/
theorem tendsto_integral_small_boundary {A : HardyFn} (hA : A.Admissible) :
    Tendsto (fun η => ∫ θ in (0 : ℝ)..π, max 0 (1 - ‖A.boundary θ‖ / η)) (𝓝[>] 0) (𝓝 0) := by
  have hπ := Real.pi_pos
  have hsub : Ι 0 π ⊆ Ioc (-π) π := by
    rw [uIoc_of_le hπ.le]
    exact Ioc_subset_Ioc_left (by linarith)
  have hbm : AEStronglyMeasurable A.boundary (volume.restrict (Ι 0 π)) :=
    A.memLp.aestronglyMeasurable.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hmeas : ∀ᶠ η in 𝓝[>] (0 : ℝ), AEStronglyMeasurable
      (fun θ => max 0 (1 - ‖A.boundary θ‖ / η)) (volume.restrict (Ι 0 π)) :=
    Eventually.of_forall fun η => (continuous_const.max (continuous_const.sub
      (continuous_id.div_const η))).comp_aestronglyMeasurable hbm.norm
  have hbound : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ᵐ θ ∂volume, θ ∈ Ι 0 π →
      ‖max 0 (1 - ‖A.boundary θ‖ / η)‖ ≤ (fun _ => (1 : ℝ)) θ := by
    filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    refine Eventually.of_forall fun θ _ => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    refine max_le zero_le_one ?_
    have : 0 ≤ ‖A.boundary θ‖ / η := by positivity
    linarith
  have hlim : ∀ᵐ θ ∂volume, θ ∈ Ι 0 π →
      Tendsto (fun η => max 0 (1 - ‖A.boundary θ‖ / η)) (𝓝[>] 0) (𝓝 ((fun _ => (0 : ℝ)) θ)) := by
    have hne : ∀ᵐ θ ∂volume, θ ∈ Ι 0 π → A.boundary θ ≠ 0 := by
      have := ae_restrict_of_ae_restrict_of_subset hsub hA.boundary_ne_zero
      exact (ae_restrict_iff' measurableSet_uIoc).mp this
    filter_upwards [hne] with θ hθ hθI
    have hpos : 0 < ‖A.boundary θ‖ := norm_pos_iff.mpr (hθ hθI)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hpos] with η hη
    symm
    refine max_eq_left ?_
    rw [sub_nonpos, le_div_iff₀ hη.1, one_mul]
    exact hη.2.le
  simpa using intervalIntegral.tendsto_integral_filter_of_dominated_convergence _ hmeas hbound
    intervalIntegrable_const hlim

/-- The phase term of the dilations converges: `∫_0^π β Re(F_r²/|F_r|²) → ∫_0^π β Re(F*²/|F*|²)`
as `r ↑ 1`. Since `A(r·) → A*` only in `L²`, the convergence is in measure: near zeros of `A*`
the integrand is bounded, and elsewhere it is controlled by `|A(r·) - A*|²`. -/
theorem tendsto_integral_phase_dilate {A : HardyFn} (hA : A.Admissible) {β : ℝ → ℝ}
    (hβ : Continuous β) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    Tendsto (fun r : ℝ => ∫ θ in (0 : ℝ)..π, β θ *
        ((A.eval (r * circlePoint θ) / sqrtOneSubSq (circlePoint θ)) ^ 2 /
          ((‖A.eval (r * circlePoint θ) / sqrtOneSubSq (circlePoint θ)‖ ^ 2 : ℝ) : ℂ)).re)
      (𝓝[<] 1)
      (𝓝 (∫ θ in (0 : ℝ)..π, β θ * (A.envFb θ ^ 2 / ((‖A.envFb θ‖ ^ 2 : ℝ) : ℂ)).re)) := by
  have hπ := Real.pi_pos
  set Φ : ℂ → ℝ := fun z => (z ^ 2 / ((‖z‖ ^ 2 : ℝ) : ℂ)).re with hΦ
  have hΦm : Measurable Φ := by
    simp only [hΦ]
    fun_prop
  have hΦb : ∀ z, |Φ z| ≤ 1 := abs_phase_le_one
  have hsm : Measurable fun θ : ℝ => sqrtOneSubSq (circlePoint θ) := by
    unfold sqrtOneSubSq circlePoint
    fun_prop
  have hsub : Ι 0 π ⊆ Ioc (-π) π := by
    rw [uIoc_of_le hπ.le]
    exact Ioc_subset_Ioc_left (by linarith)
  have hbm : AEStronglyMeasurable A.boundary (volume.restrict (Ι 0 π)) :=
    A.memLp.aestronglyMeasurable.mono_measure (Measure.restrict_mono hsub le_rfl)
  -- a function `β Φ(g)` with `g` measurable is interval integrable on `[0, π]`
  have hint : ∀ g : ℝ → ℂ, AEStronglyMeasurable g (volume.restrict (Ι 0 π)) →
      IntervalIntegrable (fun θ => β θ * Φ (g θ)) volume 0 π := by
    intro g hg
    refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun
      (hβ.aestronglyMeasurable.mul (hΦm.comp_aemeasurable hg.aemeasurable).aestronglyMeasurable)
      (Eventually.of_forall fun θ => ?_)
    simp only [Real.norm_eq_abs, abs_one, abs_mul, abs_of_nonneg (hβ0 θ)]
    simpa using mul_le_mul (hβ1 θ) (hΦb (g θ)) (abs_nonneg _) zero_le_one
  have hintF : IntervalIntegrable (fun θ => β θ * Φ (A.envFb θ)) volume 0 π :=
    hint _ ((hbm.aemeasurable.div hsm.aemeasurable).aestronglyMeasurable)
  -- the pieces of the bound
  have hsmall := tendsto_integral_small_boundary hA
  have hdil := A.tendsto_dilate
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨η, hη, hηpos⟩ := ((Metric.tendsto_nhds.mp hsmall (ε / 16) (by positivity)).and
    self_mem_nhdsWithin).exists
  rw [Real.dist_eq, sub_zero] at hη
  have hηpos : (0 : ℝ) < η := hηpos
  set ε₁ := ε / (4 * π) with hε₁def
  have hε₁ : 0 < ε₁ := by positivity
  set c := 64 / (η ^ 2 * ε₁) with hc
  have hc0 : 0 < c := by positivity
  filter_upwards [(Metric.tendsto_nhds.mp hdil (ε / (4 * c)) (by positivity)),
    Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr hr01
  rw [Real.dist_eq, sub_zero] at hr
  set d : ℝ → ℂ := fun θ => A.eval (r * circlePoint θ) - A.boundary θ with hd
  have hdmem := memLp_eval_dilate_sub A ⟨hr01.1.le, hr01.2⟩
  have hdint : IntegrableOn (fun θ => ‖d θ‖ ^ 2) (Ioc (-π) π) :=
    (memLp_two_iff_integrable_sq_norm hdmem.aestronglyMeasurable).mp hdmem
  have hdint' : IntervalIntegrable (fun θ => ‖d θ‖ ^ 2) volume (-π) π :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr hdint
  have hdint0 : IntervalIntegrable (fun θ => ‖d θ‖ ^ 2) volume 0 π :=
    hdint'.mono_set (by rw [uIcc_of_le hπ.le, uIcc_of_le (by linarith)]; exact
      Icc_subset_Icc_left (by linarith))
  have hd0 : ∫ θ in (0 : ℝ)..π, ‖d θ‖ ^ 2 ≤ ∫ θ in (-π)..π, ‖d θ‖ ^ 2 :=
    intervalIntegral.integral_mono_interval (by linarith) hπ.le le_rfl
      (Eventually.of_forall fun θ => sq_nonneg _) hdint'
  have hdr : ∫ θ in (-π)..π, ‖d θ‖ ^ 2 < ε / (4 * c) := by
    have h0 : 0 ≤ ∫ θ in (-π)..π, ‖d θ‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) fun θ _ => sq_nonneg _
    rw [abs_of_nonneg h0] at hr
    exact hr
  -- integrability of the dilated phase and of the bound
  have hintr : IntervalIntegrable (fun θ => β θ * Φ (A.eval (r * circlePoint θ) /
      sqrtOneSubSq (circlePoint θ))) volume 0 π :=
    hint _ (((continuous_eval_dilate A ⟨hr01.1.le, hr01.2⟩).aemeasurable.div
      hsm.aemeasurable).aestronglyMeasurable)
  set m : ℝ → ℝ := fun θ => max 0 (1 - ‖A.boundary θ‖ / η) with hm
  have hmint : IntervalIntegrable m volume 0 π :=
    (intervalIntegrable_const (c := (1 : ℝ))).mono_fun
      ((continuous_const.max (continuous_const.sub
        (continuous_id.div_const η))).comp_aestronglyMeasurable hbm.norm)
      (Eventually.of_forall fun θ => by
        show ‖max 0 (1 - ‖A.boundary θ‖ / η)‖ ≤ ‖(1 : ℝ)‖
        rw [Real.norm_of_nonneg (le_max_left _ _), norm_one]
        have : 0 ≤ ‖A.boundary θ‖ / η := by positivity
        exact max_le zero_le_one (by linarith))
  have hm0 : 0 ≤ ∫ θ in (0 : ℝ)..π, m θ :=
    intervalIntegral.integral_nonneg hπ.le fun θ _ => le_max_left _ _
  rw [abs_of_nonneg hm0] at hη
  -- the pointwise bound, almost everywhere on `[0, π]`
  have hpt : ∀ᵐ θ ∂(volume.restrict (Icc 0 π)),
      |β θ * Φ (A.eval (r * circlePoint θ) / sqrtOneSubSq (circlePoint θ)) -
        β θ * Φ (A.envFb θ)| ≤ 4 * m θ + ε₁ + c * ‖d θ‖ ^ 2 := by
    have hne : ∀ᵐ θ ∂(volume.restrict (Icc 0 π)), A.boundary θ ≠ 0 :=
      ae_restrict_of_ae_restrict_of_subset (Icc_subset_Ioc_iff hπ.le |>.mpr
        ⟨by linarith, le_rfl⟩) hA.boundary_ne_zero
    have hnot : ∀ x : ℝ, ∀ᵐ θ ∂(volume.restrict (Icc 0 π)), θ ≠ x := fun x =>
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton x))
    filter_upwards [hne, hnot 0, hnot π, ae_restrict_mem measurableSet_Icc] with θ h1 h2 h3 h4
    have hθ : θ ∈ Ioo 0 π := ⟨lt_of_le_of_ne h4.1 h2.symm, lt_of_le_of_ne h4.2 h3⟩
    rw [← mul_sub, abs_mul, abs_of_nonneg (hβ0 θ)]
    have hb := abs_phase_div_sub_le (A.eval (r * circlePoint θ))
      (sqrtOneSubSq_circlePoint_ne_zero hθ) h1 hηpos hε₁
    have hc' : 64 * ‖A.eval (r * circlePoint θ) - A.boundary θ‖ ^ 2 / (η ^ 2 * ε₁) =
        c * ‖d θ‖ ^ 2 := by
      simp only [hc, hd]
      ring
    rw [hc'] at hb
    have hnn : 0 ≤ 4 * m θ + ε₁ + c * ‖d θ‖ ^ 2 := by
      have := le_max_left 0 (1 - ‖A.boundary θ‖ / η)
      positivity
    calc β θ * |Φ (A.eval (r * circlePoint θ) / sqrtOneSubSq (circlePoint θ)) -
          Φ (A.envFb θ)| ≤ 1 * (4 * m θ + ε₁ + c * ‖d θ‖ ^ 2) :=
          mul_le_mul (hβ1 θ) hb (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hle := intervalIntegral.integral_mono_ae_restrict hπ.le ((hintr.sub hintF).abs)
    (((hmint.const_mul 4).add intervalIntegrable_const).add (hdint0.const_mul c)) hpt
  rw [intervalIntegral.integral_add ((hmint.const_mul 4).add intervalIntegrable_const)
      (hdint0.const_mul c), intervalIntegral.integral_add (hmint.const_mul 4)
      intervalIntegrable_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero] at hle
  rw [Real.dist_eq, ← intervalIntegral.integral_sub hintr hintF]
  calc |∫ θ in (0 : ℝ)..π, (β θ * Φ (A.eval (r * circlePoint θ) /
          sqrtOneSubSq (circlePoint θ)) - β θ * Φ (A.envFb θ))|
      ≤ ∫ θ in (0 : ℝ)..π, |β θ * Φ (A.eval (r * circlePoint θ) /
          sqrtOneSubSq (circlePoint θ)) - β θ * Φ (A.envFb θ)| :=
        intervalIntegral.abs_integral_le_integral_abs hπ.le
    _ ≤ 4 * (∫ θ in (0 : ℝ)..π, m θ) + π * ε₁ + c * ∫ θ in (0 : ℝ)..π, ‖d θ‖ ^ 2 := hle
    _ < ε := by
      have h1 : π * ε₁ = ε / 4 := by
        rw [hε₁def]
        field_simp
      have h2 : c * ∫ θ in (0 : ℝ)..π, ‖d θ‖ ^ 2 < ε / 4 := by
        calc c * ∫ θ in (0 : ℝ)..π, ‖d θ‖ ^ 2 ≤ c * ∫ θ in (-π)..π, ‖d θ‖ ^ 2 :=
              mul_le_mul_of_nonneg_left hd0 hc0.le
          _ < c * (ε / (4 * c)) := mul_lt_mul_of_pos_left hdr hc0
          _ = ε / 4 := by field_simp
      linarith

/-- A product `β X` with `β` continuous, supported in `(0, π)`, and `X` continuous on `(0, π)` is
continuous. -/
theorem continuous_mul_of_tsupport {β X : ℝ → ℝ} (hβ : Continuous β) (hβs : tsupport β ⊆ Ioo 0 π)
    (hX : ∀ x ∈ Ioo 0 π, ContinuousAt X x) : Continuous fun θ => β θ * X θ :=
  continuous_of_tsupport fun x hx =>
    hβ.continuousAt.mul (hX x (hβs (tsupport_mul_subset_left hx)))

/-- `G(x) = |F(e^{i arccos x})|² > 0` for `|x| < 1` when the power series has no zero on the
circle. -/
theorem circleModSq_pos {a : ℕ → ℝ} (hA : ∀ w : ℂ, ‖w‖ ≤ 1 → powerSeries a w ≠ 0) {x : ℝ}
    (hx : |x| < 1) : 0 < circleModSq a x := by
  have hθ : arccos x ∈ Ioo 0 π :=
    ⟨Real.arccos_pos.mpr (abs_lt.mp hx).2, Real.arccos_lt_pi.mpr (abs_lt.mp hx).1⟩
  rw [circleModSq, ite_eq_left hx]
  exact pow_pos (norm_pos_iff.mpr (div_ne_zero (hA _ (norm_circlePoint _).le)
    (sqrtOneSubSq_circlePoint_ne_zero hθ))) 2

/-- The cutoff profile factors as `b = v G` with `v = b/G`. -/
theorem cutoffProfile_div_mul {a : ℕ → ℝ} (hA : ∀ w : ℂ, ‖w‖ ≤ 1 → powerSeries a w ≠ 0)
    (β : ℝ → ℝ) (x : ℝ) :
    cutoffProfile β x / circleModSq a x * circleModSq a x = cutoffProfile β x := by
  by_cases hx : |x| < 1
  · exact div_mul_cancel₀ _ (circleModSq_pos hA hx).ne'
  · rw [cutoffProfile, ite_eq_right hx, zero_div, zero_mul]

/-! ### Fourier coefficients and the pairing `∫ f Λg` -/

/-- The Fourier coefficient on `(-π, π]` of a real function. -/
noncomputable abbrev fc (f : ℝ → ℝ) (k : ℤ) : ℂ :=
  fourierCoeffOn (neg_lt_self pi_pos) (fun θ => (f θ : ℂ)) k

/-- Parseval for real functions on `(-π, π]`. -/
theorem hasSum_norm_fc_sq {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Ioc (-π) π))) :
    HasSum (fun k => ‖fc f k‖ ^ 2) ((2 * π)⁻¹ * ∫ θ in (-π)..π, f θ ^ 2) := by
  have h := hasSum_sq_fourierCoeffOn (neg_lt_self pi_pos) hf.ofReal
  convert h using 1
  rw [smul_eq_mul, show π - -π = 2 * π by ring]
  congr 2
  ext θ
  simp

/-- `|k| |f̂(k) ĝ(k)| ≤ (t |f̂(k)|² + (|k| |ĝ(k)|)²/t)/2`. -/
theorem abs_lambdaTerm_le (a b : ℂ) (k : ℝ) {t : ℝ} (ht : 0 < t) :
    |k * (a * (starRingEnd ℂ) b).re| ≤ (t * ‖a‖ ^ 2 + (k * ‖b‖) ^ 2 / t) / 2 := by
  have h1 : |(a * (starRingEnd ℂ) b).re| ≤ ‖a‖ * ‖b‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj]
  have h2 : 0 ≤ (t * ‖a‖ - |k| * ‖b‖) ^ 2 / t := by positivity
  have e : (t * ‖a‖ ^ 2 + (k * ‖b‖) ^ 2 / t) / 2 - |k| * (‖a‖ * ‖b‖) =
      (t * ‖a‖ - |k| * ‖b‖) ^ 2 / t / 2 := by
    field_simp
    rw [← sq_abs k]
    ring
  rw [abs_mul]
  calc |k| * |(a * (starRingEnd ℂ) b).re| ≤ |k| * (‖a‖ * ‖b‖) :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ ≤ _ := by linarith

/-- The terms of `lambdaPairing f g` are summable when `f̂ ∈ ℓ²` and `k ĝ(k) ∈ ℓ²`, and
`|λ(f, g)| ≤ π (t ∑ |f̂|² + ∑ (|k| |ĝ|)² / t)` for every `t > 0`. -/
theorem summable_lambdaTerm {f g : ℝ → ℝ} (hf : Summable fun k => ‖fc f k‖ ^ 2)
    (hg : Summable fun k : ℤ => ((k : ℝ) * ‖fc g k‖) ^ 2) :
    Summable fun k : ℤ => |(k : ℝ)| * (fc f k * (starRingEnd ℂ) (fc g k)).re := by
  refine Summable.of_norm_bounded ((hf.add hg).div_const 2) fun k => ?_
  have := abs_lambdaTerm_le (fc f k) (fc g k) k one_pos
  rw [Real.norm_eq_abs, abs_mul, abs_abs, ← abs_mul]
  simpa using this

theorem abs_lambdaPairing_le {f g : ℝ → ℝ} (hf : Summable fun k => ‖fc f k‖ ^ 2)
    (hg : Summable fun k : ℤ => ((k : ℝ) * ‖fc g k‖) ^ 2) {t : ℝ} (ht : 0 < t) :
    |lambdaPairing f g| ≤
      π * (t * ∑' k, ‖fc f k‖ ^ 2 + (∑' k : ℤ, ((k : ℝ) * ‖fc g k‖) ^ 2) / t) := by
  have hπ := Real.pi_pos
  have hs := summable_lambdaTerm hf hg
  have hb : ∀ k : ℤ, ‖|(k : ℝ)| * (fc f k * (starRingEnd ℂ) (fc g k)).re‖ ≤
      (t * ‖fc f k‖ ^ 2 + ((k : ℝ) * ‖fc g k‖) ^ 2 / t) / 2 := fun k => by
    have := abs_lambdaTerm_le (fc f k) (fc g k) k ht
    rw [Real.norm_eq_abs, abs_mul, abs_abs, ← abs_mul]
    exact this
  have hsb : Summable fun k : ℤ => (t * ‖fc f k‖ ^ 2 + ((k : ℝ) * ‖fc g k‖) ^ 2 / t) / 2 :=
    ((hf.mul_left t).add (hg.div_const t)).div_const 2
  have h := (norm_tsum_le_tsum_norm hs.norm).trans (hs.norm.tsum_le_tsum hb hsb)
  rw [tsum_div_const, (hf.mul_left t).tsum_add (hg.div_const t), tsum_mul_left,
    tsum_div_const, Real.norm_eq_abs] at h
  rw [lambdaPairing, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
  calc 2 * π * |∑' k : ℤ, |(k : ℝ)| * (fc f k * (starRingEnd ℂ) (fc g k)).re|
      ≤ 2 * π * ((t * ∑' k, ‖fc f k‖ ^ 2 + (∑' k : ℤ, ((k : ℝ) * ‖fc g k‖) ^ 2) / t) / 2) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

theorem intervalIntegrable_fourier_smul {f : ℝ → ℝ} (hf : IntervalIntegrable f volume (-π) π)
    (k : ℤ) : IntervalIntegrable (fun θ => fourier (-k) (θ : AddCircle (π - -π)) • (f θ : ℂ))
      volume (-π) π := by
  have hc : Continuous fun θ : ℝ => fourier (-k) (θ : AddCircle (π - -π)) :=
    (map_continuous (fourier (-k))).comp (AddCircle.continuous_mk' _)
  have hf' : IntervalIntegrable (fun θ => (f θ : ℂ)) volume (-π) π := ⟨hf.1.ofReal, hf.2.ofReal⟩
  simpa only [smul_eq_mul] using hf'.continuousOn_mul hc.continuousOn

theorem fc_sub {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume (-π) π)
    (hg : IntervalIntegrable g volume (-π) π) (k : ℤ) :
    fc (fun θ => f θ - g θ) k = fc f k - fc g k := by
  simp only [fc, fourierCoeffOn_eq_integral]
  rw [← smul_sub, ← intervalIntegral.integral_sub (intervalIntegrable_fourier_smul hf k)
    (intervalIntegrable_fourier_smul hg k)]
  congr 2
  ext θ
  push_cast
  rw [smul_sub]

theorem lambdaPairing_sub_left {f₁ f₂ g : ℝ → ℝ}
    (h₁ : Summable fun k : ℤ => |(k : ℝ)| * (fc f₁ k * (starRingEnd ℂ) (fc g k)).re)
    (h₂ : Summable fun k : ℤ => |(k : ℝ)| * (fc f₂ k * (starRingEnd ℂ) (fc g k)).re)
    (hsub : ∀ k, fc (fun θ => f₁ θ - f₂ θ) k = fc f₁ k - fc f₂ k) :
    lambdaPairing f₁ g - lambdaPairing f₂ g = lambdaPairing (fun θ => f₁ θ - f₂ θ) g := by
  simp only [lambdaPairing]
  rw [← mul_sub, ← h₁.tsum_sub h₂]
  congr 2
  ext k
  rw [show (fun θ => ((f₁ θ - f₂ θ : ℝ) : ℂ)) = fun θ => ((f₁ θ - f₂ θ : ℝ) : ℂ) from rfl]
  change _ = |(k : ℝ)| * (fc (fun θ => f₁ θ - f₂ θ) k * (starRingEnd ℂ) (fc g k)).re
  rw [hsub, sub_mul, Complex.sub_re, mul_sub]

theorem lambdaPairing_sub_right {f g₁ g₂ : ℝ → ℝ}
    (h₁ : Summable fun k : ℤ => |(k : ℝ)| * (fc f k * (starRingEnd ℂ) (fc g₁ k)).re)
    (h₂ : Summable fun k : ℤ => |(k : ℝ)| * (fc f k * (starRingEnd ℂ) (fc g₂ k)).re)
    (hsub : ∀ k, fc (fun θ => g₁ θ - g₂ θ) k = fc g₁ k - fc g₂ k) :
    lambdaPairing f g₁ - lambdaPairing f g₂ = lambdaPairing f (fun θ => g₁ θ - g₂ θ) := by
  simp only [lambdaPairing]
  rw [← mul_sub, ← h₁.tsum_sub h₂]
  congr 2
  ext k
  change _ = |(k : ℝ)| * (fc f k * (starRingEnd ℂ) (fc (fun θ => g₁ θ - g₂ θ) k)).re
  rw [hsub, map_sub, mul_sub, Complex.sub_re, mul_sub]

/-- If `|u| ≤ t M + ε/t` for every `t > 0` and `ε → 0`, then `u → 0`. -/
theorem tendsto_zero_of_forall_pos_le {ι : Type*} {l : Filter ι} {u ε : ι → ℝ} {M : ℝ}
    (hε : Tendsto ε l (𝓝 0)) (h : ∀ᶠ i in l, ∀ t : ℝ, 0 < t → |u i| ≤ t * M + ε i / t) :
    Tendsto u l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro e he
  set t := e / (2 * (|M| + 1)) with ht
  have ht0 : 0 < t := by positivity
  have htM : t * M < e / 2 := by
    have : t * M ≤ t * |M| := mul_le_mul_of_nonneg_left (le_abs_self M) ht0.le
    have : t * |M| < t * (|M| + 1) := mul_lt_mul_of_pos_left (by linarith) ht0
    have : t * (|M| + 1) = e / 2 := by
      rw [ht]
      field_simp
    linarith
  filter_upwards [h, Metric.tendsto_nhds.mp hε (e * t / 2) (by positivity)] with i hi hεi
  rw [Real.dist_eq, sub_zero] at hεi ⊢
  have h1 : ε i / t < e / 2 := by
    rw [div_lt_iff₀ ht0]
    linarith [le_abs_self (ε i)]
  linarith [hi t ht0]

theorem intervalIntegrable_of_memLp {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Ioc (-π) π))) :
    IntervalIntegrable f volume (-π) π :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])).mpr
    (hf.integrable one_le_two)

/-- For a function on `[-π, π]` with equal endpoint values and a right derivative `g' ∈ L²`,
`k ĝ(k) = -i ĝ'(k)`, so `∑ (k |ĝ(k)|)² ≤ (2π)⁻¹ ∫ g'²`. -/
theorem summable_sq_mul_fc_of_hasDerivWithinAt {g g' : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-π) π))
    (hd : ∀ x ∈ Ioo (-π) π, HasDerivWithinAt g (g' x) (Ioi x) x)
    (hper : g π = g (-π)) (hg' : MemLp g' 2 (volume.restrict (Ioc (-π) π))) :
    Summable (fun k : ℤ => ((k : ℝ) * ‖fc g k‖) ^ 2) ∧
      ∑' k : ℤ, ((k : ℝ) * ‖fc g k‖) ^ 2 ≤ (2 * π)⁻¹ * ∫ θ in (-π)..π, g' θ ^ 2 := by
  have hπ := Real.pi_pos
  have hP := hasSum_norm_fc_sq hg'
  have hle : ∀ k : ℤ, ((k : ℝ) * ‖fc g k‖) ^ 2 ≤ ‖fc g' k‖ ^ 2 := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk
    · simp only [Int.cast_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
      positivity
    have hmin : min (-π) π = -π := min_eq_left (by linarith)
    have hmax : max (-π) π = π := max_eq_right (by linarith)
    have h := fourierCoeffOn_of_hasDeriv_right (neg_lt_self pi_pos) (f := fun θ => (g θ : ℂ))
      (f' := fun θ => (g' θ : ℂ)) hk
      (by
        rw [uIcc_of_le (by linarith)]
        exact Complex.continuous_ofReal.comp_continuousOn hg)
      (fun x hx => by
        rw [hmin, hmax] at hx
        exact (hd x hx).ofReal_comp)
      ⟨(intervalIntegrable_of_memLp hg').1.ofReal, (intervalIntegrable_of_memLp hg').2.ofReal⟩
    have hkc : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have e : (k : ℂ) * fc g k = -I * fc g' k := by
      simp only [fc]
      rw [h, hper, sub_self, mul_zero, zero_sub]
      field_simp
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    have := congrArg (‖·‖ ^ 2) e
    simp only [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_intCast] at this
    rw [← this, mul_pow, mul_pow, sq_abs]
  have hs : Summable fun k : ℤ => ((k : ℝ) * ‖fc g k‖) ^ 2 :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hle hP.summable
  refine ⟨hs, ?_⟩
  rw [← hP.tsum_eq]
  exact hs.tsum_le_tsum hle hP.summable

/-- The right derivative of `θ ↦ β(|θ|) |sin θ|` on `(-π, π)`. -/
noncomputable def evenSinDeriv (β : ℝ → ℝ) (θ : ℝ) : ℝ :=
  if 0 ≤ θ then deriv β θ * Real.sin θ + β θ * Real.cos θ
  else deriv β (-θ) * Real.sin θ - β (-θ) * Real.cos θ

theorem hasDerivWithinAt_evenSin {β : ℝ → ℝ} (hβ : Differentiable ℝ β) {x : ℝ}
    (hx : x ∈ Ioo (-π) π) :
    HasDerivWithinAt (fun θ => β |θ| * |Real.sin θ|) (evenSinDeriv β x) (Ioi x) x := by
  rcases le_or_gt 0 x with h0 | h0
  · rw [evenSinDeriv, ite_eq_left h0]
    have hd := ((hβ x).hasDerivAt.mul (Real.hasDerivAt_sin x)).hasDerivWithinAt (s := Ioi x)
    refine hd.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT hx.2] with y hy
      have hy0 : 0 ≤ y := h0.trans hy.1.le
      rw [abs_of_nonneg hy0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hy0 hy.2.le)]
      rfl
    · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 hx.2.le)]
      rfl
  · rw [evenSinDeriv, ite_eq_right (not_le.mpr h0)]
    have hd : HasDerivAt (fun y => β (-y) * -Real.sin y)
        (deriv β (-x) * Real.sin x - β (-x) * Real.cos x) x := by
      have h := ((hβ (-x)).hasDerivAt.comp x (hasDerivAt_neg x)).mul
        (Real.hasDerivAt_sin x).neg
      have e : deriv β (-x) * -1 * (-Real.sin) x + (β ∘ Neg.neg) x * -Real.cos x =
          deriv β (-x) * Real.sin x - β (-x) * Real.cos x := by
        simp only [Function.comp_apply, Pi.neg_apply]
        ring
      rw [e] at h
      exact h
    refine (hd.congr_of_eventuallyEq ?_).hasDerivWithinAt
    filter_upwards [Ioo_mem_nhds hx.1 h0] with y hy
    have hs : Real.sin y < 0 := Real.sin_neg_of_neg_of_neg_pi_lt hy.2 hy.1
    rw [abs_of_neg hy.2, abs_of_neg hs]

theorem abs_evenSinDeriv_le (β : ℝ → ℝ) (θ : ℝ) :
    |evenSinDeriv β θ| ≤ |deriv β (|θ|)| * |Real.sin θ| + |β (|θ|)| := by
  unfold evenSinDeriv
  split_ifs with h
  · rw [abs_of_nonneg h]
    calc |deriv β θ * Real.sin θ + β θ * Real.cos θ|
        ≤ |deriv β θ * Real.sin θ| + |β θ * Real.cos θ| := abs_add_le _ _
      _ ≤ |deriv β θ| * |Real.sin θ| + |β θ| * 1 := by
        rw [abs_mul, abs_mul]
        gcongr
        exact Real.abs_cos_le_one θ
      _ = _ := by ring
  · rw [abs_of_neg (not_le.mp h)]
    calc |deriv β (-θ) * Real.sin θ - β (-θ) * Real.cos θ|
        ≤ |deriv β (-θ) * Real.sin θ| + |β (-θ) * Real.cos θ| := abs_sub _ _
      _ ≤ |deriv β (-θ)| * |Real.sin θ| + |β (-θ)| * 1 := by
        rw [abs_mul, abs_mul]
        gcongr
        exact Real.abs_cos_le_one θ
      _ = _ := by ring

theorem measurable_evenSinDeriv {β : ℝ → ℝ} (hβ : Continuous β) :
    Measurable (evenSinDeriv β) := by
  unfold evenSinDeriv
  refine Measurable.ite measurableSet_Ici ?_ ?_
  · exact ((measurable_deriv β).mul Real.continuous_sin.measurable).add
      (hβ.measurable.mul Real.continuous_cos.measurable)
  · exact (((measurable_deriv β).comp measurable_neg).mul Real.continuous_sin.measurable).sub
      ((hβ.measurable.comp measurable_neg).mul Real.continuous_cos.measurable)

/-- (S6)/(Lemma 12.1) input: for `β ∈ C¹`, the even function `β(|θ|) |sin θ|` has
`∑ (k ĝ(k))² ≤ (2π)⁻¹ ∫ g'²` with `g'` its right derivative. -/
theorem summable_sq_mul_fc_evenSin {β : ℝ → ℝ} (hβ : ContDiff ℝ 1 β) :
    Summable (fun k : ℤ => ((k : ℝ) * ‖fc (fun θ => β |θ| * |Real.sin θ|) k‖) ^ 2) ∧
      ∑' k : ℤ, ((k : ℝ) * ‖fc (fun θ => β |θ| * |Real.sin θ|) k‖) ^ 2 ≤
        (2 * π)⁻¹ * ∫ θ in (-π)..π, evenSinDeriv β θ ^ 2 := by
  have hπ := Real.pi_pos
  have hβd : Differentiable ℝ β := hβ.differentiable one_ne_zero
  have hβc : Continuous β := hβ.continuous
  -- `β'` is bounded on `[0, π]`
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 π)
    (hβ.continuous_deriv le_rfl).continuousOn
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 π) hβc.continuousOn
  refine summable_sq_mul_fc_of_hasDerivWithinAt
    ((hβc.comp continuous_abs).mul Real.continuous_sin.abs).continuousOn
    (fun x hx => hasDerivWithinAt_evenSin hβd hx) (by simp) ?_
  refine MemLp.of_bound (measurable_evenSinDeriv hβc).aestronglyMeasurable (D + B) ?_
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun θ hθ => ?_)
  have hθ' : |θ| ∈ Icc 0 π := ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩⟩
  rw [Real.norm_eq_abs]
  refine (abs_evenSinDeriv_le β θ).trans ?_
  have h1 := hD _ hθ'
  have h2 := hB _ hθ'
  rw [Real.norm_eq_abs] at h1 h2
  have h3 := Real.abs_sin_le_one θ
  calc |deriv β (|θ|)| * |Real.sin θ| + |β (|θ|)| ≤ D * 1 + B :=
        add_le_add (mul_le_mul h1 h3 (abs_nonneg _) ((abs_nonneg _).trans h1)) h2
    _ = D + B := by ring

/-! ### `log |(1 - e^{2iθ})^{1/2}| ∈ L²` -/

/-- `(log x)² ≤ 16 x^{-1/2}` on `(0, 1]`. -/
theorem log_sq_le_rpow {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    Real.log x ^ 2 ≤ 16 * x ^ (-(1 / 2) : ℝ) := by
  have h := Real.abs_log_mul_self_rpow_lt x (1 / 4) hx0 hx1 (by norm_num)
  have h4 : (x ^ (1 / 4 : ℝ)) ^ 2 = x ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num
  have hsq : (Real.log x * x ^ (1 / 4 : ℝ)) ^ 2 < 16 := by
    rw [← sq_abs]
    have : (1 : ℝ) / (1 / 4) = 4 := by norm_num
    rw [this] at h
    nlinarith [abs_nonneg (Real.log x * x ^ (1 / 4 : ℝ))]
  rw [mul_pow, h4] at hsq
  have hp : 0 < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hx0 _
  rw [Real.rpow_neg hx0.le, ← div_eq_mul_inv, le_div_iff₀ hp]
  exact hsq.le

/-- `|θ|^{-1/2}` and `(π - |θ|)^{-1/2}` are integrable on `[-π, π]`. -/
theorem intervalIntegrable_abs_rpow :
    IntervalIntegrable (fun θ : ℝ => |θ| ^ (-(1 / 2) : ℝ)) volume (-π) π := by
  have hπ := Real.pi_pos
  have h0 : IntervalIntegrable (fun θ : ℝ => |θ| ^ (-(1 / 2) : ℝ)) volume 0 π :=
    (intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2)) (by norm_num)).congr_uIoo
      fun θ hθ => by
        rw [uIoo_of_le hπ.le] at hθ
        simp only [abs_of_pos hθ.1]
  refine IntervalIntegrable.trans ?_ h0
  rw [IntervalIntegrable.iff_comp_neg]
  simpa only [abs_neg, neg_neg, neg_zero] using h0.symm

theorem intervalIntegrable_pi_sub_abs_rpow :
    IntervalIntegrable (fun θ : ℝ => (π - |θ|) ^ (-(1 / 2) : ℝ)) volume (-π) π := by
  have hπ := Real.pi_pos
  have h0 : IntervalIntegrable (fun θ : ℝ => (π - |θ|) ^ (-(1 / 2) : ℝ)) volume 0 π := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2)) (by norm_num)
      (a := 0) (b := π)).comp_sub_left π
    rw [sub_zero, sub_self] at h
    refine h.symm.congr_uIoo fun θ hθ => ?_
    rw [uIoo_of_le hπ.le] at hθ
    simp only [abs_of_pos hθ.1]
  refine IntervalIntegrable.trans ?_ h0
  rw [IntervalIntegrable.iff_comp_neg]
  simpa only [abs_neg, neg_neg, neg_zero] using h0.symm

/-- Jordan's inequality on `[-π, π]`: `|sin θ| ≥ (2/π) min(|θ|, π - |θ|)`. -/
theorem two_div_pi_mul_min_le_abs_sin {θ : ℝ} (hθ : |θ| ≤ π) :
    2 / π * min |θ| (π - |θ|) ≤ |Real.sin θ| := by
  have hπ := Real.pi_pos
  have hs : |Real.sin θ| = Real.sin |θ| := by
    rcases le_or_gt 0 θ with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
        (by rwa [abs_of_nonneg h] at hθ))]
    · have h' := Real.sin_nonneg_of_nonneg_of_le_pi (x := -θ) (by linarith)
        (by rwa [abs_of_neg h] at hθ)
      rw [Real.sin_neg] at h'
      rw [abs_of_neg h, Real.sin_neg, abs_of_nonpos (by linarith)]
  rw [hs]
  rcases le_total |θ| (π / 2) with h | h
  · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans
      (Real.mul_le_sin (abs_nonneg _) h)
  · rw [← Real.sin_pi_sub]
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans
      (Real.mul_le_sin (by linarith) (by linarith))

/-- `(log |sin θ|)²` is integrable on `(-π, π]`. -/
theorem integrableOn_log_abs_sin_sq :
    IntegrableOn (fun θ => Real.log |Real.sin θ| ^ 2) (Ioc (-π) π) := by
  have hπ := Real.pi_pos
  set c : ℝ := 16 * (2 / π) ^ (-(1 / 2) : ℝ)
  have hb : IntervalIntegrable (fun θ : ℝ => c * (|θ| ^ (-(1 / 2) : ℝ) +
      (π - |θ|) ^ (-(1 / 2) : ℝ))) volume (-π) π :=
    (intervalIntegrable_abs_rpow.add intervalIntegrable_pi_sub_abs_rpow).const_mul c
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)] at hb
  refine hb.mono' ((Real.measurable_log.comp Real.continuous_sin.abs.measurable).pow_const
    2).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun θ hθ => ?_)
  have hθπ : |θ| ≤ π := abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩
  have hp1 : 0 ≤ |θ| ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
  have hp2 : 0 ≤ (π - |θ|) ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (by linarith) _
  have hc : 0 ≤ c := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  rcases eq_or_ne (Real.sin θ) 0 with h0 | h0
  · rw [h0, abs_zero, Real.log_zero]
    norm_num
    positivity
  set x := |Real.sin θ|
  have hx0 : 0 < x := abs_pos.mpr h0
  have hx1 : x ≤ 1 := Real.abs_sin_le_one θ
  set m := min |θ| (π - |θ|)
  have hjordan := two_div_pi_mul_min_le_abs_sin hθπ
  have hm : 0 < m := by
    rcases eq_or_lt_of_le (le_min (abs_nonneg θ) (by linarith : 0 ≤ π - |θ|)) with h | h
    · exfalso
      rw [← h, mul_zero] at hjordan
      -- `m = 0` means `θ = 0` or `|θ| = π`, where `sin θ = 0`
      rcases min_eq_iff.mp h.symm with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact h0 (by rw [abs_eq_zero.mp h1, Real.sin_zero])
      · have : |θ| = π := by linarith
        rcases abs_eq (by linarith) |>.mp this with h2 | h2
        · exact h0 (by rw [h2, Real.sin_pi])
        · exact h0 (by rw [h2, Real.sin_neg, Real.sin_pi, neg_zero])
    · exact h
  have h1 := log_sq_le_rpow hx0 hx1
  have h2 : x ^ (-(1 / 2) : ℝ) ≤ (2 / π * m) ^ (-(1 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hjordan (by norm_num)
  have h3 : (2 / π * m) ^ (-(1 / 2) : ℝ) = (2 / π) ^ (-(1 / 2) : ℝ) * m ^ (-(1 / 2) : ℝ) :=
    Real.mul_rpow (by positivity) hm.le
  have h4 : m ^ (-(1 / 2) : ℝ) ≤ |θ| ^ (-(1 / 2) : ℝ) + (π - |θ|) ^ (-(1 / 2) : ℝ) := by
    rcases min_choice |θ| (π - |θ|) with h | h
    · rw [show m = |θ| from h]
      linarith
    · rw [show m = π - |θ| from h]
      linarith
  have h5 : 0 ≤ (2 / π) ^ (-(1 / 2) : ℝ) := by positivity
  calc Real.log x ^ 2 ≤ 16 * x ^ (-(1 / 2) : ℝ) := h1
    _ ≤ 16 * ((2 / π) ^ (-(1 / 2) : ℝ) * m ^ (-(1 / 2) : ℝ)) := by rw [← h3]; gcongr
    _ ≤ 16 * ((2 / π) ^ (-(1 / 2) : ℝ) * (|θ| ^ (-(1 / 2) : ℝ) +
        (π - |θ|) ^ (-(1 / 2) : ℝ))) := by gcongr
    _ = c * (|θ| ^ (-(1 / 2) : ℝ) + (π - |θ|) ^ (-(1 / 2) : ℝ)) := by ring

theorem norm_one_sub_circlePoint_sq (θ : ℝ) : ‖1 - circlePoint θ ^ 2‖ = 2 * |Real.sin θ| := by
  have h : 1 - circlePoint θ ^ 2 =
      ((1 - Real.cos (2 * θ) : ℝ) : ℂ) + ((-Real.sin (2 * θ) : ℝ) : ℂ) * I := by
    rw [circlePoint_sq, circlePoint, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    push_cast
    ring
  rw [h, Complex.norm_add_mul_I, Real.cos_two_mul, Real.sin_two_mul]
  have e : (1 - (2 * Real.cos θ ^ 2 - 1)) ^ 2 + (-(2 * Real.sin θ * Real.cos θ)) ^ 2 =
      (2 * |Real.sin θ|) ^ 2 := by
    rw [mul_pow, sq_abs]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [e, Real.sqrt_sq (by positivity)]

/-- `log |(1 - e^{2iθ})^{1/2}| = ½ (log 2 + log |sin θ|)` where `sin θ ≠ 0`. -/
theorem log_norm_sqrtOneSubSq {θ : ℝ} (hθ : Real.sin θ ≠ 0) :
    Real.log ‖sqrtOneSubSq (circlePoint θ)‖ = (1 / 2) * (Real.log 2 + Real.log |Real.sin θ|) := by
  rw [sqrtOneSubSq, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_cpow_real, norm_one_sub_circlePoint_sq,
    Real.log_rpow (by positivity [abs_pos.mpr hθ]), Real.log_mul two_ne_zero (abs_ne_zero.mpr hθ)]

theorem sqrtOneSubSq_circlePoint_ne_zero' {θ : ℝ} (hθ : Real.sin θ ≠ 0) :
    sqrtOneSubSq (circlePoint θ) ≠ 0 := by
  rw [← norm_ne_zero_iff, sqrtOneSubSq, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_cpow_real, norm_one_sub_circlePoint_sq]
  exact (Real.rpow_pos_of_pos (by positivity [abs_pos.mpr hθ]) _).ne'

/-- Almost every `θ ∈ (-π, π]` has `sin θ ≠ 0`. -/
theorem ae_sin_ne_zero : ∀ᵐ θ ∂(volume.restrict (Ioc (-π) π)), Real.sin θ ≠ 0 := by
  have hnot : ∀ x : ℝ, ∀ᵐ θ ∂(volume.restrict (Ioc (-π) π)), θ ≠ x := fun x =>
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton x))
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hnot 0, hnot π] with θ hθ h0 hπ
  rcases lt_or_gt_of_ne h0 with h | h
  · exact (Real.sin_neg_of_neg_of_neg_pi_lt h hθ.1).ne
  · exact (Real.sin_pos_of_pos_of_lt_pi h (lt_of_le_of_ne hθ.2 hπ)).ne'

/-- `log |(1 - e^{2iθ})^{1/2}| ∈ L²(-π, π]`. -/
theorem memLp_log_norm_sqrtOneSubSq :
    MemLp (fun θ => Real.log ‖sqrtOneSubSq (circlePoint θ)‖) 2
      (volume.restrict (Ioc (-π) π)) := by
  have hls : MemLp (fun θ => Real.log |Real.sin θ|) 2 (volume.restrict (Ioc (-π) π)) := by
    have hm : AEStronglyMeasurable (fun θ => Real.log |Real.sin θ|)
        (volume.restrict (Ioc (-π) π)) :=
      (Real.measurable_log.comp Real.continuous_sin.abs.measurable).aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq_norm hm).mpr ?_
    have h : Integrable (fun θ => Real.log |Real.sin θ| ^ 2) (volume.restrict (Ioc (-π) π)) :=
      integrableOn_log_abs_sin_sq
    simpa only [Real.norm_eq_abs, sq_abs] using h
  refine ((memLp_const (Real.log 2)).add hls).const_mul (1 / 2) |>.ae_eq ?_
  filter_upwards [ae_sin_ne_zero] with θ hθ
  rw [log_norm_sqrtOneSubSq hθ]
  rfl

end Smoothing

namespace Smoothing

private theorem reflect_half : MeasurePreserving (fun θ : ℝ => -θ)
    (volume.restrict (Ioo (-π) 0)) (volume.restrict (Ioo 0 π)) := by
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
    (s := Ioo 0 π) measurableSet_Ioo
  convert h using 2
  ext θ
  simp only [mem_preimage, mem_Ioo]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

private theorem ae_boundary_neg (A : HardyFn) :
    ∀ᵐ θ ∂(volume.restrict (Ioo (-π) 0)),
      A.boundary (-θ) = (starRingEnd ℂ) (A.boundary θ) := by
  obtain ⟨s, hs, _, ht⟩ := A.exists_seq_tendsto_ae_dilate (r₀ := 0) one_pos
  have hpos := ae_restrict_of_ae_restrict_of_subset
    (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_left (neg_nonpos.mpr pi_pos.le))) ht
  have hneg := ae_restrict_of_ae_restrict_of_subset
    (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right pi_pos.le)) ht
  filter_upwards [reflect_half.quasiMeasurePreserving.ae hpos, hneg] with θ hp hn
  refine tendsto_nhds_unique hp (((Complex.continuous_conj.tendsto _).comp hn).congr fun n => ?_)
  change (starRingEnd ℂ) (A.eval (s n * circlePoint θ)) = _
  simp only [HardyFn.eval, Complex.conj_tsum, map_mul,
    map_pow, Complex.conj_ofReal, Extraction.conj_circlePoint]

private theorem restrict_open_right (a b : ℝ) :
    volume.restrict (Ioc a b) = volume.restrict (Ioo a b) := by
  refine Measure.restrict_congr_set ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton b : volume {b} = 0)] with x hx
  exact propext ⟨fun h => ⟨h.1, lt_of_le_of_ne h.2 hx⟩, fun h => Ioo_subset_Ioc_self h⟩

private theorem integrable_even_half {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo 0 π))
    (he : ∀ᵐ θ ∂(volume.restrict (Ioo (-π) 0)), f (-θ) = f θ) :
    IntegrableOn f (Ioc (-π) π) ∧
      (∫ θ in Ioc (-π) π, f θ) = 2 * ∫ θ in Ioo 0 π, f θ := by
  have hneg : IntegrableOn f (Ioo (-π) 0) :=
    ((reflect_half.integrable_comp hf.aestronglyMeasurable).mpr hf).congr he
  rw [← Ioc_union_Ioc_eq_Ioc (neg_nonpos.mpr pi_pos.le) pi_pos.le]
  have hneg' : IntegrableOn f (Ioc (-π) 0) := by
    rw [IntegrableOn, restrict_open_right]
    exact hneg
  have hf' : IntegrableOn f (Ioc 0 π) := by
    rw [IntegrableOn, restrict_open_right]
    exact hf
  refine ⟨integrableOn_union.mpr ⟨hneg', hf'⟩, ?_⟩
  rw [setIntegral_union (Ioc_disjoint_Ioc.mpr (by simp [pi_pos.le])) measurableSet_Ioc hneg' hf',
    restrict_open_right, restrict_open_right]
  have h := reflect_half.integral_comp
    ((MeasurableEquiv.neg ℝ).measurableEmbedding) f
  rw [← integral_congr_ae he, h, two_mul]

private theorem eval_tail_eq {A T : HardyFn} {j : ℕ}
    (hT : T.coeff = (fun k => if k = 0 then 0 else A.coeff (j + k))) {z : ℂ} (hz : ‖z‖ < 1) :
    z ^ j * T.eval z = A.eval z - ∑ p ∈ Finset.range (j + 1), (A.coeff p : ℂ) * z ^ p := by
  have h1 := (summable_norm_iff.mp
    (Hardy.summable_norm_coeff_mul_pow T.summable_sq hz)).sum_add_tsum_nat_add 1
  have h2 := (summable_norm_iff.mp
    (Hardy.summable_norm_coeff_mul_pow A.summable_sq hz)).sum_add_tsum_nat_add (j + 1)
  simp only [Finset.range_one, Finset.sum_singleton, hT, ↓reduceIte, ofReal_zero, zero_mul,
    zero_add, Nat.add_eq_zero_iff, one_ne_zero, and_false] at h1
  rw [HardyFn.eval, HardyFn.eval, hT, ← h1, ← h2, add_sub_cancel_left, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [show j + (k + 1) = k + (j + 1) by omega, pow_add z k (j + 1)]
  simp only [pow_add, pow_one]
  ring

private theorem exists_tail (A : HardyFn) (j : ℕ) :
    ∃ T : HardyFn, T.coeff = (fun k => if k = 0 then 0 else A.coeff (j + k)) ∧
      T.boundary =ᵐ[volume.restrict (Ioc (-π) π)] tailBoundary A.coeff A.boundary j := by
  have hs : Summable fun k => (if k = 0 then 0 else A.coeff (j + k)) ^ 2 := by
    have h := (summable_nat_add_iff j).mpr A.summable_sq
    exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => by
      by_cases hk : k = 0 <;> simp [hk, Nat.add_comm j k, sq_nonneg]) h
  obtain ⟨T, hT⟩ := HardyFn.exists_of_summable hs
  refine ⟨T, hT, ?_⟩
  obtain ⟨s, hs, hsl, hA⟩ := A.exists_seq_tendsto_ae_dilate (r₀ := 0) one_pos
  obtain ⟨n, hn, hTa⟩ := (T.tendstoInMeasure_dilate.comp hsl).exists_seq_tendsto_ae
  filter_upwards [hA, hTa] with θ ha ht
  have hrad : Tendsto (fun i => (s (n i) : ℂ) * circlePoint θ) atTop (𝓝 (circlePoint θ)) := by
    simpa using ((Complex.continuous_ofReal.tendsto 1).comp
      (((hsl.comp hn.tendsto_atTop).mono_right nhdsWithin_le_nhds))).mul_const (circlePoint θ)
  have he : circlePoint θ ^ j * T.boundary θ =
      A.boundary θ - ∑ p ∈ Finset.range (j + 1), (A.coeff p : ℂ) * circlePoint θ ^ p := by
    refine tendsto_nhds_unique (((hrad.pow j).mul ht).congr fun i => eval_tail_eq hT ?_)
      ((ha.comp hn.tendsto_atTop).sub (tendsto_finsetSum _ fun p _ =>
        (hrad.pow p).const_mul (A.coeff p : ℂ)))
    rw [norm_mul, norm_circlePoint, mul_one, Complex.norm_real, Real.norm_of_nonneg (hs _).2.1.le]
    exact (hs _).2.2
  show T.boundary θ = tailBoundary A.coeff A.boundary j θ
  rw [tailBoundary, ← he, ← mul_assoc]
  have hc : circlePoint (-(j * θ)) * circlePoint θ ^ j = 1 := by
    rw [Extraction.circlePoint_pow]
    simp only [circlePoint, ← Complex.exp_add]
    rw [show (↑(-(↑j * θ)) * I : ℂ) + (↑(↑j * θ) * I) = 0 by push_cast; ring, Complex.exp_zero]
  rw [hc, one_mul]

private theorem tailBoundary_step (a : ℕ → ℝ) (bd : ℝ → ℂ) (j : ℕ) (θ : ℝ) :
    tailBoundary a bd j θ = circlePoint θ * ((a (j + 1) : ℂ) + tailBoundary a bd (j + 1) θ) := by
  rw [tailBoundary, tailBoundary, Finset.sum_range_succ _ (j + 1), mul_add, ← mul_assoc]
  have h₁ : circlePoint θ * circlePoint (-((j + 1 : ℕ) * θ)) = circlePoint (-(j * θ)) := by
    simp only [circlePoint, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h₂ : circlePoint (-(j * θ)) * circlePoint θ ^ (j + 1) = circlePoint θ := by
    rw [Extraction.circlePoint_pow]
    simp only [circlePoint, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h₁]
  linear_combination (a (j + 1) : ℂ) * h₂

private theorem sin_sq_mul_norm_tail_le (a : ℕ → ℝ) (bd : ℝ → ℂ) (j : ℕ) (θ : ℝ) :
    Real.sin θ ^ 2 * ‖tailBoundary a bd (j + 1) θ‖ ^ 2 ≤
      3 * (tailBoundary a bd j θ).im ^ 2 +
      4 * (tailBoundary a bd (j + 1) θ).im ^ 2 + 3 * Real.sin θ ^ 2 * a (j + 1) ^ 2 := by
  set f := tailBoundary a bd (j + 1) θ
  have h : (tailBoundary a bd j θ).im =
      Real.cos θ * f.im + Real.sin θ * (a (j + 1) + f.re) := by
    rw [tailBoundary_step, Complex.mul_im]
    simp [circlePoint, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, f]
  have hcos : Real.cos θ ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.sin θ)]
  have hsin : Real.sin θ ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.cos θ)]
  have hu : Real.sin θ * f.re =
      (tailBoundary a bd j θ).im - Real.cos θ * f.im - Real.sin θ * a (j + 1) := by
    rw [h]
    ring
  rw [Complex.sq_norm, Complex.normSq_apply]
  calc _ = (Real.sin θ * f.re) ^ 2 + Real.sin θ ^ 2 * f.im ^ 2 := by ring
    _ ≤ _ := by
      rw [hu]
      let x := (tailBoundary a bd j θ).im
      let y := Real.cos θ * f.im
      let z := Real.sin θ * a (j + 1)
      have h1 : (x - y - z) ^ 2 ≤ 3 * x ^ 2 + 3 * y ^ 2 + 3 * z ^ 2 := by
        nlinarith [sq_nonneg (x + y), sq_nonneg (x + z), sq_nonneg (y - z)]
      have h2 : y ^ 2 ≤ f.im ^ 2 := by
        rw [show y ^ 2 = Real.cos θ ^ 2 * f.im ^ 2 by simp [y, mul_pow] ]
        exact mul_le_of_le_one_left (sq_nonneg _) hcos
      have h3 := mul_le_of_le_one_left (sq_nonneg f.im) hsin
      have h4 : z ^ 2 = Real.sin θ ^ 2 * a (j + 1) ^ 2 := by simp [z, mul_pow]
      change (x - y - z) ^ 2 + Real.sin θ ^ 2 * f.im ^ 2 ≤ 3 * x ^ 2 + 4 * f.im ^ 2 + _
      linarith

private theorem norm_tail_one_le (a : ℕ → ℝ) (bd : ℝ → ℂ) (θ : ℝ) :
    ‖tailBoundary a bd 1 θ‖ ^ 2 ≤ 2 * a 2 ^ 2 + 2 * ‖tailBoundary a bd 2 θ‖ ^ 2 := by
  rw [tailBoundary_step a bd 1, norm_mul, norm_circlePoint, one_mul]
  calc
    _ ≤ (‖(a 2 : ℂ)‖ + ‖tailBoundary a bd 2 θ‖) ^ 2 := by
      gcongr
      exact norm_add_le _ _
    _ ≤ _ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      nlinarith [sq_nonneg (|a 2| - ‖tailBoundary a bd 2 θ‖), sq_abs (a 2)]

private theorem aemeasurable_tailBoundary {μ : Measure ℝ} {a : ℕ → ℝ} {bd : ℝ → ℂ}
    (hb : AEMeasurable bd μ) (j : ℕ) : AEMeasurable (tailBoundary a bd j) μ := by
  unfold tailBoundary
  exact (Continuous.aemeasurable (by unfold circlePoint; fun_prop)).mul
    (hb.sub (Continuous.aemeasurable (by unfold circlePoint; fun_prop)))

private theorem tailBoundary_neg {a : ℕ → ℝ} {bd : ℝ → ℂ} {θ : ℝ}
    (hb : bd (-θ) = (starRingEnd ℂ) (bd θ)) (j : ℕ) :
    tailBoundary a bd j (-θ) = (starRingEnd ℂ) (tailBoundary a bd j θ) := by
  simp only [tailBoundary, map_mul, map_sub, map_sum, map_pow, Complex.conj_ofReal,
    Extraction.conj_circlePoint, hb]
  congr 2
  ring

private theorem exists_mul_tail_coeff {A : HardyFn} (hA : A.Admissible) {B : HardyFn}
    (hB : ∀ᵐ θ ∂(volume.restrict (Ioc (-π) π)), B.boundary θ * A.envFb θ = 1 - circlePoint θ ^ 2) :
    ∃ T h : ℕ → HardyFn,
      (∀ j, (T j).coeff = fun k => if k = 0 then 0 else A.coeff (j + k)) ∧
      (∀ j, (T j).boundary =ᵐ[volume.restrict (Ioc (-π) π)] tailBoundary A.coeff A.boundary j) ∧
      (∀ j, 1 ≤ j → ∀ k, (h j).coeff k =
        ∑ p ∈ Finset.range (k + 1), B.coeff p * (T j).coeff (k - p)) ∧
      (∀ j, 1 ≤ j → ∀ᵐ θ ∂(volume.restrict (Ioc (-π) π)),
        (h j).boundary θ = B.boundary θ * tailBoundary A.coeff A.boundary j θ) ∧
      Summable fun j => ∑' p, (h j).coeff p ^ 2 := by
  classical
  let μ := volume.restrict (Ioo 0 π)
  let ν := volume.restrict (Ioc (-π) π)
  have hsub : Ioo 0 π ⊆ Ioc (-π) π :=
    Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_left (neg_nonpos.mpr pi_pos.le))
  have hμν : μ ≤ ν := Measure.restrict_mono hsub le_rfl
  let g (j : ℕ) (θ : ℝ) := ‖B.boundary θ * tailBoundary A.coeff A.boundary j θ‖ ^ 2
  let d (j : ℕ) (θ : ℝ) := (tailBoundary A.coeff A.boundary (j + 1) θ).im ^ 2 / ‖A.envFb θ‖ ^ 2
  let D := topDensity A.coeff A.boundary
  let b (θ : ℝ) := ‖B.boundary θ‖ ^ 2
  let C := ∑' k, A.coeff k ^ 2
  have hb : Integrable b μ :=
    ((memLp_two_iff_integrable_sq_norm B.memLp.aestronglyMeasurable).mp B.memLp).mono_measure hμν
  have hbound : Integrable (fun θ => 28 * D θ + (3 * C) * b θ) μ :=
    (hA.topEnergy_integrable.const_mul 28).add (hb.const_mul (3 * C))
  have hstate : ∀ᵐ θ ∂μ, ∀ j : ℕ, g (j + 2) θ ≤
      12 * d j θ + 16 * d (j + 1) θ + (3 * b θ) * A.coeff (j + 2) ^ 2 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hB,
      ae_restrict_mem measurableSet_Ioo] with θ hθ ht j
    have hF : A.envFb θ ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at hθ
      exact (slitPlane_ne_zero (Smoothing.one_sub_circlePoint_sq_mem_slitPlane ht)) hθ.symm
    have hn : ‖B.boundary θ‖ * ‖A.envFb θ‖ = 2 * |Real.sin θ| := by
      rw [← norm_mul, hθ, norm_one_sub_circlePoint_sq]
    have hbEq : ‖B.boundary θ‖ ^ 2 = 4 * Real.sin θ ^ 2 / ‖A.envFb θ‖ ^ 2 := by
      rw [eq_div_iff (pow_ne_zero 2 (norm_ne_zero_iff.mpr hF)), ← mul_pow, hn, mul_pow, sq_abs]
      ring
    have hh := mul_le_mul_of_nonneg_left
      (sin_sq_mul_norm_tail_le A.coeff A.boundary (j + 1) θ)
        (show 0 ≤ 4 / ‖A.envFb θ‖ ^ 2 by positivity)
    simpa only [g, d, b, norm_mul, mul_pow, hbEq] using
      (calc
        4 * Real.sin θ ^ 2 / ‖A.envFb θ‖ ^ 2 * ‖tailBoundary A.coeff A.boundary (j + 2) θ‖ ^ 2
          = (4 / ‖A.envFb θ‖ ^ 2) *
              (Real.sin θ ^ 2 * ‖tailBoundary A.coeff A.boundary (j + 2) θ‖ ^ 2) := by ring
        _ ≤ _ := hh
        _ = 12 * d j θ + 16 * d (j + 1) θ +
            (3 * (4 * Real.sin θ ^ 2 / ‖A.envFb θ‖ ^ 2)) * A.coeff (j + 2) ^ 2 := by
          simp only [d]
          ring)
  have hsum : ∀ᵐ θ ∂μ, ∀ N : ℕ, ∑ j ∈ Finset.range N, g (j + 2) θ ≤
      28 * D θ + (3 * C) * b θ := by
    filter_upwards [hstate, hA.topDensity_summable] with θ hs hd N
    have hds : Summable fun j => d j θ := hd.div_const _
    have hdD : ∑' j, d j θ = D θ := by
      simp only [d, D, topDensity, HardyFn.envFb, tsum_div_const]
    have hshift : ∀ (k : ℕ) (w : ℕ → ℝ), (∀ i, 0 ≤ w i) → Summable w →
        (∑ j ∈ Finset.range N, w (j + k)) ≤ ∑' j, w j := by
      intro k w hw hw'
      have he := Finset.sum_image (s := Finset.range N) (g := fun j => j + k) (f := w)
        (fun _ _ _ _ h => Nat.add_right_cancel h)
      rw [← he]
      exact hw'.sum_le_tsum _ fun i _ => hw i
    calc
      _ ≤ ∑ j ∈ Finset.range N, (12 * d j θ + 16 * d (j + 1) θ +
          (3 * b θ) * A.coeff (j + 2) ^ 2) := Finset.sum_le_sum fun j _ => hs j
      _ ≤ _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        have hd0 := hshift 0 (fun j => d j θ) (fun j => by dsimp only [d]; positivity) hds
        have hd1 := hshift 1 (fun j => d j θ) (fun j => by dsimp only [d]; positivity) hds
        have ha2 := hshift 2 (fun j => A.coeff j ^ 2) (fun j => sq_nonneg _) A.summable_sq
        simp only [Nat.add_zero, hdD] at hd0
        rw [hdD] at hd1
        have hb0 : 0 ≤ 3 * b θ := by dsimp [b]; positivity
        have h := mul_le_mul_of_nonneg_left ha2 hb0
        change _ ≤ 28 * D θ + (3 * ∑' k, A.coeff k ^ 2) * b θ
        linarith
  have hgpos : ∀ j, 1 ≤ j → Integrable (g j) μ := by
    have hgm (j : ℕ) : AEStronglyMeasurable (g j) μ :=
      ((B.memLp.aemeasurable.mono_measure hμν).mul
        (aemeasurable_tailBoundary (A.memLp.aemeasurable.mono_measure hμν) j)).norm
        |>.pow_const 2 |>.aestronglyMeasurable
    have hgej (j : ℕ) : Integrable (g (j + 2)) μ := by
      refine hbound.mono' (hgm _) ?_
      filter_upwards [hsum] with θ hθ
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (Finset.single_le_sum (f := fun i => g (i + 2) θ)
        (fun i _ => sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self j))).trans (hθ (j + 1))
    intro j hj
    rcases j with _ | _ | j
    · omega
    · refine ((hb.const_mul (2 * A.coeff 2 ^ 2)).add ((hgej 0).const_mul 2)).mono' (hgm _) ?_
      apply Eventually.of_forall
      intro θ
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h := mul_le_mul_of_nonneg_left (norm_tail_one_le A.coeff A.boundary θ)
        (sq_nonneg ‖B.boundary θ‖)
      simp only [g, b, norm_mul, mul_pow, Pi.add_apply, Nat.zero_add] at h ⊢
      nlinarith only [h]
    · exact hgej j
  have hgeven (j : ℕ) : ∀ᵐ θ ∂(volume.restrict (Ioo (-π) 0)), g j (-θ) = g j θ := by
    filter_upwards [ae_boundary_neg A, ae_boundary_neg B] with θ ha hb
    dsimp only [g]
    rw [hb, tailBoundary_neg ha, ← map_mul, Complex.norm_conj]
  have hg (j : ℕ) (hj : 1 ≤ j) := integrable_even_half (hgpos j hj) (hgeven j)
  have hGint : Summable fun j => ∫ θ, g (j + 2) θ ∂ν := by
    refine summable_of_sum_range_le (fun j => integral_nonneg fun θ => sq_nonneg _)
      (c := 2 * ∫ θ, (28 * D θ + (3 * C) * b θ) ∂μ) ?_
    intro N
    have hh (j : ℕ) := (hg (j + 2) (by omega)).2
    have hgi (i : ℕ) := hgpos (i + 2) (by omega)
    calc
      _ = ∑ j ∈ Finset.range N, 2 * ∫ θ, g (j + 2) θ ∂μ :=
        Finset.sum_congr rfl fun j _ => hh j
      _ = 2 * ∫ θ, (∑ j ∈ Finset.range N, g (j + 2) θ) ∂μ := by
        rw [← Finset.mul_sum, ← integral_finsetSum _ (fun i _ => hgi i)]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (integral_mono_ae (integrable_finsetSum _ fun i _ => hgi i) hbound
          (hsum.mono fun θ hθ => hθ N)) (by norm_num)
  choose T hTc hTb using exists_tail A
  have hprod (j : ℕ) (hj : 1 ≤ j) :
      MemLp (fun θ => B.boundary θ * (T j).boundary θ) 2 ν := by
    have hm := B.memLp.aestronglyMeasurable.mul (T j).memLp.aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq_norm hm).mpr ((hg j hj).1.congr ?_)
    filter_upwards [hTb j] with θ hθ
    simp only [g, Pi.mul_apply, hθ]
  have hex (j : ℕ) : ∃ H : HardyFn, (1 ≤ j → ∀ k, H.coeff k =
      ∑ p ∈ Finset.range (k + 1), B.coeff p * (T j).coeff (k - p)) ∧
      (1 ≤ j → ∀ᵐ θ ∂ν, H.boundary θ = B.boundary θ * tailBoundary A.coeff A.boundary j θ) := by
    by_cases hj : 1 ≤ j
    · obtain ⟨H, hHc, hHb⟩ := B.exists_mul (T j) (hprod j hj)
      refine ⟨H, fun _ => hHc, fun _ => ?_⟩
      filter_upwards [hHb, hTb j] with θ h1 h2
      rw [h1, h2]
    · exact ⟨B, fun h => (hj h).elim, fun h => (hj h).elim⟩
  choose h hh using hex
  refine ⟨T, h, hTc, hTb, fun j => (hh j).1, fun j => (hh j).2,
    (summable_nat_add_iff 2).mp ?_⟩
  refine (hGint.mul_left ((2 * π)⁻¹)).congr fun j => ?_
  rw [(h (j + 2)).hasSum_coeff_sq.tsum_eq, intervalIntegral.integral_of_le (by linarith [pi_pos])]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [(hh (j + 2)).2 (by omega)] with θ hθ
  simp only [g, hθ]

end Smoothing

/-- `lower_bound.md`, Lemma 11.1 (S1): for `j ≥ 1`, `B f_j ∈ H²`, and `∑_j ‖B f_j‖²_{H²} < ∞`. -/
theorem HardyFn.Admissible.exists_mul_tail {A : HardyFn} (hA : A.Admissible) {B : HardyFn}
    (hB : ∀ᵐ θ ∂(volume.restrict (Ioc (-π) π)), B.boundary θ * A.envFb θ = 1 - circlePoint θ ^ 2) :
    ∃ h : ℕ → HardyFn,
      (∀ j, 1 ≤ j → ∀ᵐ θ ∂(volume.restrict (Ioc (-π) π)),
        (h j).boundary θ = B.boundary θ * tailBoundary A.coeff A.boundary j θ) ∧
      Summable fun j => ∑' p, (h j).coeff p ^ 2 := by
  obtain ⟨_, h, _, _, _, hb, hs⟩ := Smoothing.exists_mul_tail_coeff hA hB
  exact ⟨h, hb, hs⟩

namespace Smoothing

private theorem eval_mul_of_coeff {B T H : HardyFn}
    (hH : ∀ k, H.coeff k = ∑ p ∈ Finset.range (k + 1), B.coeff p * T.coeff (k - p))
    {z : ℂ} (hz : ‖z‖ < 1) : H.eval z = B.eval z * T.eval z := by
  let f (k : ℕ) := (B.coeff k : ℂ) * z ^ k
  let g (k : ℕ) := (T.coeff k : ℂ) * z ^ k
  have hf : Summable fun k => ‖f k‖ := Hardy.summable_norm_coeff_mul_pow B.summable_sq hz
  have hg : Summable fun k => ‖g k‖ := Hardy.summable_norm_coeff_mul_pow T.summable_sq hz
  have hc := hf.of_norm.tsum_mul_tsum_eq_tsum_sum_range hg.of_norm
    (summable_mul_of_summable_norm hf hg)
  change (∑' k, (H.coeff k : ℂ) * z ^ k) = (∑' k, f k) * ∑' k, g k
  rw [hc]
  refine tsum_congr fun k => ?_
  rw [hH, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpk : p + (k - p) = k :=
    Nat.add_sub_of_le (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hp))
  rw [Complex.ofReal_mul]
  dsimp only [f, g]
  have hpw : z ^ p * z ^ (k - p) = z ^ k := by rw [← pow_add, hpk]
  linear_combination -(B.coeff p : ℂ) * (T.coeff (k - p) : ℂ) * hpw

private theorem tailBoundary_dilate_eq {A T : HardyFn} {j : ℕ}
    (hT : T.coeff = (fun k => if k = 0 then 0 else A.coeff (j + k)))
    {r : ℝ} (hr : r ∈ Ioo 0 1) (θ : ℝ) :
    tailBoundary (fun k => r ^ k * A.coeff k) (fun θ => A.eval (r * circlePoint θ)) j θ =
      (r : ℂ) ^ j * T.eval (r * circlePoint θ) := by
  have hz : ‖(r : ℂ) * circlePoint θ‖ < 1 := by
    rw [norm_mul, norm_circlePoint, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    exact hr.2
  rw [tailBoundary]
  have h : (∑ p ∈ Finset.range (j + 1), (↑(r ^ p * A.coeff p) : ℂ) * circlePoint θ ^ p) =
      ∑ p ∈ Finset.range (j + 1), (A.coeff p : ℂ) * ((r : ℂ) * circlePoint θ) ^ p := by
    refine Finset.sum_congr rfl fun p _ => ?_
    push_cast
    rw [mul_pow]
    ring
  rw [h, ← eval_tail_eq hT hz, mul_pow, ← mul_assoc, mul_left_comm]
  have hc : circlePoint (-(j * θ)) * circlePoint θ ^ j = 1 := by
    rw [Extraction.circlePoint_pow]
    simp only [circlePoint, ← Complex.exp_add]
    rw [show (↑(-(↑j * θ)) * I : ℂ) + (↑(↑j * θ) * I) = 0 by push_cast; ring, Complex.exp_zero]
  rw [hc, mul_one]

private theorem integral_norm_eval_dilate_sq_le (H : HardyFn) {r : ℝ} (hr : r ∈ Ioo 0 1) :
    ∫ θ in Ioc (-π) π, ‖H.eval (r * circlePoint θ)‖ ^ 2 ≤
      2 * π * ∑' k, H.coeff k ^ 2 := by
  let c (k : ℕ) : ℂ := (H.coeff k : ℂ) * (r : ℂ) ^ k
  have hcs : Summable fun k => ‖c k‖ := by
    have h := Hardy.summable_norm_coeff_mul_pow H.summable_sq (z := (r : ℂ))
      (by simpa [Complex.norm_real, Real.norm_of_nonneg hr.1.le] using hr.2)
    exact h
  have heval : (fun θ => H.eval (r * circlePoint θ)) =
      (fun θ => ∑' k, c k * circlePoint θ ^ k) := by
    funext θ
    rw [HardyFn.eval]
    refine tsum_congr fun k => ?_
    rw [mul_pow, mul_assoc]
  have hp := Hardy.hasSum_sq_of_fourierCoeffOn (H.memLp_dilate hr.1.le hr.2) (b := c)
    (fun k => by rw [heval, Hardy.fourierCoeffOn_tsum_mul_circlePoint_pow hcs])
  have h := hp.summable.tsum_le_tsum (g := fun k => H.coeff k ^ 2) (fun k => ?_) H.summable_sq
  · rw [hp.tsum_eq, intervalIntegral.integral_of_le (neg_le_self pi_pos.le)] at h
    have hπ : 0 < 2 * π := by positivity
    rwa [← div_eq_inv_mul, div_le_iff₀ hπ, mul_comm] at h
  · simp only [c, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
      Real.norm_eq_abs, mul_pow, sq_abs]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (pow_nonneg hr.1.le _)
      (pow_le_one₀ hr.1.le hr.2.le))

/-- The cutoff weight divided by the nonvanishing reciprocal denominator on its support. -/
private noncomputable def cutoffMultiplier (β : ℝ → ℝ) (r θ : ℝ) : ℂ :=
  let z := (r : ℂ) * circlePoint θ
  (↑(√(β θ) * ‖sqrtOneSubSq (circlePoint θ)‖) : ℂ) / ((1 - z ^ 2) * sqrtOneSubSq z)

private theorem scale_sq_slit {r θ : ℝ} (hr : r ∈ Icc 0 1) (hθ : θ ∈ Ioo 0 π) :
    1 - ((r : ℂ) * circlePoint θ) ^ 2 ∈ slitPlane := by
  have h := re_one_sub_circlePoint_sq_pos hθ
  have he : (1 - ((r : ℂ) * circlePoint θ) ^ 2).re =
      (1 - r ^ 2) + r ^ 2 * (1 - circlePoint θ ^ 2).re := by
    rw [mul_pow, ← Complex.ofReal_pow, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.one_re,
      Complex.sub_re, Complex.one_re]
    ring
  refine Or.inl (he.symm ▸ ?_)
  rcases hr.2.eq_or_lt with hr' | hr'
  · simpa [hr'] using h
  · have h₁ : 0 < 1 - r ^ 2 := by nlinarith [mul_nonneg hr.1 (sub_nonneg.mpr hr.2)]
    have h₂ : 0 ≤ r ^ 2 * (1 - circlePoint θ ^ 2).re := by positivity
    linarith

private theorem continuousAt_cutoffMultiplier {β : ℝ → ℝ} (hβ : Continuous β)
    {r θ : ℝ} (hr : r ∈ Icc 0 1) (hθ : θ ∈ Ioo 0 π) :
    ContinuousAt (fun p : ℝ × ℝ => cutoffMultiplier β p.1 p.2) (r, θ) := by
  have hw : Continuous fun p : ℝ × ℝ => circlePoint p.2 :=
    Extraction.continuous_circlePoint.comp continuous_snd
  have hz : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) * circlePoint p.2 :=
    (Complex.continuous_ofReal.comp continuous_fst).mul hw
  have hnorm : ‖(r : ℂ) * circlePoint θ‖ ≤ 1 := by
    rw [norm_mul, norm_circlePoint, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.1]
    exact hr.2
  have hsc : ContinuousAt sqrtOneSubSq ((r : ℂ) * circlePoint θ) :=
    NodeData.continuousAt_one_sub_sq_cpow_half hnorm
  have hsl := scale_sq_slit hr hθ
  have hsn : sqrtOneSubSq ((r : ℂ) * circlePoint θ) ≠ 0 := by
    rw [sqrtOneSubSq, Ne, Complex.cpow_eq_zero_iff]
    exact fun h => (slitPlane_ne_zero hsl) h.1
  have hh : ContinuousAt (fun p : ℝ × ℝ => √(β p.2) * ‖sqrtOneSubSq (circlePoint p.2)‖) (r, θ) :=
    ((Real.continuous_sqrt.comp (hβ.comp continuous_snd)).continuousAt).mul
      (((continuousAt_sqrtOneSubSq_circlePoint hθ).comp (f := Prod.snd) (x := (r, θ))
        continuous_snd.continuousAt).norm)
  exact ((Complex.continuous_ofReal.continuousAt).comp hh).div
    (((continuous_const.sub (hz.pow 2)).continuousAt).mul
      (hsc.comp (f := fun p : ℝ × ℝ => (p.1 : ℂ) * circlePoint p.2) (x := (r, θ)) hz.continuousAt))
    (mul_ne_zero (slitPlane_ne_zero hsl) hsn)

private theorem cutoffMultiplier_bound {β : ℝ → ℝ} (hβ : Continuous β)
    (hβs : tsupport β ⊆ Ioo 0 π) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Icc 0 1, ∀ θ, ‖cutoffMultiplier β r θ‖ ≤ M := by
  have hc : IsCompact (Icc (0 : ℝ) 1 ×ˢ tsupport β) :=
    isCompact_Icc.prod (isCompact_Icc.of_isClosed_subset (isClosed_tsupport β)
      (hβs.trans Ioo_subset_Icc_self))
  have hcont : ContinuousOn (fun p : ℝ × ℝ => cutoffMultiplier β p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ tsupport β) := fun p hp =>
    (continuousAt_cutoffMultiplier hβ hp.1 (hβs hp.2)).continuousWithinAt
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hcont
  refine ⟨max 0 C, le_max_left _ _, fun r hr θ => ?_⟩
  by_cases hθ : θ ∈ tsupport β
  · exact (hC (r, θ) ⟨hr, hθ⟩).trans (le_max_right _ _)
  · simp [cutoffMultiplier, image_eq_zero_of_notMem_tsupport hθ]

private theorem tendsto_cutoffMultiplier {β : ℝ → ℝ} (hβ : Continuous β)
    (hβs : tsupport β ⊆ Ioo 0 π) {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 1)) (θ : ℝ) :
    Tendsto (fun n => cutoffMultiplier β (s n) θ) atTop (𝓝 (cutoffMultiplier β 1 θ)) := by
  by_cases hθ : θ ∈ tsupport β
  · exact (continuousAt_cutoffMultiplier hβ (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
      (hβs hθ)).tendsto.comp (hs.prodMk_nhds tendsto_const_nhds)
  · simp [cutoffMultiplier, image_eq_zero_of_notMem_tsupport hθ]

private noncomputable def unitPhase (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

private theorem norm_unitPhase_le_one (z : ℂ) : ‖unitPhase z‖ ≤ 1 := by
  rw [unitPhase, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  exact div_self_le_one _

private theorem tendsto_unitPhase {z : ℕ → ℂ} {w : ℂ} (hw : w ≠ 0)
    (h : Tendsto z atTop (𝓝 w)) : Tendsto (fun n => unitPhase (z n)) atTop (𝓝 (unitPhase w)) := by
  exact h.div (Complex.continuous_ofReal.continuousAt.tendsto.comp h.norm)
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw))

private theorem sq_im_le_norm_sq (z : ℂ) : z.im ^ 2 ≤ ‖z‖ ^ 2 := by
  rw [← sq_abs]
  gcongr
  exact Complex.abs_im_le_norm z

private theorem memLp_weighted_im {ν : Measure ℝ} {f m : ℝ → ℂ}
    (hf : MemLp f 2 ν) (hm : AEMeasurable m ν) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ θ, ‖m θ‖ ≤ M) : MemLp (fun θ => (f θ * m θ).im) 2 ν := by
  refine (hf.const_mul (M : ℂ)).of_le
    (Complex.measurable_im.comp_aemeasurable (hf.aemeasurable.mul hm)).aestronglyMeasurable
    (Eventually.of_forall fun θ => ?_)
  rw [Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_of_nonneg hM]
  exact (Complex.abs_im_le_norm _).trans (by rw [norm_mul, mul_comm M]; gcongr; exact hb θ)

private theorem norm_toLp_sq {ν : Measure ℝ} {f : ℝ → ℝ} (hf : MemLp f 2 ν) :
    ‖hf.toLp f‖ ^ 2 = ∫ θ, f θ ^ 2 ∂ν := by
  have h0 : 0 ≤ ∫ θ, f θ ^ 2 ∂ν := integral_nonneg fun θ => sq_nonneg _
  rw [Lp.norm_toLp, hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg h0 _), show (2 : ℝ)⁻¹ = 1 / 2 by ring,
    ← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt h0

private theorem tendsto_integral_sq_of_sub {ν : Measure ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ n, MemLp (f n) 2 ν) (hg : MemLp g 2 ν)
    (h : Tendsto (fun n => ∫ θ, (f n θ - g θ) ^ 2 ∂ν) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ θ, f n θ ^ 2 ∂ν) atTop (𝓝 (∫ θ, g θ ^ 2 ∂ν)) := by
  have ht0 := ENNReal.tendsto_ofReal
    ((Real.continuousAt_rpow_const 0 (2 : ℝ)⁻¹ (Or.inr (by norm_num))).tendsto.comp h)
  rw [Real.zero_rpow (by norm_num), ENNReal.ofReal_zero] at ht0
  have ht1 : Tendsto (fun n => eLpNorm (f n - g) 2 ν) atTop (𝓝 0) := by
    refine ht0.congr fun n => ?_
    rw [((hf n).sub hg).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
    simp [Pi.sub_apply, Real.norm_eq_abs, sq_abs]
  have ht2 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf g hg).mpr ht1
  simpa only [norm_toLp_sq] using ht2.norm.pow 2


private theorem sq_norm_add_le (z w : ℂ) : ‖z + w‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * ‖w‖ ^ 2 :=
  calc
    _ ≤ (‖z‖ + ‖w‖) ^ 2 := by gcongr; exact norm_add_le _ _
    _ ≤ _ := by nlinarith [sq_nonneg (‖z‖ - ‖w‖)]

/-- A uniformly bounded, a.e.-convergent weight preserves convergence of the squared
imaginary-part integrals under Hardy dilation. -/
private theorem tendsto_weighted_dilate_integral_sq (H : HardyFn) {s : ℕ → ℝ}
    (hs : ∀ n, s n ∈ Ioo 0 1) (hsl : Tendsto s atTop (𝓝[<] 1))
    {m : ℕ → ℝ → ℂ} {v : ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ n, AEMeasurable (m n) (volume.restrict (Ioc (-π) π)))
    (hv : AEMeasurable v (volume.restrict (Ioc (-π) π)))
    (hbm : ∀ n θ, ‖m n θ‖ ≤ M) (hbv : ∀ θ, ‖v θ‖ ≤ M)
    (hml : ∀ᵐ θ ∂(volume.restrict (Ioc (-π) π)), Tendsto (fun n => m n θ) atTop (𝓝 (v θ))) :
    Tendsto (fun n => ∫ θ in Ioc (-π) π, (H.eval (s n * circlePoint θ) * m n θ).im ^ 2) atTop
      (𝓝 (∫ θ in Ioc (-π) π, (H.boundary θ * v θ).im ^ 2)) := by
  let ν := volume.restrict (Ioc (-π) π)
  let f (n : ℕ) (θ : ℝ) := (H.eval (s n * circlePoint θ) * m n θ).im
  let g (θ : ℝ) := (H.boundary θ * v θ).im
  have hx (n : ℕ) := H.memLp_dilate (hs n).1.le (hs n).2
  have hf (n : ℕ) : MemLp (f n) 2 ν := memLp_weighted_im (hx n) (hm n) hM (hbm n)
  have hg : MemLp g 2 ν := memLp_weighted_im H.memLp hv hM hbv
  refine tendsto_integral_sq_of_sub hf hg ?_
  let Δ (n : ℕ) (θ : ℝ) := ‖H.eval (s n * circlePoint θ) - H.boundary θ‖ ^ 2
  let E (n : ℕ) (θ : ℝ) := ‖H.boundary θ * (m n θ - v θ)‖ ^ 2
  have hbound (n : ℕ) (θ : ℝ) :
      (f n θ - g θ) ^ 2 ≤ (2 * M ^ 2) * Δ n θ + 2 * E n θ := by
    have he : H.eval (s n * circlePoint θ) * m n θ - H.boundary θ * v θ =
        (H.eval (s n * circlePoint θ) - H.boundary θ) * m n θ +
          H.boundary θ * (m n θ - v θ) := by ring
    have h₁ := sq_im_le_norm_sq (H.eval (s n * circlePoint θ) * m n θ - H.boundary θ * v θ)
    simp only [Complex.sub_im] at h₁
    rw [he] at h₁
    change (f n θ - g θ) ^ 2 ≤ _ at h₁
    refine h₁.trans ((sq_norm_add_le _ _).trans ?_)
    simp only [Δ, E, norm_mul, mul_pow]
    have h₂ : ‖m n θ‖ ^ 2 ≤ M ^ 2 := by gcongr; exact hbm n θ
    nlinarith [mul_le_mul_of_nonneg_left h₂ (sq_nonneg ‖H.eval (s n * circlePoint θ) -
      H.boundary θ‖)]
  have hEi_bound : Integrable (fun θ => (2 * M) ^ 2 * ‖H.boundary θ‖ ^ 2) ν :=
    ((memLp_two_iff_integrable_sq_norm H.memLp.aestronglyMeasurable).mp H.memLp).const_mul _
  have hEb (n : ℕ) (θ : ℝ) : ‖E n θ‖ ≤ (2 * M) ^ 2 * ‖H.boundary θ‖ ^ 2 := by
    have hb : ‖m n θ - v θ‖ ≤ 2 * M :=
      (norm_sub_le _ _).trans (by linarith [hbm n θ, hbv θ])
    simp only [E, Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
    rw [mul_comm]
    gcongr
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hb 2
  have hEi (n : ℕ) : Integrable (E n) ν :=
    hEi_bound.mono'
      ((H.memLp.aemeasurable.mul ((hm n).sub hv)).norm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall (hEb n))
  have hEt : Tendsto (fun n => ∫ θ, E n θ ∂ν) atTop (𝓝 0) := by
    have ht : ∀ᵐ θ ∂ν, Tendsto (fun n => E n θ) atTop (𝓝 0) := by
      filter_upwards [hml] with θ hθ
      simpa [E] using (((hθ.sub_const (v θ)).const_mul (H.boundary θ)).norm.pow 2)
    simpa using tendsto_integral_of_dominated_convergence _ (fun n => (hEi n).aestronglyMeasurable)
      hEi_bound (fun n => Eventually.of_forall (hEb n)) ht
  have hΔt : Tendsto (fun n => ∫ θ, Δ n θ ∂ν) atTop (𝓝 0) := by
    have ht := H.tendsto_dilate.comp hsl
    simpa only [Function.comp_def, intervalIntegral.integral_of_le (neg_le_self pi_pos.le)] using ht
  have hlim : Tendsto (fun n => (2 * M ^ 2) * (∫ θ, Δ n θ ∂ν) + 2 * (∫ θ, E n θ ∂ν))
      atTop (𝓝 0) := by simpa using (hΔt.const_mul (2 * M ^ 2)).add (hEt.const_mul 2)
  refine squeeze_zero (fun n => integral_nonneg fun θ => sq_nonneg _) (fun n => ?_) hlim
  have hΔi : Integrable (Δ n) ν :=
    (memLp_two_iff_integrable_sq_norm ((hx n).sub H.memLp).aestronglyMeasurable).mp
      ((hx n).sub H.memLp)
  have hfi : Integrable (fun θ => (f n θ - g θ) ^ 2) ν := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm ((hf n).sub hg).aestronglyMeasurable).mp ((hf n).sub hg)
  have h := integral_mono (μ := ν) hfi ((hΔi.const_mul (2 * M ^ 2)).add ((hEi n).const_mul 2))
    (hbound n)
  simp only [Pi.add_apply] at h
  rw [integral_add (hΔi.const_mul (2 * M ^ 2)) ((hEi n).const_mul 2), integral_const_mul,
    integral_const_mul] at h
  exact h


private theorem weighted_im_sq_eq {b q : ℝ} (hb : 0 ≤ b) {u w a B T d H : ℂ}
    (hu : u ≠ 0) (hw : w ≠ 0) (ha : a ≠ 0) (hd : d ≠ 0)
    (hB : B * (a / u) = d) (hH : H = B * T) :
    (H * ((q : ℂ) * ((↑(√b * ‖w‖) : ℂ) / (d * u)) * unitPhase a)).im ^ 2 =
      b * (((q : ℂ) * T).im ^ 2 / ‖a / w‖ ^ 2) := by
  have hBA : B * a = d * u := by
    rw [← hB, ← mul_div_assoc, div_mul_cancel₀ _ hu]
  have hBn : B ≠ 0 := by
    intro h
    rw [h, zero_mul] at hBA
    exact (mul_ne_zero hd hu) hBA.symm
  have hn : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha)
  have hAlg : H * ((q : ℂ) * ((↑(√b * ‖w‖) : ℂ) / (d * u)) * unitPhase a) =
      (↑(√b * ‖w‖ / ‖a‖) : ℂ) * ((q : ℂ) * T) := by
    rw [hH, ← hBA, unitPhase]
    push_cast
    field_simp
  rw [hAlg, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    mul_pow, div_pow, mul_pow, Real.sq_sqrt hb, norm_div, div_pow]
  field_simp [norm_ne_zero_iff.mpr ha, norm_ne_zero_iff.mpr hw]

private theorem measurable_cutoffMultiplier {β : ℝ → ℝ} (hβ : Continuous β) (r : ℝ) :
    Measurable (cutoffMultiplier β r) := by
  unfold cutoffMultiplier sqrtOneSubSq circlePoint
  fun_prop

private theorem sq_weighted_im_le (z a : ℂ) {M : ℝ} (hM : ‖a‖ ≤ M) :
    (z * a).im ^ 2 ≤ M ^ 2 * ‖z‖ ^ 2 := by
  refine (sq_im_le_norm_sq _).trans ?_
  rw [norm_mul, mul_pow, mul_comm]
  gcongr

set_option maxHeartbeats 500000 in
private theorem tendsto_integral_dilate_topDensity_seq {A : HardyFn} (hA : A.Admissible)
    {β : ℝ → ℝ} (hβ : Continuous β) (hβs : tsupport β ⊆ Ioo 0 π) (hβ0 : 0 ≤ β)
    {s : ℕ → ℝ} (hs : ∀ n, s n ∈ Ioo 0 1) (hsl : Tendsto s atTop (𝓝[<] 1))
    (hsae : ∀ᵐ θ ∂(volume.restrict (Ioc (-π) π)),
      Tendsto (fun n => A.eval (s n * circlePoint θ)) atTop (𝓝 (A.boundary θ))) :
    Tendsto (fun n : ℕ => ∫ θ in (0 : ℝ)..π, β θ *
        topDensity (fun k => s n ^ k * A.coeff k) (fun θ => A.eval (s n * circlePoint θ)) θ)
      atTop (𝓝 (∫ θ in (0 : ℝ)..π, β θ * topDensity A.coeff A.boundary θ)) := by
  obtain ⟨B, hBe, hBb⟩ := hA.recip
  obtain ⟨T, H, hTc, _, hHc, hHb, hHs⟩ := exists_mul_tail_coeff hA hBb
  obtain ⟨M, hM, hMb⟩ := cutoffMultiplier_bound hβ hβs
  let ν := volume.restrict (Ioc (-π) π)
  let x (n : ℕ) (θ : ℝ) : ℂ := (s n : ℂ) * circlePoint θ
  let m (n j : ℕ) (θ : ℝ) :=
    ((s n ^ (j + 1) : ℝ) : ℂ) * cutoffMultiplier β (s n) θ * unitPhase (A.eval (x n θ))
  let v (θ : ℝ) := cutoffMultiplier β 1 θ * unitPhase (A.boundary θ)
  have hx (n : ℕ) (θ : ℝ) : ‖x n θ‖ < 1 := by
    dsimp only [x]
    rw [norm_mul, norm_circlePoint, mul_one, Complex.norm_real, Real.norm_of_nonneg (hs n).1.le]
    exact (hs n).2
  have hm (n j : ℕ) : AEMeasurable (m n j) ν := by
    have hC := (continuous_eval_dilate A ⟨(hs n).1.le, (hs n).2⟩).measurable
    exact ((measurable_const.mul (measurable_cutoffMultiplier hβ _)).mul
      (hC.div (Complex.measurable_ofReal.comp hC.norm))).aemeasurable
  have hv : AEMeasurable v ν := (measurable_cutoffMultiplier hβ 1).aemeasurable.mul
    (A.memLp.aemeasurable.div (Complex.measurable_ofReal.comp_aemeasurable
      A.memLp.aemeasurable.norm))
  have hbm (n j : ℕ) (θ : ℝ) : ‖m n j θ‖ ≤ M := by
    dsimp only [m]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (hs n).1.le _)]
    apply (mul_le_of_le_one_right (mul_nonneg (pow_nonneg (hs n).1.le (j + 1)) (norm_nonneg _))
      (norm_unitPhase_le_one _)).trans
    calc
      _ ≤ ‖cutoffMultiplier β (s n) θ‖ := mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ (hs n).1.le (hs n).2.le)
      _ ≤ M := hMb _ ⟨(hs n).1.le, (hs n).2.le⟩ θ
  have hbv (θ : ℝ) : ‖v θ‖ ≤ M := by
    dsimp only [v]
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_unitPhase_le_one _)).trans
      (hMb 1 (by simp) θ)
  have hmta (j : ℕ) : ∀ᵐ θ ∂ν, Tendsto (fun n => m n j θ) atTop (𝓝 (v θ)) := by
    have hs' := hsl.mono_right nhdsWithin_le_nhds
    have hpow := Complex.continuous_ofReal.continuousAt.tendsto.comp (hs'.pow (j + 1))
    filter_upwards [hsae, hA.boundary_ne_zero] with θ hθ hθ0
    simpa [m, v, x] using
      (hpow.mul (tendsto_cutoffMultiplier hβ hβs hs' θ)).mul (tendsto_unitPhase hθ0 hθ)
  let X (n j : ℕ) (θ : ℝ) := ((H (j + 1)).eval (x n θ) * m n j θ).im ^ 2
  let Y (j : ℕ) (θ : ℝ) := ((H (j + 1)).boundary θ * v θ).im ^ 2
  have hX (n j : ℕ) : Integrable (X n j) ν := by
    have h := memLp_weighted_im ((H (j + 1)).memLp_dilate (hs n).1.le (hs n).2)
      (hm n j) hM (hbm n j)
    simpa only [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  have hY (j : ℕ) : Integrable (Y j) ν := by
    have h := memLp_weighted_im (H (j + 1)).memLp hv hM hbv
    simpa only [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  let C (j : ℕ) := M ^ 2 * (2 * π * ∑' k, (H (j + 1)).coeff k ^ 2)
  have hC : Summable C := (((summable_nat_add_iff 1).mpr hHs).mul_left (2 * π)).mul_left _
  have hXi (n j : ℕ) : (∫ θ, X n j θ ∂ν) ≤ C j := by
    have h := (H (j + 1)).memLp_dilate (hs n).1.le (hs n).2
    have hi := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
    calc
      _ ≤ ∫ θ, M ^ 2 * ‖(H (j + 1)).eval (x n θ)‖ ^ 2 ∂ν :=
        integral_mono (hX n j) (hi.const_mul _) (fun θ => sq_weighted_im_le _ _ (hbm n j θ))
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (integral_norm_eval_dilate_sq_le _ (hs n)) (sq_nonneg _)
  have hYi (j : ℕ) : (∫ θ, Y j θ ∂ν) ≤ C j := by
    have h := (H (j + 1)).memLp
    have hi := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
    have hparseval := (H (j + 1)).hasSum_coeff_sq.tsum_eq
    rw [intervalIntegral.integral_of_le (neg_le_self pi_pos.le)] at hparseval
    have he : (2 * π) * ∑' k, (H (j + 1)).coeff k ^ 2 = ∫ θ, ‖(H (j + 1)).boundary θ‖ ^ 2 ∂ν := by
      rw [hparseval, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    calc
      _ ≤ ∫ θ, M ^ 2 * ‖(H (j + 1)).boundary θ‖ ^ 2 ∂ν :=
        integral_mono (hY j) (hi.const_mul _) (fun θ => sq_weighted_im_le _ _ (hbv θ))
      _ = _ := by dsimp only [C]; rw [integral_const_mul, he]
  -- The same summable coefficient bound applies to all radii and to the limit.
  have hconv : Tendsto (fun n => ∑' j, ∫ θ, X n j θ ∂ν) atTop
      (𝓝 (∑' j, ∫ θ, Y j θ ∂ν)) := by
    refine tendsto_tsum_of_dominated_convergence hC (fun j => ?_)
      (Eventually.of_forall fun n j => ?_)
    · exact tendsto_weighted_dilate_integral_sq (H (j + 1)) hs hsl hM (fun n => hm n j) hv
        (fun n => hbm n j) hbv (hmta j)
    · rw [Real.norm_of_nonneg (integral_nonneg fun θ => sq_nonneg _)]
      exact hXi n j
  have hint_eq (f : ℝ → ℝ) :
      ∫ θ, β θ * f θ ∂ν = ∫ θ in (0 : ℝ)..π, β θ * f θ := by
    rw [intervalIntegral.integral_of_le pi_pos.le]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
      (Ioc_subset_Ioc_left (neg_nonpos.mpr pi_pos.le)) (fun θ hθ => ?_)
    have hβθ := image_eq_zero_of_notMem_tsupport (f := β)
      (fun ht => hθ.2 (Ioo_subset_Ioc_self (hβs ht)))
    rw [hβθ, zero_mul]
  have hL (n : ℕ) : (∑' j, ∫ θ, X n j θ ∂ν) = ∫ θ in (0 : ℝ)..π, β θ *
      topDensity (fun k => s n ^ k * A.coeff k) (fun θ => A.eval (x n θ)) θ := by
    have hint : Summable fun j => ∫ θ, ‖X n j θ‖ ∂ν := by
      simp only [X, Real.norm_of_nonneg (sq_nonneg _)]
      exact Summable.of_nonneg_of_le (fun j => integral_nonneg fun θ => sq_nonneg _) (hXi n) hC
    rw [integral_tsum_of_summable_integral_norm (hX n) hint, ← hint_eq]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro θ
    by_cases hθ : θ ∈ tsupport β
    · have hθ' := hβs hθ
      have heq (j : ℕ) : X n j θ = β θ *
          ((tailBoundary (fun k => s n ^ k * A.coeff k) (fun θ => A.eval (x n θ))
            (j + 1) θ).im ^ 2 /
          ‖A.eval (x n θ) / sqrtOneSubSq (circlePoint θ)‖ ^ 2) := by
        have hH := eval_mul_of_coeff (hHc (j + 1) (by omega)) (hx n θ)
        have hD :
            tailBoundary (fun k => s n ^ k * A.coeff k) (fun θ => A.eval (x n θ)) (j + 1) θ =
              (↑(s n ^ (j + 1)) : ℂ) * (T (j + 1)).eval (x n θ) := by
          rw [Complex.ofReal_pow]
          exact tailBoundary_dilate_eq (hTc (j + 1)) (hs n) θ
        have h := weighted_im_sq_eq (q := s n ^ (j + 1)) (u := sqrtOneSubSq (x n θ))
          (w := sqrtOneSubSq (circlePoint θ)) (a := A.eval (x n θ)) (B := B.eval (x n θ))
          (T := (T (j + 1)).eval (x n θ)) (d := 1 - (x n θ) ^ 2) (H := (H (j + 1)).eval (x n θ))
          (hβ0 θ) (Extraction.sqrtOneSubSq_ne_zero (hx n θ))
          (sqrtOneSubSq_circlePoint_ne_zero hθ') (hA.eval_ne_zero _ (hx n θ))
          (slitPlane_ne_zero (scale_sq_slit (Ioo_subset_Icc_self (hs n)) hθ')) (hBe _ (hx n θ)) hH
        rw [hD]
        exact h
      simp_rw [heq, tsum_mul_left, tsum_div_const, topDensity]
    · simp [X, m, cutoffMultiplier, image_eq_zero_of_notMem_tsupport hθ]
  have hR : (∑' j, ∫ θ, Y j θ ∂ν) =
      ∫ θ in (0 : ℝ)..π, β θ * topDensity A.coeff A.boundary θ := by
    have hint : Summable fun j => ∫ θ, ‖Y j θ‖ ∂ν := by
      simp only [Y, Real.norm_of_nonneg (sq_nonneg _)]
      exact Summable.of_nonneg_of_le (fun j => integral_nonneg fun θ => sq_nonneg _) hYi hC
    rw [integral_tsum_of_summable_integral_norm hY hint, ← hint_eq]
    apply integral_congr_ae
    have hh := eventually_countable_forall.mpr (fun j => hHb (j + 1) (by omega))
    filter_upwards [hBb, hA.boundary_ne_zero, hh] with θ hθ hAθ hHθ
    by_cases hβθ : θ ∈ tsupport β
    · have hθ' := hβs hβθ
      have hw := sqrtOneSubSq_circlePoint_ne_zero hθ'
      have heq (j : ℕ) : Y j θ = β θ * ((tailBoundary A.coeff A.boundary (j + 1) θ).im ^ 2 /
          ‖A.envFb θ‖ ^ 2) := by
        have h := weighted_im_sq_eq (q := 1) (w := sqrtOneSubSq (circlePoint θ))
          (hβ0 θ) hw hw hAθ
          (slitPlane_ne_zero (Smoothing.one_sub_circlePoint_sq_mem_slitPlane hθ')) hθ (hHθ j)
        simpa only [Y, v, cutoffMultiplier, HardyFn.envFb, Complex.ofReal_one, one_mul] using h
      simp_rw [heq, tsum_mul_left, tsum_div_const, topDensity, HardyFn.envFb]
    · simp [Y, v, cutoffMultiplier, image_eq_zero_of_notMem_tsupport hβθ]
  rw [hR] at hconv
  exact hconv.congr hL

end Smoothing

/-- `lower_bound.md`, Lemma 11.2 (S2): for continuous `β ≥ 0` with support in `(0, π)`, the energy
density of the dilation `A(rz)` (coefficients `r^k a_k`, boundary function `A(r e^{iθ})`),
integrated against `β`, converges as `r ↑ 1` to that of `A`. -/
theorem HardyFn.Admissible.tendsto_integral_dilate_topDensity {A : HardyFn} (hA : A.Admissible)
    {β : ℝ → ℝ} (hβ : Continuous β) (hβs : tsupport β ⊆ Ioo 0 π) (hβ0 : 0 ≤ β) :
    Tendsto (fun r : ℝ => ∫ θ in (0 : ℝ)..π, β θ *
        topDensity (fun k => r ^ k * A.coeff k) (fun θ => A.eval (r * circlePoint θ)) θ)
      (𝓝[<] 1) (𝓝 (∫ θ in (0 : ℝ)..π, β θ * topDensity A.coeff A.boundary θ)) := by
  refine tendsto_of_subseq_tendsto fun r hr => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hr.eventually (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)))
  have ht : Tendsto (fun n => r (n + N)) atTop (𝓝[<] 1) := hr.comp (tendsto_add_atTop_nat N)
  obtain ⟨n, hn, hae⟩ := (A.tendstoInMeasure_dilate.comp ht).exists_seq_tendsto_ae
  refine ⟨fun k => n k + N, Smoothing.tendsto_integral_dilate_topDensity_seq hA hβ hβs hβ0
    (fun k => hN (n k + N) (by omega)) (ht.comp hn.tendsto_atTop) hae⟩

namespace Smoothing

open scoped ComplexConjugate


private theorem summable_supported_range {E : Type*} [NormedAddCommGroup E]
    (f : ℕ → E) (n : ℕ) : Summable fun j => if j < n then f j else 0 := by
  exact summable_of_ne_finset_zero (s := Finset.range n)
    (fun j hj => ite_eq_right (by simpa using hj))

private theorem tsum_supported_range {E : Type*} [NormedAddCommGroup E]
    (f : ℕ → E) (n : ℕ) :
    (∑' j, if j < n then f j else 0) = ∑ j ∈ Finset.range n, f j := by
  rw [tsum_eq_sum (s := Finset.range n) (fun j hj => ite_eq_right (by simpa using hj))]
  exact Finset.sum_congr rfl fun j hj => ite_eq_left (Finset.mem_range.mp hj)

private theorem summable_pairs_succ {a : ℕ → ℝ}
    (h₀ : Summable fun p => |a p|) (h₁ : Summable fun p : ℕ => (p : ℝ) * |a p|) :
    Summable fun pq : ℕ × ℕ =>
      ((pq.1 : ℝ) + 1) * |a pq.1| * (((pq.2 : ℝ) + 1) * |a pq.2|) := by
  have hs : Summable fun p : ℕ => ((p : ℝ) + 1) * |a p| := by
    simpa only [add_mul, one_mul] using h₁.add h₀
  exact hs.mul_of_nonneg hs (fun p => by positivity) (fun p => by positivity)

set_option maxHeartbeats 1000000 in
/-- Expand a product of tails, then sum over the indices common to both tails. -/
private theorem tsum_tails_mul {f g u : ℕ → ℂ}
    (hf : Summable fun p => ‖f p‖) (hg : Summable fun q => ‖g q‖)
    (hf₁ : Summable fun p : ℕ => (p : ℝ) * ‖f p‖) (hu : ∀ j, ‖u j‖ ≤ 1) :
    let T : ℕ → ℂ := fun j => u j * (∑' p, if j < p then f p else 0) *
        (∑' q, if j < q then g q else 0)
    Summable T ∧
      (∑' j, T j) =
        ∑' pq : ℕ × ℕ, f pq.1 * g pq.2 * (∑ j ∈ Finset.range (min pq.1 pq.2), u j) := by
  dsimp
  let K : (ℕ × ℕ) × ℕ → ℂ := fun r =>
    if r.2 < min r.1.1 r.1.2 then f r.1.1 * g r.1.2 * u r.2 else 0
  have hb : Summable fun r : (ℕ × ℕ) × ℕ =>
      if r.2 < min r.1.1 r.1.2 then ‖f r.1.1‖ * ‖g r.1.2‖ else 0 := by
    have hn (r : (ℕ × ℕ) × ℕ) :
        0 ≤ (if r.2 < min r.1.1 r.1.2 then ‖f r.1.1‖ * ‖g r.1.2‖ else 0) := by
      split <;> positivity
    refine (summable_prod_of_nonneg hn).mpr ⟨fun pq => ?_, ?_⟩
    · exact summable_supported_range (fun _ => ‖f pq.1‖ * ‖g pq.2‖) (min pq.1 pq.2)
    · simp_rw [tsum_supported_range, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun pq => ?_)
        (hf₁.mul_of_nonneg hg (fun _ => by positivity) (fun _ => by positivity))
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_left _ _) (by positivity)
  have hK : Summable K := hb.of_norm_bounded fun r => by
    dsimp [K]
    split
    · rw [norm_mul, norm_mul]
      exact mul_le_of_le_one_right (by positivity) (hu _)
    · rw [norm_zero]
  have hT : ∀ j, (∑' pq : ℕ × ℕ, K (pq, j)) =
      u j * (∑' p, if j < p then f p else 0) * (∑' q, if j < q then g q else 0) := by
    intro j
    have hf' : Summable fun p => ‖if j < p then f p else 0‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => by split <;> simp) hf
    have hg' : Summable fun q => ‖if j < q then g q else 0‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => by split <;> simp) hg
    rw [mul_assoc, tsum_mul_tsum_of_summable_norm hf' hg', ← tsum_mul_left]
    apply tsum_congr
    intro pq
    by_cases hp : j < pq.1 <;> by_cases hq : j < pq.2 <;>
      simp [K, lt_min_iff, hp, hq, mul_comm, mul_left_comm]
  refine ⟨hK.prod_symm.prod.congr hT, ?_⟩
  simp_rw [← hT]
  rw [show (∑' (j : ℕ) (pq : ℕ × ℕ), K (pq, j)) = ∑' (pq : ℕ × ℕ) (j : ℕ), K (pq, j)
      from (show Summable (Function.uncurry (fun pq j => K (pq, j))) from hK).tsum_comm]
  apply tsum_congr
  intro pq
  rw [Finset.mul_sum, ← tsum_supported_range]

/-- Split a pair of indices into the diagonal and the two strict triangles. -/
private noncomputable def pairTriangle : (ℕ ⊕ ((ℕ × ℕ) ⊕ (ℕ × ℕ))) ≃ ℕ × ℕ :=
  Equiv.ofBijective
    (Sum.elim (fun q => (q, q))
      (Sum.elim (fun p : ℕ × ℕ => (p.2 + (p.1 + 1), p.2))
        (fun p : ℕ × ℕ => (p.2, p.2 + (p.1 + 1)))))
    ⟨by
      rintro (q | (⟨k, q⟩ | ⟨k, q⟩)) (q' | (⟨k', q'⟩ | ⟨k', q'⟩)) h <;>
        simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at h <;>
        first
        | omega
        | (apply congrArg Sum.inl; omega)
        | (apply congrArg Sum.inr; apply congrArg Sum.inl; exact Prod.ext (by omega) (by omega))
        | (apply congrArg Sum.inr; apply congrArg Sum.inr; exact Prod.ext (by omega) (by omega))
    , by
      rintro ⟨p, q⟩
      rcases lt_trichotomy p q with hpq | rfl | hqp
      · exact ⟨Sum.inr (Sum.inr (q - p - 1, p)), by simp; omega⟩
      · exact ⟨Sum.inl p, rfl⟩
      · exact ⟨Sum.inr (Sum.inl (p - q - 1, q)), by simp; omega⟩⟩

private theorem tsum_pair_triangle {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : ℕ × ℕ → E} (hf : Summable f) (hsymm : ∀ p q, f (p, q) = f (q, p)) :
    (∑' pq : ℕ × ℕ, f pq) =
      (∑' q : ℕ, f (q, q)) + 2 • (∑' k : ℕ, ∑' q : ℕ, f (q + (k + 1), q)) := by
  have hs := pairTriangle.summable_iff.mpr hf
  have hdiag : Summable fun q : ℕ => f (q, q) :=
    hs.comp_injective Sum.inl_injective
  have hL : Summable fun p : ℕ × ℕ => f (p.2 + (p.1 + 1), p.2) :=
    hs.comp_injective (Sum.inr_injective.comp Sum.inl_injective)
  have hR : Summable fun p : ℕ × ℕ => f (p.2, p.2 + (p.1 + 1)) :=
    hL.congr fun p => hsymm _ _
  rw [← pairTriangle.tsum_eq f]
  let g : (ℕ × ℕ) ⊕ (ℕ × ℕ) → E := Sum.elim
    (fun p => f (p.2 + (p.1 + 1), p.2)) (fun p => f (p.2, p.2 + (p.1 + 1)))
  have hg : Summable g := Summable.sum g hL hR
  rw [tsum_congr (g := Sum.elim (fun q => f (q, q)) g)
    (by rintro (q | (p | p)) <;> rfl)]
  rw [Summable.tsum_sum (f := Sum.elim (fun q => f (q, q)) g) hdiag hg]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [Summable.tsum_sum (f := g) hL hR]
  change (∑' q, f (q, q)) + ((∑' p : ℕ × ℕ, f (p.2 + (p.1 + 1), p.2)) +
    (∑' p : ℕ × ℕ, f (p.2, p.2 + (p.1 + 1)))) = _
  rw [hL.tsum_prod, hR.tsum_prod]
  simp_rw [hsymm _ (_ + _), two_nsmul]

private theorem summable_coeff_kernel {a : ℕ → ℝ} {u : (ℕ × ℕ) → ℂ}
    (h₀ : Summable fun p => |a p|) (h₁ : Summable fun p : ℕ => (p : ℝ) * |a p|)
    (hu : ∀ p q : ℕ, ‖u (p, q)‖ ≤ (p : ℝ) + q + 1) :
    Summable fun pq : ℕ × ℕ => ((a pq.1 * a pq.2 : ℝ) : ℂ) * u pq := by
  refine (summable_pairs_succ h₀ h₁).of_norm_bounded fun ⟨p, q⟩ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  calc
    _ ≤ |a p| * |a q| * ((p : ℝ) + q + 1) :=
      mul_le_mul_of_nonneg_left (hu p q) (by positivity)
    _ ≤ |a p| * |a q| * (((p : ℝ) + 1) * ((q : ℝ) + 1)) := by
      gcongr
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) p) (Nat.cast_nonneg (α := ℝ) q)]
    _ = _ := by ring

private theorem tsum_coeff_kernel_dist {a : ℕ → ℝ} {u : ℕ → ℂ}
    (h : Summable fun pq : ℕ × ℕ => ((a pq.1 * a pq.2 : ℝ) : ℂ) * u (Nat.dist pq.1 pq.2)) :
    (∑' pq : ℕ × ℕ, ((a pq.1 * a pq.2 : ℝ) : ℂ) * u (Nat.dist pq.1 pq.2)) =
      (autocorr a 0 : ℂ) * u 0 +
        2 * ∑' k : ℕ, (autocorr a (k + 1) : ℂ) * u (k + 1) := by
  rw [tsum_pair_triangle h (by intro p q; rw [mul_comm (a p), Nat.dist_comm]), two_nsmul,
    ← two_mul]
  have hterm (k : ℕ) :
      (∑' q : ℕ, ((a (q + k) * a q : ℝ) : ℂ) * u k) = (autocorr a k : ℂ) * u k := by
    rw [tsum_mul_right, autocorr, Complex.ofReal_tsum]
  simp_rw [Nat.dist_self, show ∀ k q : ℕ, Nat.dist (q + (k + 1)) q = k + 1 by
    intro k q; rw [Nat.dist_eq_sub_of_le_right (by omega)]; omega]
  rw [show (∑' q : ℕ, ((a q * a q : ℝ) : ℂ) * u 0) =
    (autocorr a 0 : ℂ) * u 0 by simpa using hterm 0, show (∑' k : ℕ, ∑' q : ℕ,
    ((a (q + (k + 1)) * a q : ℝ) : ℂ) * u (k + 1)) =
      ∑' k : ℕ, (autocorr a (k + 1) : ℂ) * u (k + 1) from tsum_congr (fun k => hterm (k + 1))]

private theorem conj_pow_mul_pow {z : ℂ} (hz : ‖z‖ = 1) (q k : ℕ) :
    (z ^ (q + k)) * conj (z ^ q) = z ^ k := by
  rw [pow_add, mul_right_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, hz]
  simp

private theorem re_mul_conj_comm (x y : ℂ) : (x * conj y).re = (y * conj x).re := by
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private theorem re_coeff_circle_diff (a : ℕ → ℝ) {z : ℂ} (hz : ‖z‖ = 1) (p q : ℕ) :
    (((a p : ℂ) * z ^ p) * conj ((a q : ℂ) * z ^ q)).re =
      (((a p * a q : ℝ) : ℂ) * z ^ Nat.dist p q).re := by
  have step (q k : ℕ) :
      ((a (q + k) : ℂ) * z ^ (q + k)) * conj ((a q : ℂ) * z ^ q) =
        ((a (q + k) * a q : ℝ) : ℂ) * z ^ k := by
    rw [map_mul, Complex.conj_ofReal, Complex.ofReal_mul, ← conj_pow_mul_pow hz q k]
    ring
  rcases le_total q p with h | h
  · rw [show p = q + (p - q) by omega, step, Nat.dist_eq_sub_of_le_right (by omega)]
    simp
  · have hswap : (((a p : ℂ) * z ^ p) * conj ((a q : ℂ) * z ^ q)).re =
        (((a q : ℂ) * z ^ q) * conj ((a p : ℂ) * z ^ p)).re :=
      re_mul_conj_comm _ _
    rw [hswap, Nat.dist_comm, mul_comm (a p), Nat.dist_eq_sub_of_le_right h]
    conv_lhs => rw [show q = p + (q - p) by omega]
    rw [step, Nat.add_sub_of_le h]

private theorem summable_coeff_weight_geometric {a : ℕ → ℝ} {C ρ : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ : ρ < 1) (ha : ∀ p, |a p| ≤ C * ρ ^ p) (m : ℕ)
    (θ : ℝ) : Summable fun p : ℕ => (p : ℝ) ^ m * ‖(a p : ℂ) * circlePoint θ ^ p‖ := by
  simpa [norm_mul, norm_pow, norm_circlePoint, Complex.norm_real, Real.norm_eq_abs] using
    summable_geometric_bound hρ₀ hρ ha m

private theorem summable_autocorr_weight_geometric {a : ℕ → ℝ} {C ρ : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ : ρ < 1) (ha : ∀ p, |a p| ≤ C * ρ ^ p)
    (m : ℕ) (θ : ℝ) :
    Summable fun k : ℕ => (k : ℝ) ^ m * ‖(autocorr a k : ℂ) * circlePoint θ ^ k‖ :=
  summable_coeff_weight_geometric hρ₀ hρ (abs_autocorr_le hρ₀ hρ ha) m θ

private theorem two_mul_re (z : ℂ) : ((2 : ℂ) * z).re = 2 * z.re := by
  simp [Complex.mul_re]

private theorem two_mul_im (z : ℂ) : ((2 : ℂ) * z).im = 2 * z.im := by
  simp [Complex.mul_im]

set_option maxHeartbeats 800000 in
/-- The cosine expansion of the squared modulus of a power series with real coefficients. -/
theorem powerSeries_norm_sq_eq_tsum_cos {a : ℕ → ℝ} {C ρ : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ : ρ < 1) (ha : ∀ p, |a p| ≤ C * ρ ^ p) (θ : ℝ) :
    ‖powerSeries a (circlePoint θ)‖ ^ 2 = autocorr a 0 +
      2 * ∑' k : ℕ, autocorr a (k + 1) * Real.cos ((k + 1) * θ) := by
  let z := circlePoint θ
  let f : ℕ → ℂ := fun n => (a n : ℂ) * z ^ n
  have hz : ‖z‖ = 1 := norm_circlePoint θ
  have hf : Summable fun p => ‖f p‖ := by
    simpa [f, z] using summable_coeff_weight_geometric hρ₀ hρ ha 0 θ
  have hfc : Summable fun p => ‖conj (f p)‖ := hf.congr fun p => (Complex.norm_conj _).symm
  have hK : Summable fun pq : ℕ × ℕ =>
      ((a pq.1 * a pq.2 : ℝ) : ℂ) * z ^ Nat.dist pq.1 pq.2 := by
    refine summable_coeff_kernel (u := fun pq => z ^ Nat.dist pq.1 pq.2)
      (by simpa using summable_geometric_bound hρ₀ hρ ha 0)
      (by simpa using summable_geometric_bound hρ₀ hρ ha 1) ?_
    intro p q
    simp only [norm_pow, hz, one_pow]
    linarith [Nat.cast_nonneg (α := ℝ) p, Nat.cast_nonneg (α := ℝ) q]
  have hseries : Summable fun k : ℕ => (autocorr a (k + 1) : ℂ) * z ^ (k + 1) := by
    have hc : Summable fun k : ℕ => ‖(autocorr a k : ℂ) * z ^ k‖ := by
      simpa only [pow_zero, one_mul] using summable_autocorr_weight_geometric hρ₀ hρ ha 0 θ
    exact ((summable_nat_add_iff 1).mpr hc).of_norm
  have he := tsum_mul_tsum_of_summable_norm hf hfc
  have hconj : conj (∑' p, f p) = ∑' p, conj (f p) :=
    Complex.conjCLE.toContinuousLinearMap.map_tsum hf.of_norm
  rw [← hconj] at he
  have he := congrArg Complex.re he
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re,
    Complex.re_tsum (summable_mul_of_summable_norm hf hfc)] at he
  change ‖powerSeries a z‖ ^ 2 = _
  rw [show powerSeries a z = ∑' k, f k from rfl, he]
  simp_rw [show ∀ pq : ℕ × ℕ, (f pq.1 * conj (f pq.2)).re =
    (((a pq.1 * a pq.2 : ℝ) : ℂ) * z ^ Nat.dist pq.1 pq.2).re
    from fun pq => re_coeff_circle_diff a hz _ _]
  rw [← Complex.re_tsum hK, tsum_coeff_kernel_dist hK, Complex.add_re, two_mul_re,
    Complex.re_tsum hseries]
  dsimp [z]
  simp_rw [PhaseLaw.circlePoint_pow]
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero,
    circlePoint, Complex.exp_ofReal_mul_I_re, Nat.cast_add, Nat.cast_zero, Nat.cast_one,
    Real.cos_zero, mul_one]

private theorem circleSeries_tail_as_tsum {a : ℕ → ℝ} {θ : ℝ} {j : ℕ}
    (h : Summable fun p : ℕ => (a p : ℂ) * circlePoint θ ^ p) :
    tailBoundary a (fun θ => powerSeries a (circlePoint θ)) j θ =
      (circlePoint θ)⁻¹ ^ j * ∑' p, if j < p then (a p : ℂ) * circlePoint θ ^ p else 0 := by
  rw [tailBoundary, ← PhaseLaw.conj_circlePoint, ← PhaseLaw.circlePoint_pow, map_pow,
    ← Complex.inv_eq_conj (norm_circlePoint θ)]
  congr 1
  have hs : Summable fun p : ℕ => if p < j + 1 then (a p : ℂ) * circlePoint θ ^ p else 0 :=
    summable_supported_range _ _
  have ht : Summable fun p : ℕ => if j < p then (a p : ℂ) * circlePoint θ ^ p else 0 := by
    exact (h.indicator (Set.Ioi j)).congr fun p => by simp [Set.indicator_apply]
  have he (p : ℕ) :
      (a p : ℂ) * circlePoint θ ^ p =
        (if p < j + 1 then (a p : ℂ) * circlePoint θ ^ p else 0) +
        (if j < p then (a p : ℂ) * circlePoint θ ^ p else 0) := by
    by_cases hp : j < p
    · simp [hp, show ¬p < j + 1 by omega]
    · simp [hp, show p < j + 1 by omega]
  dsimp only [powerSeries]
  rw [tsum_congr he, hs.tsum_add ht, tsum_supported_range, add_sub_cancel_left]

private theorem weighted_circleSeries_geometric_sum {z : ℂ} (hz : z ≠ 0)
    (hzz : 1 - z ^ 2 ≠ 0) (m d : ℕ) :
    z ^ (2 * m + d) * (∑ j ∈ Finset.range m, (z⁻¹ ^ j) ^ 2) =
      z ^ 2 / (1 - z ^ 2) * (z ^ d - z ^ (2 * m + d)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have he : 2 * (m + 1) + d = 2 * m + d + 2 := by omega
    rw [Finset.sum_range_succ, mul_add]
    have h₁ : z ^ (2 * (m + 1) + d) * (∑ j ∈ Finset.range m, (z⁻¹ ^ j) ^ 2) =
        z ^ 2 * (z ^ (2 * m + d) * (∑ j ∈ Finset.range m, (z⁻¹ ^ j) ^ 2)) := by
      rw [he, pow_add]
      ring
    have h₂ : z ^ (2 * (m + 1) + d) * (z⁻¹ ^ m) ^ 2 = z ^ d * z ^ 2 := by
      rw [he, pow_add, pow_add _ (2 * m), mul_comm 2 m, pow_mul, inv_pow, inv_pow]
      field_simp
    rw [h₁, ih, h₂, he, pow_add]
    field_simp
    ring

private theorem circleSeries_weighted_tsum {a : ℕ → ℝ} {z : ℂ}
    (h : Summable fun p : ℕ => (p : ℂ) * ((a p : ℂ) * z ^ p)) :
    (∑' p : ℕ, (p : ℂ) * ((a p : ℂ) * z ^ p)) = z * powerSeriesDeriv a z := by
  rw [← h.sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, zero_add]
  rw [powerSeriesDeriv, ← tsum_mul_left]
  apply tsum_congr
  intro k
  push_cast
  rw [pow_succ]
  ring

private theorem circleSeries_dist_le (p q : ℕ) :
    Nat.dist p q ≤ p + q ∧ p + q = 2 * min p q + Nat.dist p q := by
  unfold Nat.dist
  omega

set_option maxHeartbeats 2500000 in
/-- Compute the unnormalized energy using the squared moduli and the squares of the tails. -/
private theorem circleSeries_tail_energy {a : ℕ → ℝ} {C ρ : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ : ρ < 1) (ha : ∀ p, |a p| ≤ C * ρ ^ p)
    {θ : ℝ} (hzz : 1 - circlePoint θ ^ 2 ≠ 0) :
    let z := circlePoint θ
    let A := powerSeries a z
    let D := z * powerSeriesDeriv a z
    let t := z ^ 2 / (1 - z ^ 2)
    (∑' j : ℕ, (tailBoundary a (fun θ => powerSeries a (circlePoint θ)) (j + 1) θ).im ^ 2) =
      ((D * conj A).re - lambdaModSq a θ / 2 -
        t.re * (‖A‖ ^ 2 - (A ^ 2).re) +
        t.im * (hilbertModSq a θ - (A ^ 2).im)) / 2 - A.im ^ 2 := by
  dsimp only
  let z := circlePoint θ
  let f : ℕ → ℂ := fun n => (a n : ℂ) * z ^ n
  let A := powerSeries a z
  let D := z * powerSeriesDeriv a z
  let T : ℕ → ℂ := fun j => tailBoundary a (fun θ => powerSeries a (circlePoint θ)) j θ
  let t := z ^ 2 / (1 - z ^ 2)
  have hz : ‖z‖ = 1 := norm_circlePoint θ
  have hzne : z ≠ 0 := by intro h; simp [h] at hz
  have hzf (n : ℕ) : ‖f n‖ = |a n| := by
    simp [f, norm_pow, hz, Complex.norm_real, Real.norm_eq_abs]
  have hf : Summable fun p => ‖f p‖ := by
    simpa [f, z] using summable_coeff_weight_geometric hρ₀ hρ ha 0 θ
  have hfw : Summable fun p : ℕ => (p : ℝ) * ‖f p‖ := by
    simpa [f, z] using summable_coeff_weight_geometric hρ₀ hρ ha 1 θ
  have ha₀ : Summable fun p => |a p| := hf.congr hzf
  have ha₁ : Summable fun p : ℕ => (p : ℝ) * |a p| := hfw.congr fun p => by rw [hzf]
  have hfc : Summable fun p => ‖conj (f p)‖ := hf.congr fun p => (Complex.norm_conj _).symm
  have hfd : Summable fun p : ℕ => ‖(p : ℂ) * f p‖ := hfw.congr fun p => by
    simp
  have hT (j : ℕ) : T j = z⁻¹ ^ j * ∑' p, if j < p then f p else 0 :=
    circleSeries_tail_as_tsum hf.of_norm
  have hconj {u : ℕ → ℂ} (hu : Summable u) :
      conj (∑' p, u p) = ∑' p, conj (u p) :=
    Complex.conjCLE.toContinuousLinearMap.map_tsum hu
  have hu (j : ℕ) : ‖(z⁻¹ ^ j) ^ 2‖ ≤ 1 := by rw [norm_pow, norm_pow, norm_inv, hz]; simp
  let P : (ℕ × ℕ) → ℝ := fun pq => (f pq.1 * conj (f pq.2)).re
  have hPsymm (p q : ℕ) : P (p, q) = P (q, p) := by
    simp [P, Complex.mul_re, mul_comm]
  have hPform (p q : ℕ) :
      P (p, q) = (((a p * a q : ℝ) : ℂ) * z ^ Nat.dist p q).re :=
    re_coeff_circle_diff a hz p q
  have hN (j : ℕ) :
      T j * conj (T j) =
        (1 : ℂ) * (∑' p, if j < p then f p else 0) *
          (∑' q, if j < q then conj (f q) else 0) := by
    rw [hT, map_mul, mul_mul_mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      norm_pow, norm_inv, hz]
    simp only [inv_one, one_pow, Complex.ofReal_one]
    have hF : Summable fun p => if j < p then f p else 0 := by
      exact (hf.of_norm.indicator (Set.Ioi j)).congr fun p => by simp [Set.indicator_apply]
    have hC : (∑' q, conj (if j < q then f q else 0)) =
        ∑' q, if j < q then conj (f q) else 0 :=
      tsum_congr fun q => by split <;> simp [*]
    simp only [hconj hF, hC, one_mul]
  obtain ⟨hNsum, hNtsum⟩ := tsum_tails_mul (u := fun _ => 1) hf hfc hfw (fun _ => by simp)
  have hNsum' : Summable fun j => T j * conj (T j) := hNsum.congr fun j => (hN j).symm
  have hNre :
      (∑' j : ℕ, ‖T j‖ ^ 2) = ∑' pq : ℕ × ℕ, ((min pq.1 pq.2 : ℕ) : ℝ) * P pq := by
    have hprod :
        Summable fun pq : ℕ × ℕ => (f pq.1 * conj (f pq.2)) *
          ((min pq.1 pq.2 : ℕ) : ℂ) := by
      refine (summable_coeff_kernel (u := fun pq =>
        z ^ pq.1 * conj (z ^ pq.2) * ((min pq.1 pq.2 : ℕ) : ℂ)) ha₀ ha₁ ?_).congr ?_
      · intro p q
        simp only [norm_mul, norm_pow, Complex.norm_conj, hz, one_pow, one_mul,
          Complex.norm_natCast]
        have hmin : ((min p q : ℕ) : ℝ) ≤ p := by exact_mod_cast min_le_left p q
        linarith [Nat.cast_nonneg (α := ℝ) q]
      · intro pq
        simp only [f, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
        ring
    have hprod_eq :
        (∑' j, T j * conj (T j)) =
          ∑' pq : ℕ × ℕ, (f pq.1 * conj (f pq.2)) * ((min pq.1 pq.2 : ℕ) : ℂ) := by
      simpa only [hN, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] using hNtsum
    have he := congrArg Complex.re hprod_eq
    rw [Complex.re_tsum hNsum', Complex.re_tsum hprod] at he
    simpa only [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re, Complex.mul_re,
      Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero, mul_comm ((min _ _ : ℕ) : ℝ),
      P] using he
  let K : (ℕ × ℕ) → ℂ := fun pq => ((a pq.1 * a pq.2 : ℝ) : ℂ)
    * z ^ Nat.dist pq.1 pq.2
  let W : (ℕ × ℕ) → ℂ := fun pq => ((a pq.1 * a pq.2 : ℝ) : ℂ)
    * ((Nat.dist pq.1 pq.2 : ℂ) * z ^ Nat.dist pq.1 pq.2)
  have hK : Summable K := summable_coeff_kernel ha₀ ha₁ (fun p q => by
    simp only [norm_pow, hz, one_pow]
    linarith [Nat.cast_nonneg (α := ℝ) p, Nat.cast_nonneg (α := ℝ) q])
  have hW : Summable W := summable_coeff_kernel ha₀ ha₁ (fun p q => by
    simp [norm_pow, hz]
    have hd : (Nat.dist p q : ℝ) ≤ p + q := by exact_mod_cast (circleSeries_dist_le p q).1
    linarith)
  let L := ∑' pq : ℕ × ℕ, K pq
  have hL_re : L.re = ‖A‖ ^ 2 := by
    have hprod := summable_mul_of_summable_norm hf hfc
    have he := tsum_mul_tsum_of_summable_norm hf hfc
    rw [← hconj hf.of_norm] at he
    have he := congrArg Complex.re he
    rw [Complex.re_tsum hprod] at he
    rw [show L.re = ∑' pq : ℕ × ℕ, (K pq).re from Complex.re_tsum hK]
    simp_rw [show ∀ pq : ℕ × ℕ, (K pq).re = P pq from fun pq => (hPform _ _).symm]
    simpa only [A, powerSeries, f, P, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_re] using he.symm
  have hL_im : L.im = hilbertModSq a θ := by
    have hseries : Summable fun k : ℕ => (autocorr a (k + 1) : ℂ) * z ^ (k + 1) := by
      have hc : Summable fun k : ℕ => ‖(autocorr a k : ℂ) * z ^ k‖ := by
        simpa only [pow_zero, one_mul] using summable_autocorr_weight_geometric hρ₀ hρ ha 0 θ
      exact ((summable_nat_add_iff 1).mpr hc).of_norm
    have he := congrArg Complex.im (tsum_coeff_kernel_dist (a := a) (u := fun k => z ^ k) hK)
    dsimp [L]
    rw [he, Complex.add_im, two_mul_im, Complex.im_tsum hseries]
    simp only [z, pow_zero, mul_one, Complex.ofReal_im, zero_add, PhaseLaw.circlePoint_pow,
      PhaseLaw.ofReal_mul_circlePoint_im, hilbertModSq, Nat.cast_add, Nat.cast_one]
  have hW_re : (∑' pq : ℕ × ℕ, W pq).re = lambdaModSq a θ := by
    have hseries : Summable fun k : ℕ =>
        (autocorr a (k + 1) : ℂ) * (((k + 1 : ℕ) : ℂ) * z ^ (k + 1)) := by
      refine ((summable_nat_add_iff 1).mpr
        (summable_autocorr_weight_geometric hρ₀ hρ ha 1 θ)).of_norm_bounded fun k => ?_
      simp only [norm_mul, Complex.norm_natCast, pow_one]
      exact le_of_eq (mul_left_comm _ _ _)
    have he := congrArg Complex.re
      (tsum_coeff_kernel_dist (a := a) (u := fun k => (k : ℂ) * z ^ k) hW)
    rw [he, Complex.add_re, two_mul_re, Complex.re_tsum hseries]
    dsimp [z]
    simp_rw [PhaseLaw.circlePoint_pow]
    simp only [lambdaModSq, Nat.cast_zero, zero_mul, mul_zero, Complex.zero_re, zero_add,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.add_im, Complex.natCast_re, Complex.natCast_im, Complex.one_re, Complex.one_im,
      sub_zero, circlePoint, Complex.exp_ofReal_mul_I_re, Nat.cast_add, Nat.cast_one]
    congr 1
    apply tsum_congr
    intro k
    ring
  have hDP : (D * conj A).re = ∑' pq : ℕ × ℕ, (pq.1 : ℝ) * P pq := by
    have he := tsum_mul_tsum_of_summable_norm hfd hfc
    rw [← hconj hf.of_norm, circleSeries_weighted_tsum (a := a) (z := z) hfd.of_norm] at he
    have he := congrArg Complex.re he
    rw [Complex.re_tsum (summable_mul_of_summable_norm hfd hfc)] at he
    simpa [P, D, A, powerSeries, f, mul_assoc, Complex.mul_re] using he
  have hsumP : Summable fun pq : ℕ × ℕ => (pq.1 : ℝ) * P pq := by
    have hs := Complex.hasSum_re (summable_mul_of_summable_norm hfd hfc).hasSum
    exact hs.summable.congr fun pq => by
      simp [P, mul_assoc, Complex.mul_re]
  have hsumW : Summable fun pq : ℕ × ℕ => (W pq).re :=
    (Complex.hasSum_re hW.hasSum).summable
  have hsumN :
      (∑' j : ℕ, ‖T j‖ ^ 2) = (D * conj A).re - lambdaModSq a θ / 2 := by
    have hw (pq : ℕ × ℕ) : (W pq).re = (Nat.dist pq.1 pq.2 : ℝ) * P pq := by
      obtain ⟨p, q⟩ := pq
      rw [hPform]
      simp [W, Complex.mul_re]
      ring
    have hsumP' : Summable fun pq : ℕ × ℕ => (pq.2 : ℝ) * P pq :=
      hsumP.prod_symm.congr fun ⟨p, q⟩ => by
        change (q : ℝ) * P (q, p) = q * P (p, q)
        rw [hPsymm q p]
    have hep : (∑' pq : ℕ × ℕ, (pq.2 : ℝ) * P pq) = ∑' pq : ℕ × ℕ, (pq.1 : ℝ) * P pq := by
      rw [← (Equiv.prodComm ℕ ℕ).tsum_eq (fun pq : ℕ × ℕ => (pq.2 : ℝ) * P pq)]
      exact tsum_congr fun ⟨p, q⟩ => by
        change (p : ℝ) * P (q, p) = p * P (p, q)
        rw [hPsymm q p]
    rw [hNre, hDP, ← hW_re, Complex.re_tsum hW]
    have he : (∑' pq : ℕ × ℕ, (pq.1 : ℝ) * P pq) =
        ((∑' pq : ℕ × ℕ, (pq.1 : ℝ) * P pq) + ∑' pq : ℕ × ℕ, (pq.2 : ℝ) * P pq) / 2 := by
      rw [hep]
      ring
    nth_rw 1 [he]
    rw [← hsumP.tsum_add hsumP', ← sub_div,
      ← (hsumP.add hsumP').tsum_sub hsumW, ← tsum_div_const]
    apply tsum_congr
    rintro ⟨p, q⟩
    rw [hw]
    have hdist : (p : ℝ) + q = 2 * ((min p q : ℕ) : ℝ) + Nat.dist p q := by
      exact_mod_cast (circleSeries_dist_le p q).2
    change ((min p q : ℕ) : ℝ) * P (p, q) =
      ((p : ℝ) * P (p, q) + (q : ℝ) * P (p, q) - (Nat.dist p q : ℝ) * P (p, q)) / 2
    linear_combination -(P (p, q) / 2) * hdist
  have hQ (j : ℕ) :
      T j ^ 2 = (z⁻¹ ^ j) ^ 2 *
          (∑' p, if j < p then f p else 0) * (∑' q, if j < q then f q else 0) := by
    rw [hT]
    ring
  obtain ⟨hQsum, hQtsum⟩ := tsum_tails_mul hf hf hfw hu
  have hQsum' : Summable fun j => T j ^ 2 := hQsum.congr fun j => (hQ j).symm
  have hsumQ : (∑' j, T j ^ 2) = t * (L - A ^ 2) := by
    rw [show (∑' j, T j ^ 2) =
      (∑' j, (z⁻¹ ^ j) ^ 2 * (∑' p, if j < p then f p else 0) *
          (∑' q, if j < q then f q else 0)) from tsum_congr hQ, hQtsum]
    have hprod : Summable fun pq : ℕ × ℕ => f pq.1 * f pq.2 :=
      summable_mul_of_summable_norm hf hf
    have hprod' : A ^ 2 = ∑' pq : ℕ × ℕ, f pq.1 * f pq.2 := by
      simpa [A, powerSeries, f, pow_two] using tsum_mul_tsum_of_summable_norm hf hf
    rw [hprod', show L = ∑' pq : ℕ × ℕ, K pq from rfl, ← hK.tsum_sub hprod, ← tsum_mul_left]
    apply tsum_congr
    rintro ⟨p, q⟩
    have hd := (circleSeries_dist_le p q).2
    simp only [t, f, K, Complex.ofReal_mul]
    simp only [mul_mul_mul_comm, ← pow_add]
    rw [mul_assoc, hd, weighted_circleSeries_geometric_sum hzne hzz]
    ring
  have hIm (j : ℕ) : (T j).im ^ 2 = (‖T j‖ ^ 2 - (T j ^ 2).re) / 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [pow_two, Complex.mul_re]
    ring
  have hNorm : Summable fun j => ‖T j‖ ^ 2 := by
    simpa only [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re] using
      (Complex.hasSum_re hNsum'.hasSum).summable
  have hRe := (Complex.hasSum_re hQsum'.hasSum).summable
  have himsum : Summable fun j => (T j).im ^ 2 :=
    ((hNorm.sub hRe).div_const 2).congr fun j => (hIm j).symm
  have hT0 : (T 0).im = A.im := by
    have hphase : circlePoint (-(↑(0 : ℕ) * θ)) = 1 := by simp [circlePoint]
    simp only [T, tailBoundary, hphase, one_mul, Nat.zero_add, Finset.sum_range_one,
      pow_zero, mul_one, Complex.sub_im, Complex.ofReal_im, sub_zero, A, z]
  have hsplit := himsum.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, hT0] at hsplit
  change (∑' j : ℕ, (T (j + 1)).im ^ 2) =
    ((D * conj A).re - lambdaModSq a θ / 2 -
      t.re * (‖A‖ ^ 2 - (A ^ 2).re) +
      t.im * (hilbertModSq a θ - (A ^ 2).im)) / 2 - A.im ^ 2
  calc
    _ = (∑' j : ℕ, (T j).im ^ 2) - A.im ^ 2 := by linarith
    _ = _ := by
      rw [tsum_congr hIm, tsum_div_const, hNorm.tsum_sub hRe, hsumN, ← Complex.re_tsum hQsum',
        hsumQ, Complex.mul_re t (L - A ^ 2), Complex.sub_re, Complex.sub_im, hL_re, hL_im]
      ring

end Smoothing

open Smoothing in
open scoped ComplexConjugate in
set_option maxHeartbeats 1000000 in
/-- `lower_bound.md`, Lemma 11.3 (S3), the cancellation identity: if `|a_p| ≤ C ρ^p` with `ρ < 1`
and `A(e^{iθ}) ≠ 0`, `θ ∈ (0, π)`, then with `w = e^{iθ}`, `F = A/(1 - w²)^{1/2}`, `p = |A|²`,

`∑_{j ≥ 1} (Im f_j(w))² / |F|² = sin θ Re(w A'/A + w²/(1 - w²)) + ½ Re(F²/|F|²)
  + (-Λp + cot θ 𝓗p) / (4 |F|²)`,

where `Re(w A'/A + w²/(1 - w²)) = Re(w F'/F)`. -/
theorem topDensity_eq_of_geometric {a : ℕ → ℝ} {C ρ : ℝ} (hρ : ρ < 1)
    (ha : ∀ p, |a p| ≤ C * ρ ^ p) {θ : ℝ} (hθ : θ ∈ Ioo 0 π)
    (hA : powerSeries a (circlePoint θ) ≠ 0) :
    topDensity a (fun θ => powerSeries a (circlePoint θ)) θ =
      Real.sin θ * (circlePoint θ * powerSeriesDeriv a (circlePoint θ) /
          powerSeries a (circlePoint θ) + circlePoint θ ^ 2 / (1 - circlePoint θ ^ 2)).re +
        (1 / 2) * ((powerSeries a (circlePoint θ) / sqrtOneSubSq (circlePoint θ)) ^ 2 /
          ((‖powerSeries a (circlePoint θ) / sqrtOneSubSq (circlePoint θ)‖ ^ 2 : ℝ) : ℂ)).re +
        (-lambdaModSq a θ + Real.cos θ / Real.sin θ * hilbertModSq a θ) /
          (4 * ‖powerSeries a (circlePoint θ) / sqrtOneSubSq (circlePoint θ)‖ ^ 2) := by
  have hρ₀ : 0 ≤ ρ := by
    by_contra! h
    have hC : 0 ≤ C := (abs_nonneg _).trans (by simpa using ha 0)
    have hCρ : 0 ≤ C * ρ := (abs_nonneg _).trans (by simpa using ha 1)
    have hC' : C = 0 := by
      by_contra! hne
      exact (not_lt_of_ge hCρ) (mul_neg_of_pos_of_neg (lt_of_le_of_ne hC hne.symm) h)
    have hzero (p : ℕ) : a p = 0 := by
      have hle : |a p| ≤ 0 := by simpa [hC'] using ha p
      exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
    exact hA (by simp [powerSeries, hzero])
  let z := circlePoint θ
  let A := powerSeries a z
  let D := z * powerSeriesDeriv a z
  let F := A / sqrtOneSubSq z
  let t := z ^ 2 / (1 - z ^ 2)
  let s := Real.sin θ
  let c := Real.cos θ
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have ht : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hzz : 1 - z ^ 2 ≠ 0 :=
    slitPlane_ne_zero (Smoothing.one_sub_circlePoint_sq_mem_slitPlane hθ)
  have hF : F ≠ 0 := div_ne_zero hA (sqrtOneSubSq_circlePoint_ne_zero hθ)
  have hz : z = (c : ℂ) + (s : ℂ) * I := PhaseLaw.circlePoint_eq_cos_add_sin θ
  have hcot : (1 + ((c / s : ℝ) : ℂ) * I) * (1 - z ^ 2) = 2 := by
    rw [hz]
    apply Complex.ext <;>
      simp [pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] <;>
      field_simp [hs.ne'] <;> nlinarith [congrArg (fun x : ℝ => s * x) ht,
        congrArg (fun x : ℝ => c * x) ht]
  have htform : t = -(1 / 2 : ℂ) + ((c / s / 2 : ℝ) : ℂ) * I := by
    apply (div_eq_iff hzz).mpr
    have he : (-(1 / 2 : ℂ) + ((c / s / 2 : ℝ) : ℂ) * I) =
        (1 + ((c / s : ℝ) : ℂ) * I) / 2 - 1 := by
      push_cast
      ring
    rw [he]
    calc
      z ^ 2 = 2 / 2 - (1 - z ^ 2) := by ring
      _ = ((1 + ((c / s : ℝ) : ℂ) * I) * (1 - z ^ 2)) / 2 -
          (1 - z ^ 2) := by rw [hcot]
      _ = _ := by ring
  have ht_re : t.re = -(1 / 2) := by
    rw [htform]
    norm_num [Complex.add_re, Complex.mul_re]
  have ht_im : t.im = c / s / 2 := by
    rw [htform]
    norm_num [Complex.add_im, Complex.mul_im]
  have hp : ‖A‖ ^ 2 = 2 * s * ‖F‖ ^ 2 := by
    have hm : ‖sqrtOneSubSq z‖ ^ 2 = 2 * s := by
      simpa [z, s, abs_of_pos (show 0 < Real.sin θ from hs)] using
        Extraction.norm_sqrtOneSubSq_circlePoint_sq θ
    rw [show ‖F‖ ^ 2 = ‖A‖ ^ 2 / ‖sqrtOneSubSq z‖ ^ 2 by
      dsimp only [F]; rw [norm_div, div_pow], hm]
    field_simp [hs.ne']
  have hphase : (A ^ 2).re - c / s * (A ^ 2).im = 2 * (F ^ 2).re := by
    have hroot : sqrtOneSubSq z ^ 2 = 1 - z ^ 2 := by
      rw [sqrtOneSubSq, ← Complex.cpow_mul_nat]
      norm_num [Complex.cpow_one]
    have hprod : (1 + ((c / s : ℝ) : ℂ) * I) * A ^ 2 = 2 * F ^ 2 := by
      dsimp only [F]
      rw [div_pow, hroot, ← hcot]
      field_simp [hzz]
    simpa [Complex.mul_re, Complex.add_re, Complex.add_im] using congrArg Complex.re hprod
  have hD : (D * conj A).re = ‖A‖ ^ 2 * (D / A).re := by
    have hprod : D * conj A = (D / A) * ((‖A‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      field_simp [show A ≠ 0 from hA]
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      mul_comm (D / A).re] using congrArg Complex.re hprod
  have hi : A.im ^ 2 = (‖A‖ ^ 2 - (A ^ 2).re) / 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [pow_two, Complex.mul_re]
    ring
  have hnum := circleSeries_tail_energy hρ₀ hρ ha hzz
  change (∑' j : ℕ, (tailBoundary a (fun θ => powerSeries a (circlePoint θ)) (j + 1) θ).im ^ 2) =
    ((D * conj A).re - lambdaModSq a θ / 2 -
      t.re * (‖A‖ ^ 2 - (A ^ 2).re) + t.im * (hilbertModSq a θ - (A ^ 2).im)) / 2 -
      A.im ^ 2 at hnum
  rw [topDensity]
  change _ / ‖F‖ ^ 2 =
    s * (D / A + t).re + (1 / 2) * (F ^ 2 / ((‖F‖ ^ 2 : ℝ) : ℂ)).re +
      (-lambdaModSq a θ + c / s * hilbertModSq a θ) / (4 * ‖F‖ ^ 2)
  rw [hnum, hD, ht_re, ht_im, hi, Complex.add_re, ht_re, Complex.div_ofReal_re, hp]
  have hn : ‖F‖ ≠ 0 := norm_ne_zero_iff.mpr hF
  have hphase' := congrArg (fun x : ℝ => x * s) hphase
  field_simp [hs.ne'] at hphase'
  field_simp [hn, hs.ne']
  nlinarith only [hphase']

namespace Smoothing

private theorem geometric_nonneg_of_powerSeries_zero_ne {a : ℕ → ℝ} {C ρ : ℝ}
    (ha : ∀ p, |a p| ≤ C * ρ ^ p) (hA : powerSeries a 0 ≠ 0) : 0 ≤ ρ := by
  have h0 : powerSeries a 0 = (a 0 : ℂ) := by
    rw [powerSeries, tsum_eq_single 0]
    · simp
    · intro n hn
      simp [zero_pow hn]
  have ha0 : a 0 ≠ 0 := fun h => hA (by simp [h0, h])
  have hC : 0 < C := (abs_pos.mpr ha0).trans_le (by simpa using ha 0)
  exact nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (by simpa using ha 1)) hC

private theorem analyticOnNhd_powerSeries {a : ℕ → ℝ} {C ρ : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ : ρ < 1) (ha : ∀ p, |a p| ≤ C * ρ ^ p) :
    AnalyticOnNhd ℂ (powerSeries a) (Metric.closedBall 0 1) := by
  let r := (ρ + 1) / 2
  have hr₀ : 0 < r := by dsimp [r]; linarith
  have hr₁ : r < 1 := by dsimp [r]; linarith
  have hρr : ρ / r < 1 := (div_lt_one hr₀).mpr (by dsimp [r]; linarith)
  let b : ℕ → ℝ := fun n => a n / r ^ n
  have hb : ∀ n, |b n| ≤ C * (ρ / r) ^ n := by
    intro n
    change |a n / r ^ n| ≤ _
    rw [abs_div, abs_of_nonneg (pow_nonneg hr₀.le n)]
    calc |a n| / r ^ n ≤ (C * ρ ^ n) / r ^ n :=
          div_le_div_of_nonneg_right (ha n) (pow_nonneg hr₀.le n)
      _ = C * (ρ / r) ^ n := (mul_div_assoc C (ρ ^ n) (r ^ n)).trans
        (congrArg (C * ·) (div_pow ρ r n).symm)
  have hbs' : Summable (fun n => b n ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_)
      (((summable_geometric_of_lt_one (sq_nonneg (ρ / r)) (by
        nlinarith [div_nonneg hρ₀ hr₀.le] : (ρ / r) ^ 2 < 1)).mul_left (C ^ 2)))
    rw [← sq_abs (b n), ← pow_mul, mul_comm 2 n, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb n) 2
  obtain ⟨A, hA⟩ := HardyFn.exists_of_summable hbs'
  have he : ∀ n, r ^ n * A.coeff n = a n := by
    intro n
    rw [show A.coeff n = b n from congrFun hA n]
    dsimp [b]
    field_simp
  simpa only [← powerSeries_dilate, he] using A.analyticOnNhd_dilate hr₀.le hr₁

private theorem cos_arccos_mem {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    arccos x ∈ Ioo 0 π :=
  ⟨arccos_pos.mpr hx.2, arccos_lt_pi.mpr hx.1⟩

private theorem sin_arccos_pos {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    0 < Real.sin (arccos x) :=
  sin_pos_of_pos_of_lt_pi (cos_arccos_mem hx).1 (cos_arccos_mem hx).2

private theorem circleModSq_eq {a : ℕ → ℝ} {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    circleModSq a x = ‖powerSeries a (circlePoint (arccos x))‖ ^ 2 /
      (2 * √(1 - x ^ 2)) := by
  rw [circleModSq, ite_eq_left (abs_lt.mpr hx), norm_div, div_pow, sqrtOneSubSq,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_cpow_real, ← Real.sqrt_eq_rpow, sq_sqrt (norm_nonneg _),
    norm_one_sub_circlePoint_sq, abs_of_pos (sin_arccos_pos hx), Real.sin_arccos]

/-- The squared circle modulus, before division by the arcsine weight, is smooth
on the open diameter. -/
private theorem contDiffOn_powerSeries_normSq_arccos {a : ℕ → ℝ} {C ρ : ℝ} (hρ₀ : 0 ≤ ρ)
    (hρ : ρ < 1) (ha : ∀ p, |a p| ≤ C * ρ ^ p) :
    ContDiffOn ℝ ∞ (fun x => ‖powerSeries a (circlePoint (arccos x))‖ ^ 2 / 2) (Ioo (-1) 1) := by
  intro x hx
  apply ContDiffAt.contDiffWithinAt
  have hc : ContDiffAt ℝ ∞ (fun x => circlePoint (arccos x)) x := by
    have hl : ContDiff ℝ ∞ (fun θ : ℝ => (θ : ℂ) * Complex.I) :=
      Complex.ofRealCLM.contDiff.mul contDiff_const
    have h : ContDiff ℝ ∞ circlePoint := hl.cexp
    exact h.contDiffAt.comp x (contDiffAt_arccos (ne_of_gt hx.1) (ne_of_lt hx.2))
  have ha' := analyticOnNhd_powerSeries hρ₀ hρ ha
    (circlePoint (arccos x)) (mem_closedBall_zero_iff.mpr (norm_circlePoint _).le)
  have ha'' : AnalyticAt ℝ (powerSeries a) (circlePoint (arccos x)) := ha'.restrictScalars
  have hPS : ContDiffAt ℝ ∞ (fun y => powerSeries a (circlePoint (arccos y))) x :=
    ContDiffAt.comp (g := powerSeries a) x ha''.contDiffAt hc
  have hre := (Complex.reCLM.contDiff.contDiffAt (x := powerSeries a
    (circlePoint (arccos x)))).comp x hPS
  have him := (Complex.imCLM.contDiff.contDiffAt (x := powerSeries a
    (circlePoint (arccos x)))).comp x hPS
  simpa only [Complex.sq_norm, Complex.normSq_apply, ← pow_two, Complex.reCLM_apply,
      Complex.imCLM_apply, Function.comp_apply] using ((hre.pow 2).add (him.pow 2)).div_const 2

private theorem circleModSq_regular {a : ℕ → ℝ} {C ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ : ρ < 1)
    (ha : ∀ p, |a p| ≤ C * ρ ^ p) :
    Measurable (circleModSq a) ∧ Integrable (circleModSq a) ∧
      ContDiffOn ℝ ∞ (circleModSq a) (Ioo (-1) 1) := by
  let P : ℝ → ℝ := fun x => ‖powerSeries a (circlePoint (arccos x))‖ ^ 2 / 2
  have hP : Continuous P :=
    ((continuous_powerSeries_circlePoint hρ₀ hρ ha).comp continuous_arccos).norm.pow 2
      |>.div_const _
  have hE : circleModSq a =
      (Ioo (-1 : ℝ) 1).indicator (fun x => P x * (√(1 - x ^ 2))⁻¹) := by
    ext x
    by_cases hx : x ∈ Ioo (-1 : ℝ) 1
    · rw [indicator_of_mem hx, circleModSq_eq hx]
      dsimp [P]
      ring
    · have hx' : ¬ |x| < 1 := fun h => hx (abs_lt.mp h)
      simp [circleModSq, hx, hx']
  refine ⟨hE ▸ ((hP.measurable.mul (by fun_prop)).indicator measurableSet_Ioo), ?_, ?_⟩
  · rw [hE, integrable_indicator_iff measurableSet_Ioo]
    have h := Polynomial.Chebyshev.intervalIntegrable_sqrt_one_sub_sq_inv.continuousOn_mul
      (g := P) hP.continuousOn
    simpa only [Real.sqrt_inv] using (h.1.mono_set Ioo_subset_Ioc_self)
  · intro x hx
    have hu : (0 : ℝ) < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hP' : ContDiffAt ℝ ∞ P x :=
      (contDiffOn_powerSeries_normSq_arccos hρ₀ hρ ha).contDiffAt (Ioo_mem_nhds hx.1 hx.2)
    have hu' : ContDiffAt ℝ ∞ (fun x : ℝ => √(1 - x ^ 2)) x :=
      (by fun_prop : ContDiffAt ℝ ∞ (fun x : ℝ => 1 - x ^ 2) x).sqrt hu.ne'
    refine ((hP'.div hu' (sqrt_pos.mpr hu).ne').congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    rw [circleModSq_eq hy]
    dsimp [P]
    ring

/-- A cutoff on the upper semicircle gives a smooth quotient supported in a compact
subinterval of the line. -/
private theorem cutoffQuotient_regular {a : ℕ → ℝ} {β : ℝ → ℝ}
    (hG : ContDiffOn ℝ ∞ (circleModSq a) (Ioo (-1) 1))
    (hA : ∀ w : ℂ, ‖w‖ ≤ 1 → powerSeries a w ≠ 0)
    (hβ : ContDiff ℝ ∞ β) (hβs : tsupport β ⊆ Ioo 0 π) :
    ContDiff ℝ ∞ (fun x => cutoffProfile β x / circleModSq a x) ∧
      ∃ R : ℝ, 0 ≤ R ∧ R < 1 ∧
      Function.support (fun x => cutoffProfile β x / circleModSq a x) ⊆ Icc (-R) R := by
  let K := Real.cos '' tsupport β ∪ {0}
  have hK : IsCompact K :=
    ((isCompact_Icc.of_isClosed_subset (isClosed_tsupport β)
      (hβs.trans Ioo_subset_Icc_self)).image Real.continuous_cos).union isCompact_singleton
  have hKsub : K ⊆ Ioo (-1 : ℝ) 1 := by
    rintro x (⟨θ, hθ, rfl⟩ | hx)
    · exact Real.mapsTo_cos_Ioo (hβs hθ)
    · have hx' : x = 0 := hx
      simp [hx']
  obtain ⟨m, hm, hmax⟩ := hK.exists_isMaxOn ⟨0, Or.inr rfl⟩ continuous_abs.continuousOn
  have hR : |m| < 1 := abs_lt.mpr (hKsub hm)
  have hsup : Function.support (fun x => cutoffProfile β x / circleModSq a x) ⊆
      Icc (-|m|) |m| := by
    intro x hx
    have hx' : |x| < 1 := by
      by_contra! hn
      exact hx (by simp [cutoffProfile, ite_eq_right hn.not_gt])
    have hβx : β (arccos x) ≠ 0 := by
      intro h
      exact hx (by simp [cutoffProfile, h])
    have hxK : x ∈ K := Or.inl ⟨arccos x, subset_tsupport _ hβx,
      cos_arccos (abs_lt.mp hx').1.le (abs_lt.mp hx').2.le⟩
    exact abs_le.mp (hmax hxK)
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_, |m|, abs_nonneg _, hR, hsup⟩
  by_cases hx : x ∈ Ioo (-1 : ℝ) 1
  · have h₁ : ContDiffAt ℝ ∞ (fun y => β (arccos y)) x :=
      hβ.contDiffAt.comp x (contDiffAt_arccos (ne_of_gt hx.1) (ne_of_lt hx.2))
    have h₂ : ContDiffAt ℝ ∞ (fun y : ℝ => √(1 - y ^ 2)) x :=
      (by fun_prop : ContDiffAt ℝ ∞ (fun y : ℝ => 1 - y ^ 2) x).sqrt
        (by nlinarith [hx.1, hx.2])
    refine ((h₁.mul h₂).div (hG.contDiffAt (Ioo_mem_nhds hx.1 hx.2))
      (circleModSq_pos hA (abs_lt.mpr hx)).ne').congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    simp [cutoffProfile, ite_eq_left (abs_lt.mpr hy)]
  · have hx' : x ∉ Icc (-|m|) |m| := fun h => hx (Icc_subset_Ioo (by linarith) hR h)
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx'] with y hy
    exact Function.notMem_support.mp (fun h => hy (hsup h))

/-- On the complement of a fixed diagonal strip the squared Cauchy kernel decays
uniformly for the first variable in `[-1, 1]`. -/
private theorem inv_sub_sq_le_of_separated {x y δ : ℝ} (hx : |x| ≤ 1) (hδ : 0 < δ)
    (hxy : δ ≤ |x - y|) :
    ((x - y) ^ 2)⁻¹ ≤ (2 + 3 / δ ^ 2) * (1 + y ^ 2)⁻¹ := by
  have hxy' : 0 < (x - y) ^ 2 :=
    sq_pos_of_ne_zero (abs_pos.mp (hδ.trans_le hxy))
  have hx' : x ^ 2 ≤ 1 := by
    rw [← sq_abs x]
    nlinarith [abs_nonneg x]
  have hδ' : δ ^ 2 ≤ (x - y) ^ 2 := by
    rw [← sq_abs (x - y)]
    gcongr
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hxy' (by positivity)]
  have h : (3 / δ ^ 2) * δ ^ 2 ≤ (3 / δ ^ 2) * (x - y) ^ 2 :=
    mul_le_mul_of_nonneg_left hδ' (by positivity)
  rw [div_mul_cancel₀ _ (pow_ne_zero _ hδ.ne')] at h
  nlinarith [sq_nonneg (2 * x - y)]

/-- An integrable majorant for truncated kernels with the first variable on the cutoff. -/
private theorem integrable_cutoff_majorant {v G : ℝ → ℝ} {R V M δ : ℝ}
    (hV : 0 ≤ V) (hM : 0 ≤ M) (hδ : 0 < δ) (hR : R ≤ 1)
    (hv : ∀ x, ‖v x‖ ≤ V) (hs : Function.support v ⊆ Icc (-R) R)
    (hG : Integrable G) (hGM : ∀ x ∈ Icc (-R) R, ‖G x‖ ≤ M) :
    ∃ B : ℝ × ℝ → ℝ, Integrable B ∧ (∀ p, 0 ≤ B p) ∧
      ∀ p : ℝ × ℝ, δ ≤ |p.1 - p.2| →
        ‖v p.1 * (G p.1 - G p.2) / (p.1 - p.2) ^ 2‖ ≤ B p := by
  let U := (Icc (-R) R).indicator (fun _ => V)
  let W := fun y : ℝ => (M * (1 + y ^ 2)⁻¹ + ‖G y‖) * (2 + 3 / δ ^ 2)
  have hU : Integrable U :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (isCompact_Icc.measure_lt_top (μ := volume)).ne)
  have hW : Integrable W :=
    ((integrable_inv_one_add_sq.const_mul M).add hG.norm).mul_const _
  have hW₀ : ∀ y, 0 ≤ W y := by
    intro y
    dsimp [W]
    positivity
  refine ⟨fun p => U p.1 * W p.2, hU.mul_prod hW, fun p => ?_, ?_⟩
  · have hU₀ : 0 ≤ U p.1 := by
      dsimp [U]
      by_cases h : p.1 ∈ Icc (-R) R <;> simp [h, hV]
    exact mul_nonneg hU₀ (hW₀ _)
  · intro p hp
    change _ ≤ U p.1 * W p.2
    by_cases hp₁ : p.1 ∈ Icc (-R) R
    · have hx : |p.1| ≤ 1 := (abs_le.mpr hp₁).trans hR
      have hi := inv_sub_sq_le_of_separated hx hδ hp
      have hi' : ((p.1 - p.2) ^ 2)⁻¹ ≤ 2 + 3 / δ ^ 2 := by
        have hI : (1 + p.2 ^ 2)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))
        exact hi.trans ((mul_le_mul_of_nonneg_left hI (by positivity)).trans_eq (mul_one _))
      rw [show U p.1 = V from indicator_of_mem hp₁ _, norm_div, norm_mul,
        Real.norm_of_nonneg (sq_nonneg _), div_eq_mul_inv, mul_assoc]
      apply mul_le_mul (hv _) _ (by positivity) hV
      calc ‖G p.1 - G p.2‖ * ((p.1 - p.2) ^ 2)⁻¹ ≤
          (M + ‖G p.2‖) * ((p.1 - p.2) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right
            ((norm_sub_le _ _).trans (add_le_add_left (hGM _ hp₁) _)) (by positivity)
      _ = M * ((p.1 - p.2) ^ 2)⁻¹ + ‖G p.2‖ * ((p.1 - p.2) ^ 2)⁻¹ := by ring
      _ ≤ M * ((2 + 3 / δ ^ 2) * (1 + p.2 ^ 2)⁻¹) + ‖G p.2‖ * (2 + 3 / δ ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hi hM)
          (mul_le_mul_of_nonneg_left hi' (norm_nonneg _))
      _ = W p.2 := by dsimp [W]; ring
    · have hv₀ : v p.1 = 0 := Function.notMem_support.mp (fun h => hp₁ (hs h))
      simp [hv₀, U, hp₁]

/-- A uniform first-order Taylor remainder on a compact interval. -/
private theorem norm_taylor_remainder_le {G : ℝ → ℝ} {b M : ℝ}
    (hG : ∀ x ∈ Icc (-b) b, DifferentiableAt ℝ G x)
    (hG' : ∀ x ∈ Icc (-b) b, DifferentiableAt ℝ (deriv G) x)
    (hG'' : ∀ x ∈ Icc (-b) b, ‖deriv (deriv G) x‖ ≤ M)
    {x y : ℝ} (hx : x ∈ Icc (-b) b) (hy : y ∈ Icc (-b) b) :
    ‖G x - G y - deriv G x * (x - y)‖ ≤ M * (x - y) ^ 2 := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  have hsub : Icc (min x y) (max x y) ⊆ Icc (-b) b := by
    exact Icc_subset_Icc (le_min hx.1 hy.1) (max_le hx.2 hy.2)
  obtain ⟨c, hc, hc'⟩ := exists_deriv_eq_slope G (min_lt_max.mpr hxy)
    (fun z hz => (hG z (hsub hz)).continuousAt.continuousWithinAt)
    (fun z hz => (hG z (hsub (Ioo_subset_Icc_self hz))).differentiableWithinAt)
  have hc'' : G x - G y = deriv G c * (x - y) := by
    rcases lt_or_gt_of_ne hxy with h | h
    · rw [min_eq_left h.le, max_eq_right h.le] at hc'
      have e := (eq_div_iff (sub_ne_zero.mpr h.ne.symm)).mp hc'
      linear_combination e
    · rw [min_eq_right h.le, max_eq_left h.le] at hc'
      exact ((eq_div_iff (sub_ne_zero.mpr h.ne.symm)).mp hc').symm
  have hdist : ‖c - x‖ ≤ ‖x - y‖ := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
    rcases lt_or_gt_of_ne hxy with h | h
    · rw [min_eq_left h.le, max_eq_right h.le] at hc
      rw [abs_of_neg (sub_neg.mpr h)]
      exact ⟨by linarith [hc.1], by linarith [hc.2]⟩
    · rw [min_eq_right h.le, max_eq_left h.le] at hc
      rw [abs_of_pos (sub_pos.mpr h)]
      exact ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have hL := (convex_Icc (-b) b).norm_image_sub_le_of_norm_deriv_le hG' hG'' hx
    (hsub (Ioo_subset_Icc_self hc))
  have hM := (norm_nonneg _).trans (hG'' x hx)
  rw [hc'', ← sub_mul, norm_mul, Real.norm_eq_abs (x - y), ← sq_abs (x - y), pow_two]
  exact (mul_le_mul_of_nonneg_right (hL.trans (mul_le_mul_of_nonneg_left hdist hM))
    (abs_nonneg _)).trans_eq (by rw [Real.norm_eq_abs]; ring)

private theorem integrable_of_near_far {f B : ℝ × ℝ → ℝ} {b δ C : ℝ}
    (hf : Measurable f) (hB : Integrable B) (hB₀ : ∀ p, 0 ≤ B p) (hC : 0 ≤ C)
    (hnear : ∀ p : ℝ × ℝ, |p.1 - p.2| < δ →
      ‖f p‖ ≤ (Icc (-b) b ×ˢ Icc (-b) b).indicator (fun _ => C) p)
    (hfar : ∀ p : ℝ × ℝ, δ ≤ |p.1 - p.2| → ‖f p‖ ≤ B p) :
    Integrable f := by
  let K := Icc (-b) b ×ˢ Icc (-b) b
  have hKm : MeasurableSet K := measurableSet_Icc.prod measurableSet_Icc
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hI : Integrable (K.indicator fun _ => C) :=
    (integrable_indicator_iff hKm).mpr (integrableOn_const (hKc.measure_lt_top (μ := volume)).ne)
  refine (hI.add hB).mono' hf.aestronglyMeasurable (ae_of_all _ fun p => ?_)
  by_cases hp : |p.1 - p.2| < δ
  · exact (hnear p hp).trans (le_add_of_nonneg_right (hB₀ p))
  · exact (hfar p (not_lt.mp hp)).trans (le_add_of_nonneg_left
      (by by_cases hp' : p ∈ K <;> simp [hp', hC]))

/-- Excision of a shrinking strip around a removable diagonal zero. -/
private theorem tendsto_setIntegral_excision {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f d : α → ℝ} (hf : Integrable f μ) (hd : Measurable d)
    (h0 : ∀ p, d p = 0 → f p = 0) (hd₀ : 0 ≤ d) :
    Tendsto (fun ε : ℝ => ∫ p in {p | ε < d p}, f p ∂μ) (𝓝[>] 0)
      (𝓝 (∫ p, f p ∂μ)) := by
  have hm : ∀ ε : ℝ, MeasurableSet {p | ε < d p} :=
    fun ε => measurableSet_lt measurable_const hd
  simp_rw [← integral_indicator (hm _)]
  refine tendsto_integral_filter_of_dominated_convergence (fun p => ‖f p‖)
    (Eventually.of_forall fun ε => hf.aestronglyMeasurable.indicator (hm ε))
    (Eventually.of_forall fun ε => ae_of_all _ fun p => ?_) hf.norm
    (ae_of_all _ fun p => ?_)
  · by_cases h : ε < d p
    · simp [h]
    · simp [h]
  · refine tendsto_const_nhds.congr' ?_
    rcases eq_or_lt_of_le (hd₀ p) with h | h
    · exact Eventually.of_forall fun ε => by
        have hz : f p = 0 := h0 p h.symm
        by_cases hε : ε < d p <;> simp [hε, hz]
    · filter_upwards [Ioo_mem_nhdsGT h] with ε hε
      simp [hε.2]

private theorem integral_odd_excision (x C ε δ : ℝ) :
    ∫ y, (if ε < |x - y| ∧ |x - y| < δ then C / (x - y) else 0) = 0 := by
  let f : ℝ → ℝ := fun y => if ε < |x - y| ∧ |x - y| < δ then C / (x - y) else 0
  let e : ℝ ≃ₜ ℝ := (Homeomorph.neg ℝ).trans (Homeomorph.addLeft (2 * x))
  have he : MeasurePreserving e (volume : Measure ℝ) volume :=
    (measurePreserving_add_left volume (2 * x)).comp (Measure.measurePreserving_neg volume)
  have hflip : ∀ y, f (e y) = -f y := by
    intro y
    have h : x - e y = -(x - y) := by
      change x - (2 * x + -y) = _
      ring
    simp only [f, h, abs_neg, div_neg]
    split <;> simp
  have h := he.integral_comp e.measurableEmbedding f
  simp_rw [hflip, integral_neg] at h
  change ∫ y, f y = 0
  linarith

private theorem integrable_odd_excision (x C : ℝ) {ε δ : ℝ} (hε : 0 < ε) :
    Integrable (fun y => if ε < |x - y| ∧ |x - y| < δ then C / (x - y) else 0) := by
  let K := Icc (x - δ) (x + δ)
  have hI : Integrable (K.indicator (fun _ => |C| / ε)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (isCompact_Icc.measure_lt_top (μ := volume)).ne)
  refine hI.mono' ((Measurable.ite ?_ (by fun_prop) measurable_const).aestronglyMeasurable)
    (ae_of_all _ fun y => ?_)
  · have hm : Measurable (fun y : ℝ => |x - y|) := by fun_prop
    exact (measurableSet_lt measurable_const hm).inter (measurableSet_lt hm measurable_const)
  · by_cases h : ε < |x - y| ∧ |x - y| < δ
    · have hy : y ∈ K := by
        have h' := abs_lt.mp h.2
        exact ⟨by linarith [h'.2], by linarith [h'.1]⟩
      simp only [ite_eq_left h, indicator_of_mem hy, Real.norm_eq_abs, abs_div]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hε h.1.le
    · simp only [ite_eq_right h, norm_zero]
      exact indicator_nonneg (fun _ _ => div_nonneg (abs_nonneg _) hε.le) _

/-- A compactly supported test function pairs the pointwise hypersingular limit with
the absolutely integrable symmetric difference kernel. -/
private theorem integral_hypersingular_pairing {v G P : ℝ → ℝ} {R : ℝ}
    (hR₀ : 0 ≤ R) (hR : R < 1) (hv : ContDiff ℝ ∞ v)
    (hs : Function.support v ⊆ Icc (-R) R)
    (hGm : Measurable G) (hGi : Integrable G) (hG : ContDiffOn ℝ ∞ G (Ioo (-1) 1))
    (hP : ∀ x ∈ Icc (-R) R,
      Tendsto (fun ε : ℝ => ∫ y in {y | ε < |x - y|}, (G x - G y) / (x - y) ^ 2)
        (𝓝[>] 0) (𝓝 (P x))) :
    Integrable (fun p : ℝ × ℝ => (v p.1 - v p.2) * (G p.1 - G p.2) / (p.1 - p.2) ^ 2) ∧
    (∫ x, v x * P x) =
      (1 / 2) * ∫ p : ℝ × ℝ, (v p.1 - v p.2) * (G p.1 - G p.2) / (p.1 - p.2) ^ 2 := by
  let b := (R + 1) / 2
  let δ := b - R
  let J := Icc (-b) b
  let K := Icc (-R) R
  have hb : R < b := by dsimp [b]; linarith
  have hb₁ : b < 1 := by dsimp [b]; linarith
  have hδ : 0 < δ := sub_pos.mpr hb
  have hJ : J ⊆ Ioo (-1 : ℝ) 1 := Icc_subset_Ioo (by linarith) hb₁
  have hK : K ⊆ J := Icc_subset_Icc (by linarith) hb.le
  have h0 : (0 : ℝ) ∈ J := ⟨by linarith, by linarith⟩
  have hnear : ∀ {x y : ℝ}, x ∈ K → |x - y| < δ → y ∈ J := by
    intro x y hx hxy
    obtain ⟨h₁, h₂⟩ := abs_lt.mp hxy
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hG' := hG.deriv_of_isOpen isOpen_Ioo (show ∞ + 1 ≤ (∞ : ℕ∞ω) by simp)
  have hG'' := hG'.deriv_of_isOpen isOpen_Ioo (show ∞ + 1 ≤ (∞ : ℕ∞ω) by simp)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hG.continuousOn.mono hJ)
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (hG'.continuousOn.mono hJ)
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (hG''.continuousOn.mono hJ)
  obtain ⟨V, hV⟩ := isCompact_Icc.exists_bound_of_continuousOn (hv.continuous.continuousOn (s := J))
  obtain ⟨V₁, hV₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hv.continuous_deriv (by simp)).continuousOn (s := J))
  have hM₀ := (norm_nonneg _).trans (hM 0 h0)
  have hM₁₀ := (norm_nonneg _).trans (hM₁ 0 h0)
  have hM₂₀ := (norm_nonneg _).trans (hM₂ 0 h0)
  have hV₀ := (norm_nonneg _).trans (hV 0 h0)
  have hV₁₀ := (norm_nonneg _).trans (hV₁ 0 h0)
  have hv0 : ∀ x ∉ K, v x = 0 := fun x hx => Function.notMem_support.mp fun h => hx (hs h)
  have hV' : ∀ x, ‖v x‖ ≤ V := fun x => by
    by_cases hx : x ∈ K
    · exact hV x (hK hx)
    · simpa [hv0 x hx] using hV₀
  have hdG : ∀ x ∈ J, DifferentiableAt ℝ G x := fun x hx =>
    ((hG.contDiffAt (Ioo_mem_nhds (hJ hx).1 (hJ hx).2)).differentiableAt (by simp))
  have hdG' : ∀ x ∈ J, DifferentiableAt ℝ (deriv G) x := fun x hx =>
    ((hG'.contDiffAt (Ioo_mem_nhds (hJ hx).1 (hJ hx).2)).differentiableAt (by simp))
  let d : ℝ × ℝ → ℝ := fun p => |p.1 - p.2|
  let U : ℝ × ℝ → ℝ := fun p => v p.1 * (G p.1 - G p.2) / (p.1 - p.2) ^ 2
  let T : ℝ × ℝ → ℝ := fun p => v p.1 *
    (G p.1 - G p.2 - (if d p < δ then deriv G p.1 * (p.1 - p.2) else 0)) /
    (p.1 - p.2) ^ 2
  let S : ℝ × ℝ → ℝ := fun p => (v p.1 - v p.2) * (G p.1 - G p.2) / (p.1 - p.2) ^ 2
  let exc : ℝ → Set (ℝ × ℝ) := fun ε => {p | ε < d p}
  have hdm : Measurable d := by dsimp [d]; fun_prop
  have hvm := hv.continuous.measurable
  have hUm : Measurable U := by dsimp [U]; fun_prop
  have hSm : Measurable S := by dsimp [S]; fun_prop
  have hTm : Measurable T := by
    have hif : Measurable (fun p : ℝ × ℝ =>
        if d p < δ then deriv G p.1 * (p.1 - p.2) else 0) :=
      Measurable.ite (measurableSet_lt hdm measurable_const)
        (((measurable_deriv G).comp measurable_fst).mul (by fun_prop)) measurable_const
    exact (hv.continuous.measurable.comp measurable_fst |>.mul
      (((hGm.comp measurable_fst).sub (hGm.comp measurable_snd)).sub hif)).div (by fun_prop)
  have hSm' : ∀ ε, MeasurableSet (exc ε) := fun ε => measurableSet_lt measurable_const hdm
  have hfar : ∀ ε > 0, ∃ B : ℝ × ℝ → ℝ, Integrable B ∧ (∀ p, 0 ≤ B p) ∧
      ∀ p : ℝ × ℝ, ε ≤ d p → ‖U p‖ ≤ B p := fun ε hε =>
    integrable_cutoff_majorant hV₀ hM₀ hε hR.le hV' hs hGi (fun x hx => hM x (hK hx))
  obtain ⟨B, hBi, hB₀, hB⟩ := hfar δ hδ
  have hTi : Integrable T := by
    refine integrable_of_near_far (b := b) (δ := δ) hTm hBi hB₀ (mul_nonneg hV₀ hM₂₀) ?_ ?_
    · intro p hp
      by_cases hx : p.1 ∈ K
      · have hy := hnear hx hp
        have hz : p ∈ J ×ˢ J := ⟨hK hx, hy⟩
        have hrem := norm_taylor_remainder_le hdG hdG' hM₂ (hK hx) hy
        rw [indicator_of_mem hz]
        dsimp only [T]
        rw [ite_eq_left hp, norm_div, norm_mul, Real.norm_of_nonneg (sq_nonneg _), mul_div_assoc]
        refine mul_le_mul (hV' _) ?_ (by positivity) hV₀
        exact div_le_of_le_mul₀ (sq_nonneg _) hM₂₀ hrem
      · simp only [T, hv0 _ hx, zero_mul, zero_div, norm_zero]
        exact indicator_nonneg (fun _ _ => mul_nonneg hV₀ hM₂₀) _
    · intro p hp
      simpa only [T, d, ite_eq_right (not_lt.mpr hp), sub_zero, U] using hB p hp
  have hSi : Integrable S := by
    refine integrable_of_near_far (b := b) (δ := δ) hSm (hBi.add hBi.swap)
      (fun p => add_nonneg (hB₀ p) (hB₀ p.swap)) (mul_nonneg hV₁₀ hM₁₀) ?_ ?_
    · intro p hp
      by_cases h : p ∈ J ×ˢ J
      · have hvL := (convex_Icc (-b) b).norm_image_sub_le_of_norm_deriv_le
          (fun x _ => hv.differentiable (by simp) x) hV₁ h.2 h.1
        have hGL := (convex_Icc (-b) b).norm_image_sub_le_of_norm_deriv_le hdG hM₁ h.2 h.1
        rw [indicator_of_mem h]
        simp only [S]
        rw [norm_div, norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
        refine div_le_of_le_mul₀ (sq_nonneg _) (mul_nonneg hV₁₀ hM₁₀) ?_
        calc ‖v p.1 - v p.2‖ * ‖G p.1 - G p.2‖ ≤
              (V₁ * ‖p.1 - p.2‖) * (M₁ * ‖p.1 - p.2‖) :=
            mul_le_mul hvL hGL (norm_nonneg _) (by positivity)
          _ = V₁ * M₁ * (p.1 - p.2) ^ 2 := by
            rw [Real.norm_eq_abs, ← sq_abs (p.1 - p.2)]
            ring
      · have hx : p.1 ∉ K := fun hx => h ⟨hK hx, hnear hx hp⟩
        have hy : p.2 ∉ K := fun hy => h
          ⟨hnear hy (by simpa only [abs_sub_comm p.2 p.1] using hp), hK hy⟩
        rw [indicator_of_notMem h]
        simp [S, hv0 _ hx, hv0 _ hy]
    · intro p hp
      have hswap : δ ≤ d p.swap := by
        simpa only [d, Prod.fst_swap, Prod.snd_swap, abs_sub_comm p.2 p.1] using hp
      have hsum : S p = U p + U p.swap := by
        dsimp [S, U]
        rw [show (p.2 - p.1) ^ 2 = (p.1 - p.2) ^ 2 by ring, ← add_div]
        congr 1
        ring
      rw [hsum]
      exact (norm_add_le _ _).trans (add_le_add (hB p hp) (hB _ hswap))
  have hUi : ∀ ε > 0, Integrable ((exc ε).indicator U) := by
    intro ε hε
    obtain ⟨Bε, hBεi, hBε₀, hBε⟩ := hfar ε hε
    refine hBεi.mono' (hUm.aestronglyMeasurable.indicator (hSm' ε)) (ae_of_all _ fun p => ?_)
    by_cases hp : p ∈ exc ε
    · rw [indicator_of_mem hp]
      exact hBε p (le_of_lt hp)
    · simpa [indicator_of_notMem hp] using hBε₀ p
  have hslice : ∀ {x ε}, 0 < ε → Integrable (fun y => T (x, y)) →
      (∫ y, (exc ε).indicator U (x, y)) = ∫ y, (exc ε).indicator T (x, y) := by
    intro x ε hε hTxi
    let A : ℝ → Set ℝ := fun ε => {y | ε < |x - y|}
    let Jε : ℝ → ℝ := fun y =>
      if ε < |x - y| ∧ |x - y| < δ then (v x * deriv G x) / (x - y) else 0
    have hi : Integrable (fun y => (exc ε).indicator T (x, y)) := by
      change Integrable ((A ε).indicator (fun y => T (x, y)))
      exact hTxi.indicator (measurableSet_lt measurable_const (by fun_prop))
    have hdecomp : ∀ y, (exc ε).indicator U (x, y) = (exc ε).indicator T (x, y) + Jε y := by
      intro y
      by_cases hy : ε < |x - y|
      · have hy' : (x, y) ∈ exc ε := hy
        have hxy : x - y ≠ 0 := abs_pos.mp (hε.trans hy)
        rw [indicator_of_mem hy', indicator_of_mem hy']
        change v x * (G x - G y) / (x - y) ^ 2 =
          v x * (G x - G y - (if |x - y| < δ then deriv G x * (x - y) else 0)) /
            (x - y) ^ 2 + Jε y
        by_cases hz : |x - y| < δ
        · simp only [Jε, hy, hz, and_self, ite_true]
          field_simp
          ring
        · simp [Jε, hz]
      · have hy' : (x, y) ∉ exc ε := hy
        simp [indicator_of_notMem hy', Jε, hy]
    simp_rw [hdecomp]
    rw [integral_add hi (integrable_odd_excision _ _ hε), integral_odd_excision, add_zero]
  have hdiag : ∀ p, d p = 0 → p.1 = p.2 := fun p h => sub_eq_zero.mp (abs_eq_zero.mp h)
  have hD₀ : 0 ≤ d := fun p => abs_nonneg _
  have hTlim := tendsto_setIntegral_excision hTi hdm
    (fun p hp => by simp [T, hdiag p hp]) hD₀
  have hSlim := tendsto_setIntegral_excision hSi hdm
    (fun p hp => by simp [S, hdiag p hp]) hD₀
  have hsym : ∀ ε > 0, (∫ p in exc ε, S p) = 2 * ∫ p in exc ε, T p := by
    intro ε hε
    have hu := hUi ε hε
    have ht := hTi.indicator (hSm' ε)
    have hsum : ∀ p, (exc ε).indicator S p =
        (exc ε).indicator U p + (exc ε).indicator U p.swap := by
      intro p
      have hflip : p ∈ exc ε ↔ p.swap ∈ exc ε := by
        change ε < |p.1 - p.2| ↔ ε < |p.2 - p.1|
        rw [abs_sub_comm]
      by_cases hp : p ∈ exc ε
      · rw [indicator_of_mem hp, indicator_of_mem hp, indicator_of_mem (hflip.mp hp)]
        dsimp [S, U]
        rw [show (p.2 - p.1) ^ 2 = (p.1 - p.2) ^ 2 by ring, ← add_div]
        congr 1
        ring
      · rw [indicator_of_notMem hp, indicator_of_notMem hp,
          indicator_of_notMem (fun h => hp (hflip.mpr h)), zero_add]
    simp_rw [← integral_indicator (hSm' ε)]
    simp_rw [hsum]
    have hu' : Integrable (fun p : ℝ × ℝ => (exc ε).indicator U p.swap) := hu.swap
    rw [integral_add hu hu']
    simp only [Measure.volume_eq_prod ℝ ℝ, integral_prod_swap, ← two_mul]
    congr 1
    rw [integral_prod _ hu, integral_prod _ ht]
    refine integral_congr_ae ?_
    filter_upwards [hTi.prod_right_ae] with x hx
    exact hslice hε hx
  have hS_eq : (∫ p, S p) = 2 * ∫ p, T p := by
    apply tendsto_nhds_unique hSlim
    refine (hTlim.const_mul 2).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (hsym ε hε).symm
  have hT_eq : (∫ p, T p) = ∫ x, v x * P x := by
    rw [Measure.volume_eq_prod ℝ ℝ, integral_prod _ hTi]
    refine integral_congr_ae ?_
    filter_upwards [hTi.prod_right_ae] with x hx
    by_cases h : x ∈ K
    · have hlim := tendsto_setIntegral_excision hx (f := fun y => T (x, y))
        (d := fun y => |x - y|) (by fun_prop)
        (fun y hy => by simp [T, sub_eq_zero.mp (abs_eq_zero.mp hy)]) (fun y => abs_nonneg _)
      refine tendsto_nhds_unique hlim ((hP x h).const_mul (v x) |>.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hm : MeasurableSet {y : ℝ | ε < |x - y|} := measurableSet_lt measurable_const
        (by fun_prop)
      rw [← integral_const_mul, ← integral_indicator hm, ← integral_indicator hm]
      calc
        _ = ∫ y, (exc ε).indicator U (x, y) := by
          congr 1
          ext y
          by_cases hy : ε < |x - y|
          · have hy' : (x, y) ∈ exc ε := hy
            simp [hy, indicator_of_mem hy', U, mul_div_assoc]
          · have hy' : (x, y) ∉ exc ε := hy
            simp [hy, indicator_of_notMem hy']
        _ = ∫ y, (exc ε).indicator T (x, y) := hslice hε hx
        _ = _ := by rfl
    · simp [T, hv0 _ h]
  refine ⟨hSi, ?_⟩
  change (∫ x, v x * P x) = 1 / 2 * ∫ p, S p
  rw [hS_eq, hT_eq]
  ring

private theorem integral_cos_substitution (f : ℝ → ℝ) :
    ∫ x in Ioo (-1 : ℝ) 1, f x = ∫ θ in Ioo (0 : ℝ) π, Real.sin θ * f (Real.cos θ) := by
  have himg : Real.cos '' Ioo 0 π = Ioo (-1 : ℝ) 1 := by
    refine le_antisymm Real.mapsTo_cos_Ioo.image_subset ?_
    intro x hx
    exact ⟨arccos x, cos_arccos_mem hx, cos_arccos hx.1.le hx.2.le⟩
  have h := integral_image_eq_integral_abs_deriv_smul (f := Real.cos) (f' := fun θ => -Real.sin θ)
    measurableSet_Ioo (fun θ _ => (Real.hasDerivAt_cos θ).hasDerivWithinAt)
    (Real.strictAntiOn_cos.injOn.mono Ioo_subset_Icc_self) f
  rw [himg] at h
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  rw [smul_eq_mul, abs_neg, abs_of_pos (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)]

private theorem hasDerivAt_neg_dslope {q : ℝ → ℝ} {s y : ℝ}
    (hq : DifferentiableAt ℝ q s) (hsy : s ≠ y) :
    HasDerivAt (fun t => -dslope q y t)
      ((q s - q y - deriv q s * (s - y)) / (s - y) ^ 2) s := by
  have h := ((hasDerivAt_const s (q y)).sub hq.hasDerivAt).div
    ((hasDerivAt_id s).sub_const y) (sub_ne_zero.mpr hsy)
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [isOpen_ne.mem_nhds hsy] with t ht
    rw [dslope_of_ne q ht, slope_def_field, ← neg_div, neg_sub]
    rfl
  · simp only [id, zero_sub, Pi.sub_apply]
    ring

private theorem norm_sub_le_of_hasDerivAt_Ioo {f f' : ℝ → ℝ} {a b K : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hbound : ∀ t ∈ Ioo a b, ‖f' t‖ ≤ K) :
    ‖f b - f a‖ ≤ K * ‖b - a‖ := by
  rcases hab.eq_or_lt with h | h
  · simp [h]
  obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope f h hf
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
  rw [(hd c hc).deriv] at he
  have hdif := (eq_div_iff (sub_ne_zero.mpr h.ne.symm)).mp he
  rw [← hdif, norm_mul]
  exact mul_le_mul_of_nonneg_right (hbound c hc) (norm_nonneg _)

private theorem lipschitzOnWith_neg_dslope_of_remainder_bound {q : ℝ → ℝ} {y a b K : ℝ}
    (hq : Continuous q) (hd : ∀ t ∈ Icc a b, DifferentiableAt ℝ q t) (hK : 0 ≤ K)
    (hr : ∀ t ∈ Icc a b, t ≠ y → ‖(q t - q y - deriv q t * (t - y)) / (t - y) ^ 2‖ ≤ K) :
    LipschitzOnWith (Real.nnabs K) (fun t => -dslope q y t) (Icc a b) := by
  let f (t : ℝ) := -dslope q y t
  have hfc : ContinuousOn f (Icc a b) := by
    intro t ht
    by_cases hy : t = y
    · subst t
      exact ((continuousAt_dslope_same.mpr (hd _ ht)).neg).continuousWithinAt
    · exact (((continuousAt_dslope_of_ne hy).mpr hq.continuousAt).neg).continuousWithinAt
  have hseg {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u ≤ v)
      (hy : y ∉ Ioo u v) : ‖f v - f u‖ ≤ K * ‖v - u‖ := by
    have hs : Icc u v ⊆ Icc a b := Icc_subset_Icc hu.1 hv.2
    refine norm_sub_le_of_hasDerivAt_Ioo huv (hfc.mono hs)
      (fun t ht => hasDerivAt_neg_dslope (hd t (hs (Ioo_subset_Icc_self ht)))
        (fun e => hy (e ▸ ht)))
      (fun t ht => hr t (hs (Ioo_subset_Icc_self ht)) (fun e => hy (e ▸ ht)))
  have hordered {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u ≤ v) :
      ‖f v - f u‖ ≤ K * ‖v - u‖ := by
    by_cases hy : y ∈ Ioo u v
    · have hy' : y ∈ Icc a b := ⟨hu.1.trans hy.1.le, hy.2.le.trans hv.2⟩
      have h1 := hseg hu hy' hy.1.le (fun hy => (lt_irrefl y) hy.2)
      have h2 := hseg hy' hv hy.2.le (fun hy => (lt_irrefl y) hy.1)
      calc
        _ = ‖(f v - f y) + (f y - f u)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖f v - f y‖ + ‖f y - f u‖ := norm_add_le _ _
        _ ≤ K * ‖v - y‖ + K * ‖y - u‖ := add_le_add h2 h1
        _ = _ := by
          rw [Real.norm_of_nonneg (sub_nonneg.mpr hy.2.le),
            Real.norm_of_nonneg (sub_nonneg.mpr hy.1.le), Real.norm_of_nonneg (sub_nonneg.mpr huv)]
          ring
    · exact hseg hu hv huv hy
  refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_nnabs, abs_of_nonneg hK]
  rcases le_total t s with h | h
  · exact hordered ht hs h
  · rw [norm_sub_rev (f s) (f t), norm_sub_rev s t]
    exact hordered hs ht h

/-- Differentiate the regular part of the Hilbert transform on the interior of the interval. -/
private theorem integral_neg_dslope_hasDerivAt {q : ℝ → ℝ} (hq : Continuous q)
    (hqs : ContDiffOn ℝ 2 q (Ioo (-1) 1)) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1)
    {μ : Measure ℝ} (hμ : Integrable (fun _ : ℝ => (1 : ℝ)) μ)
    (hμsupport : ∀ᵐ y ∂μ, y ∈ Icc (-1 : ℝ) 1)
    (hμx : ∀ᵐ y ∂μ, y ≠ x) :
    Integrable (fun y => (q x - q y - deriv q x * (x - y)) / (x - y) ^ 2) μ ∧
      HasDerivAt (fun s => ∫ y, -dslope q y s ∂μ)
        (∫ y, (q x - q y - deriv q x * (x - y)) / (x - y) ^ 2 ∂μ) x := by
  let b := (1 + |x|) / 2
  let δ := (1 - |x|) / 4
  let J := Icc (x - δ) (x + δ)
  have hx1 : |x| < 1 := abs_lt.mpr hx
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hb : b < 1 := by dsimp [b]; linarith
  have hxJ : x ∈ J := ⟨by dsimp [δ]; linarith, by dsimp [δ]; linarith⟩
  have hJ : J ∈ 𝓝 x := Icc_mem_nhds (sub_lt_self _ hδ) (lt_add_of_pos_right _ hδ)
  have hJB : J ⊆ Icc (-b) b := by
    intro s hs
    have h₁ := hs.1
    have h₂ := hs.2
    have ha := le_abs_self x
    have ha' := neg_abs_le x
    dsimp [b, δ] at *
    exact ⟨by linarith, by linarith⟩
  have hB : Icc (-b) b ⊆ Ioo (-1 : ℝ) 1 :=
    fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hdq (s : ℝ) (hs : s ∈ Ioo (-1 : ℝ) 1) : DifferentiableAt ℝ q s :=
    (hqs.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by norm_num)
  have hdqs : ContDiffOn ℝ 1 (deriv q) (Ioo (-1 : ℝ) 1) :=
    hqs.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hdq' (s : ℝ) (hs : s ∈ Ioo (-1 : ℝ) 1) : DifferentiableAt ℝ (deriv q) s :=
    (hdqs.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by norm_num)
  have hcq'' : ContinuousOn (deriv (deriv q)) (Ioo (-1 : ℝ) 1) :=
    hdqs.continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hq.continuousOn
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := -b) (b := b)).exists_bound_of_continuousOn
    (hdqs.continuousOn.mono hB)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -b) (b := b)).exists_bound_of_continuousOn (hcq''.mono hB)
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC x (Ioo_subset_Icc_self hx))
  have hD₀ : 0 ≤ D := (norm_nonneg _).trans (hD x (hJB hxJ))
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM x (hJB hxJ))
  let K := M + (2 * C + 2 * D) / δ ^ 2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let R (s y : ℝ) := (q s - q y - deriv q s * (s - y)) / (s - y) ^ 2
  have hlocal (s : ℝ) (hs : s ∈ J) (y : ℝ) (hy : y ∈ Icc (-1 : ℝ) 1) (hsy : s ≠ y) :
      ‖R s y‖ ≤ K := by
    have hsB := hJB hs
    by_cases hyB : y ∈ Icc (-b) b
    · have h := norm_taylor_remainder_le (fun t ht => hdq t (hB ht))
          (fun t ht => hdq' t (hB ht)) hM hsB hyB
      simp only [R, norm_div, norm_pow]
      rw [Real.norm_eq_abs (s - y), sq_abs, div_le_iff₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr hsy))]
      refine h.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      dsimp [K]
      exact le_add_of_nonneg_right (by positivity)
    · have hsep : δ ≤ |s - y| := by
        have h₁ := hs.1
        have h₂ := hs.2
        have hxlo := neg_abs_le x
        have hxhi := le_abs_self x
        have hyB' : y < -b ∨ b < y := by
          by_contra! h
          exact hyB ⟨h.1, h.2⟩
        rcases hyB' with hyB | hyB
        · rw [abs_of_nonneg]
          · dsimp [b, δ] at *
            linarith
          · dsimp [b, δ] at *
            linarith
        · rw [abs_of_nonpos]
          · dsimp [b, δ] at *
            linarith
          · dsimp [b, δ] at *
            linarith
      have hδle : δ ^ 2 ≤ ‖s - y‖ ^ 2 := by rw [Real.norm_eq_abs]; gcongr
      have hsy2 : ‖s - y‖ ≤ 2 := by
        have hsI := Ioo_subset_Icc_self (hB hsB)
        exact abs_le.mpr ⟨by linarith [hsI.1, hy.2], by linarith [hsI.2, hy.1]⟩
      have hnum : ‖q s - q y - deriv q s * (s - y)‖ ≤ 2 * C + 2 * D := by
        calc
          _ ≤ (‖q s‖ + ‖q y‖) + ‖deriv q s‖ * ‖s - y‖ := by
            rw [← norm_mul]
            exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
          _ ≤ _ := by
            have h₁ := hC s (Ioo_subset_Icc_self (hB hsB))
            have h₂ := hC y hy
            have h₃ := mul_le_mul (hD s hsB) hsy2 (norm_nonneg _) hD₀
            linarith
      calc
        _ ≤ (2 * C + 2 * D) / δ ^ 2 := by
          simp only [R, norm_div, norm_pow]
          exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hδle)
        _ ≤ _ := le_add_of_nonneg_left hM₀
  let F (s y : ℝ) := -dslope q y s
  have hFy (s : ℝ) (hs : s ∈ Ioo (-1 : ℝ) 1) : Continuous (F s) := by
    have h := (continuousOn_univ.mp ((continuousOn_dslope Filter.univ_mem).mpr
      ⟨hq.continuousOn, hdq s hs⟩)).neg
    have he : F s = fun y => -dslope q s y := by
      funext y
      by_cases hy : y = s
      · subst y
        rfl
      · dsimp only [F]
        rw [dslope_of_ne q hy, dslope_of_ne q (Ne.symm hy), slope_comm]
    rw [he]
    exact h
  have hF_int : Integrable (F x) μ := by
    obtain ⟨L, hL⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (hFy x hx).continuousOn
    exact (show Integrable (fun _ : ℝ => L) μ by simpa using hμ.const_mul L).mono'
      (hFy x hx).aestronglyMeasurable (hμsupport.mono hL)
  have hR_m : AEStronglyMeasurable (R x) μ := by
    apply Measurable.aestronglyMeasurable
    dsimp only [R]
    fun_prop
  exact hasDerivAt_integral_of_dominated_loc_of_lip (F := F) (x₀ := x) (bound := fun _ => K)
    hJ (eventually_of_mem hJ fun s hs => (hFy s (hB (hJB hs))).aestronglyMeasurable) hF_int hR_m
    (hμsupport.mono fun y hy =>
      lipschitzOnWith_neg_dslope_of_remainder_bound hq (fun s hs => hdq s (hB (hJB hs))) hK
        (fun s hs hsy => hlocal s hs y hy hsy))
    (by simpa using hμ.const_mul K)
    (hμx.mono fun y hy => hasDerivAt_neg_dslope (hdq x hx) hy.symm)

private noncomputable def arcsineWeight : ℝ → ℝ :=
  (Ioo (-1 : ℝ) 1).indicator (fun y => (√(1 - y ^ 2))⁻¹)

private theorem arcsineWeight_eq {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) :
    arcsineWeight y = (1 - y ^ 2) ^ (-1 / 2 : ℝ) := by
  have hn : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  rw [arcsineWeight, indicator_of_mem hy, Real.sqrt_eq_rpow,
    show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hn]

private theorem arcsine_excision_eq (x ε : ℝ) :
    {y : ℝ | ε < |x - y|} = Iio (x - ε) ∪ Ioi (x + ε) := by
  ext y
  simp only [mem_ofPred_eq, mem_union, mem_Iio, mem_Ioi, lt_abs]
  constructor <;> intro h <;> rcases h with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

private theorem arcsine_excision_interval {x ε : ℝ} (hε : 0 < ε) (hl : -1 < x - ε)
    (hr : x + ε < 1) {f : ℝ → ℝ}
    (hleft : IntervalIntegrable f volume (-1) (x - ε))
    (hright : IntervalIntegrable f volume (x + ε) 1) :
    ∫ y in {y : ℝ | ε < |x - y|} ∩ Ioo (-1) 1, f y =
      (∫ y in (-1 : ℝ)..(x - ε), f y) + ∫ y in (x + ε)..1, f y := by
  have hset : {y : ℝ | ε < |x - y|} ∩ Ioo (-1) 1 =
      Ioo (-1) (x - ε) ∪ Ioo (x + ε) 1 := by
    rw [arcsine_excision_eq]
    ext y
    simp only [mem_inter_iff, mem_union, mem_Iio, mem_Ioi, mem_Ioo]
    constructor
    · rintro ⟨hy | hy, hl', hr'⟩
      · exact Or.inl ⟨hl', hy⟩
      · exact Or.inr ⟨hy, hr'⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨Or.inl h2, h1, by linarith⟩
      · exact ⟨Or.inr h1, by linarith, h2⟩
  rw [hset, intervalIntegral.integral_of_le hl.le, intervalIntegral.integral_of_le hr.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  apply setIntegral_union ?_ measurableSet_Ioo
    (hleft.1.mono_set Ioo_subset_Ioc_self) (hright.1.mono_set Ioo_subset_Ioc_self)
  refine disjoint_left.mpr fun y hy hy' => ?_
  linarith [hy.2, hy'.1]

private theorem arcsine_excision_kernel {x ε : ℝ} (hε : 0 < ε) (hl : -1 < x - ε)
    (hr : x + ε < 1) :
    ∫ y in {y : ℝ | ε < |x - y|} ∩ Ioo (-1) 1, (x - y)⁻¹ =
      Real.log ((1 + x) / (1 - x)) := by
  have hL : ∀ y ∈ Icc (-1) (x - ε), 0 < x - y := fun y hy => by linarith [hy.2]
  have hR : ∀ y ∈ Icc (x + ε) 1, 0 < y - x := fun y hy => by linarith [hy.1]
  have hIL : IntervalIntegrable (fun y : ℝ => (x - y)⁻¹) volume (-1) (x - ε) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hl.le]
    exact (continuousOn_const.sub continuousOn_id).inv₀ fun y hy => (hL y hy).ne'
  have hIR : IntervalIntegrable (fun y : ℝ => (x - y)⁻¹) volume (x + ε) 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hr.le]
    exact (continuousOn_const.sub continuousOn_id).inv₀ fun y hy => by
      change x - y ≠ 0
      linarith [hR y hy]
  rw [arcsine_excision_interval hε hl hr hIL hIR]
  have hl_eq : ∫ y in (-1 : ℝ)..(x - ε), (x - y)⁻¹ =
      -Real.log (x - (x - ε)) - -Real.log (x - (-1)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun y => -Real.log (x - y)) hl.le
      (fun y hy => ?_) (fun y hy => ?_) hIL
    · have h := (Real.continuousAt_log (hL y hy).ne').comp
        ((continuous_const.sub continuous_id).continuousAt (x := y))
      exact h.neg.continuousWithinAt
    · have h := (((hasDerivAt_id y).const_sub x).log (hL y (Ioo_subset_Icc_self hy)).ne').neg
      convert h using 1
      · rfl
      · simp only [id_eq, neg_div, neg_neg, one_div]
  have hr_eq : ∫ y in (x + ε)..1, (x - y)⁻¹ =
      -Real.log (1 - x) - -Real.log (x + ε - x) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun y => -Real.log (y - x)) hr.le
      (fun y hy => ?_) (fun y hy => ?_) hIR
    · have h : ContinuousAt (fun z : ℝ => z - x) y := by fun_prop
      exact (h.log (hR y hy).ne').neg.continuousWithinAt
    · have h := (((hasDerivAt_id y).sub_const x).log (hR y (Ioo_subset_Icc_self hy)).ne').neg
      have he : (x - y)⁻¹ = -(1 / (y - x)) := by
        rw [show x - y = -(y - x) by ring, inv_neg, one_div]
      rw [he]
      exact h
  rw [hl_eq, hr_eq, show x - (x - ε) = ε by ring, show x + ε - x = ε by ring,
    show x - -1 = 1 + x by ring, Real.log_div (by linarith : 1 + x ≠ 0) (by linarith : 1 - x ≠ 0)]
  ring

private theorem arcsine_set_excision_limit {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo (-1 : ℝ) 1))
    (x : ℝ) :
    Tendsto (fun ε : ℝ => ∫ y in {y : ℝ | ε < |x - y|} ∩ Ioo (-1) 1, f y) (𝓝[>] 0)
      (𝓝 (∫ y in Ioo (-1 : ℝ) 1, f y)) := by
  have hm (ε : ℝ) : MeasurableSet {y : ℝ | ε < |x - y|} := by
    rw [arcsine_excision_eq]
    exact measurableSet_Iio.union measurableSet_Ioi
  simp_rw [inter_comm {y : ℝ | _} (Ioo (-1 : ℝ) 1), ← setIntegral_indicator (hm _)]
  refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖f y‖)
    (Eventually.of_forall fun ε => hf.aestronglyMeasurable.indicator (hm ε)) ?_ hf.norm ?_
  · exact Eventually.of_forall fun ε => ae_of_all _ fun y => by
      by_cases hy : ε < |x - y| <;> simp [hy]
  · filter_upwards [ae_restrict_of_ae ((countable_singleton x).ae_notMem volume)] with y hy
    have hxy : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hy))
    refine (tendsto_const_nhds (x := f y)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hxy] with ε hε
    exact (indicator_of_mem (show y ∈ {y : ℝ | ε < |x - y|} from hε.2) f).symm

private theorem arcsine_integral_supported {T : Set ℝ} {f : ℝ → ℝ}
    (h : ∀ y ∉ Ioo (-1 : ℝ) 1, f y = 0) :
    ∫ y in T, f y = ∫ y in T ∩ Ioo (-1 : ℝ) 1, f y := by
  rw [← setIntegral_indicator measurableSet_Ioo]
  congr 1
  ext y
  by_cases hy : y ∈ Ioo (-1 : ℝ) 1
  · rw [indicator_of_mem hy]
  · rw [indicator_of_notMem hy, h y hy]

/-- The finite Hilbert transform of the arcsine density vanishes in the open interval. -/
private theorem tendsto_arcsineHilbert {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    Tendsto (fun ε : ℝ => ∫ y in {y : ℝ | ε < |x - y|}, arcsineWeight y / (x - y))
      (𝓝[>] 0) (𝓝 0) := by
  let D : ℝ → ℝ := fun y => ((1 - y ^ 2) ^ (-1 / 2 : ℝ) - (1 - x ^ 2) ^ (-1 / 2 : ℝ)) / (x - y)
  have hD : IntervalIntegrable D volume (-1) 1 :=
    HilbertTransform.intervalIntegrable_divDiff_rpow (by norm_num) hx
  have hL := arcsine_set_excision_limit (hD.1.mono_set Ioo_subset_Ioc_self) x
  have hzero := finiteHilbert_eq (γ := -1 / 2) (by norm_num) hx
  simp only [show 2 * (-1 / 2 : ℝ) + 1 = 0 by norm_num, zero_mul] at hzero
  rw [finiteHilbert, intervalIntegral.integral_of_le (by norm_num),
    integral_Ioc_eq_integral_Ioo] at hzero
  change (∫ y in Ioo (-1 : ℝ) 1, D y) +
    (1 - x ^ 2) ^ (-1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x)) = 0 at hzero
  rw [← arcsineWeight_eq hx] at hzero
  have h := hL.add_const (arcsineWeight x * Real.log ((1 + x) / (1 - x)))
  rw [hzero] at h
  apply h.congr'
  have hδ : 0 < min (x + 1) (1 - x) := lt_min (by linarith [hx.1]) (by linarith [hx.2])
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  have hl : -1 < x - ε := by linarith [lt_of_lt_of_le hε.2 (min_le_left _ _)]
  have hr : x + ε < 1 := by linarith [lt_of_lt_of_le hε.2 (min_le_right _ _)]
  rw [arcsine_integral_supported (f := fun y => arcsineWeight y / (x - y))
    (fun y hy => by rw [arcsineWeight, indicator_of_notMem hy, zero_div]),
    ← arcsine_excision_kernel hε.1 hl hr, ← integral_const_mul]
  have hT : MeasurableSet ({y : ℝ | ε < |x - y|} ∩ Ioo (-1) 1) := by
    rw [arcsine_excision_eq]
    exact (measurableSet_Iio.union measurableSet_Ioi).inter measurableSet_Ioo
  rw [← integral_add]
  · apply setIntegral_congr_fun hT
    intro y hy
    simp only [D, arcsineWeight_eq hx, arcsineWeight_eq hy.2, div_eq_mul_inv]
    ring
  · exact hD.1.mono_set fun _ hy => Ioo_subset_Ioc_self hy.2
  · refine (integrableOn_const (C := ε⁻¹ * |arcsineWeight x|) ?_).mono' ?_ ?_
    · exact (lt_of_le_of_lt (measure_mono inter_subset_right)
        (isCompact_Icc.measure_lt_top |>.trans_le' (measure_mono Ioo_subset_Icc_self))).ne
    · exact (measurable_const.mul (by fun_prop)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hT] with y hy
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hε.1 hy.1.le) (abs_nonneg _)

private theorem integrable_arcsineWeight : Integrable arcsineWeight := by
  rw [arcsineWeight, integrable_indicator_iff measurableSet_Ioo]
  refine ((HilbertTransform.intervalIntegrable_one_sub_sq_rpow
    (γ := -1 / 2) (by norm_num)).1.mono_set Ioo_subset_Ioc_self).congr_fun ?_ measurableSet_Ioo
  intro y hy
  simpa only [arcsineWeight, indicator_of_mem hy] using (arcsineWeight_eq hy).symm

private theorem integrableOn_arcsineWeight_div_pow (x : ℝ) {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    IntegrableOn (fun y => arcsineWeight y / (x - y) ^ n) {y : ℝ | ε < |x - y|} := by
  have hT : MeasurableSet {y : ℝ | ε < |x - y|} := by
    rw [arcsine_excision_eq]
    exact measurableSet_Iio.union measurableSet_Ioi
  refine (integrable_arcsineWeight.norm.const_mul (ε ^ n)⁻¹).restrict.mono' ?_ ?_
  · have hm : Measurable arcsineWeight :=
      (by fun_prop : Measurable (fun y : ℝ => (√(1-y^2))⁻¹)).indicator measurableSet_Ioo
    exact (hm.div (by fun_prop)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hT] with y hy
    rw [norm_div, norm_pow, Real.norm_eq_abs, div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (inv_anti₀ (pow_pos hε n) (pow_le_pow_left₀ hε.le hy.le n)) (abs_nonneg _)

private theorem arcsine_excision_inv_sq (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun y => ((x - y) ^ 2)⁻¹) {y : ℝ | ε < |x - y|} ∧
      (∫ y in {y : ℝ | ε < |x - y|}, ((x - y) ^ 2)⁻¹) = 2 / ε := by
  let f : ℝ → ℝ := fun y => (y ^ 2)⁻¹
  have hf : ∀ y ∈ Ioi ε, y ^ (-2 : ℝ) = f y := by
    intro y hy
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hε.trans hy).le,
      Real.rpow_natCast]
  have hi := (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) hε).congr_fun hf measurableSet_Ioi
  have hI : ∫ y in Ioi ε, f y = ε⁻¹ := by
    rw [← setIntegral_congr_fun measurableSet_Ioi hf, integral_Ioi_rpow_of_lt (by norm_num) hε]
    norm_num [Real.rpow_neg hε.le]
  let e : ℝ ≃ₜ ℝ := (Homeomorph.neg ℝ).trans (Homeomorph.addLeft x)
  let e' : ℝ ≃ₜ ℝ := Homeomorph.addRight (-x)
  have he : MeasurePreserving e (volume : Measure ℝ) volume :=
    (measurePreserving_add_left volume x).comp (Measure.measurePreserving_neg volume)
  have he' : MeasurePreserving e' (volume : Measure ℝ) volume :=
    measurePreserving_add_right volume (-x)
  have hL : e ⁻¹' Ioi ε = Iio (x - ε) := by
    ext y; change ε < x + -y ↔ y < x - ε; constructor <;> intro h <;> linarith
  have hR : e' ⁻¹' Ioi ε = Ioi (x + ε) := by
    ext y; change ε < y + -x ↔ x + ε < y; constructor <;> intro h <;> linarith
  have hfc : f ∘ e = fun y => ((x - y) ^ 2)⁻¹ := by
    ext y
    change ((x + -y) ^ 2)⁻¹ = _
    rw [sub_eq_add_neg]
  have hfc' : f ∘ e' = fun y => ((x - y) ^ 2)⁻¹ := by
    ext y
    change ((y + -x) ^ 2)⁻¹ = _
    rw [show y + -x = -(x - y) by ring, neg_sq]
  have hiL := (he.integrableOn_comp_preimage e.measurableEmbedding).2 hi
  have hiR := (he'.integrableOn_comp_preimage e'.measurableEmbedding).2 hi
  rw [hL, hfc] at hiL
  rw [hR, hfc'] at hiR
  have hIL := he.setIntegral_preimage_emb e.measurableEmbedding f (Ioi ε)
  have hIR := he'.setIntegral_preimage_emb e'.measurableEmbedding f (Ioi ε)
  change (∫ y in e ⁻¹' Ioi ε, (f ∘ e) y) = _ at hIL
  change (∫ y in e' ⁻¹' Ioi ε, (f ∘ e') y) = _ at hIR
  rw [hL, hfc, hI] at hIL
  rw [hR, hfc', hI] at hIR
  have hdis : Disjoint (Iio (x - ε)) (Ioi (x + ε)) :=
    disjoint_left.mpr fun y hy hy' => by linarith [show y < x - ε from hy, show x + ε < y from hy']
  rw [arcsine_excision_eq]
  exact ⟨hiL.union hiR, by rw [setIntegral_union hdis measurableSet_Ioi hiL hiR, hIL, hIR]; ring⟩

private theorem hasDerivAt_arcsine_sqrt {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun y : ℝ => √(1 - y ^ 2)) (-y / √(1 - y ^ 2)) y := by
  have hu : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have h := ((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_pow 2 y)).sqrt hu.ne'
  convert h using 1
  simp [Pi.sub_apply]
  ring

private theorem arcsine_primitive_deriv {x y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) (hxy : x ≠ y) :
    HasDerivAt (fun y : ℝ => √(1 - y ^ 2) / (x - y))
      ((1 - x * y) / (x - y) ^ 2 * (1 - y ^ 2) ^ (-1 / 2 : ℝ)) y := by
  have hu : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have hs := Real.sqrt_pos.mpr hu
  have h := (hasDerivAt_arcsine_sqrt hy).div ((hasDerivAt_id y).const_sub x) (sub_ne_zero.mpr hxy)
  convert h using 1
  · ext z
    simp [Pi.div_apply]
  · rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hu.le, ← Real.sqrt_eq_rpow]
    simp only [sub_neg_eq_add, mul_neg, id_eq]
    field_simp [hs.ne', sub_ne_zero.mpr hxy]
    rw [Real.sq_sqrt hu.le]
    ring

private theorem arcsine_excision_derivative {x ε : ℝ} (hε : 0 < ε) (hl : -1 < x - ε)
    (hr : x + ε < 1) :
    ∫ y in {y : ℝ | ε < |x - y|}, (1 - x * y) / (x - y) ^ 2 * arcsineWeight y =
      (√(1 - (x - ε) ^ 2) + √(1 - (x + ε) ^ 2)) / ε := by
  let f : ℝ → ℝ := fun y => (1 - x * y) / (x - y) ^ 2 * (1 - y ^ 2) ^ (-1 / 2 : ℝ)
  let F : ℝ → ℝ := fun y => √(1 - y ^ 2) / (x - y)
  have hleft : ∀ y ∈ Icc (-1) (x - ε), x - y ≠ 0 := fun y hy => by linarith [hy.2]
  have hright : ∀ y ∈ Icc (x + ε) 1, x - y ≠ 0 := fun y hy => by linarith [hy.1]
  have hL : Icc (-1 : ℝ) (x - ε) ⊆ Icc (-1) 1 := Icc_subset_Icc_right (by linarith)
  have hR : Icc (x + ε) 1 ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc_left (by linarith)
  have hi := HilbertTransform.intervalIntegrable_one_sub_sq_rpow (γ := -1 / 2) (by norm_num)
  have hIL : IntervalIntegrable f volume (-1) (x - ε) := by
    refine (hi.mono_set (by rwa [uIcc_of_le hl.le, uIcc_of_le (by norm_num)])).continuousOn_mul ?_
    rw [uIcc_of_le hl.le]
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy => pow_ne_zero _ (hleft y hy)
  have hIR : IntervalIntegrable f volume (x + ε) 1 := by
    refine (hi.mono_set (by rwa [uIcc_of_le hr.le, uIcc_of_le (by norm_num)])).continuousOn_mul ?_
    rw [uIcc_of_le hr.le]
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy => pow_ne_zero _ (hright y hy)
  have hF {s : Set ℝ} (h : ∀ y ∈ s, x - y ≠ 0) : ContinuousOn F s :=
    ContinuousOn.div (by fun_prop) (by fun_prop) h
  have hFleft : ∫ y in (-1 : ℝ)..(x - ε), f y = F (x - ε) - F (-1) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hl.le (hF hleft) ?_ hIL
    intro y hy
    exact arcsine_primitive_deriv ⟨hy.1, by linarith [hy.2]⟩
      (sub_ne_zero.mp (hleft y (Ioo_subset_Icc_self hy)))
  have hFright : ∫ y in (x + ε)..1, f y = F 1 - F (x + ε) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.le (hF hright) ?_ hIR
    intro y hy
    exact arcsine_primitive_deriv ⟨by linarith [hy.1], hy.2⟩
      (sub_ne_zero.mp (hright y (Ioo_subset_Icc_self hy)))
  have hT : MeasurableSet ({y : ℝ | ε < |x - y|} ∩ Ioo (-1) 1) := by
    rw [arcsine_excision_eq]
    exact (measurableSet_Iio.union measurableSet_Ioi).inter measurableSet_Ioo
  rw [arcsine_integral_supported (fun y hy => by simp [arcsineWeight, hy]),
    setIntegral_congr_fun hT (g := f) (fun y hy => by rw [arcsineWeight_eq hy.2]),
    arcsine_excision_interval hε hl hr hIL hIR, hFleft, hFright]
  simp only [F, neg_sq, one_pow, sub_self, Real.sqrt_zero, zero_div, sub_zero, zero_sub]
  rw [show x - (x - ε) = ε by ring, show x - (x + ε) = -ε by ring, div_neg, neg_neg, add_div]

/-- The arcsine density has zero hypersingular principal value in the open interval. -/
private theorem tendsto_arcsineHypersingular {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    Tendsto (fun ε : ℝ => ∫ y in {y : ℝ | ε < |x - y|},
      (arcsineWeight x - arcsineWeight y) / (x - y) ^ 2) (𝓝[>] 0) (𝓝 0) := by
  let F : ℝ → ℝ := fun y => √(1 - y ^ 2)
  have hF := hasDerivAt_arcsine_sqrt hx
  have hplus := hF.tendsto_slope_zero_right
  have hneg : Tendsto (fun e : ℝ => -e) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [neg_zero] using ((continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with e he
      exact neg_ne_zero.mpr (show 0 < e from he).ne'
  have hminus := hF.tendsto_slope_zero.comp hneg
  have hSym : Tendsto (fun ε : ℝ => (2 * F x - (F (x - ε) + F (x + ε))) / ε)
      (𝓝[>] 0) (𝓝 0) := by
    have h := hminus.sub hplus
    rw [sub_self] at h
    refine h.congr fun ε => ?_
    simp only [Function.comp_apply, smul_eq_mul, ← sub_eq_add_neg, div_eq_mul_inv, F]
    ring
  have hu : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hlim := (hSym.add ((tendsto_arcsineHilbert hx).const_mul x)).div_const (1 - x ^ 2)
  simp only [mul_zero, add_zero, zero_div] at hlim
  refine hlim.congr' ?_
  have hδ : 0 < min (x + 1) (1 - x) := lt_min (by linarith [hx.1]) (by linarith [hx.2])
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  have hl : -1 < x - ε := by linarith [lt_of_lt_of_le hε.2 (min_le_left _ _)]
  have hr : x + ε < 1 := by linarith [lt_of_lt_of_le hε.2 (min_le_right _ _)]
  let T := {y : ℝ | ε < |x - y|}
  let J : ℝ := ∫ y in T, arcsineWeight y / (x - y)
  let K : ℝ := ∫ y in T, arcsineWeight y / (x - y) ^ 2
  have hi1 : IntegrableOn (fun y => arcsineWeight y / (x - y)) T := by
    simpa using integrableOn_arcsineWeight_div_pow x hε.1 1
  have hi2 : IntegrableOn (fun y => arcsineWeight y / (x - y) ^ 2) T :=
    integrableOn_arcsineWeight_div_pow x hε.1 2
  have hT : MeasurableSet T := by
    dsimp [T]; rw [arcsine_excision_eq]; exact measurableSet_Iio.union measurableSet_Ioi
  have hI : (1 - x ^ 2) * K + x * J = (F (x - ε) + F (x + ε)) / ε := by
    dsimp only [J, K]
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hi2.const_mul _) (hi1.const_mul _)]
    rw [← arcsine_excision_derivative hε.1 hl hr]
    refine setIntegral_congr_fun hT fun y hy => ?_
    have hxy : x - y ≠ 0 := by
      exact abs_ne_zero.mp (ne_of_gt (hε.1.trans hy))
    field_simp [hxy]
    ring
  obtain ⟨hki, hk⟩ := arcsine_excision_inv_sq x hε.1
  have hsum : ∫ y in T, (arcsineWeight x - arcsineWeight y) / (x - y) ^ 2 =
      arcsineWeight x * (2 / ε) - K := by
    simp only [sub_div]
    have hi : IntegrableOn (fun y => arcsineWeight x / (x - y) ^ 2) T := by
      simpa only [T, IntegrableOn, div_eq_mul_inv] using hki.const_mul (arcsineWeight x)
    rw [integral_sub hi hi2]
    change (∫ y in T, arcsineWeight x * ((x - y) ^ 2)⁻¹) - K = _
    rw [integral_const_mul, hk]
  have hw : (1 - x ^ 2) * arcsineWeight x = F x := by
    rw [arcsineWeight, indicator_of_mem hx]
    change _ * (F x)⁻¹ = F x
    rw [← div_eq_mul_inv, div_eq_iff (Real.sqrt_pos.mpr hu).ne', ← pow_two]
    exact (Real.sq_sqrt hu.le).symm
  change ((2 * F x - (F (x - ε) + F (x + ε))) / ε + x * J) / (1 - x ^ 2) = _
  rw [hsum, div_eq_iff hu.ne']
  rw [sub_mul, mul_right_comm, mul_comm (arcsineWeight x), hw]
  linear_combination hI

private theorem arcsineWeight_nonneg' (y : ℝ) : 0 ≤ arcsineWeight y :=
  indicator_nonneg (fun _ _ => inv_nonneg.mpr (sqrt_nonneg _)) y

private theorem arcsineWeight_measurable' : Measurable arcsineWeight := by
  exact Measurable.indicator (by fun_prop) measurableSet_Ioo

private noncomputable def arcsineWeightNN (y : ℝ) : ℝ≥0 :=
  ⟨arcsineWeight y, arcsineWeight_nonneg' y⟩

private theorem arcsineWeightNN_measurable : Measurable arcsineWeightNN :=
  arcsineWeight_measurable'.subtype_mk

private theorem measureT_eq_arcsineWeight :
    Polynomial.Chebyshev.measureT =
      (volume : Measure ℝ).withDensity (fun y => (arcsineWeightNN y : ENNReal)) := by
  rw [Polynomial.Chebyshev.measureT, restrict_withDensity measurableSet_Ioc,
    ← withDensity_indicator measurableSet_Ioc]
  congr 1
  funext y
  by_cases hy : y ∈ Ioo (-1 : ℝ) 1
  · rw [indicator_of_mem (Ioo_subset_Ioc_self hy)]
    congr 1
    apply NNReal.eq
    simp only [arcsineWeightNN, arcsineWeight, NNReal.coe_mk, indicator_of_mem hy, Real.sqrt_inv]
    rfl
  · have hy' : y = 1 ∨ y ∉ Ioc (-1 : ℝ) 1 := by
      by_cases h : y ∈ Ioc (-1 : ℝ) 1
      · exact Or.inl (le_antisymm h.2 (by by_contra! hh; exact hy ⟨h.1, hh⟩))
      · exact Or.inr h
    rcases hy' with rfl | hn
    · norm_num [arcsineWeightNN, arcsineWeight]; rfl
    · simp [arcsineWeightNN, arcsineWeight, hn, hy]; rfl

private theorem integral_measureT_eq_arcsineWeight (f : ℝ → ℝ) :
    ∫ y, f y ∂Polynomial.Chebyshev.measureT = ∫ y, arcsineWeight y * f y := by
  rw [measureT_eq_arcsineWeight, integral_withDensity_eq_integral_smul arcsineWeightNN_measurable]
  rfl

private theorem integrable_arcsineWeight_mul {f : ℝ → ℝ}
    (hf : Integrable f Polynomial.Chebyshev.measureT) :
    Integrable (fun y => arcsineWeight y * f y) := by
  rw [measureT_eq_arcsineWeight] at hf
  exact (integrable_withDensity_iff_integrable_coe_smul arcsineWeightNN_measurable).mp hf

private theorem abs_sin_nat_mul_le (n : ℕ) (θ : ℝ) :
    |Real.sin (n * θ)| ≤ n * |Real.sin θ| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, Real.sin_add]
    calc
      |Real.sin (n * θ) * Real.cos θ + Real.cos (n * θ) * Real.sin θ| ≤
          |Real.sin (n * θ)| * |Real.cos θ| + |Real.cos (n * θ)| * |Real.sin θ| := by
        simpa only [abs_mul] using abs_add_le (Real.sin (n * θ) * Real.cos θ)
          (Real.cos (n * θ) * Real.sin θ)
      _ ≤ (n * |Real.sin θ|) * 1 + 1 * |Real.sin θ| := by
        gcongr
        · exact Real.abs_cos_le_one _
        · exact Real.abs_cos_le_one _
      _ = _ := by ring

private theorem abs_cos_nat_mul_sub_le (n : ℕ) (θ φ : ℝ) :
    |Real.cos (n * θ) - Real.cos (n * φ)| ≤ (n : ℝ) ^ 2 * |Real.cos θ - Real.cos φ| := by
  rw [Real.cos_sub_cos, Real.cos_sub_cos (x := θ), abs_mul, abs_mul,
    abs_mul, abs_mul]
  simp only [abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  rw [show ((n : ℝ) * θ + n * φ) / 2 = n * ((θ + φ) / 2) by ring,
    show ((n : ℝ) * θ - n * φ) / 2 = n * ((θ - φ) / 2) by ring]
  calc
    _ ≤ 2 * ((n : ℝ) * |Real.sin ((θ + φ) / 2)|) * ((n : ℝ) * |Real.sin ((θ - φ) / 2)|) := by
      gcongr <;> exact abs_sin_nat_mul_le n _
    _ = _ := by ring

private noncomputable def chebMode (n : ℕ) (x : ℝ) : ℝ :=
  Real.cos (n * arccos x)

private noncomputable def modeDiff (n : ℕ) (x y : ℝ) : ℝ :=
  (chebMode n x - chebMode n y) / (x - y)

private theorem ae_measureT_ne (x : ℝ) : ∀ᵐ y ∂Polynomial.Chebyshev.measureT, y ≠ x := by
  have hvol : ∀ᵐ y : ℝ, y ≠ x := compl_mem_ae_iff.mpr (measure_singleton x)
  unfold Polynomial.Chebyshev.measureT
  exact ae_restrict_of_ae ((withDensity_absolutelyContinuous volume _) hvol)

private theorem ae_measureT_mem_Ioo : ∀ᵐ y ∂Polynomial.Chebyshev.measureT, y ∈ Ioo (-1 : ℝ) 1 := by
  have h : ∀ᵐ y ∂Polynomial.Chebyshev.measureT, y ∈ Ioc (-1 : ℝ) 1 := by
    unfold Polynomial.Chebyshev.measureT
    exact ae_restrict_mem measurableSet_Ioc
  filter_upwards [h, ae_measureT_ne 1] with y hy hne
  exact ⟨hy.1, lt_of_le_of_ne hy.2 hne⟩

private theorem modeDiff_integrable (n : ℕ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    Integrable (modeDiff n x) Polynomial.Chebyshev.measureT := by
  have hcont : Continuous (chebMode n) := by unfold chebMode; fun_prop
  have hd : DifferentiableAt ℝ (chebMode n) x := by
    have h := (Real.hasDerivAt_arccos (ne_of_gt hx.1) (ne_of_lt hx.2)).const_mul (n : ℝ)
    exact (Real.hasDerivAt_cos _).comp x h |>.differentiableAt
  have hi : Integrable (dslope (chebMode n) x) Polynomial.Chebyshev.measureT :=
    Polynomial.Chebyshev.integrable_measureT
      (((continuousOn_dslope univ_mem).mpr ⟨hcont.continuousOn, hd⟩).mono (subset_univ _))
  refine hi.congr ?_
  filter_upwards [ae_measureT_ne x] with y hy
  rw [dslope_of_ne _ hy, slope_def_field, modeDiff, ← neg_div_neg_eq]
  simp [neg_sub]

private theorem chebMode_integral_ne_zero {n : ℕ} (hn : n ≠ 0) :
    ∫ y, chebMode n y ∂Polynomial.Chebyshev.measureT = 0 := by
  rw [← Polynomial.Chebyshev.integral_eval_T_real_measureT_of_ne_zero (n := n)
    (by exact_mod_cast hn)]
  refine integral_congr_ae ?_
  filter_upwards [ae_measureT_mem_Ioo] with y hy
  rw [← cos_arccos hy.1.le hy.2.le, Polynomial.Chebyshev.T_real_cos]
  push_cast
  rw [chebMode, Real.arccos_cos (Real.arccos_nonneg y) (Real.arccos_le_pi y)]

private theorem integral_modeDiff (n : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    ∫ y, modeDiff n (Real.cos θ) y ∂Polynomial.Chebyshev.measureT =
      π * Real.sin (n * θ) / Real.sin θ := by
  let x := Real.cos θ
  have hx : x ∈ Ioo (-1 : ℝ) 1 := Real.mapsTo_cos_Ioo hθ
  have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have h1 : ∀ y ∈ Ioo (-1 : ℝ) 1, chebMode 1 y = y := fun y hy => by
    simp [chebMode, cos_arccos hy.1.le hy.2.le]
  have hrec : ∀ n : ℕ, ∀ y ∈ Ioo (-1 : ℝ) 1,
      chebMode (n + 2) y = 2 * y * chebMode (n + 1) y - chebMode n y := by
    intro n y hy
    have e := congrArg₂ (· + ·) (Real.cos_add ((n + 1 : ℕ) * arccos y) (arccos y))
      (Real.cos_sub ((n + 1 : ℕ) * arccos y) (arccos y))
    have e1 : (((n + 1 : ℕ) : ℝ) * arccos y) + arccos y = (n + 2 : ℕ) * arccos y := by
      push_cast; ring
    have e2 : (((n + 1 : ℕ) : ℝ) * arccos y) - arccos y = n * arccos y := by push_cast; ring
    rw [e1, e2, cos_arccos hy.1.le hy.2.le] at e
    dsimp [chebMode]
    linarith
  have hrecs : ∀ n : ℕ, Real.sin ((n + 2 : ℕ) * θ) =
      2 * Real.cos θ * Real.sin ((n + 1 : ℕ) * θ) - Real.sin (n * θ) := by
    intro n
    have e := congrArg₂ (· + ·) (Real.sin_add ((n + 1 : ℕ) * θ) θ)
      (Real.sin_sub ((n + 1 : ℕ) * θ) θ)
    have e1 : (((n + 1 : ℕ) : ℝ) * θ) + θ = (n + 2 : ℕ) * θ := by push_cast; ring
    have e2 : (((n + 1 : ℕ) : ℝ) * θ) - θ = n * θ := by push_cast; ring
    rw [e1, e2] at e
    linarith [show Real.sin ((n + 1 : ℕ) * θ) * Real.cos θ =
      Real.cos θ * Real.sin ((n + 1 : ℕ) * θ) from mul_comm _ _]
  change ∫ y, modeDiff n x y ∂Polynomial.Chebyshev.measureT = _
  induction n using Nat.twoStepInduction with
  | zero => simp [modeDiff, chebMode]
  | one =>
    have heq : modeDiff 1 x =ᵐ[Polynomial.Chebyshev.measureT] fun _ => 1 := by
      filter_upwards [ae_measureT_mem_Ioo, ae_measureT_ne x] with y hy hne
      simp [modeDiff, h1 x hx, h1 y hy, sub_ne_zero.mpr hne.symm]
    rw [integral_congr_ae heq, Polynomial.Chebyshev.integral_measureT_eq_integral_cos]
    simp [hsin]
  | more n hn hn₁ =>
    have heq : modeDiff (n + 2) x =ᵐ[Polynomial.Chebyshev.measureT] fun y =>
        (2 * x * modeDiff (n + 1) x y - modeDiff n x y) + 2 * chebMode (n + 1) y := by
      filter_upwards [ae_measureT_mem_Ioo, ae_measureT_ne x] with y hy hne
      simp only [modeDiff, hrec n x hx, hrec n y hy]
      field_simp [sub_ne_zero.mpr hne.symm]
      ring
    have hc : Integrable (chebMode (n + 1)) Polynomial.Chebyshev.measureT :=
      Polynomial.Chebyshev.integrable_measureT (by unfold chebMode; fun_prop)
    have hi := modeDiff_integrable n hx
    have hi₁ : Integrable (fun y => 2 * x * modeDiff (n + 1) x y) Polynomial.Chebyshev.measureT :=
      (modeDiff_integrable (n + 1) hx).const_mul (2 * x)
    have hd : Integrable (fun y => 2 * x * modeDiff (n + 1) x y - modeDiff n x y)
        Polynomial.Chebyshev.measureT := hi₁.sub hi
    rw [integral_congr_ae heq, integral_add hd (hc.const_mul 2),
      integral_sub hi₁ hi, integral_const_mul, integral_const_mul,
      chebMode_integral_ne_zero (by omega), mul_zero, add_zero, hn, hn₁, hrecs]
    dsimp [x]
    ring

private theorem norm_modeDiff_le (n : ℕ) {x y : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1)
    (hy : y ∈ Ioo (-1 : ℝ) 1) : ‖modeDiff n x y‖ ≤ (n : ℝ) ^ 2 := by
  have h := abs_cos_nat_mul_sub_le n (arccos x) (arccos y)
  rw [cos_arccos hx.1.le hx.2.le, cos_arccos hy.1.le hy.2.le] at h
  by_cases hxy : x = y
  · simp [modeDiff, hxy]
  rw [modeDiff, Real.norm_eq_abs, abs_div, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hxy))]
  exact h

/-- The nonsingular portion of the arcsine Hilbert transform, evaluated by cosine modes. -/
private theorem integral_arcsine_sub_powerSeries {a : ℕ → ℝ} {C ρ : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ : ρ < 1) (ha : ∀ p, |a p| ≤ C * ρ ^ p)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    let q := fun x => ‖powerSeries a (circlePoint (arccos x))‖ ^ 2 / 2
    (∫ y, (q y - q (Real.cos θ)) / (Real.cos θ - y) ∂Polynomial.Chebyshev.measureT) =
      -(π / 2) * hilbertModSq a θ / Real.sin θ := by
  let μ := Polynomial.Chebyshev.measureT
  let x := Real.cos θ
  let q := fun x => ‖powerSeries a (circlePoint (arccos x))‖ ^ 2 / 2
  let g : ℕ → ℝ → ℝ := fun k y => autocorr a (k + 1) * chebMode (k + 1) y
  let F : ℕ → ℝ → ℝ := fun k y => -autocorr a (k + 1) * modeDiff (k + 1) x y
  let b : ℕ → ℝ := fun k => ((k + 1 : ℕ) : ℝ) ^ 2 * |autocorr a (k + 1)|
  have hx : x ∈ Ioo (-1 : ℝ) 1 := Real.mapsTo_cos_Ioo hθ
  have hq (y : ℝ) : q y = autocorr a 0 / 2 + ∑' k, g k y := by
    dsimp [q, g, chebMode]
    rw [powerSeries_norm_sq_eq_tsum_cos hρ₀ hρ ha]
    push_cast
    ring
  have hB : Summable b := (summable_nat_add_iff 1).mpr
    (summable_geometric_bound hρ₀ hρ (abs_autocorr_le hρ₀ hρ ha) 2)
  have hG (y : ℝ) : Summable fun k => g k y := by
    refine ((summable_nat_add_iff 1).mpr (by
      simpa only [pow_zero, one_mul] using
        summable_geometric_bound hρ₀ hρ (abs_autocorr_le hρ₀ hρ ha) 0 :
        Summable fun k : ℕ => |autocorr a k|)).of_norm_bounded fun k => ?_
    simp only [g, chebMode, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hF (k : ℕ) : Integrable (F k) μ :=
    (modeDiff_integrable (k + 1) hx).const_mul _
  have hFb (k : ℕ) : ∀ᵐ y ∂μ, ‖F k y‖ ≤ b k := by
    filter_upwards [ae_measureT_mem_Ioo] with y hy
    rw [show F k y = -autocorr a (k + 1) * modeDiff (k + 1) x y from rfl,
      norm_mul, norm_neg, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (norm_modeDiff_le (k + 1) hx hy) (abs_nonneg _)).trans_eq
      (mul_comm _ _)
  have hFsum : Summable fun k : ℕ => ∫ y, ‖F k y‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _) (fun k => ?_)
      (hB.mul_right π)
    have hc : Integrable (fun _ : ℝ => b k) μ :=
      Polynomial.Chebyshev.integrable_measureT continuousOn_const
    calc
      (∫ y, ‖F k y‖ ∂μ) ≤ ∫ _ : ℝ, b k ∂μ := integral_mono_ae (hF k).norm hc (hFb k)
      _ = b k * π := by rw [Polynomial.Chebyshev.integral_measureT_eq_integral_cos]; simp [mul_comm]
  have hseries (y : ℝ) : (q y - q x) / (x - y) = ∑' k : ℕ, F k y := by
    rw [hq y, hq x, add_sub_add_left_eq_sub, ← (hG y).tsum_sub (hG x), ← tsum_div_const]
    apply tsum_congr
    intro k
    dsimp [g, F, modeDiff]
    ring
  change (∫ y, (q y - q x) / (x - y) ∂μ) = _
  simp_rw [hseries]
  rw [← integral_tsum_of_summable_integral_norm hF hFsum]
  simp only [F, μ, x, integral_const_mul, integral_modeDiff _ hθ]
  rw [hilbertModSq, ← mul_assoc, ← tsum_mul_left, ← tsum_div_const]
  apply tsum_congr
  intro k
  push_cast
  ring

private theorem hasDerivAt_hilbertModSq {a : ℕ → ℝ} {C ρ : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ : ρ < 1) (ha : ∀ p, |a p| ≤ C * ρ ^ p) (θ : ℝ) :
    HasDerivAt (hilbertModSq a) (lambdaModSq a θ) θ := by
  let g : ℕ → ℝ → ℝ := fun k t => autocorr a (k + 1) * Real.sin (((k : ℝ) + 1) * t)
  let g' : ℕ → ℝ → ℝ := fun k t => ((k : ℝ) + 1) * autocorr a (k + 1) * Real.cos (((k : ℝ) + 1) * t)
  let b : ℕ → ℝ := fun k => ((k : ℝ) + 1) * |autocorr a (k + 1)|
  have hb : Summable b := by
    simpa only [b, Nat.cast_add, Nat.cast_one, pow_one] using
      (summable_nat_add_iff 1).mpr (summable_geometric_bound hρ₀ hρ (abs_autocorr_le hρ₀ hρ ha) 1)
  have hd (k : ℕ) (t : ℝ) : HasDerivAt (g k) (g' k t) t := by
    have h := (Real.hasDerivAt_sin (((k : ℝ) + 1) * t)).comp t
      ((hasDerivAt_id t).const_mul ((k : ℝ) + 1))
    convert h.const_mul (autocorr a (k + 1)) using 1
    · rfl
    · dsimp [g']
      ring
  have hbd (k : ℕ) (t : ℝ) : ‖g' k t‖ ≤ b k := by
    dsimp [g', b]
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ k + 1)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have h0 : Summable fun k : ℕ => g k 0 := by simp [g]
  exact (hasDerivAt_tsum hb hd hbd h0 θ).const_mul 2

/-- The weighted Taylor remainder is the regular part of the hypersingular integral.
The other two terms are the hypersingular and Cauchy integrals of the weight itself. -/
private theorem tendsto_hypersingular_mul_of_remainder {W q : ℝ → ℝ}
    {x : ℝ} (hx : |x| ≤ 1) (hWm : Measurable W) (hWi : Integrable W)
    (hR : Integrable (fun y => W y * ((q x - q y - deriv q x * (x - y)) / (x - y) ^ 2)))
    (hW₁ : Tendsto (fun ε : ℝ => ∫ y in {y | ε < |x - y|}, W y / (x - y))
      (𝓝[>] 0) (𝓝 0))
    (hW₂ : Tendsto (fun ε : ℝ => ∫ y in {y | ε < |x - y|}, (W x - W y) / (x - y) ^ 2)
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε : ℝ => ∫ y in {y | ε < |x - y|},
      (W x * q x - W y * q y) / (x - y) ^ 2) (𝓝[>] 0)
      (𝓝 (∫ y, W y * ((q x - q y - deriv q x * (x - y)) / (x - y) ^ 2))) := by
  let E : ℝ → Set ℝ := fun ε => {y | ε < |x - y|}
  let R : ℝ → ℝ := fun y => W y * ((q x - q y - deriv q x * (x - y)) / (x - y) ^ 2)
  have hRt := tendsto_setIntegral_excision (f := R) hR
    (d := fun y => |x - y|) (by fun_prop)
    (fun y hy => by simp [R, sub_eq_zero.mp (abs_eq_zero.mp hy)]) (fun _ => abs_nonneg _)
  have h := ((hW₂.const_mul (q x)).add (hW₁.const_mul (deriv q x))).add hRt
  simp only [mul_zero, add_zero, zero_add] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hEm : MeasurableSet (E ε) := measurableSet_lt measurable_const (by fun_prop)
  have hsub : ∀ y ∈ E ε, 0 < |x - y| := fun y hy => hε.trans hy
  have hWi₁ : IntegrableOn (fun y => W y / (x - y)) (E ε) := by
    refine ((hWi.norm.mul_const ε⁻¹).integrableOn (s := E ε)).mono'
      (hWm.div (by fun_prop)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hEm] with y hy
    rw [norm_div, Real.norm_eq_abs (x - y), div_eq_mul_inv]
    gcongr
    exact (show ε < |x - y| from hy).le
  have hKi : IntegrableOn (fun y => ((x - y) ^ 2)⁻¹) (E ε) := by
    refine ((integrable_inv_one_add_sq.const_mul (2 + 3 / ε ^ 2)).integrableOn (s := E ε)).mono'
      (by fun_prop) ?_
    filter_upwards [ae_restrict_mem hEm] with y hy
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_sub_sq_le_of_separated hx hε (show ε < |x - y| from hy).le
  have hWi₂ : IntegrableOn (fun y => W y / (x - y) ^ 2) (E ε) := by
    refine ((hWi.norm.mul_const (ε ^ 2)⁻¹).integrableOn (s := E ε)).mono'
      (hWm.div (by fun_prop)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hEm] with y hy
    rw [norm_div, Real.norm_of_nonneg (sq_nonneg _), div_eq_mul_inv, ← sq_abs (x - y)]
    gcongr
    exact (show ε < |x - y| from hy).le
  have hI₂ : IntegrableOn (fun y => (W x - W y) / (x - y) ^ 2) (E ε) := by
    refine ((hKi.const_mul (W x)).sub hWi₂).congr (ae_of_all _ fun y => ?_)
    simp only [Pi.sub_apply, div_eq_mul_inv]
    ring
  change (q x * ∫ y in E ε, (W x - W y) / (x - y) ^ 2) +
    (deriv q x * ∫ y in E ε, W y / (x - y)) + (∫ y in E ε, R y) =
      ∫ y in E ε, (W x * q x - W y * q y) / (x - y) ^ 2
  have hRi : IntegrableOn R (E ε) := hR.integrableOn
  have hsum : IntegrableOn (fun y => q x * ((W x - W y) / (x - y) ^ 2) +
      deriv q x * (W y / (x - y))) (E ε) :=
    (hI₂.const_mul (q x)).add (hWi₁.const_mul (deriv q x))
  have heq := integral_add hsum hRi
  change (∫ y in E ε, (q x * ((W x - W y) / (x - y) ^ 2) + deriv q x * (W y / (x - y))) + R y) =
    (∫ y in E ε, q x * ((W x - W y) / (x - y) ^ 2) + deriv q x * (W y / (x - y))) +
      ∫ y in E ε, R y at heq
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hI₂.const_mul _) (hWi₁.const_mul _), ← heq]
  refine setIntegral_congr_fun hEm fun y hy => ?_
  have hne := abs_pos.mp (hsub y hy)
  dsimp only [R, Pi.add_apply]
  field_simp
  ring

end Smoothing

open Smoothing in
/-- `lower_bound.md`, Lemma 11.4 (S4), the local identity: for coefficients with geometric decay
whose power series has no zero on the closed disc, and `θ ∈ (0, π)`, `x = cos θ`,
`Λp - cot θ 𝓗p = 2 sin² θ Λ_ℝ G(x)` with `Λ_ℝ G(x) = π⁻¹ PV ∫ (G(x) - G(y))/(x - y)² dy` and
`G = circleModSq a`. The principal value is the limit of the integrals over `|x - y| > ε`. The
proof subtracts the constant and linear contributions to the arcsine-weighted kernel, then
evaluates the derivative of the remaining divided difference integral by Chebyshev modes. -/
theorem tendsto_integral_hypersingular_circleModSq {a : ℕ → ℝ} {C ρ : ℝ} (hρ : ρ < 1)
    (ha : ∀ p, |a p| ≤ C * ρ ^ p) (hA : ∀ w : ℂ, ‖w‖ ≤ 1 → powerSeries a w ≠ 0) {θ : ℝ}
    (hθ : θ ∈ Ioo 0 π) :
    Tendsto (fun ε : ℝ => ∫ y in {y : ℝ | ε < |Real.cos θ - y|},
        (circleModSq a (Real.cos θ) - circleModSq a y) / (Real.cos θ - y) ^ 2) (𝓝[>] 0)
      (𝓝 (π * (lambdaModSq a θ - Real.cos θ / Real.sin θ * hilbertModSq a θ) /
        (2 * Real.sin θ ^ 2))) := by
  have hρ₀ := geometric_nonneg_of_powerSeries_zero_ne ha (hA 0 (by simp))
  let x := Real.cos θ
  let q : ℝ → ℝ := fun y => ‖powerSeries a (circlePoint (arccos y))‖ ^ 2 / 2
  let μ := Polynomial.Chebyshev.measureT
  let H : ℝ → ℝ := fun t => ∫ y, -dslope q y t ∂μ
  let R : ℝ → ℝ := fun y => (q x - q y - deriv q x * (x - y)) / (x - y) ^ 2
  have hx : x ∈ Ioo (-1 : ℝ) 1 := Real.mapsTo_cos_Ioo hθ
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hqc : Continuous q :=
    ((continuous_powerSeries_circlePoint hρ₀ hρ ha).comp continuous_arccos).norm.pow 2
      |>.div_const _
  have hqd : ContDiffOn ℝ 2 q (Ioo (-1) 1) :=
    (contDiffOn_powerSeries_normSq_arccos hρ₀ hρ ha).of_le (by simp)
  have hμc : Integrable (fun _ : ℝ => (1 : ℝ)) μ :=
    Polynomial.Chebyshev.integrable_measureT continuousOn_const
  have hμs : ∀ᵐ y ∂μ, y ∈ Icc (-1 : ℝ) 1 := ae_measureT_mem_Ioo.mono Ioo_subset_Icc_self
  obtain ⟨hRi, hHd⟩ := integral_neg_dslope_hasDerivAt hqc hqd hx hμc hμs (ae_measureT_ne x)
  have hmode : (fun t => -(π / 2) * hilbertModSq a t / Real.sin t) =ᶠ[𝓝 θ]
      fun t => H (Real.cos t) := by
    filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with t ht
    rw [← integral_arcsine_sub_powerSeries hρ₀ hρ ha ht]
    change (∫ y, (q y - q (Real.cos t)) / (Real.cos t - y) ∂μ) =
      ∫ y, -dslope q y (Real.cos t) ∂μ
    refine integral_congr_ae ?_
    filter_upwards [ae_measureT_ne (Real.cos t)] with y hy
    rw [dslope_of_ne _ hy.symm, slope_def_field]
    ring
  have hder := (hasDerivAt_hilbertModSq hρ₀ hρ ha θ).const_mul (-(π / 2))
  have hquot := hder.div (Real.hasDerivAt_sin θ) hs.ne'
  have hchain := (hHd.comp θ (Real.hasDerivAt_cos θ)).congr_of_eventuallyEq hmode
  have hval : (∫ y, R y ∂μ) = π *
      (lambdaModSq a θ - Real.cos θ / Real.sin θ * hilbertModSq a θ) /
        (2 * Real.sin θ ^ 2) := by
    have h := hchain.unique hquot
    apply mul_right_cancel₀ (neg_ne_zero.mpr hs.ne')
    rw [h]
    field_simp [hs.ne']
    ring
  have hEq : circleModSq a = fun y => arcsineWeight y * q y := by
    ext y
    by_cases hy : y ∈ Ioo (-1 : ℝ) 1
    · rw [circleModSq_eq hy, arcsineWeight, indicator_of_mem hy]
      dsimp [q]
      ring
    · have hy' : ¬ |y| < 1 := fun h => hy (abs_lt.mp h)
      simp [circleModSq, arcsineWeight, hy, hy']
  have hwt := tendsto_hypersingular_mul_of_remainder (W := arcsineWeight) (q := q)
    (abs_lt.mpr hx).le arcsineWeight_measurable' integrable_arcsineWeight
    (integrable_arcsineWeight_mul hRi) (tendsto_arcsineHilbert hx) (tendsto_arcsineHypersingular hx)
  rw [← integral_measureT_eq_arcsineWeight R, hval] at hwt
  simpa only [hEq, x] using hwt

open Smoothing in
/-- `lower_bound.md`, Lemma 11.4 (S4), the symmetric pairing: for coefficients with geometric
decay whose power series has no zero on the closed disc, and `β ∈ C_c^∞((0, π))`,
`∫_0^π β (Λp - cot θ 𝓗p)/(4|F|²) dθ = (4π)⁻¹ ∬ (v(x) - v(y))(G(x) - G(y))/(x - y)² dx dy` with
`G = circleModSq a`, `v = b/G`, `b = cutoffProfile β`, and the double integrand is integrable.
From the local identity, `dθ = dx/√(1 - x²)`, and symmetrization of the truncated integrals
`∬_{|x - y| > ε} v(x)(G(x) - G(y))/(x - y)²`. -/
theorem integral_lambdaModSq_eq_pairing {a : ℕ → ℝ} {C ρ : ℝ} (hρ : ρ < 1)
    (ha : ∀ p, |a p| ≤ C * ρ ^ p) (hA : ∀ w : ℂ, ‖w‖ ≤ 1 → powerSeries a w ≠ 0)
    {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) (hβs : tsupport β ⊆ Ioo 0 π) :
    Integrable (fun p : ℝ × ℝ =>
      (cutoffProfile β p.1 / circleModSq a p.1 - cutoffProfile β p.2 / circleModSq a p.2) *
        (circleModSq a p.1 - circleModSq a p.2) / (p.1 - p.2) ^ 2) ∧
    ∫ θ in (0 : ℝ)..π, β θ * (lambdaModSq a θ - Real.cos θ / Real.sin θ * hilbertModSq a θ) /
        (4 * ‖powerSeries a (circlePoint θ) / sqrtOneSubSq (circlePoint θ)‖ ^ 2) =
      (4 * π)⁻¹ * ∫ p : ℝ × ℝ,
        (cutoffProfile β p.1 / circleModSq a p.1 - cutoffProfile β p.2 / circleModSq a p.2) *
          (circleModSq a p.1 - circleModSq a p.2) / (p.1 - p.2) ^ 2 := by
  have hρ₀ := geometric_nonneg_of_powerSeries_zero_ne ha (hA 0 (by simp))
  let G := circleModSq a
  let v : ℝ → ℝ := fun x => cutoffProfile β x / G x
  let Q : ℝ → ℝ := fun θ => lambdaModSq a θ - Real.cos θ / Real.sin θ * hilbertModSq a θ
  let P : ℝ → ℝ := fun x => π * Q (arccos x) / (2 * Real.sin (arccos x) ^ 2)
  obtain ⟨hGm, hGi, hG⟩ := circleModSq_regular hρ₀ hρ ha
  obtain ⟨hv, R, hR₀, hR, hs⟩ := cutoffQuotient_regular hG hA hβ hβs
  have hsub : Icc (-R) R ⊆ Ioo (-1 : ℝ) 1 := Icc_subset_Ioo (by linarith) hR
  have hP : ∀ x ∈ Icc (-R) R,
      Tendsto (fun ε : ℝ => ∫ y in {y | ε < |x - y|}, (G x - G y) / (x - y) ^ 2)
        (𝓝[>] 0) (𝓝 (P x)) := by
    intro x hx
    have hx' := hsub hx
    simpa only [G, Q, P, cos_arccos hx'.1.le hx'.2.le] using
      tendsto_integral_hypersingular_circleModSq hρ ha hA (cos_arccos_mem hx')
  obtain ⟨hi, he⟩ := integral_hypersingular_pairing hR₀ hR hv hs hGm hGi hG hP
  refine ⟨hi, ?_⟩
  have hEq : (∫ x, v x * P x) =
      (2 * π) * ∫ θ in (0 : ℝ)..π,
        β θ * Q θ / (4 * ‖powerSeries a (circlePoint θ) / sqrtOneSubSq (circlePoint θ)‖ ^ 2) := by
    have hV : (Ioo (-1 : ℝ) 1).indicator (fun x => v x * P x) = fun x => v x * P x := by
      ext x
      by_cases hx : x ∈ Ioo (-1 : ℝ) 1
      · exact indicator_of_mem hx _
      · have h : v x = 0 := Function.notMem_support.mp fun e => hx (hsub (hs e))
        simp [hx, h]
    calc
      _ = ∫ x, (Ioo (-1 : ℝ) 1).indicator (fun x => v x * P x) x :=
        congrArg (fun f : ℝ → ℝ => ∫ x, f x) hV.symm
      _ = ∫ θ in Ioo (0 : ℝ) π, Real.sin θ * (v (Real.cos θ) * P (Real.cos θ)) := by
        rw [integral_indicator measurableSet_Ioo, integral_cos_substitution]
      _ = _ := by
        rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo,
          ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
        have hθ' := Real.mapsTo_cos_Ioo hθ
        have hθ'' := arccos_cos hθ.1.le hθ.2.le
        have hsin := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
        have hsqrt : √(1 - Real.cos θ ^ 2) = Real.sin θ := by rw [← sin_arccos, hθ'']
        simp only [v, P, G, cutoffProfile, circleModSq, ite_eq_left (abs_lt.mpr hθ'), hθ'', hsqrt]
        field_simp [hsin.ne']
        ring
  change _ = (4 * π)⁻¹ * ∫ p : ℝ × ℝ,
    (v p.1 - v p.2) * (G p.1 - G p.2) / (p.1 - p.2) ^ 2
  change (∫ x, v x * P x) = _ at he
  rw [hEq] at he
  have hπ : π ≠ 0 := Real.pi_pos.ne'
  apply mul_left_cancel₀ (show 2 * π ≠ 0 by positivity)
  rw [he]
  field_simp
  ring

/-- `lower_bound.md`, Lemma 11.5 (S5), AM–GM: if `v, G ≥ 0`, `b = v G`, the symmetric integrand is
integrable and `[√b]² < ∞`, then
`∬ (v(x) - v(y))(G(x) - G(y))/(x - y)² ≤ [√b]²`, since the numerator is at most
`(√b(x) - √b(y))²`. -/
theorem integral_pairing_le_hHalfSq {v G : ℝ → ℝ} (hv : 0 ≤ v) (hG : 0 ≤ G)
    (hint : Integrable fun p : ℝ × ℝ => (v p.1 - v p.2) * (G p.1 - G p.2) / (p.1 - p.2) ^ 2)
    (hfin : hHalfSq (fun x => √(v x * G x)) ≠ ⊤) :
    ∫ p : ℝ × ℝ, (v p.1 - v p.2) * (G p.1 - G p.2) / (p.1 - p.2) ^ 2 ≤
      (hHalfSq fun x => √(v x * G x)).toReal := by
  -- pointwise, the numerator is at most `(√b(x) - √b(y))²` by AM–GM
  have hpt : ∀ p : ℝ × ℝ, (v p.1 - v p.2) * (G p.1 - G p.2) / (p.1 - p.2) ^ 2 ≤
      (√(v p.1 * G p.1) - √(v p.2 * G p.2)) ^ 2 / (p.1 - p.2) ^ 2 := by
    intro p
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have h1 := hv p.1
    have h2 := hv p.2
    have h3 := hG p.1
    have h4 := hG p.2
    have hamgm : 2 * (√(v p.1 * G p.1) * √(v p.2 * G p.2)) ≤
        v p.1 * G p.2 + v p.2 * G p.1 := by
      rw [← sqrt_mul (mul_nonneg h1 h3), show v p.1 * G p.1 * (v p.2 * G p.2) =
        (v p.1 * G p.2) * (v p.2 * G p.1) by ring, sqrt_mul (mul_nonneg h1 h4)]
      nlinarith [sq_nonneg (√(v p.1 * G p.2) - √(v p.2 * G p.1)),
        sq_sqrt (mul_nonneg h1 h4), sq_sqrt (mul_nonneg h2 h3)]
    rw [sub_sq, sq_sqrt (mul_nonneg h1 h3), sq_sqrt (mul_nonneg h2 h4)]
    nlinarith
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint]
  refine (sub_le_self _ ENNReal.toReal_nonneg).trans (ENNReal.toReal_mono hfin ?_)
  exact lintegral_mono fun p => ENNReal.ofReal_le_ofReal (hpt p)

section

open scoped Nat ComplexConjugate

namespace Smoothing

private theorem logDeriv_memLp_of_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Ioc (-π) π)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-π) π)
    hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  exact (ae_restrict_iff' measurableSet_Ioc).mpr
    (Eventually.of_forall fun θ hθ => hC θ (Ioc_subset_Icc_self hθ))

private theorem logDeriv_hasSum_fc_mul {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioc (-π) π)))
    (hg : MemLp g 2 (volume.restrict (Ioc (-π) π))) :
    HasSum (fun k => (fc f k * conj (fc g k)).re)
      ((2 * π)⁻¹ * ∫ θ in (-π)..π, f θ * g θ) := by
  have h := (Complex.reCLM.hasSum (Hardy.hasSum_fourierCoeffOn_mul hg.ofReal hf.ofReal 0))
  have hconj : ∀ k : ℤ, fc g (-k) = conj (fc g k) := fun k => by
    simpa only [neg_neg, Complex.conj_ofReal] using
      (Outer.fourierCoeffOn_conj (fun θ => (g θ : ℂ)) (-k))
  simp only [zero_sub, Complex.reCLM_apply] at h
  change HasSum (fun k => (fc g (-k) * fc f k).re) _ at h
  simp_rw [hconj, mul_comm (conj (fc g _))] at h
  convert h using 1
  · rw [fourierCoeffOn_eq_integral]
    simp only [neg_zero, fourier_zero, one_smul]
    rw [show π - -π = 2 * π by ring]
    simp only [Complex.real_smul]
    have hh : ∫ θ in (-π)..π, (g θ : ℂ) * (f θ : ℂ) =
        ∫ θ in (-π)..π, ((f θ * g θ : ℝ) : ℂ) := by
      refine intervalIntegral.integral_congr fun θ _ => ?_
      push_cast
      ring
    have e := congrArg (fun x : ℂ => (((1 / (2 * π) : ℝ) : ℂ) * x).re) hh
    rw [intervalIntegral.integral_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re, one_div] at e
    convert e.symm using 2
    simp only [one_div]
    rfl

private theorem logDeriv_taylor_summable {G : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hG : DifferentiableOn ℂ G (Metric.ball 0 R)) :
    Summable fun n : ℕ => ‖(n ! : ℂ)⁻¹ * iteratedDeriv n G 0‖ := by
  obtain ⟨r, h1, h2⟩ := exists_between hR
  have hr : 0 < r := by linarith
  have h := Complex.hasSum_taylorSeries_on_ball hG (z := (r : ℂ))
    (mem_ball_zero_iff.mpr (by simpa only [Complex.norm_real, Real.norm_of_nonneg hr.le] using h2))
  let c : ℕ → ℂ := fun n => (n ! : ℂ)⁻¹ * iteratedDeriv n G 0
  have hs : Summable fun n => c n * (r : ℂ) ^ n := by
    refine h.summable.congr fun n => ?_
    simp only [sub_zero, smul_eq_mul, c]
    ring
  obtain ⟨M, hM⟩ := hs.tendsto_atTop_zero.norm.bddAbove_range
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    ((summable_geometric_of_lt_one (inv_nonneg.mpr hr.le) (inv_lt_one_of_one_lt₀ h1)).mul_left M)
  have hn : ‖c n * (r : ℂ) ^ n‖ ≤ M := hM ⟨n, rfl⟩
  change ‖c n‖ ≤ M * r⁻¹ ^ n
  calc ‖c n‖ = ‖c n * (r : ℂ) ^ n‖ * r⁻¹ ^ n := by
        rw [norm_mul (c n), norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_assoc,
          ← mul_pow, mul_inv_cancel₀ hr.ne', one_pow, mul_one]
    _ ≤ M * r⁻¹ ^ n := mul_le_mul_of_nonneg_right hn (by positivity)

private theorem logDeriv_fc_analytic {G : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hG : DifferentiableOn ℂ G (Metric.ball 0 R)) (k : ℤ) :
    fc (fun θ => (circlePoint θ * deriv G (circlePoint θ)).re) k =
      Complex.ofReal |(k : ℝ)| * fc (fun θ => (G (circlePoint θ)).re) k := by
  let c : ℕ → ℂ := fun n => (n ! : ℂ)⁻¹ * iteratedDeriv n G 0
  let d : ℕ → ℂ := fun n => (n ! : ℂ)⁻¹ * iteratedDeriv n (deriv G) 0
  have hc : Summable fun n => ‖c n‖ := logDeriv_taylor_summable hR hG
  have hG' := hG.deriv Metric.isOpen_ball
  have hd : Summable fun n => ‖d n‖ := logDeriv_taylor_summable hR hG'
  have hcθ : ∀ θ, G (circlePoint θ) = ∑' n, c n * circlePoint θ ^ n := fun θ => by
    symm
    simpa only [sub_zero, c] using Complex.taylorSeries_eq_on_ball'
      (z := circlePoint θ) (mem_ball_zero_iff.mpr (by rwa [norm_circlePoint])) hG
  have hdθ : ∀ θ, deriv G (circlePoint θ) = ∑' n, d n * circlePoint θ ^ n := fun θ => by
    symm
    simpa only [sub_zero, d] using Complex.taylorSeries_eq_on_ball'
      (z := circlePoint θ) (mem_ball_zero_iff.mpr (by rwa [norm_circlePoint])) hG'
  have hcd : ∀ n : ℕ, d n = (n + 1 : ℕ) * c (n + 1) := by
    intro n
    simp only [d, c, iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul]
    have hne : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [mul_inv_rev]
    push_cast
    field_simp [hne]

  let e : ℕ → ℂ := fun n => (n : ℂ) * c n
  have he : Summable fun n => ‖e n‖ := by
    apply (summable_nat_add_iff 1).mp
    simpa only [e, hcd, Nat.succ_eq_add_one] using hd
  have heθ : ∀ θ, circlePoint θ * deriv G (circlePoint θ) = ∑' n, e n * circlePoint θ ^ n := by
    intro θ
    have hsum : Summable fun n => e n * circlePoint θ ^ n :=
      Summable.of_norm_bounded he fun n => by simp [norm_pow, norm_circlePoint]
    rw [hdθ, ← tsum_mul_left, ← hsum.sum_add_tsum_nat_add 1]
    simp only [Finset.sum_range_one, e, Nat.cast_zero, zero_mul, zero_add]
    refine tsum_congr fun n => ?_
    rw [hcd, pow_succ]
    ring
  simp only [hcθ, heθ, fc, Outer.fourierCoeffOn_re_tsum hc, Outer.fourierCoeffOn_re_tsum he]
  obtain hk | rfl | hk := lt_trichotomy k 0
  · simp only [ite_eq_right (not_le.mpr hk), ite_eq_left (neg_nonneg.mpr hk.le), zero_add,
      e, map_mul, Complex.conj_natCast, abs_of_neg (show (k : ℝ) < 0 by exact_mod_cast hk)]
    have hcast : (((-k).toNat : ℕ) : ℂ) = -(k : ℂ) := by
      exact_mod_cast Int.toNat_of_nonneg (neg_nonneg.mpr hk.le)
    rw [hcast]
    push_cast
    ring
  · simp [e]
  · simp only [ite_eq_left hk.le, ite_eq_right (not_le.mpr (neg_neg_of_pos hk)), map_zero,
      add_zero, e, abs_of_pos (show 0 < (k : ℝ) by exact_mod_cast hk)]
    have hcast : ((k.toNat : ℕ) : ℂ) = (k : ℂ) := by exact_mod_cast Int.toNat_of_nonneg hk.le
    rw [hcast]
    push_cast
    ring

private theorem logDeriv_lambdaPairing_analytic {G : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hG : DifferentiableOn ℂ G (Metric.ball 0 R)) {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    lambdaPairing (fun θ => (G (circlePoint θ)).re) ψ =
      ∫ θ in (-π)..π, (circlePoint θ * deriv G (circlePoint θ)).re * ψ θ := by
  have hw : ∀ θ : ℝ, circlePoint θ ∈ Metric.ball 0 R := fun θ =>
    mem_ball_zero_iff.mpr (by simpa only [norm_circlePoint] using hR)
  have hz : Continuous circlePoint := by unfold circlePoint; fun_prop
  have hG' := (hG.deriv Metric.isOpen_ball).continuousOn
  have hc : Continuous fun θ => (circlePoint θ * deriv G (circlePoint θ)).re :=
    Complex.continuous_re.comp (hz.mul (hG'.comp_continuous hz hw))
  have h := logDeriv_hasSum_fc_mul (logDeriv_memLp_of_continuous hc)
    (logDeriv_memLp_of_continuous hψ)
  have hre (k : ℤ) : (fc (fun θ => (circlePoint θ * deriv G (circlePoint θ)).re) k *
      conj (fc ψ k)).re = |(k : ℝ)| * (fc (fun θ => (G (circlePoint θ)).re) k *
        conj (fc ψ k)).re := by
    rw [logDeriv_fc_analytic hR hG, mul_assoc, Complex.mul_re]
    simp
  simp_rw [hre] at h
  rw [lambdaPairing]
  change 2 * π * (∑' k : ℤ, |(k : ℝ)| * (fc (fun θ => (G (circlePoint θ)).re) k *
    conj (fc ψ k)).re) = _
  rw [h.tsum_eq, ← mul_assoc, mul_inv_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0), one_mul]

/-- Geometric decay gives the termwise derivative on a disc containing the closed unit disc. -/
private theorem logDeriv_hasDerivAt_powerSeries {a : ℕ → ℝ} {C ρ : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ : ρ < 1) (ha : ∀ p, |a p| ≤ C * ρ ^ p) :
    ∃ R : ℝ, 1 < R ∧ ∀ z ∈ Metric.ball (0 : ℂ) R,
      HasDerivAt (powerSeries a) (powerSeriesDeriv a z) z := by
  obtain ⟨R, hR, hρR⟩ : ∃ R : ℝ, 1 < R ∧ ρ * R < 1 := by
    by_cases h0 : ρ = 0
    · exact ⟨2, by norm_num, by simp [h0]⟩
    have hpos : 0 < ρ := lt_of_le_of_ne hρ₀ (Ne.symm h0)
    obtain ⟨R, hR, hR'⟩ := exists_between (one_lt_inv₀ hpos |>.2 hρ)
    exact ⟨R, hR, by rwa [mul_comm, ← lt_div_iff₀ hpos, one_div]⟩
  have hR₀ : 0 < R := by linarith
  let u : ℕ → ℝ := fun n => C * ρ * ((n : ℝ) * (ρ * R) ^ (n - 1))
  have hu : Summable u := by
    apply (summable_nat_add_iff 1).mp
    have h := (summable_pow_mul_geometric_of_norm_lt_one 1 (r := ρ * R) (by
      rwa [Real.norm_of_nonneg (mul_nonneg hρ₀ hR₀.le)]))
    have h' := (h.add (summable_geometric_of_lt_one (mul_nonneg hρ₀ hR₀.le) hρR)).mul_left (C * ρ)
    refine h'.congr fun n => ?_
    simp only [u, pow_one, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    ring
  let f : ℕ → ℂ → ℂ := fun n z => (a n : ℂ) * z ^ n
  let f' : ℕ → ℂ → ℂ := fun n z => (a n : ℂ) * ((n : ℂ) * z ^ (n - 1))
  have hf : ∀ n z, z ∈ Metric.ball (0 : ℂ) R → HasDerivAt (f n) (f' n z) z := fun n z _ =>
    (hasDerivAt_pow n z).const_mul _
  have hbound : ∀ n z, z ∈ Metric.ball (0 : ℂ) R → ‖f' n z‖ ≤ u n := by
    intro n z hz
    cases n with
    | zero => simp [f', u]
    | succ n =>
      simp only [f', u, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_natCast, Nat.succ_sub_one]
      simp only [Nat.cast_add, Nat.cast_one]
      have h := ha (n + 1)
      rw [pow_succ] at h
      calc |a n.succ| * ((n + 1 : ℝ) * ‖z‖ ^ n)
          ≤ C * (ρ ^ n * ρ) * ((n + 1 : ℝ) * R ^ n) := by
            exact mul_le_mul h (by gcongr; exact (mem_ball_zero_iff.mp hz).le)
              (by positivity) ((abs_nonneg _).trans h)
        _ = C * ρ * ((n + 1 : ℝ) * (ρ * R) ^ n) := by rw [mul_pow]; ring
  have hf0 : Summable fun n => f n 0 := by
    apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    have hn' : n ≠ 0 := by simpa using hn
    simp [f, zero_pow hn']
  refine ⟨R, hR, fun z hz => ?_⟩
  have hd := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℂ) R).isPreconnected
    hf hbound (Metric.mem_ball_self hR₀) hf0 hz
  have hs : Summable fun n => f' n z := Summable.of_norm_bounded hu fun n => hbound n z hz
  change HasDerivAt (fun z => ∑' n, f n z) _ z
  convert hd using 1
  symm
  rw [← hs.sum_add_tsum_nat_add 1, Finset.sum_range_one]
  simp only [f', Nat.cast_zero, zero_mul, mul_zero, zero_add, powerSeriesDeriv]
  refine tsum_congr fun k => ?_
  push_cast
  ring

private theorem logDeriv_hasLog {a : ℕ → ℝ}
    (hd : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt (powerSeries a) (powerSeriesDeriv a z) z)
    (hA : ∀ w : ℂ, ‖w‖ ≤ 1 → powerSeries a w ≠ 0) :
    ∃ G : ℂ → ℂ, ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (G z).re = Real.log ‖powerSeries a z‖ - (1 / 2) * Real.log ‖1 - z ^ 2‖ ∧
        HasDerivAt G (powerSeriesDeriv a z / powerSeries a z + z / (1 - z ^ 2)) z := by
  have hdiff : DifferentiableOn ℂ (powerSeries a) (Metric.ball 0 1) := fun z hz =>
    (hd z hz).differentiableAt.differentiableWithinAt
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, powerSeries a z ≠ 0 := fun z hz =>
    hA z (mem_ball_zero_iff.mp hz).le
  have hA0 := hA 0 (by simp)
  obtain ⟨L, hL, -, hLe⟩ := SineDeficit.exists_log_of_ne_zero (hdiff.div_const (powerSeries a 0))
    (fun z hz => div_ne_zero (hne z hz) hA0) (div_self hA0)
  let G : ℂ → ℂ := fun z =>
    L z + Complex.log (powerSeries a 0) - (1 / 2 : ℂ) * Complex.log (1 - z ^ 2)
  refine ⟨G, fun z hz => ?_⟩
  have hL' : HasDerivAt L (deriv L z) z :=
    (hL.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
  have he : (fun z => Complex.exp (L z)) =ᶠ[𝓝 z] fun z => powerSeries a z / powerSeries a 0 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw using hLe w hw
  have he' := (hL'.cexp).congr_of_eventuallyEq he.symm
  have hLderiv : deriv L z = powerSeriesDeriv a z / powerSeries a z := by
    have h := he'.unique ((hd z hz).div_const (powerSeries a 0))
    rw [hLe z hz] at h
    apply (eq_div_iff (hne z hz)).2
    field_simp [hA0] at h
    linear_combination h
  have h1 : 1 - z ^ 2 ∈ Complex.slitPlane := Or.inl (by
    have hnorm : ‖z ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
    simp only [Complex.sub_re, Complex.one_re]
    exact sub_pos.mpr ((Complex.re_le_norm _).trans_lt hnorm))
  constructor
  · have h := congrArg (fun w : ℂ => Real.log ‖w‖) (hLe z hz)
    rw [Complex.norm_exp, Real.log_exp, norm_div, Real.log_div (norm_ne_zero_iff.mpr (hne z hz))
      (norm_ne_zero_iff.mpr hA0)] at h
    simp only [G, Complex.sub_re, Complex.add_re, Complex.log_re, Complex.mul_re]
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    linarith
  · have hs := (hasDerivAt_const z (1 : ℂ)).sub (hasDerivAt_pow 2 z)
    have hs' := (Complex.hasDerivAt_log h1).comp z hs
    rw [hLderiv] at hL'
    convert (hL'.add_const (Complex.log (powerSeries a 0))).sub
      (hs'.const_mul (1 / 2 : ℂ)) using 1 <;> simp [G]
    · ext w
      simp only [Pi.sub_apply]
    · ring

/-- The modulus of the radial denominator bounds the boundary denominator. -/
private theorem logDeriv_radial_norm_lower {w : ℂ} (hw : ‖w‖ = 1) {r : ℝ} :
    r * ‖1 - w ^ 2‖ ≤ ‖1 - ((r : ℂ) * w) ^ 2‖ := by
  have he : ‖1 - ((r : ℂ) * w) ^ 2‖ ^ 2 = (1 - r ^ 2) ^ 2 + r ^ 2 * ‖1 - w ^ 2‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
      Complex.normSq_sub, mul_pow, Complex.normSq_mul, ← Complex.ofReal_pow]
    simp only [map_mul, Complex.conj_ofReal, one_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.conj_re, Complex.normSq_eq_norm_sq,
      norm_one, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg r), norm_pow, hw,
      one_pow, mul_one]
    ring
  have h1 : (r * ‖1 - w ^ 2‖)^2 ≤ ‖1 - ((r : ℂ) * w) ^ 2‖ ^ 2 := by
    rw [he, mul_pow]
    exact le_add_of_nonneg_left (sq_nonneg _)
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) h1

private theorem logDeriv_abs_log_radial {w : ℂ} (hw : ‖w‖ = 1) {r : ℝ} (hr₀ : 1 / 2 ≤ r)
    (hr : r ≤ 1) (h : 1 - w ^ 2 ≠ 0) :
    |Real.log ‖1 - ((r : ℂ) * w) ^ 2‖| ≤ |Real.log ‖1 - w ^ 2‖| + Real.log 2 := by
  have h0 : 0 < ‖1 - w ^ 2‖ := norm_pos_iff.mpr h
  have h1 : ‖1 - w ^ 2‖ / 2 ≤ ‖1 - ((r : ℂ) * w) ^ 2‖ :=
    (by nlinarith : ‖1 - w ^ 2‖ / 2 ≤ r * ‖1 - w ^ 2‖).trans
      (logDeriv_radial_norm_lower hw)
  have h2 : ‖1 - ((r : ℂ) * w) ^ 2‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_pow, norm_mul, hw, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith : 0 ≤ r)]
    nlinarith
  have h3 := Real.log_le_log (by positivity : 0 < ‖1 - w ^ 2‖ / 2) h1
  have h4 := Real.log_le_log ((by positivity : 0 < ‖1 - w ^ 2‖ / 2).trans_le h1) h2
  rw [Real.log_div h0.ne' two_ne_zero] at h3
  exact abs_le.mpr ⟨by linarith [neg_abs_le (Real.log ‖1 - w ^ 2‖)],
    by linarith [abs_nonneg (Real.log ‖1 - w ^ 2‖)]⟩

private theorem logDeriv_lambdaPairing_limit {u : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ}
    (hu : ∀ᶠ r in 𝓝[<] (1 : ℝ), MemLp (u r) 2 (volume.restrict (Ioc (-π) π)))
    (h1 : MemLp (u 1) 2 (volume.restrict (Ioc (-π) π)))
    (hψ : Summable fun k : ℤ => ((k : ℝ) * ‖fc ψ k‖) ^ 2)
    (hL : Tendsto (fun r => ∫ θ in (-π)..π, (u r θ - u 1 θ) ^ 2) (𝓝[<] 1) (𝓝 0)) :
    Tendsto (fun r => lambdaPairing (u r) ψ) (𝓝[<] 1) (𝓝 (lambdaPairing (u 1) ψ)) := by
  have he := (hL.const_mul (2 * π)⁻¹).const_mul π
  rw [mul_zero, mul_zero] at he
  rw [← tendsto_sub_nhds_zero_iff]
  refine tendsto_zero_of_forall_pos_le
    (M := π * ∑' k : ℤ, ((k : ℝ) * ‖fc ψ k‖) ^ 2) he ?_
  filter_upwards [hu] with r hr t ht
  show |lambdaPairing (u r) ψ - lambdaPairing (u 1) ψ| ≤ _
  rw [lambdaPairing_sub_left (summable_lambdaTerm (hasSum_norm_fc_sq hr).summable hψ)
    (summable_lambdaTerm (hasSum_norm_fc_sq h1).summable hψ)
    (fc_sub (intervalIntegrable_of_memLp hr) (intervalIntegrable_of_memLp h1))]
  have h := hasSum_norm_fc_sq (hr.sub h1)
  have hb := abs_lambdaPairing_le h.summable hψ (inv_pos.mpr ht)
  rw [h.tsum_eq, div_inv_eq_mul] at hb
  exact hb.trans (le_of_eq (by simp only [Pi.sub_apply]; ring))

private theorem logDeriv_radial_pairing {a : ℕ → ℝ} {G : ℂ → ℂ}
    (hG : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (G z).re = Real.log ‖powerSeries a z‖ - (1 / 2) * Real.log ‖1 - z ^ 2‖ ∧
        HasDerivAt G (powerSeriesDeriv a z / powerSeries a z + z / (1 - z ^ 2)) z)
    {r : ℝ} (hr : r ∈ Ioo 0 1) {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    lambdaPairing (fun θ => Real.log ‖powerSeries a (r * circlePoint θ)‖ -
      (1 / 2) * Real.log ‖1 - ((r : ℂ) * circlePoint θ) ^ 2‖) ψ =
      ∫ θ in (-π)..π, (((r : ℂ) * circlePoint θ) *
        (powerSeriesDeriv a (r * circlePoint θ) / powerSeries a (r * circlePoint θ)) +
        ((r : ℂ) * circlePoint θ) ^ 2 / (1 - ((r : ℂ) * circlePoint θ) ^ 2)).re * ψ θ := by
  have hr' : 1 < r⁻¹ := (one_lt_inv₀ hr.1).mpr hr.2
  let H : ℂ → ℂ := fun z => G (r * z)
  have hw : ∀ z ∈ Metric.ball (0 : ℂ) r⁻¹, (r : ℂ) * z ∈ Metric.ball 0 1 := by
    intro z hz
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
      ← lt_div_iff₀' hr.1, one_div]
    exact mem_ball_zero_iff.mp hz
  have hH : ∀ z ∈ Metric.ball (0 : ℂ) r⁻¹, HasDerivAt H
      (((powerSeriesDeriv a (r * z) / powerSeries a (r * z)) +
        ((r : ℂ) * z) / (1 - ((r : ℂ) * z) ^ 2)) * r) z := fun z hz => by
    convert (hG _ (hw z hz)).2.comp z ((hasDerivAt_id z).const_mul (r : ℂ)) using 1 <;>
      simp [H, Function.comp_def]
  have hdiff : DifferentiableOn ℂ H (Metric.ball 0 r⁻¹) := fun z hz =>
    (hH z hz).differentiableAt.differentiableWithinAt
  have h := logDeriv_lambdaPairing_analytic hr' hdiff hψ
  have hcircle : ∀ θ, circlePoint θ ∈ Metric.ball (0 : ℂ) r⁻¹ := fun θ =>
    mem_ball_zero_iff.mpr (by simpa [norm_circlePoint] using hr')
  have hre : ∀ θ, (H (circlePoint θ)).re = _ := fun θ =>
    (hG _ (hw _ (hcircle θ))).1
  simp_rw [hre, (hH _ (hcircle _)).deriv] at h
  rw [h]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  congr 2
  ring

end Smoothing

open Smoothing in
/-- `lower_bound.md`, Proposition 11.6 (S6), the derivative term at fixed `r`: for coefficients
with geometric decay whose power series has no zero on the closed disc, and `β ∈ C_c^∞((0, π))`,
`∫_0^π β s Re(wF'/F) = ½ ∫_{-π}^{π} u Λ(βs)` with `u = log |F|` on the circle and `βs` extended
evenly. -/
theorem integral_mul_logDeriv_eq_lambdaPairing {a : ℕ → ℝ} {C ρ : ℝ} (hρ : ρ < 1)
    (ha : ∀ p, |a p| ≤ C * ρ ^ p) (hA : ∀ w : ℂ, ‖w‖ ≤ 1 → powerSeries a w ≠ 0)
    {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) (hβs : tsupport β ⊆ Ioo 0 π) :
    ∫ θ in (0 : ℝ)..π, β θ * Real.sin θ *
        (circlePoint θ * powerSeriesDeriv a (circlePoint θ) / powerSeries a (circlePoint θ) +
          circlePoint θ ^ 2 / (1 - circlePoint θ ^ 2)).re =
      (1 / 2) * lambdaPairing
        (fun θ => Real.log ‖powerSeries a (circlePoint θ) / sqrtOneSubSq (circlePoint θ)‖)
        (fun θ => β |θ| * |Real.sin θ|) := by
  obtain ⟨R, hR, hd⟩ := logDeriv_hasDerivAt_powerSeries
    (geometric_nonneg_of_powerSeries_zero_ne ha (hA 0 (by simp))) hρ ha
  have hdiff : DifferentiableOn ℂ (powerSeries a) (Metric.ball 0 R) := fun z hz =>
    (hd z hz).differentiableAt.differentiableWithinAt
  have hdir : ContinuousOn (powerSeriesDeriv a) (Metric.ball 0 R) :=
    (hdiff.deriv Metric.isOpen_ball).continuousOn.congr fun z hz => (hd z hz).deriv.symm
  have hsub : Metric.closedBall (0 : ℂ) 1 ⊆ Metric.ball 0 R := Metric.closedBall_subset_ball hR
  have hAc := hdiff.continuousOn.mono hsub
  have hAl : ContinuousOn (fun z => Real.log ‖powerSeries a z‖) (Metric.closedBall 0 1) :=
    hAc.norm.log fun z hz => norm_ne_zero_iff.mpr (hA z (mem_closedBall_zero_iff.mp hz))
  obtain ⟨G, hG⟩ := logDeriv_hasLog (fun z hz => hd z (Metric.ball_subset_ball hR.le hz)) hA
  let ψ : ℝ → ℝ := fun θ => β |θ| * |Real.sin θ|
  have hψ : Continuous ψ := (hβ.continuous.comp continuous_abs).mul Real.continuous_sin.abs
  have hψs : Summable fun k : ℤ => ((k : ℝ) * ‖fc ψ k‖) ^ 2 :=
    (summable_sq_mul_fc_evenSin (hβ.of_le (by simp))).1
  let w : ℝ → ℝ → ℂ := fun r θ => (r : ℂ) * circlePoint θ
  let U : ℝ → ℝ → ℝ := fun r θ => Real.log ‖powerSeries a (w r θ)‖ -
    (1 / 2) * Real.log ‖1 - w r θ ^ 2‖
  let Q : ℂ → ℂ := fun z => z * powerSeriesDeriv a z / powerSeries a z
  let V : ℝ → ℝ → ℝ := fun r θ => (Q (w r θ) + w r θ ^ 2 / (1 - w r θ ^ 2)).re * ψ θ
  have hwθ : ∀ r, Continuous (w r) := fun r => by unfold w circlePoint; fun_prop
  have hwr : ∀ θ, Continuous fun r => w r θ := fun θ => by unfold w; fun_prop
  have hwnorm (r : ℝ) (hr : 0 ≤ r) (θ : ℝ) : ‖w r θ‖ = r := by
    dsimp only [w]
    rw [norm_mul, norm_circlePoint, mul_one, Complex.norm_real, Real.norm_of_nonneg hr]
  have hwC (r : ℝ) (hr : r ∈ Icc 0 1) (θ : ℝ) : w r θ ∈ Metric.closedBall (0 : ℂ) 1 :=
    mem_closedBall_zero_iff.mpr ((hwnorm r hr.1 θ).trans_le hr.2)
  have hden (r : ℝ) (hr : r ∈ Ioo 0 1) (θ : ℝ) : 1 - w r θ ^ 2 ≠ 0 := by
    intro h
    have heq : ‖w r θ ^ 2‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
    rw [norm_pow, hwnorm r hr.1.le] at heq
    nlinarith [hr.1, hr.2]
  have hden1 (θ : ℝ) (hθ : Real.sin θ ≠ 0) : 1 - w 1 θ ^ 2 ≠ 0 := by
    rw [← norm_ne_zero_iff, show w 1 θ = circlePoint θ by simp [w], norm_one_sub_circlePoint_sq]
    exact mul_ne_zero two_ne_zero (abs_ne_zero.mpr hθ)
  have hUc (r : ℝ) (hr : r ∈ Ioo 0 1) : Continuous (U r) := by
    exact (hAl.comp_continuous (hwθ r) (hwC r ⟨hr.1.le, hr.2.le⟩)).sub
      (continuous_const.mul ((continuous_const.sub ((hwθ r).pow 2)).norm.log fun θ =>
        norm_ne_zero_iff.mpr (hden r hr θ)))
  have hQc : ContinuousOn Q (Metric.closedBall (0 : ℂ) 1) :=
    (continuousOn_id.mul (hdir.mono hsub)).div hAc fun z hz => hA z (mem_closedBall_zero_iff.mp hz)
  have hVc (r : ℝ) (hr : r ∈ Ioo 0 1) : Continuous (V r) := by
    exact (Complex.continuous_re.comp ((hQc.comp_continuous (hwθ r) (hwC r ⟨hr.1.le, hr.2.le⟩)).add
      (((hwθ r).pow 2).div (continuous_const.sub ((hwθ r).pow 2)) (hden r hr)))).mul hψ
  have hUw (θ : ℝ) (hθ : Real.sin θ ≠ 0) : U 1 θ =
      Real.log ‖powerSeries a (circlePoint θ) / sqrtOneSubSq (circlePoint θ)‖ := by
    have ha0 := hA (circlePoint θ) (by simp only [norm_circlePoint, le_rfl])
    have hs0 := sqrtOneSubSq_circlePoint_ne_zero' hθ
    rw [norm_div, Real.log_div (norm_ne_zero_iff.mpr ha0) (norm_ne_zero_iff.mpr hs0)]
    simp only [U, w, Complex.ofReal_one, one_mul, log_norm_sqrtOneSubSq hθ,
      norm_one_sub_circlePoint_sq, Real.log_mul two_ne_zero (abs_ne_zero.mpr hθ)]
  -- The boundary logarithm is in L² and bounds the radial logarithms up to a constant.
  have hJ : MemLp (fun θ => Real.log ‖1 - circlePoint θ ^ 2‖) 2
      (volume.restrict (Ioc (-π) π)) := by
    refine (memLp_log_norm_sqrtOneSubSq.const_mul (2 : ℝ)).ae_eq ?_
    filter_upwards [ae_sin_ne_zero] with θ hθ
    rw [log_norm_sqrtOneSubSq hθ, norm_one_sub_circlePoint_sq,
      Real.log_mul two_ne_zero (abs_ne_zero.mpr hθ)]
    ring
  have hU1 : MemLp (U 1) 2 (volume.restrict (Ioc (-π) π)) := by
    have h := logDeriv_memLp_of_continuous (hAl.comp_continuous (hwθ 1) (hwC 1 (by simp)))
    exact h.sub (by simpa only [w, Complex.ofReal_one, one_mul] using hJ.const_mul (1 / 2 : ℝ))
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hAl
  have hr_event : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Ioo (1 / 2) 1 := Ioo_mem_nhdsLT (by norm_num)
  have hUlim : Tendsto (fun r => ∫ θ in (-π)..π, (U r θ - U 1 θ) ^ 2)
      (𝓝[<] 1) (𝓝 0) := by
    let bound : ℝ → ℝ := fun θ =>
      2 * (M + (1 / 2) * (|Real.log ‖1 - circlePoint θ ^ 2‖| + Real.log 2))
    have hb : MemLp bound 2 (volume.restrict (Ioc (-π) π)) :=
      ((memLp_const M).add ((hJ.norm.add (memLp_const (Real.log 2))).const_mul
        (1 / 2 : ℝ))).const_mul 2
    have hI : IntervalIntegrable (fun θ => bound θ ^ 2) volume (-π) π :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [pi_pos])).mpr
        (by
          simpa only [IntegrableOn, Real.norm_eq_abs, sq_abs] using
            hb.integrable_norm_pow two_ne_zero)
    have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (l := 𝓝[<] (1 : ℝ)) (F := fun r θ => (U r θ - U 1 θ) ^ 2) (f := fun _ => 0)
        (fun θ => bound θ ^ 2)
      ?_ ?_ hI ?_
    · simpa using h
    · rw [uIoc_of_le (by linarith [pi_pos])]
      filter_upwards [hr_event] with r hr
      exact ((hUc r ⟨by linarith [hr.1], hr.2⟩).aestronglyMeasurable.sub
        hU1.aestronglyMeasurable).pow 2
    · rw [uIoc_of_le (by linarith [pi_pos])]
      filter_upwards [hr_event] with r hr
      apply (ae_restrict_iff' measurableSet_Ioc).1
      filter_upwards [ae_sin_ne_zero] with θ hθ
      have hbound (s : ℝ) (hs : s ∈ Icc (1 / 2) 1) : ‖U s θ‖ ≤ bound θ / 2 := by
        have hM' := hM (w s θ) (hwC s ⟨by linarith [hs.1], hs.2⟩ θ)
        have hJ' := logDeriv_abs_log_radial (norm_circlePoint θ) hs.1 hs.2
          (by simpa [w] using hden1 θ hθ)
        refine (norm_sub_le _ _).trans ?_
        simp only [bound, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hM' ⊢
        change _ + 1 / 2 * |Real.log ‖1 - w s θ ^ 2‖| ≤ _
        change |Real.log ‖powerSeries a (w s θ)‖| ≤ M at hM'
        linarith
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (U r θ - U 1 θ)]
      exact pow_le_pow_left₀ (abs_nonneg _) (by
        have hh := (norm_sub_le (U r θ) (U 1 θ)).trans
          (add_le_add (hbound r ⟨hr.1.le, hr.2.le⟩) (hbound 1 (by norm_num)))
        rw [Real.norm_eq_abs] at hh
        linarith) 2
    · rw [uIoc_of_le (by linarith [pi_pos])]
      apply (ae_restrict_iff' measurableSet_Ioc).1
      filter_upwards [ae_sin_ne_zero] with θ hθ
      have hwlim : Tendsto (fun r => w r θ) (𝓝[<] 1) (𝓝 (w 1 θ)) :=
        (hwr θ).continuousAt.continuousWithinAt
      have hAl' : ContinuousAt (fun z => Real.log ‖powerSeries a z‖) (w 1 θ) := by
        have hz := hsub (hwC 1 (by simp) θ)
        exact ((hd _ hz).continuousAt.norm).log (norm_ne_zero_iff.mpr
          (hA _ ((hwnorm 1 (by norm_num) θ).trans_le le_rfl)))
      have hJl : ContinuousAt (fun z : ℂ => Real.log ‖1 - z ^ 2‖) (w 1 θ) :=
        (by fun_prop : ContinuousAt (fun z : ℂ => ‖1 - z ^ 2‖) (w 1 θ)).log
          (norm_ne_zero_iff.mpr (hden1 θ hθ))
      have hUl : Tendsto (fun r => U r θ) (𝓝[<] 1) (𝓝 (U 1 θ)) := by
        simpa only [U, Function.comp_def] using
          (hAl'.tendsto.comp hwlim).sub ((hJl.tendsto.comp hwlim).const_mul (1 / 2 : ℝ))
      simpa only [sub_self, zero_pow two_ne_zero] using (hUl.sub_const (U 1 θ)).pow 2
  have hPairing := logDeriv_lambdaPairing_limit
    (hr_event.mono fun r hr => logDeriv_memLp_of_continuous (hUc r ⟨by linarith [hr.1], hr.2⟩))
    hU1 hψs hUlim
  obtain ⟨N, hN⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hQc
  have hVlim : Tendsto (fun r => ∫ θ in (-π)..π, V r θ) (𝓝[<] 1)
      (𝓝 (∫ θ in (-π)..π, V 1 θ)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun θ => N * |ψ θ| + |β (|θ|)|)
    · exact hr_event.mono fun r hr => (hVc r ⟨by linarith [hr.1], hr.2⟩).aestronglyMeasurable
    · filter_upwards [hr_event] with r hr
      refine Eventually.of_forall fun θ _ => ?_
      by_cases hθ : Real.sin θ = 0
      · simp only [V, ψ, hθ, abs_zero, mul_zero, norm_zero, zero_add]
        exact abs_nonneg _
      have hr₀ : 0 < r := by linarith [hr.1]
      have hn := logDeriv_radial_norm_lower (r := r) (norm_circlePoint θ)
      rw [norm_one_sub_circlePoint_sq] at hn
      have hz : 0 < ‖1 - w r θ ^ 2‖ := norm_pos_iff.mpr (hden r ⟨hr₀, hr.2⟩ θ)
      have hsing : ‖w r θ ^ 2 / (1 - w r θ ^ 2)‖ * |ψ θ| ≤ |β (|θ|)| := by
        rw [norm_div, norm_pow, hwnorm r hr₀.le, mul_comm, ← mul_div_assoc, div_le_iff₀ hz]
        simp only [ψ, abs_mul, abs_abs, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        change |Real.sin θ| * r ^ 2 ≤ ‖1 - w r θ ^ 2‖
        have hrr : r ^ 2 ≤ r * 2 := by nlinarith [hr.1, hr.2]
        calc |Real.sin θ| * r ^ 2 ≤ |Real.sin θ| * (r * 2) :=
              mul_le_mul_of_nonneg_left hrr (abs_nonneg _)
          _ = r * (2 * |Real.sin θ|) := by ring
          _ ≤ ‖1 - w r θ ^ 2‖ := hn
      calc ‖V r θ‖ ≤ (‖Q (w r θ)‖ + ‖w r θ ^ 2 / (1 - w r θ ^ 2)‖) * |ψ θ| := by
            dsimp only [V]
            rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right
              ((Complex.abs_re_le_norm _).trans (norm_add_le _ _)) (abs_nonneg _)
        _ ≤ N * |ψ θ| + |β (|θ|)| := by
            rw [add_mul]
            exact add_le_add (mul_le_mul_of_nonneg_right
              (hN _ (hwC r ⟨hr₀.le, hr.2.le⟩ θ)) (abs_nonneg _)) hsing
    · exact ((continuous_const.mul hψ.abs).add
        (hβ.continuous.comp continuous_abs).abs).intervalIntegrable _ _
    · rw [uIoc_of_le (by linarith [pi_pos])]
      apply (ae_restrict_iff' measurableSet_Ioc).1
      filter_upwards [ae_sin_ne_zero] with θ hθ
      have hwlim : Tendsto (fun r => w r θ) (𝓝[<] 1) (𝓝 (w 1 θ)) :=
        (hwr θ).continuousAt.continuousWithinAt
      have hball : w 1 θ ∈ Metric.ball (0 : ℂ) R := hsub (hwC 1 (by simp) θ)
      have hQ' : ContinuousAt Q (w 1 θ) :=
        (continuousAt_id.mul (hdir.continuousAt (Metric.isOpen_ball.mem_nhds hball))).div
          (hd _ hball).continuousAt (hA _ (mem_closedBall_zero_iff.mp (hwC 1 (by simp) θ)))
      have hsing : ContinuousAt (fun z : ℂ => z ^ 2 / (1 - z ^ 2)) (w 1 θ) :=
        (continuousAt_id.pow 2).div (continuousAt_const.sub (continuousAt_id.pow 2)) (hden1 θ hθ)
      exact ((Complex.continuous_re.continuousAt.comp (hQ'.add hsing)).tendsto.comp
        hwlim).mul_const _
  have hEq : (fun r => lambdaPairing (U r) ψ) =ᶠ[𝓝[<] 1] fun r => ∫ θ in (-π)..π, V r θ := by
    filter_upwards [hr_event] with r hr
    rw [show U r = fun θ =>
      Real.log ‖powerSeries a (w r θ)‖ - (1 / 2) * Real.log ‖1 - w r θ ^ 2‖ from rfl]
    rw [logDeriv_radial_pairing hG ⟨by linarith [hr.1], hr.2⟩ hψ]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [V, Q, w, mul_div_assoc]
  have hlim := tendsto_nhds_unique hPairing (hVlim.congr' hEq.symm)
  have heq : lambdaPairing (U 1) ψ = lambdaPairing
      (fun θ => Real.log ‖powerSeries a (circlePoint θ) / sqrtOneSubSq (circlePoint θ)‖) ψ := by
    unfold lambdaPairing
    congr 1
    apply tsum_congr
    intro k
    let f : ℝ → ℝ := fun θ =>
      Real.log ‖powerSeries a (circlePoint θ) / sqrtOneSubSq (circlePoint θ)‖
    have hfc : fc (U 1) k = fc f k := by
      have ha : (fun θ => (U 1 θ : ℂ)) =ᵐ[volume.restrict (Ioc (-π) π)] fun θ => (f θ : ℂ) := by
        filter_upwards [ae_sin_ne_zero] with θ hθ
        exact congrArg Complex.ofReal (hUw θ hθ)
      exact congrFun (fourierCoeffOn_congr_ae (neg_lt_self pi_pos) ha) k
    change |(k : ℝ)| * (fc (U 1) k * conj (fc ψ k)).re = |(k : ℝ)| * (fc f k * conj (fc ψ k)).re
    rw [hfc]
  rw [heq] at hlim
  have heven : Function.Even (V 1) := by
    intro θ
    have hAconj : ∀ z, powerSeries a (conj z) = conj (powerSeries a z) := fun z => by
      rw [powerSeries, powerSeries, Complex.conj_tsum]
      exact tsum_congr fun n => by rw [map_mul, map_pow, Complex.conj_ofReal]
    have hDconj : ∀ z, powerSeriesDeriv a (conj z) = conj (powerSeriesDeriv a z) := fun z => by
      rw [powerSeriesDeriv, powerSeriesDeriv, Complex.conj_tsum]
      exact tsum_congr fun n => by rw [map_mul, map_pow, Complex.conj_ofReal]
    have hc (z : ℂ) : (Q (conj z) + (conj z) ^ 2 / (1 - (conj z) ^ 2)).re =
        (Q z + z ^ 2 / (1 - z ^ 2)).re := by
      rw [← Complex.conj_re (Q z + z ^ 2 / (1 - z ^ 2))]
      simp only [Q, hAconj, hDconj, map_add, map_div₀, map_sub, map_pow, map_one, map_mul]
    change V 1 (-θ) = V 1 θ
    simp only [V, w, Complex.ofReal_one, one_mul, Outer.circlePoint_neg, hc,
      ψ, abs_neg, Real.sin_neg]
  have hv1 : Continuous (V 1) := by
    have hc : Continuous circlePoint := by unfold circlePoint; fun_prop
    have hC : Continuous fun θ => Q (circlePoint θ) :=
      hQc.comp_continuous hc
        (fun θ => by simpa only [w, Complex.ofReal_one, one_mul] using hwC 1 (by simp) θ)
    let F : ℝ → ℝ := fun θ => β θ *
      ((Q (circlePoint θ) + circlePoint θ ^ 2 / (1 - circlePoint θ ^ 2)).re * Real.sin θ)
    have hF : Continuous F := by
      refine continuous_mul_of_tsupport hβ.continuous hβs fun θ hθ => ?_
      have hz := slitPlane_ne_zero (Smoothing.one_sub_circlePoint_sq_mem_slitPlane hθ)
      have hd := (hc.continuousAt.pow 2).div (continuousAt_const.sub (hc.continuousAt.pow 2)) hz
      exact (Complex.continuous_re.continuousAt.comp (hC.continuousAt.add hd)).mul
        Real.continuous_sin.continuousAt
    have hVF (θ : ℝ) : V 1 θ = F |θ| := by
      have he : V 1 θ = V 1 |θ| := by
        obtain h | h := le_or_gt 0 θ
        · rw [abs_of_nonneg h]
        · rw [abs_of_neg h, heven θ]
      rw [he]
      by_cases hθ : |θ| ∈ Ioo 0 π
      · simp only [V, w, ψ, F, Complex.ofReal_one, one_mul, abs_abs,
          abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)]
        ring
      · have hz : β |θ| = 0 := by
          by_contra h
          exact hθ (hβs (subset_tsupport _ h))
        simp [V, ψ, F, hz]
    rw [show V 1 = F ∘ abs from funext hVF]
    exact hF.comp continuous_abs
  rw [hlim, ← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (hv1.intervalIntegrable _ _) (hv1.intervalIntegrable _ _)]
  have hneg : ∫ θ in (-π)..0, V 1 θ = ∫ θ in (0 : ℝ)..π, V 1 θ := by
    have hh := (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := π) (V 1)).symm
    simp only [neg_zero] at hh
    exact hh.trans (intervalIntegral.integral_congr fun θ _ => heven θ)
  rw [hneg, ← two_mul, ← mul_assoc, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul]
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  rw [uIcc_of_le pi_pos.le] at hθ
  simp only [V, w, Complex.ofReal_one, one_mul, Q, ψ, abs_of_nonneg hθ.1,
    abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)]
  ring

end

open Smoothing in
/-- `lower_bound.md`, proof of Proposition 11.6 (S6), the derivative term as `r ↑ 1`:
`∫ u_r Λ(βs) → ∫ H Λ(βs)`, since `u_r = log |A(r·)| - ½ log |1 - e^{2iθ}| → H` in `L²`
(Lemma 7.2(4)) and `Λ(βs)` is smooth. -/
theorem HardyFn.Admissible.tendsto_lambdaPairing_dilate {A : HardyFn} (hA : A.Admissible)
    {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) (_hβs : tsupport β ⊆ Ioo 0 π) :
    Tendsto (fun r : ℝ => lambdaPairing
        (fun θ => Real.log ‖A.eval (r * circlePoint θ) / sqrtOneSubSq (circlePoint θ)‖)
        (fun θ => β |θ| * |Real.sin θ|))
      (𝓝[<] 1) (𝓝 (lambdaPairing A.logModulus fun θ => β |θ| * |Real.sin θ|)) := by
  have hπ := Real.pi_pos
  obtain ⟨hY, -⟩ := summable_sq_mul_fc_evenSin (hβ.of_le (by simp))
  set Y := ∑' k : ℤ, ((k : ℝ) * ‖fc (fun θ => β |θ| * |Real.sin θ|) k‖) ^ 2
  have hq := memLp_log_norm_sqrtOneSubSq
  have hH := hA.logModulus_memLp
  -- `H = log |A*| - log |(1 - e^{2iθ})^{1/2}|` almost everywhere
  have hHeq : A.logModulus =ᵐ[volume.restrict (Ioc (-π) π)] fun θ =>
      Real.log ‖A.boundary θ‖ - Real.log ‖sqrtOneSubSq (circlePoint θ)‖ := by
    filter_upwards [hA.boundary_ne_zero, ae_sin_ne_zero] with θ h1 h2
    rw [HardyFn.logModulus, HardyFn.envFb, norm_div, Real.log_div (norm_ne_zero_iff.mpr h1)
      (norm_ne_zero_iff.mpr (sqrtOneSubSq_circlePoint_ne_zero' h2))]
  set ε : ℝ → ℝ := fun r => π * ((2 * π)⁻¹ * ∫ θ in (-π)..π,
    (Real.log ‖A.eval (r * circlePoint θ)‖ - Real.log ‖A.boundary θ‖) ^ 2)
  have hε : Tendsto ε (𝓝[<] 1) (𝓝 0) := by
    have h := ((hA.tendsto_log_dilate).const_mul (2 * π)⁻¹).const_mul π
    rw [mul_zero, mul_zero] at h
    exact h
  rw [← tendsto_sub_nhds_zero_iff]
  refine tendsto_zero_of_forall_pos_le (M := π * Y) hε ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr t ht
  set u : ℝ → ℝ := fun θ =>
    Real.log ‖A.eval (r * circlePoint θ) / sqrtOneSubSq (circlePoint θ)‖ with hu_def
  -- the dilation is continuous and zero-free on the circle
  have hc := continuous_eval_dilate A ⟨hr.1.le, hr.2⟩
  have hne : ∀ θ, A.eval (r * circlePoint θ) ≠ 0 := fun θ => hA.eval_ne_zero _ (by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le, norm_circlePoint, mul_one]
    exact hr.2)
  have hlc : Continuous fun θ => Real.log ‖A.eval (r * circlePoint θ)‖ :=
    hc.norm.log fun θ => norm_ne_zero_iff.mpr (hne θ)
  have hlm : MemLp (fun θ => Real.log ‖A.eval (r * circlePoint θ)‖) 2
      (volume.restrict (Ioc (-π) π)) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-π) π)
      hlc.continuousOn
    refine MemLp.of_bound hlc.aestronglyMeasurable C ?_
    exact (ae_restrict_iff' measurableSet_Ioc).mpr
      (Eventually.of_forall fun θ hθ => hC θ (Ioc_subset_Icc_self hθ))
  have hueq : u =ᵐ[volume.restrict (Ioc (-π) π)] fun θ =>
      Real.log ‖A.eval (r * circlePoint θ)‖ - Real.log ‖sqrtOneSubSq (circlePoint θ)‖ := by
    filter_upwards [ae_sin_ne_zero] with θ h2
    show Real.log ‖A.eval (r * circlePoint θ) / sqrtOneSubSq (circlePoint θ)‖ = _
    rw [norm_div, Real.log_div (norm_ne_zero_iff.mpr (hne θ))
      (norm_ne_zero_iff.mpr (sqrtOneSubSq_circlePoint_ne_zero' h2))]
  have hu : MemLp u 2 (volume.restrict (Ioc (-π) π)) := (hlm.sub hq).ae_eq hueq.symm
  have hd : MemLp (fun θ => u θ - A.logModulus θ) 2 (volume.restrict (Ioc (-π) π)) :=
    hu.sub hH
  have hdeq : (fun θ => u θ - A.logModulus θ) =ᵐ[volume.restrict (Ioc (-π) π)] fun θ =>
      Real.log ‖A.eval (r * circlePoint θ)‖ - Real.log ‖A.boundary θ‖ := by
    filter_upwards [hueq, hHeq] with θ h1 h2
    rw [h1, h2]
    ring
  have hX := hasSum_norm_fc_sq hd
  have hXeq : (2 * π)⁻¹ * ∫ θ in (-π)..π, (u θ - A.logModulus θ) ^ 2 =
      (2 * π)⁻¹ * ∫ θ in (-π)..π,
        (Real.log ‖A.eval (r * circlePoint θ)‖ - Real.log ‖A.boundary θ‖) ^ 2 := by
    congr 1
    rw [intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith)]
    refine integral_congr_ae ?_
    filter_upwards [hdeq] with θ h
    rw [h]
  show |lambdaPairing u _ - lambdaPairing A.logModulus _| ≤ _
  rw [lambdaPairing_sub_left (summable_lambdaTerm (hasSum_norm_fc_sq hu).summable hY)
      (summable_lambdaTerm (hasSum_norm_fc_sq hH).summable hY)
      (fc_sub (intervalIntegrable_of_memLp hu) (intervalIntegrable_of_memLp hH))]
  have hb := abs_lambdaPairing_le hX.summable hY (inv_pos.mpr ht)
  rw [hX.tsum_eq, hXeq] at hb
  refine hb.trans (le_of_eq ?_)
  rw [div_inv_eq_mul]
  simp only [ε]
  ring



open Smoothing in
/-- `lower_bound.md`, Proposition 11.6 (S6): for `β ∈ C_c^∞((0, π))` with `0 ≤ β ≤ 1` and
`[√b]² < ∞`,
`𝓔 ≥ ∫_0^π β · (energy density) ≥ ½ ∫_{-π}^{π} H Λ(βs) + ½ ∫_0^π β Re(F*²/|F*|²) - c[β]`.
It combines (S2)–(S5) at fixed `r` with the limits `r ↑ 1`. The finiteness hypothesis holds for
every such `β` (`√β` is Lipschitz by Glaeser's inequality), but it is assumed here because the
cutoffs `β_δ = χ_δ²` of §12 have smooth square roots and supply it directly. -/
theorem HardyFn.Admissible.topEnergy_ge {A : HardyFn} (hA : A.Admissible) {β : ℝ → ℝ}
    (hβ : ContDiff ℝ ∞ β) (hβs : tsupport β ⊆ Ioo 0 π) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hfin : hHalfSq (fun x => √(cutoffProfile β x)) ≠ ⊤) :
    (∫ θ in (0 : ℝ)..π, β θ * topDensity A.coeff A.boundary θ) ≤ A.topEnergy ∧
      (1 / 2) * lambdaPairing A.logModulus (fun θ => β |θ| * |Real.sin θ|) +
          (1 / 2) * (∫ θ in (0 : ℝ)..π,
            β θ * (A.envFb θ ^ 2 / ((‖A.envFb θ‖ ^ 2 : ℝ) : ℂ)).re) - cutoffEnergy β ≤
        ∫ θ in (0 : ℝ)..π, β θ * topDensity A.coeff A.boundary θ := by
  have hπ := Real.pi_pos
  have hβc : Continuous β := hβ.continuous
  have hβ0' : ∀ θ, θ ∉ Ioo 0 π → β θ = 0 := fun θ hθ =>
    image_eq_zero_of_notMem_tsupport fun h => hθ (hβs h)
  refine ⟨?_, ?_⟩
  · -- `β ≤ 1` and the density is nonnegative and integrable
    have hT0 : ∀ θ, 0 ≤ topDensity A.coeff A.boundary θ := fun θ =>
      div_nonneg (tsum_nonneg fun j => sq_nonneg _) (sq_nonneg _)
    have hTint : IntervalIntegrable (topDensity A.coeff A.boundary) volume 0 π :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hπ.le).mpr hA.topEnergy_integrable
    rw [HardyFn.topEnergy]
    refine intervalIntegral.integral_mono_on hπ.le (hTint.continuousOn_mul hβc.continuousOn)
      hTint fun θ _ => ?_
    calc β θ * topDensity A.coeff A.boundary θ ≤ 1 * topDensity A.coeff A.boundary θ :=
          mul_le_mul_of_nonneg_right (hβ1 θ) (hT0 θ)
      _ = _ := one_mul _
  -- at fixed `r`, (S3)–(S5) and the derivative term give the bound for the dilation
  have hfix : ∀ r ∈ Ioo (0 : ℝ) 1,
      (1 / 2) * lambdaPairing
          (fun θ => Real.log ‖A.eval (r * circlePoint θ) / sqrtOneSubSq (circlePoint θ)‖)
          (fun θ => β |θ| * |Real.sin θ|) +
        (1 / 2) * (∫ θ in (0 : ℝ)..π, β θ *
          ((A.eval (r * circlePoint θ) / sqrtOneSubSq (circlePoint θ)) ^ 2 /
            ((‖A.eval (r * circlePoint θ) / sqrtOneSubSq (circlePoint θ)‖ ^ 2 : ℝ) : ℂ)).re) -
        cutoffEnergy β ≤
      ∫ θ in (0 : ℝ)..π, β θ * topDensity (fun k => r ^ k * A.coeff k)
        (fun θ => A.eval (r * circlePoint θ)) θ := by
    intro r hr
    set a : ℕ → ℝ := fun k => r ^ k * A.coeff k with ha_def
    have ha : ∀ p, |a p| ≤ √(∑' j, A.coeff j ^ 2) * r ^ p := fun p => by
      rw [ha_def, abs_mul, abs_pow, abs_of_nonneg hr.1.le, mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_coeff_le_sqrt A p) (by positivity [hr.1])
    have hP : ∀ w, powerSeries a w = A.eval (r * w) := powerSeries_dilate A r
    have hA0 : ∀ w : ℂ, ‖w‖ ≤ 1 → powerSeries a w ≠ 0 := fun w hw => by
      rw [hP]
      refine hA.eval_ne_zero _ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      calc r * ‖w‖ ≤ r * 1 := mul_le_mul_of_nonneg_left hw hr.1.le
        _ < 1 := by linarith [hr.2]
    have hPc := continuous_powerSeries_circlePoint hr.1.le hr.2 ha
    have hP'c := continuous_powerSeriesDeriv_circlePoint hr.1.le hr.2 ha
    have hΛc := continuous_lambdaModSq hr.1.le hr.2 ha
    have hHc := continuous_hilbertModSq hr.1.le hr.2 ha
    have hPne : ∀ θ, powerSeries a (circlePoint θ) ≠ 0 := fun θ =>
      hA0 _ (norm_circlePoint θ).le
    have hFne : ∀ θ ∈ Ioo 0 π,
        powerSeries a (circlePoint θ) / sqrtOneSubSq (circlePoint θ) ≠ 0 := fun θ hθ =>
      div_ne_zero (hPne θ) (sqrtOneSubSq_circlePoint_ne_zero hθ)
    have hFc : ∀ θ ∈ Ioo 0 π, ContinuousAt
        (fun θ => powerSeries a (circlePoint θ) / sqrtOneSubSq (circlePoint θ)) θ := fun θ hθ =>
      hPc.continuousAt.div (continuousAt_sqrtOneSubSq_circlePoint hθ)
        (sqrtOneSubSq_circlePoint_ne_zero hθ)
    have hcircle : Continuous circlePoint := by
      unfold circlePoint
      fun_prop
    -- the three terms of (S3)
    set D : ℝ → ℝ := fun θ => Real.sin θ * (circlePoint θ * powerSeriesDeriv a (circlePoint θ) /
        powerSeries a (circlePoint θ) + circlePoint θ ^ 2 / (1 - circlePoint θ ^ 2)).re with hD
    set Ph : ℝ → ℝ := fun θ => (1 / 2) *
        ((powerSeries a (circlePoint θ) / sqrtOneSubSq (circlePoint θ)) ^ 2 /
          ((‖powerSeries a (circlePoint θ) / sqrtOneSubSq (circlePoint θ)‖ ^ 2 : ℝ) : ℂ)).re
      with hPh
    set Q : ℝ → ℝ := fun θ => (lambdaModSq a θ - Real.cos θ / Real.sin θ * hilbertModSq a θ) /
        (4 * ‖powerSeries a (circlePoint θ) / sqrtOneSubSq (circlePoint θ)‖ ^ 2) with hQ
    have hDc : Continuous fun θ => β θ * D θ := by
      refine continuous_mul_of_tsupport hβc hβs fun θ hθ => ?_
      have h1 : 1 - circlePoint θ ^ 2 ≠ 0 :=
        slitPlane_ne_zero (Smoothing.one_sub_circlePoint_sq_mem_slitPlane hθ)
      exact Real.continuous_sin.continuousAt.mul (Complex.continuous_re.continuousAt.comp
        (((hcircle.continuousAt.mul hP'c.continuousAt).div hPc.continuousAt (hPne θ)).add
          ((hcircle.continuousAt.pow 2).div (continuousAt_const.sub
            (hcircle.continuousAt.pow 2)) h1)))
    have hPhc : Continuous fun θ => β θ * Ph θ := by
      refine continuous_mul_of_tsupport hβc hβs fun θ hθ => ?_
      have hn : ((‖powerSeries a (circlePoint θ) / sqrtOneSubSq (circlePoint θ)‖ ^ 2 : ℝ) : ℂ)
          ≠ 0 := by
        exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr (hFne θ hθ))
      exact continuousAt_const.mul (Complex.continuous_re.continuousAt.comp
        (((hFc θ hθ).pow 2).div (Complex.continuous_ofReal.continuousAt.comp
          ((hFc θ hθ).norm.pow 2)) hn))
    have hQc : Continuous fun θ => β θ * Q θ := by
      refine continuous_mul_of_tsupport hβc hβs fun θ hθ => ?_
      have hs : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
      have hn : 4 * ‖powerSeries a (circlePoint θ) / sqrtOneSubSq (circlePoint θ)‖ ^ 2 ≠ 0 :=
        mul_ne_zero four_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hFne θ hθ)))
      exact (hΛc.continuousAt.sub ((Real.continuous_cos.continuousAt.div
        Real.continuous_sin.continuousAt hs).mul hHc.continuousAt)).div
          (continuousAt_const.mul ((hFc θ hθ).norm.pow 2)) hn
    -- (S3), multiplied by `β`
    have hsplit : ∀ θ, β θ * topDensity a (fun θ => A.eval (r * circlePoint θ)) θ =
        β θ * D θ + β θ * Ph θ - β θ * Q θ := by
      intro θ
      by_cases hθ : θ ∈ Ioo 0 π
      · have h := topDensity_eq_of_geometric hr.2 ha hθ (hPne θ)
        rw [show (fun θ => A.eval (r * circlePoint θ)) =
          fun θ => powerSeries a (circlePoint θ) from funext fun θ => (hP _).symm, h]
        simp only [hD, hPh, hQ]
        ring
      · rw [hβ0' θ hθ]
        ring
    have hint : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f volume 0 π :=
      fun f hf => hf.intervalIntegrable _ _
    rw [intervalIntegral.integral_congr fun θ _ => hsplit θ,
      intervalIntegral.integral_sub ((hint _ hDc).add (hint _ hPhc)) (hint _ hQc),
      intervalIntegral.integral_add (hint _ hDc) (hint _ hPhc)]
    -- the derivative term
    have hDeq : ∫ θ in (0 : ℝ)..π, β θ * D θ = (1 / 2) * lambdaPairing
        (fun θ => Real.log ‖A.eval (r * circlePoint θ) / sqrtOneSubSq (circlePoint θ)‖)
        (fun θ => β |θ| * |Real.sin θ|) := by
      have h := integral_mul_logDeriv_eq_lambdaPairing hr.2 ha hA0 hβ hβs
      simp only [hP] at h
      rw [← h]
      simp only [hD, hP, mul_assoc]
    -- the phase term
    have hPheq : ∫ θ in (0 : ℝ)..π, β θ * Ph θ = (1 / 2) * ∫ θ in (0 : ℝ)..π, β θ *
        ((A.eval (r * circlePoint θ) / sqrtOneSubSq (circlePoint θ)) ^ 2 /
          ((‖A.eval (r * circlePoint θ) / sqrtOneSubSq (circlePoint θ)‖ ^ 2 : ℝ) : ℂ)).re := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1
      ext θ
      simp only [hPh, hP]
      ring
    -- the positive-kernel term, by (S4) and (S5)
    have hQle : ∫ θ in (0 : ℝ)..π, β θ * Q θ ≤ cutoffEnergy β := by
      obtain ⟨hI, hE⟩ := integral_lambdaModSq_eq_pairing hr.2 ha hA0 hβ hβs
      have hv : 0 ≤ fun x => cutoffProfile β x / circleModSq a x := fun x => by
        refine div_nonneg ?_ ?_
        · unfold cutoffProfile
          split_ifs
          · exact mul_nonneg (hβ0 _) (Real.sqrt_nonneg _)
          · exact le_rfl
        · unfold circleModSq
          split_ifs
          · positivity
          · exact le_rfl
      have hG : 0 ≤ circleModSq a := fun x => by
        unfold circleModSq
        split_ifs
        · positivity
        · exact le_rfl
      have hvG : (fun x => √(cutoffProfile β x / circleModSq a x * circleModSq a x)) =
          fun x => √(cutoffProfile β x) := funext fun x => by
        rw [cutoffProfile_div_mul hA0]
      have h5 := integral_pairing_le_hHalfSq hv hG hI (by rw [hvG]; exact hfin)
      rw [hvG] at h5
      have heq : ∫ θ in (0 : ℝ)..π, β θ * Q θ = (4 * π)⁻¹ * ∫ p : ℝ × ℝ,
          (cutoffProfile β p.1 / circleModSq a p.1 - cutoffProfile β p.2 / circleModSq a p.2) *
            (circleModSq a p.1 - circleModSq a p.2) / (p.1 - p.2) ^ 2 := by
        rw [← hE]
        congr 1
        ext θ
        simp only [hQ]
        ring
      rw [heq, cutoffEnergy, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right h5 (by positivity)
    rw [hDeq, hPheq]
    linarith
  -- let `r ↑ 1`: (S2), the phase term and the derivative term converge
  have hlimL := hA.tendsto_integral_dilate_topDensity hβc hβs hβ0
  have hlimD := (hA.tendsto_lambdaPairing_dilate hβ hβs).const_mul (1 / 2)
  have hlimP := (tendsto_integral_phase_dilate hA hβc hβ0 hβ1).const_mul (1 / 2)
  refine le_of_tendsto_of_tendsto ((hlimD.add hlimP).sub_const _) hlimL ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
  exact hfix r hr


end Erdos1131
