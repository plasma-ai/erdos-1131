module

public import Erdos1131.Lower.Outer
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.PSeries

/-!
# The low-frequency sine deficit (lower bound, §9)

The sine deficit `Δ_n = 2n - π ∑ sin φ_i` has the exact form (D1)
`Δ_n = -½ ∫_0^1 (1 + r⁻²) log(F_n(r) F_n(-r)) dr` (`sineDeficitN_eq_integral`). For node sets
with `I ≤ 2`, the bound `‖A_n‖_{H²} ≤ C` gives `|F_n(z)| ≤ C / (1 - |z|²)`, and the expansion of
`(1 - z²)/F_n` gives the interpolation lower bound `F_n(r) ≥ (1 - r)²/(2√C₁)`. Near `r = 0` the
even function `F_n(z) F_n(-z) - 1` vanishes at `0` and is bounded on `|z| < 3/4`, so a Schwarz
lemma gives `|F_n(r) F_n(-r) - 1| ≤ D r²`. These bounds dominate the integrand by
`K (1 + |log (1 - r)|)` uniformly in `n`, and `Δ_n → Δ` by dominated convergence (Lemma 9.2).
In terms of the coefficients `L_k` of `log F` and Parseval, `Δ = ∫_0^π H Λs` with `s = |sin|`
(D2, Lemma 9.3).
-/

@[expose] public section

open Complex Filter MeasureTheory Polynomial Real Set Topology
open scoped Nat

namespace Erdos1131

/-! ### Helpers: the square root `(1 - z²)^{1/2}` and a holomorphic logarithm -/

namespace SineDeficit

/-- A zero-free holomorphic function on the unit disc with `F(0) = 1` has a holomorphic
logarithm `G` with `G(0) = 0`. -/
theorem exists_log_of_ne_zero {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (Metric.ball 0 1))
    (hF0 : ∀ z ∈ Metric.ball (0 : ℂ) 1, F z ≠ 0) (hF1 : F 0 = 1) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (Metric.ball 0 1) ∧ G 0 = 0 ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, Complex.exp (G z) = F z := by
  have hdF : DifferentiableOn ℂ (deriv F) (Metric.ball 0 1) := hF.deriv Metric.isOpen_ball
  have hq : DifferentiableOn ℂ (fun z => deriv F z / F z) (Metric.ball 0 1) :=
    hdF.div hF hF0
  obtain ⟨G, hG0, hG⟩ := hq.isExactOn_ball.with_val_at 0 0
  have hGd : DifferentiableOn ℂ G (Metric.ball 0 1) := fun z hz =>
    (hG z hz).differentiableAt.differentiableWithinAt
  refine ⟨G, hGd, hG0, fun z hz => ?_⟩
  -- `F e^{-G}` has zero derivative on the disc
  have hK : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt (fun w => F w * Complex.exp (-G w)) 0 w := by
    intro w hw
    have h1 : HasDerivAt F (deriv F w) w :=
      (hF.differentiableAt (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt
    have h2 := ((hG w hw).neg).cexp
    convert h1.mul h2 using 1
    field_simp [hF0 w hw]
    ring
  have hKd : DifferentiableOn ℂ (fun w => F w * Complex.exp (-G w)) (Metric.ball 0 1) :=
    fun w hw => (hK w hw).differentiableAt.differentiableWithinAt
  have hconst := Metric.isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0 : ℂ) 1).isPreconnected hKd (fun w hw => (hK w hw).deriv) hz
    (Metric.mem_ball_self one_pos)
  simp only [hF1, hG0, neg_zero, Complex.exp_zero, mul_one] at hconst
  calc Complex.exp (G z) = F z * Complex.exp (-G z) * Complex.exp (G z) := by
        rw [hconst, one_mul]
    _ = F z := by rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]


theorem differentiableOn_sqrtOneSubSq : DifferentiableOn ℂ sqrtOneSubSq (Metric.ball 0 1) := by
  unfold sqrtOneSubSq
  refine DifferentiableOn.cpow_const (by fun_prop) fun z hz => ?_
  refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
  have hz' : ‖z‖ < 1 := by simpa using hz
  have : (z ^ 2).re ≤ ‖z‖ ^ 2 := (Complex.re_le_norm _).trans (by rw [norm_pow])
  have : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
  simp only [Complex.sub_re, Complex.one_re]
  linarith

theorem sqrtOneSubSq_ne_zero {z : ℂ} (hz : ‖z‖ < 1) : sqrtOneSubSq z ≠ 0 := by
  unfold sqrtOneSubSq
  rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]
  left
  intro h
  have : ‖z ^ 2‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
  rw [norm_pow] at this
  nlinarith [norm_nonneg z]

theorem sqrtOneSubSq_ofReal {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) :
    sqrtOneSubSq r = ((√(1 - r ^ 2) : ℝ) : ℂ) := by
  have h : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  unfold sqrtOneSubSq
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow h]
  push_cast
  ring_nf

theorem eval_ofReal (A : HardyFn) (r : ℝ) :
    A.eval r = ((∑' k, A.coeff k * r ^ k : ℝ) : ℂ) := by
  rw [HardyFn.eval, Complex.ofReal_tsum]
  push_cast
  rfl

theorem eval_zero (A : HardyFn) : A.eval 0 = A.coeff 0 := by
  rw [HardyFn.eval, tsum_eq_single 0 fun k hk => by simp [zero_pow hk]]
  simp

/-- The Fourier coefficients of `s = |sin|` on `(-π, π]`: `ŝ(k) = π⁻¹ ∫_0^π sin θ cos kθ dθ`. -/
theorem fourierCoeffOn_abs_sin (k : ℤ) :
    fourierCoeffOn (neg_lt_self pi_pos) (fun θ => ((|Real.sin θ| : ℝ) : ℂ)) k =
      ((π⁻¹ * ∫ θ in (0 : ℝ)..π, Real.sin θ * Real.cos (k * θ) : ℝ) : ℂ) := by
  rw [fourierCoeffOn_eq_integral]
  simp only [fourier_coe_apply, smul_eq_mul]
  have hT : π - -π = 2 * π := by ring
  have he : ∀ x : ℝ, Complex.exp (2 * π * I * ((-k : ℤ) : ℂ) * x / ((π - -π : ℝ) : ℂ)) =
      Complex.exp (-(k * x) * I) := fun x => by
    congr 1
    rw [hT]
    push_cast
    field_simp
  simp_rw [he]
  have hc : Continuous fun x : ℝ => Complex.exp (-(k * x) * I) * ((|Real.sin x| : ℝ) : ℂ) := by
    fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  have hneg : ∫ x in (-π)..0, Complex.exp (-(k * x) * I) * ((|Real.sin x| : ℝ) : ℂ) =
      ∫ x in (0 : ℝ)..π, Complex.exp ((k * x) * I) * ((|Real.sin x| : ℝ) : ℂ) := by
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := π)
      (fun x : ℝ => Complex.exp (-(k * x) * I) * ((|Real.sin x| : ℝ) : ℂ))
    rw [neg_zero] at h
    rw [← h]
    congr 1
    ext x
    simp only [Real.sin_neg, abs_neg]
    push_cast
    ring_nf
  have hc' : Continuous fun x : ℝ => Complex.exp ((k * x) * I) * ((|Real.sin x| : ℝ) : ℂ) := by
    fun_prop
  rw [hneg, ← intervalIntegral.integral_add (hc'.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  have hpt : ∀ x ∈ uIcc (0 : ℝ) π, Complex.exp ((k * x) * I) * ((|Real.sin x| : ℝ) : ℂ) +
      Complex.exp (-(k * x) * I) * ((|Real.sin x| : ℝ) : ℂ) =
      ((2 * (Real.sin x * Real.cos (k * x)) : ℝ) : ℂ) := by
    intro x hx
    rw [uIcc_of_le pi_pos.le] at hx
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2), ← add_mul,
      ← Complex.two_cos]
    push_cast
    ring
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_const_mul, Complex.real_smul, hT]
  push_cast
  field_simp


/-- `|ab| ≤ a² + b²`, in the form used for summability. -/
theorem abs_mul_le_sq_add_sq (a b : ℝ) : |a * b| ≤ a ^ 2 + b ^ 2 := by
  rw [abs_mul]
  nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b, abs_nonneg a, abs_nonneg b]

theorem summable_one_div_add_one_sq : Summable fun j : ℕ => (1 / ((j : ℝ) + 1)) ^ 2 := by
  have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  refine this.congr fun j => ?_
  push_cast
  rw [div_pow, one_pow]

/-! ### Lemma 9.2: bounds on `log (F_n(r) F_n(-r))` uniform in `n` -/

open NodeData

/-- `‖A_n‖²_{H²} ≤ 8 C₂ / π`. -/
theorem tsum_envelopeCoeff_sq_le {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ} (hx : x ∈ nodeSets n)
    (hI : lagrangeIntegral x ≤ 2) :
    Summable (fun k => envelopeCoeff x k ^ 2) ∧ ∑' k, envelopeCoeff x k ^ 2 ≤ 8 / π * 51216 := by
  have hs := hasSum_envelopeCoeff_sq (by omega) hx
  refine ⟨hs.summable, ?_⟩
  rw [hs.tsum_eq]
  exact mul_le_mul_of_nonneg_left (integral_nodeW_sq_le hn hx hI) (by positivity)

/-- The upper bound `|F_n(z)| ≤ ‖A_n‖_{H²} / (1 - |z|²) ≤ √(8 C₂ / π) / (1 - |z|²)` on the disc. -/
theorem norm_aeval_envelopePoly_le {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ} (hx : x ∈ nodeSets n)
    (hI : lagrangeIntegral x ≤ 2) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖Polynomial.aeval z (envelopePoly x)‖ ≤ √(8 / π * 51216) / (1 - ‖z‖ ^ 2) := by
  obtain ⟨hs, hle⟩ := tsum_envelopeCoeff_sq_le hn hx hI
  have h1 := Hardy.norm_tsum_sq_le hs hz
  rw [(hasSum_envelopeCoeff_mul_pow x hz.le).tsum_eq, norm_mul, mul_pow] at h1
  set w := (1 - z ^ 2) ^ (1 / 2 : ℂ)
  set F := Polynomial.aeval z (envelopePoly x)
  have hz2 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
  have hd : 0 < 1 - ‖z‖ ^ 2 := by linarith
  have hw : 1 - ‖z‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    have : ‖w‖ ^ 2 = ‖1 - z ^ 2‖ := by
      rw [← norm_pow]
      congr 1
      simp only [w, one_div]
      exact Complex.cpow_ofNat_inv_pow _ 2
    rw [this]
    calc 1 - ‖z‖ ^ 2 = ‖(1 : ℂ)‖ - ‖z ^ 2‖ := by simp [norm_pow]
      _ ≤ ‖1 - z ^ 2‖ := norm_sub_norm_le _ _
  have h2 : ‖w‖ ^ 2 * ‖F‖ ^ 2 ≤ (8 / π * 51216) / (1 - ‖z‖ ^ 2) :=
    h1.trans (div_le_div_of_nonneg_right hle hd.le)
  rw [le_div_iff₀ hd] at h2 ⊢
  apply Real.le_sqrt_of_sq_le
  have h3 : (1 - ‖z‖ ^ 2) * ‖F‖ ^ 2 ≤ ‖w‖ ^ 2 * ‖F‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hw (by positivity)
  nlinarith

/-- The lower bound `|1 - z²| (1 - |z|) ≤ 2 √C₁ |F_n(z)|` on the disc, from the expansion of
`(1 - z²)/F_n` (Lemma 7.1, finite form) and `∑ |b_i| ≤ √C₁`. -/
theorem norm_one_sub_sq_mul_le {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ} (hx : x ∈ nodeSets n)
    (hI : lagrangeIntegral x ≤ 2) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖1 - z ^ 2‖ * (1 - ‖z‖) ≤ 2 * √25608 * ‖Polynomial.aeval z (envelopePoly x)‖ := by
  have hF0 := aeval_envelopePoly_ne_zero hx hz
  have hs := hasSum_one_sub_sq_div_envelope hn hx hz
  have hb := sum_abs_baryWeight_le hn hx hI
  have hd : ∀ j : ℕ, |2 * ∑ i, baryWeight x i *
      (Chebyshev.T ℝ ((n - 1 + j : ℕ) : ℤ)).eval (x i)| ≤ 2 * √25608 := by
    intro j
    rw [abs_mul, abs_two]
    gcongr
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ hb)
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    have hxi := hx.2 i
    rw [← cos_arccos hxi.1 hxi.2, Chebyshev.T_real_cos]
    exact abs_cos_le_one _
  have hgeo : HasSum (fun j : ℕ => 2 * √25608 * ‖z‖ ^ j) (2 * √25608 / (1 - ‖z‖)) := by
    have := (hasSum_geometric_of_lt_one (norm_nonneg z) hz).mul_left (2 * √25608)
    simpa [div_eq_mul_inv] using this
  have hnorm := hs.norm_le_of_bounded hgeo fun j => by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hd j) (by positivity)
  have h1 : 0 < 1 - ‖z‖ := by linarith
  rw [norm_div, div_le_div_iff₀ (norm_pos_iff.mpr hF0) h1] at hnorm
  linarith

/-- `F_n(r) > 0` for real `r ∈ (-1, 1)`: each factor is at least `(1 - |r|)²`. -/
theorem eval_envelopePoly_pos {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ nodeSets n) {r : ℝ}
    (hr : |r| < 1) : 0 < (envelopePoly x).eval r := by
  simp only [envelopePoly, eval_prod, eval_add, eval_sub, eval_one, eval_mul, eval_C, eval_X,
    eval_pow]
  refine Finset.prod_pos fun i _ => ?_
  have hxi := hx.2 i
  have h1 : |x i * r| ≤ |r| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨hxi.1, hxi.2⟩)
  nlinarith [abs_le.mp h1, sq_abs r, abs_nonneg r]

/-- Real bounds: `(1 - r²)(1 - |r|) ≤ 2 √C₁ F_n(r)` and `F_n(r) ≤ √(8 C₂ / π) / (1 - r²)`. -/
theorem eval_envelopePoly_bounds {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ} (hx : x ∈ nodeSets n)
    (hI : lagrangeIntegral x ≤ 2) {r : ℝ} (hr : |r| < 1) :
    (1 - r ^ 2) * (1 - |r|) ≤ 2 * √25608 * (envelopePoly x).eval r ∧
      (envelopePoly x).eval r ≤ √(8 / π * 51216) / (1 - r ^ 2) := by
  have hpos := eval_envelopePoly_pos hx hr
  have hzr : ‖(r : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have he : Polynomial.aeval (r : ℂ) (envelopePoly x) = (((envelopePoly x).eval r : ℝ) : ℂ) :=
    (Polynomial.ofReal_eval _ _).symm
  have hn' : ‖Polynomial.aeval (r : ℂ) (envelopePoly x)‖ = (envelopePoly x).eval r := by
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
  have hnr : ‖(r : ℂ)‖ = |r| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have h1 := norm_one_sub_sq_mul_le hn hx hI hzr
  have h2 := norm_aeval_envelopePoly_le hn hx hI hzr
  rw [hn', hnr] at h1 h2
  rw [sq_abs] at h2
  refine ⟨le_trans ?_ h1, h2⟩
  have hr2 : r ^ 2 < 1 := by nlinarith [sq_abs r, abs_nonneg r]
  have : ‖(1 : ℂ) - (r : ℂ) ^ 2‖ = 1 - r ^ 2 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by linarith)]
  rw [this]

/-- A second-order Schwarz lemma: an even holomorphic `f` on `‖z‖ < R` with `f 0 = 0` and
`‖f‖ ≤ B` satisfies `‖f z‖ ≤ B (‖z‖ / R)²`. -/
theorem norm_le_of_even {f : ℂ → ℂ} (hf : Differentiable ℂ f) (heven : ∀ z, f (-z) = f z)
    (h0 : f 0 = 0) {R B : ℝ} (hB : ∀ z ∈ Metric.ball (0 : ℂ) R, ‖f z‖ ≤ B) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) R) : ‖f z‖ ≤ B * (‖z‖ / R) ^ 2 := by
  have hd := (hf 0).hasDerivAt
  have hd' : HasDerivAt f (deriv f 0 * -1) 0 := by
    have h := (hf (-0)).hasDerivAt.comp (0 : ℂ) (hasDerivAt_neg (0 : ℂ))
    have hfun : (f ∘ fun x => -x) = f := funext fun w => heven w
    rw [hfun, neg_zero] at h
    exact h
  have hzero : deriv f 0 = 0 := by
    have := hd.unique hd'
    linear_combination this / 2
  have hlo : (fun w => f w - f 0) =o[𝓝 0] fun w => ‖w - 0‖ ^ 1 := by
    have h := hasDerivAt_iff_isLittleO.mp hd
    simp only [hzero, smul_zero, sub_zero] at h
    simpa only [pow_one, sub_zero] using h.norm_right
  have hmaps : Set.MapsTo f (Metric.ball 0 R) (Metric.closedBall (f 0) B) := fun w hw => by
    rw [Metric.mem_closedBall, h0, dist_zero_right]
    exact hB w hw
  have := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO hf.differentiableOn hmaps hlo hz
  rwa [h0, dist_zero_right, dist_zero_right] at this

/-- Near `r = 0`: `|F_n(r) F_n(-r) - 1| ≤ D r²` for `|r| < 3/4`, uniformly over node sets with
`I ≤ 2`. The function `F_n(z) F_n(-z) - 1` is even, vanishes at `0` and is bounded on the disc of
radius `3/4` by the `H²` bound. -/
theorem abs_eval_mul_eval_neg_sub_one_le {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ}
    (hx : x ∈ nodeSets n) (hI : lagrangeIntegral x ≤ 2) {r : ℝ} (hr : |r| < 3 / 4) :
    |(envelopePoly x).eval r * (envelopePoly x).eval (-r) - 1| ≤
      ((16 / 7 * √(8 / π * 51216)) ^ 2 + 1) * (4 / 3) ^ 2 * r ^ 2 := by
  set P := envelopePoly x
  set f : ℂ → ℂ := fun z => Polynomial.aeval z P * Polynomial.aeval (-z) P - 1 with hf_def
  have hfd : Differentiable ℂ f := by
    have h1 : Differentiable ℂ fun z : ℂ => Polynomial.aeval z P :=
      Polynomial.differentiable_aeval _
    have h2 : Differentiable ℂ fun z : ℂ => Polynomial.aeval (-z) P := h1.comp differentiable_neg
    exact (h1.mul h2).sub_const 1
  have heven : ∀ z, f (-z) = f z := fun z => by simp only [hf_def, neg_neg]; ring
  have h0 : f 0 = 0 := by
    simp [hf_def, P, envelopePoly]
  set M := √(8 / π * 51216)
  have hB : ∀ z ∈ Metric.ball (0 : ℂ) (3 / 4), ‖f z‖ ≤ (16 / 7 * M) ^ 2 + 1 := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hle : ∀ w : ℂ, ‖w‖ < 3 / 4 → ‖Polynomial.aeval w P‖ ≤ 16 / 7 * M := by
      intro w hw
      refine (norm_aeval_envelopePoly_le hn hx hI (by linarith)).trans ?_
      have hw2 : ‖w‖ ^ 2 ≤ 9 / 16 := by nlinarith [norm_nonneg w]
      rw [div_le_iff₀ (by linarith)]
      have hM : 0 ≤ M := Real.sqrt_nonneg _
      nlinarith
    have a1 := hle z hz
    have a2 := hle (-z) (by rwa [norm_neg])
    calc ‖f z‖ ≤ ‖Polynomial.aeval z P * Polynomial.aeval (-z) P‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ (16 / 7 * M) * (16 / 7 * M) + 1 := by
          rw [norm_mul, norm_one]
          gcongr
      _ = _ := by ring
  have hzr : (r : ℂ) ∈ Metric.ball (0 : ℂ) (3 / 4) := by
    rwa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
  have h := norm_le_of_even hfd heven h0 hB hzr
  have hfr : f r = ((P.eval r * P.eval (-r) - 1 : ℝ) : ℂ) := by
    simp only [hf_def]
    have e1 : Polynomial.aeval (r : ℂ) P = ((P.eval r : ℝ) : ℂ) := (Polynomial.ofReal_eval _ _).symm
    have e2 : Polynomial.aeval (-(r : ℂ)) P = ((P.eval (-r) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_neg]; exact (Polynomial.ofReal_eval _ _).symm
    rw [e1, e2]
    push_cast
    ring
  rw [hfr, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs] at h
  calc _ ≤ _ := h
    _ = _ := by rw [div_pow, ← sq_abs r]; field_simp

/-- `|log y| ≤ |y - 1| / c` for `0 < c ≤ 1` and `y ≥ c`. -/
theorem abs_log_le_of_le {c y : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hy : c ≤ y) :
    |Real.log y| ≤ |y - 1| / c := by
  have hy0 : 0 < y := hc.trans_le hy
  rw [le_div_iff₀ hc]
  rcases le_or_gt 1 y with h1 | h1
  · rw [abs_of_nonneg (Real.log_nonneg h1), abs_of_nonneg (by linarith)]
    have := Real.log_le_sub_one_of_pos hy0
    nlinarith [Real.log_nonneg h1]
  · rw [abs_of_neg (Real.log_neg hy0 h1), abs_of_neg (by linarith)]
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hy0)
    rw [Real.log_inv] at h
    have : (y⁻¹ - 1) * y = 1 - y := by field_simp
    nlinarith [Real.log_neg hy0 h1]

/-- The constant `2 √C₁` of the interpolation lower bound. -/
noncomputable def lowA : ℝ := 2 * √25608

/-- The `H²` bound `√(8 C₂ / π)` of the envelopes. -/
noncomputable def upM : ℝ := √(8 / π * 51216)

/-- The constant of the bound `|F_n(r) F_n(-r) - 1| ≤ D r²` near `0`. -/
noncomputable def nearD : ℝ := ((16 / 7 * upM) ^ 2 + 1) * (4 / 3) ^ 2

/-- The constant of the dominating function `K (1 + |log (1 - r)|)`. -/
noncomputable def domK : ℝ :=
  32 * lowA ^ 2 * nearD + 20 + 10 * |Real.log lowA| + 10 * |Real.log upM|

/-- `1 ≤ 2 √C₁`. -/
theorem one_le_lowA : 1 ≤ lowA := by
  have : (1 : ℝ) ≤ √25608 := Real.one_le_sqrt.mpr (by norm_num)
  unfold lowA; linarith

/-- `0 < √(8 C₂ / π)`. -/
theorem upM_pos : 0 < upM := Real.sqrt_pos.mpr (by positivity)

/-- `0 ≤ D`. -/
theorem nearD_nonneg : 0 ≤ nearD := by unfold nearD; positivity

/-- The three bounds on `q = F_n(r) F_n(-r)` for `r ∈ (0, 1)`, uniform over node sets with
`I ≤ 2`. -/
theorem eval_mul_eval_neg_bounds {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ} (hx : x ∈ nodeSets n)
    (hI : lagrangeIntegral x ≤ 2) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (1 - r) ^ 4 / lowA ^ 2 ≤ (envelopePoly x).eval r * (envelopePoly x).eval (-r) ∧
      (envelopePoly x).eval r * (envelopePoly x).eval (-r) ≤ upM ^ 2 / (1 - r) ^ 2 ∧
      (r ≤ 1 / 2 → |(envelopePoly x).eval r * (envelopePoly x).eval (-r) - 1| ≤
        nearD * r ^ 2) := by
  have hr0 := hr.1
  have hr1 := hr.2
  have hra : |r| < 1 := by rw [abs_of_pos hr0]; exact hr1
  have hrb : |-r| < 1 := by rwa [abs_neg]
  obtain ⟨l1, u1⟩ := eval_envelopePoly_bounds hn hx hI hra
  obtain ⟨l2, u2⟩ := eval_envelopePoly_bounds hn hx hI hrb
  rw [abs_of_pos hr0] at l1
  rw [abs_neg, abs_of_pos hr0, neg_sq] at l2
  rw [neg_sq] at u2
  have p1 := eval_envelopePoly_pos hx hra
  have p2 := eval_envelopePoly_pos hx hrb
  have ha := one_le_lowA
  have hM := upM_pos
  change (1 - r ^ 2) * (1 - r) ≤ lowA * _ at l1 l2
  change _ ≤ upM / (1 - r ^ 2) at u1 u2
  have h1r : 0 < 1 - r := by linarith
  have hsq : (1 - r) ^ 2 ≤ (1 - r ^ 2) * (1 - r) := by nlinarith
  have hsq' : 1 - r ≤ 1 - r ^ 2 := by nlinarith
  have lo1 : (1 - r) ^ 2 / lowA ≤ (envelopePoly x).eval r := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have lo2 : (1 - r) ^ 2 / lowA ≤ (envelopePoly x).eval (-r) := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hi1 : (envelopePoly x).eval r ≤ upM / (1 - r) :=
    u1.trans (div_le_div_of_nonneg_left hM.le h1r hsq')
  have hi2 : (envelopePoly x).eval (-r) ≤ upM / (1 - r) :=
    u2.trans (div_le_div_of_nonneg_left hM.le h1r hsq')
  refine ⟨?_, ?_, fun hr2 => ?_⟩
  · calc (1 - r) ^ 4 / lowA ^ 2 = ((1 - r) ^ 2 / lowA) * ((1 - r) ^ 2 / lowA) := by ring
      _ ≤ _ := mul_le_mul lo1 lo2 (by positivity) p1.le
  · calc _ ≤ (upM / (1 - r)) * (upM / (1 - r)) := mul_le_mul hi1 hi2 p2.le (by positivity)
      _ = _ := by rw [div_mul_div_comm, sq, sq]
  · have h := abs_eval_mul_eval_neg_sub_one_le hn hx hI (r := r) (by rw [abs_of_pos hr0]; linarith)
    exact h

/-- The dominating bound `|(1 + r⁻²) log q| ≤ K (1 + |log (1 - r)|)` for every `q` satisfying the
bounds of `eval_mul_eval_neg_bounds`. -/
theorem abs_mul_log_le {r q : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hlo : (1 - r) ^ 4 / lowA ^ 2 ≤ q)
    (hhi : q ≤ upM ^ 2 / (1 - r) ^ 2) (h0 : r ≤ 1 / 2 → |q - 1| ≤ nearD * r ^ 2) :
    |(1 + r⁻¹ ^ 2) * Real.log q| ≤ domK * (1 + |Real.log (1 - r)|) := by
  have hr0 := hr.1
  have hr1 := hr.2
  have ha := one_le_lowA
  have hM := upM_pos
  have hD := nearD_nonneg
  have h1r : 0 < 1 - r := by linarith
  have hl : 0 ≤ |Real.log (1 - r)| := abs_nonneg _
  have hla : 0 ≤ |Real.log lowA| := abs_nonneg _
  have hlM : 0 ≤ |Real.log upM| := abs_nonneg _
  have hq0 : 0 < q := lt_of_lt_of_le (by positivity) hlo
  have hK : 32 * lowA ^ 2 * nearD + 20 + 10 * |Real.log lowA| + 10 * |Real.log upM| = domK := rfl
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 + r⁻¹ ^ 2)]
  rcases le_or_gt r (1 / 2) with hr2 | hr2
  · -- near `0`: `|log q| ≤ 16 a² |q - 1| ≤ 16 a² D r²`
    have hc0 : 0 < 1 / (16 * lowA ^ 2) := by positivity
    have hc1 : 1 / (16 * lowA ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have hcq : 1 / (16 * lowA ^ 2) ≤ q := by
      refine le_trans ?_ hlo
      have h4 : (1 / 2 : ℝ) ^ 4 ≤ (1 - r) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hlog := abs_log_le_of_le hc0 hc1 hcq
    rw [div_div_eq_mul_div, div_one] at hlog
    have hlog' : |Real.log q| ≤ 16 * lowA ^ 2 * (nearD * r ^ 2) := by
      refine hlog.trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (h0 hr2) (by positivity)
    have hrr : (1 + r⁻¹ ^ 2) * r ^ 2 = r ^ 2 + 1 := by field_simp
    calc (1 + r⁻¹ ^ 2) * |Real.log q| ≤ (1 + r⁻¹ ^ 2) * (16 * lowA ^ 2 * (nearD * r ^ 2)) :=
          mul_le_mul_of_nonneg_left hlog' (by positivity)
      _ = 16 * lowA ^ 2 * nearD * ((1 + r⁻¹ ^ 2) * r ^ 2) := by ring
      _ ≤ 16 * lowA ^ 2 * nearD * 2 := by
          rw [hrr]
          exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ ≤ domK := by rw [← hK]; linarith
      _ ≤ domK * (1 + |Real.log (1 - r)|) :=
          le_mul_of_one_le_right (by rw [← hK]; positivity) (by linarith)
  · -- near `1`: `log q` lies between `4 log (1 - r) - 2 log a` and `2 log M - 2 log (1 - r)`
    have hlog1 : Real.log (1 - r) ≤ 0 := Real.log_nonpos h1r.le (by linarith)
    have hlo' : 4 * Real.log (1 - r) - 2 * Real.log lowA ≤ Real.log q := by
      have := Real.log_le_log (by positivity) hlo
      rwa [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at this
    have hhi' : Real.log q ≤ 2 * Real.log upM - 2 * Real.log (1 - r) := by
      have := Real.log_le_log hq0 hhi
      rwa [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at this
    have habs : |Real.log q| ≤ 4 * |Real.log (1 - r)| + 2 * |Real.log lowA| +
        2 * |Real.log upM| := by
      rw [abs_of_nonpos hlog1, abs_le]
      have e1 := le_abs_self (Real.log lowA)
      have e2 := le_abs_self (Real.log upM)
      constructor <;> linarith
    have hinv : r⁻¹ ^ 2 ≤ 4 := by
      have : r⁻¹ < 2 := by rw [inv_lt_comm₀ hr0 (by norm_num)]; linarith
      nlinarith [inv_pos.mpr hr0]
    calc (1 + r⁻¹ ^ 2) * |Real.log q| ≤ 5 * (4 * |Real.log (1 - r)| + 2 * |Real.log lowA| +
          2 * |Real.log upM|) :=
          mul_le_mul (by linarith) habs (abs_nonneg _) (by norm_num)
      _ ≤ domK * (1 + |Real.log (1 - r)|) := by
          have h32 : 0 ≤ 32 * lowA ^ 2 * nearD := by positivity
          rw [← hK]; nlinarith

/-- The integrand of (D1) is measurable. -/
theorem measurable_integrand {n : ℕ} (x : Fin n → ℝ) :
    Measurable fun r : ℝ => (1 + r⁻¹ ^ 2) *
      Real.log ((envelopePoly x).eval r * (envelopePoly x).eval (-r)) := by
  have hc : Continuous fun r : ℝ => (envelopePoly x).eval r * (envelopePoly x).eval (-r) :=
    (envelopePoly x).continuous.mul ((envelopePoly x).continuous.comp continuous_neg)
  exact (measurable_const.add (measurable_inv.pow_const 2)).mul
    (Real.measurable_log.comp hc.measurable)

/-- The dominating function `K (1 + |log (1 - r)|)` is integrable on `(0, 1)`. -/
theorem intervalIntegrable_dom :
    IntervalIntegrable (fun r : ℝ => domK * (1 + |Real.log (1 - r)|)) volume 0 1 := by
  have h := (intervalIntegral.intervalIntegrable_log' (a := (1 : ℝ)) (b := 0)).comp_sub_left 1
  simp only [sub_self, sub_zero] at h
  exact (intervalIntegrable_const.add h.abs).const_mul _

end SineDeficit

open SineDeficit

/-- `lower_bound.md`, Lemma 9.2: along a `LowerLimit`, `Δ_n → Δ`, and the integral defining `Δ`
converges absolutely. -/
theorem LowerLimit.tendsto_sineDeficitN {S : NodeSeq} (L : LowerLimit S) :
    IntegrableOn (fun r : ℝ => (1 + r⁻¹ ^ 2) *
        Real.log ((L.A.envF r).re * (L.A.envF (-r)).re)) (Ioo 0 1) ∧
      Tendsto (fun k => sineDeficitN (L.nodes k)) atTop (𝓝 L.A.sineDeficit) := by
  set q : ℕ → ℝ → ℝ := fun k r =>
    (envelopePoly (L.nodes k)).eval r * (envelopePoly (L.nodes k)).eval (-r) with hq_def
  set Q : ℝ → ℝ := fun r => (L.A.envF r).re * (L.A.envF (-r)).re with hQ_def
  set F : ℕ → ℝ → ℝ := fun k r => (1 + r⁻¹ ^ 2) * Real.log (q k r) with hF_def
  set f : ℝ → ℝ := fun r => (1 + r⁻¹ ^ 2) * Real.log (Q r) with hf_def
  set g : ℝ → ℝ := fun r => domK * (1 + |Real.log (1 - r)|) with hg_def
  have hk : ∀ k, 2 ≤ L.size k ∧ L.nodes k ∈ nodeSets (L.size k) ∧
      lagrangeIntegral (L.nodes k) ≤ 2 := fun k => ⟨S.two_le _, S.mem _, S.le_two _⟩
  -- pointwise convergence of `F_n(r)` for `|r| < 1`
  have hconv : ∀ r : ℝ, |r| < 1 →
      Tendsto (fun k => (envelopePoly (L.nodes k)).eval r) atTop (𝓝 (L.A.envF r).re) := by
    intro r hr
    have hball : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rwa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    have h := (Complex.continuous_re.tendsto _).comp
      (L.tendstoLocallyUniformlyOn_envelope.tendsto_at hball)
    refine h.congr fun k => ?_
    have e : Polynomial.aeval (r : ℂ) (envelopePoly (L.nodes k)) =
        (((envelopePoly (L.nodes k)).eval r : ℝ) : ℂ) := (Polynomial.ofReal_eval _ _).symm
    simp only [Function.comp_apply, e, Complex.ofReal_re]
  have hqc : ∀ r ∈ Ioo (0 : ℝ) 1, Tendsto (fun k => q k r) atTop (𝓝 (Q r)) := by
    intro r hr
    have h1 : |r| < 1 := by rw [abs_of_pos hr.1]; exact hr.2
    have h2 : |-r| < 1 := by rwa [abs_neg]
    have h3 := hconv (-r) h2
    rw [Complex.ofReal_neg] at h3
    exact (hconv r h1).mul h3
  -- the bounds, for `q_n` and in the limit for `Q`
  have hb : ∀ k, ∀ r ∈ Ioo (0 : ℝ) 1, _ := fun k r hr =>
    eval_mul_eval_neg_bounds (hk k).1 (hk k).2.1 (hk k).2.2 hr
  have hQb : ∀ r ∈ Ioo (0 : ℝ) 1, (1 - r) ^ 4 / lowA ^ 2 ≤ Q r ∧ Q r ≤ upM ^ 2 / (1 - r) ^ 2 ∧
      (r ≤ 1 / 2 → |Q r - 1| ≤ nearD * r ^ 2) := by
    intro r hr
    refine ⟨ge_of_tendsto' (hqc r hr) fun k => (hb k r hr).1,
      le_of_tendsto' (hqc r hr) fun k => (hb k r hr).2.1, fun hr2 => ?_⟩
    exact le_of_tendsto' ((hqc r hr).sub_const 1).abs fun k => (hb k r hr).2.2 hr2
  have hQpos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < Q r := fun r hr =>
    lt_of_lt_of_le (by have := one_le_lowA; have : 0 < 1 - r := by linarith [hr.2]
                       positivity) (hQb r hr).1
  have hFc : ∀ r ∈ Ioo (0 : ℝ) 1, Tendsto (fun k => F k r) atTop (𝓝 (f r)) := fun r hr =>
    ((Real.continuousAt_log (hQpos r hr).ne').tendsto.comp (hqc r hr)).const_mul _
  have hFb : ∀ k, ∀ r ∈ Ioo (0 : ℝ) 1, ‖F k r‖ ≤ g r := fun k r hr => by
    obtain ⟨b1, b2, b3⟩ := hb k r hr
    rw [Real.norm_eq_abs]
    exact abs_mul_log_le hr b1 b2 b3
  have hfb : ∀ r ∈ Ioo (0 : ℝ) 1, ‖f r‖ ≤ g r := fun r hr => by
    obtain ⟨b1, b2, b3⟩ := hQb r hr
    rw [Real.norm_eq_abs]
    exact abs_mul_log_le hr b1 b2 b3
  have hFm : ∀ k, Measurable (F k) := fun k => measurable_integrand (L.nodes k)
  -- a.e. on `Ι 0 1 = (0, 1]`, the point lies in `(0, 1)`
  have hae : ∀ᵐ r ∂volume, r ∈ Set.uIoc (0 : ℝ) 1 → r ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (measure_singleton (1 : ℝ))] with r hr1 hr
    rw [uIoc_of_le zero_le_one] at hr
    exact ⟨hr.1, lt_of_le_of_ne hr.2 hr1⟩
  have hint : Tendsto (fun k => ∫ r in (0 : ℝ)..1, F k r) atTop (𝓝 (∫ r in (0 : ℝ)..1, f r)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence g
      (Eventually.of_forall fun k => (hFm k).aestronglyMeasurable)
      (Eventually.of_forall fun k => ?_) intervalIntegrable_dom ?_
    · filter_upwards [hae] with r hr hr'
      exact hFb k r (hr hr')
    · filter_upwards [hae] with r hr hr'
      exact hFc r (hr hr')
  refine ⟨?_, ?_⟩
  · have hgi : IntegrableOn g (Ioo 0 1) :=
      (intervalIntegrable_dom.def'.mono_set (by
        rw [uIoc_of_le zero_le_one]; exact Ioo_subset_Ioc_self))
    have hfm : AEStronglyMeasurable f (volume.restrict (Ioo 0 1)) := by
      refine aestronglyMeasurable_of_tendsto_ae atTop (f := F)
        (fun k => (hFm k).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact hFc r hr
    refine hgi.mono' hfm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact hfb r hr
  · have heq : ∀ k, sineDeficitN (L.nodes k) = -(1 / 2) * ∫ r in (0 : ℝ)..1, F k r :=
      fun k => sineDeficitN_eq_integral (hk k).2.1
    simp only [heq]
    exact hint.const_mul _

/-- For an admissible envelope, `F` is real and positive on `(-1, 1)` and
`log F(r) = ∑ L_k r^k` there (`lower_bound.md`, proof of Lemma 9.3, from Lemma 7.2(3)). -/
theorem HardyFn.Admissible.hasSum_logCoeff {A : HardyFn} (hA : A.Admissible) {r : ℝ}
    (hr : r ∈ Ioo (-1 : ℝ) 1) :
    (A.envF r).im = 0 ∧ 0 < (A.envF r).re ∧
      HasSum (fun k => A.logCoeff k * r ^ k) (Real.log (A.envF r).re) := by
  have hball : ∀ z : ℂ, z ∈ Metric.ball (0 : ℂ) 1 ↔ ‖z‖ < 1 := fun z => by simp
  have hFd : DifferentiableOn ℂ A.envF (Metric.ball 0 1) :=
    (HardyFn.differentiableOn_eval_and_norm_le A).1.div differentiableOn_sqrtOneSubSq
      fun z hz => sqrtOneSubSq_ne_zero ((hball z).mp hz)
  have hF0 : ∀ z ∈ Metric.ball (0 : ℂ) 1, A.envF z ≠ 0 := fun z hz =>
    div_ne_zero (hA.eval_ne_zero z ((hball z).mp hz)) (sqrtOneSubSq_ne_zero ((hball z).mp hz))
  have hF1 : A.envF 0 = 1 := by
    rw [HardyFn.envF, eval_zero, hA.coeff_zero, sqrtOneSubSq]
    simp
  obtain ⟨G, hGd, hG0, hGe⟩ := exists_log_of_ne_zero hFd hF0 hF1
  have hrball : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [hball, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hr
  -- `F` is real on `(-1, 1)`
  have hreal : A.envF r = (((∑' k, A.coeff k * r ^ k) / √(1 - r ^ 2) : ℝ) : ℂ) := by
    rw [HardyFn.envF, eval_ofReal, sqrtOneSubSq_ofReal hr, Complex.ofReal_div]
  have him : (A.envF r).im = 0 := by rw [hreal, Complex.ofReal_im]
  -- positivity by the intermediate value theorem
  have hcont : ContinuousOn (fun s : ℝ => (A.envF s).re) (Ioo (-1) 1) := by
    refine Complex.continuous_re.comp_continuousOn ?_
    refine hFd.continuousOn.comp Complex.continuous_ofReal.continuousOn fun s hs => ?_
    rw [hball, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hs
  have hne : ∀ s ∈ Ioo (-1 : ℝ) 1, (A.envF s).re ≠ 0 := by
    intro s hs h
    have hs' : (s : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [hball, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hs
    have him' : (A.envF s).im = 0 := by
      rw [HardyFn.envF, eval_ofReal, sqrtOneSubSq_ofReal hs, ← Complex.ofReal_div,
        Complex.ofReal_im]
    exact hF0 _ hs' (Complex.ext h him')
  have hpos : 0 < (A.envF r).re := by
    by_contra hle
    push Not at hle
    have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hsub : uIcc 0 r ⊆ Ioo (-1 : ℝ) 1 :=
      (convex_Ioo (-1 : ℝ) 1).ordConnected.uIcc_subset h0 hr
    obtain ⟨c, hc, hc0⟩ := intermediate_value_uIcc (hcont.mono hsub)
      (show (0 : ℝ) ∈ uIcc ((fun s : ℝ => (A.envF s).re) 0) ((fun s : ℝ => (A.envF s).re) r) by
        simp only [Complex.ofReal_zero, hF1, Complex.one_re]
        exact Set.mem_uIcc.mpr (Or.inr ⟨hle, zero_le_one⟩))
    exact hne c (hsub hc) hc0
  refine ⟨him, hpos, ?_⟩
  -- `log F = G` near `0`
  have hloc : (fun z => Complex.log (A.envF z)) =ᶠ[𝓝 0] G := by
    have hGc : ContinuousAt G 0 :=
      (hGd.differentiableAt (Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball_self one_pos))).continuousAt
    have hsmall : ∀ᶠ z in 𝓝 (0 : ℂ), ‖G z‖ < 1 := by
      have := hGc.norm.eventually (gt_mem_nhds (show ‖G 0‖ < 1 by simp [hG0]))
      exact this
    filter_upwards [hsmall, Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos)]
      with z hz hzb
    have him1 : |(G z).im| < 1 := (Complex.abs_im_le_norm _).trans_lt hz
    rw [← hGe z hzb, Complex.log_exp (by linarith [(abs_lt.mp him1).1, pi_gt_three])
      (by linarith [(abs_lt.mp him1).2, pi_gt_three])]
  have htaylor := Complex.hasSum_re (hasSum_taylorSeries_on_ball hGd hrball)
  -- the real part of `G(r)` is `log F(r)`
  have hGr : (G r).re = Real.log (A.envF r).re := by
    have h := congrArg norm (hGe r hrball)
    rw [Complex.norm_exp] at h
    have hFr : ‖A.envF r‖ = (A.envF r).re := by
      rw [← Complex.re_add_im (A.envF r), him]
      simp [abs_of_pos hpos]
    rw [hFr] at h
    rw [← h, Real.log_exp]
  rw [← hGr]
  refine htaylor.congr_fun fun k => ?_
  simp only [sub_zero, smul_eq_mul, HardyFn.logCoeff, hloc.iteratedDeriv_eq k]
  rw [← Complex.ofReal_pow, div_eq_mul_inv, mul_left_comm, Complex.re_ofReal_mul,
    mul_comm (iteratedDeriv k G 0), mul_comm]

/-- `lower_bound.md`, Lemma 9.3, (D2): `Δ = ∫_0^π H Λs = ½ ∫_{-π}^{π} H Λs` with `s = |sin|`. -/
theorem HardyFn.Admissible.sineDeficit_eq {A : HardyFn} (hA : A.Admissible) :
    A.sineDeficit = (1 / 2) * lambdaPairing A.logModulus (fun θ => |Real.sin θ|) := by
  set L := A.logCoeff with hL
  -- `L_0 = 0`
  have hF1 : A.envF 0 = 1 := by
    rw [HardyFn.envF, eval_zero, hA.coeff_zero, sqrtOneSubSq]
    simp
  have hL0 : L 0 = 0 := by
    have h := (hA.hasSum_logCoeff (r := 0) ⟨by norm_num, by norm_num⟩).2.2
    have h' : HasSum (fun k => A.logCoeff k * (0 : ℝ) ^ k) (A.logCoeff 0 * (0 : ℝ) ^ 0) :=
      hasSum_single 0 fun k hk => by simp [hk]
    rw [pow_zero, mul_one] at h'
    rw [Complex.ofReal_zero, hF1, Complex.one_re, Real.log_one] at h
    exact h'.unique h
  -- `∑ L_k² < ∞` by Parseval
  have hLsq : Summable fun j : ℕ => L (j + 2) ^ 2 := by
    have hm : MemLp (fun θ => ((A.logModulus θ : ℝ) : ℂ)) 2 (volume.restrict (Ioc (-π) π)) :=
      hA.logModulus_memLp.ofReal
    have hP := (hasSum_sq_fourierCoeffOn (neg_lt_self pi_pos) hm).summable
    have hinj : Function.Injective fun j : ℕ => ((j + 2 : ℕ) : ℤ) := fun a b h => by
      simpa using h
    have := (hP.comp_injective hinj).mul_left 4
    refine this.congr fun j => ?_
    simp only [Function.comp_apply]
    have hne : ((j + 2 : ℕ) : ℤ) ≠ 0 := by positivity
    rw [hA.logModulus_fourier]
    simp only [hne, ↓reduceIte, Int.natAbs_natCast, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  -- the series of `log F(r) + log F(-r)`, shifted past the vanishing terms `k = 0, 1`
  have hser : ∀ r ∈ Ioo (0 : ℝ) 1, HasSum (fun j : ℕ => L (j + 2) *
      ((1 + (-1) ^ j) * (r ^ (j + 2) + r ^ j)))
      ((1 + r⁻¹ ^ 2) * Real.log ((A.envF r).re * (A.envF (-r)).re)) := by
    intro r hr
    have h1 := hA.hasSum_logCoeff (r := r) ⟨by linarith [hr.1], hr.2⟩
    have h2 := hA.hasSum_logCoeff (r := -r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
    push_cast at h2
    have h12 := h1.2.2.add h2.2.2
    rw [← Real.log_mul h1.2.1.ne' h2.2.1.ne'] at h12
    have hs := (hasSum_nat_add_iff' 2).mpr h12
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, ← hL, hL0,
      zero_mul, zero_add, mul_neg, add_neg_cancel, sub_zero] at hs
    have hr0 : r ≠ 0 := hr.1.ne'
    refine (hs.mul_left (1 + r⁻¹ ^ 2)).congr_fun fun j => ?_
    have hneg : (-r) ^ (j + 2) = (-1) ^ j * r ^ (j + 2) := by
      rw [neg_pow, pow_add (-1 : ℝ)]
      norm_num
    rw [hneg]
    field_simp
    ring
  -- integrate termwise: `Δ = -½ ∑_j L_{j+2} c_j`
  set c : ℕ → ℝ := fun j => (1 + (-1) ^ j) * (1 / ((j : ℝ) + 3) + 1 / ((j : ℝ) + 1)) with hc
  have hc0 : ∀ j, 0 ≤ c j := fun j => by
    have : 0 ≤ 1 + (-1 : ℝ) ^ j := by
      rcases neg_one_pow_eq_or ℝ j with h | h <;> rw [h] <;> norm_num
    positivity
  have hcle : ∀ j, c j ≤ 4 * (1 / ((j : ℝ) + 1)) := fun j => by
    have h1 : 1 + (-1 : ℝ) ^ j ≤ 2 := by
      rcases neg_one_pow_eq_or ℝ j with h | h <;> rw [h] <;> norm_num
    have h2 : 1 / ((j : ℝ) + 3) ≤ 1 / ((j : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have h3 : 0 ≤ 1 + (-1 : ℝ) ^ j := by
      rcases neg_one_pow_eq_or ℝ j with h | h <;> rw [h] <;> norm_num
    calc c j ≤ 2 * (1 / ((j : ℝ) + 1) + 1 / ((j : ℝ) + 1)) :=
          mul_le_mul h1 (by linarith) (by positivity) zero_le_two
      _ = 4 * (1 / ((j : ℝ) + 1)) := by ring
  set F : ℕ → ℝ → ℝ := fun j r => L (j + 2) * ((1 + (-1) ^ j) * (r ^ (j + 2) + r ^ j)) with hF
  have hFi : ∀ j, ∫ r in Ioc (0 : ℝ) 1, F j r = L (j + 2) * c j := fun j => by
    rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_add
        ((by fun_prop : Continuous fun r : ℝ => r ^ (j + 2)).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun r : ℝ => r ^ j).intervalIntegrable _ _),
      integral_pow, integral_pow]
    simp only [hc]
    push_cast
    ring_nf
  have hFn : ∀ j, ∫ r in Ioc (0 : ℝ) 1, ‖F j r‖ = |L (j + 2)| * c j := fun j => by
    have : ∀ r ∈ Ioc (0 : ℝ) 1,
        ‖F j r‖ = |L (j + 2)| * ((1 + (-1) ^ j) * (r ^ (j + 2) + r ^ j)) := by
      intro r hr
      have h3 : 0 ≤ 1 + (-1 : ℝ) ^ j := by
        rcases neg_one_pow_eq_or ℝ j with h | h <;> rw [h] <;> norm_num
      have hr0 := hr.1.le
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (show 0 ≤ (1 + (-1) ^ j) * (r ^ (j + 2) + r ^ j) by positivity)]
    rw [setIntegral_congr_fun measurableSet_Ioc this, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_add
        ((by fun_prop : Continuous fun r : ℝ => r ^ (j + 2)).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun r : ℝ => r ^ j).intervalIntegrable _ _),
      integral_pow, integral_pow]
    simp only [hc]
    push_cast
    ring_nf
  have hsumc : Summable fun j => |L (j + 2)| * c j := by
    refine Summable.of_nonneg_of_le (fun j => mul_nonneg (abs_nonneg _) (hc0 j)) (fun j => ?_)
      (hLsq.add (summable_one_div_add_one_sq.mul_left 16))
    have := abs_mul_le_sq_add_sq (L (j + 2)) (c j)
    rw [abs_mul, abs_of_nonneg (hc0 j)] at this
    have h4 : c j ^ 2 ≤ 16 * (1 / ((j : ℝ) + 1)) ^ 2 := by
      have := pow_le_pow_left₀ (hc0 j) (hcle j) 2
      nlinarith
    linarith
  have hint : HasSum (fun j => L (j + 2) * c j)
      (∫ r in Ioc (0 : ℝ) 1, (1 + r⁻¹ ^ 2) * Real.log ((A.envF r).re * (A.envF (-r)).re)) := by
    have h := hasSum_integral_of_summable_integral_norm (μ := volume.restrict (Ioc (0 : ℝ) 1))
      (F := F) (fun j => (by fun_prop : Continuous (F j)).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self) (by simpa only [hFn] using hsumc)
    simp only [hFi] at h
    convert h using 1
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (measure_singleton (1 : ℝ)))]
      with r hr hr1
    exact ((hser r ⟨hr.1, lt_of_le_of_ne hr.2 hr1⟩).tsum_eq).symm
  have hΔ : A.sineDeficit = -(1 / 2) * ∑' j, L (j + 2) * c j := by
    rw [HardyFn.sineDeficit, intervalIntegral.integral_of_le zero_le_one, hint.tsum_eq]
  -- the pairing: `½ ∫ H Λs = ∑_n n L_n m_n` with `m_n = ∫_0^π sin θ cos nθ`
  set m : ℕ → ℝ := fun n => ∫ θ in (0 : ℝ)..π, Real.sin θ * Real.cos (n * θ) with hm
  set v : ℕ → ℝ := fun n => n * (L n / 2) * (π⁻¹ * m n) with hv
  have hT : ∀ k : ℤ, |(k : ℝ)| * (fourierCoeffOn (neg_lt_self pi_pos)
      (fun θ => (A.logModulus θ : ℂ)) k * (starRingEnd ℂ) (fourierCoeffOn (neg_lt_self pi_pos)
        (fun θ => ((|Real.sin θ| : ℝ) : ℂ)) k)).re = v k.natAbs := by
    intro k
    rw [hA.logModulus_fourier, fourierCoeffOn_abs_sin, Complex.conj_ofReal]
    rcases eq_or_ne k 0 with rfl | hk
    · simp [hv]
    simp only [hk, ↓reduceIte]
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
    have hna : ((k.natAbs : ℕ) : ℝ) = |(k : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
    have hint : ∫ θ in (0 : ℝ)..π, Real.sin θ * Real.cos (k * θ) = m k.natAbs := by
      simp only [hm, hna]
      congr 1
      ext θ
      rcases abs_choice (k : ℝ) with h | h <;> rw [h]
      rw [neg_mul, Real.cos_neg]
    rw [hint, hv]
    simp only
    rw [hna]
    ring
  have hv0 : v 0 = 0 := by simp [hv]
  have hv1 : v 1 = 0 := by
    simp only [hv, hm]
    rw [show ((1 : ℕ) : ℝ) = 1 by norm_num] at *
    have := integral_sin_mul_cos_one
    push_cast at this
    rw [this]
    ring
  have hvj : ∀ j, 2 * π * v (j + 2) = -(1 / 2) * (L (j + 2) * c j) := fun j => by
    simp only [hv, hm, hc]
    rw [integral_sin_mul_cos_nat (by omega)]
    push_cast
    have hcos : Real.cos (((j : ℝ) + 2) * π) = (-1) ^ j := by
      rw [show ((j : ℝ) + 2) * π = ((j + 2 : ℕ) : ℝ) * π by push_cast; ring, Real.cos_nat_mul_pi,
        pow_add]
      norm_num
    rw [hcos]
    have h1 : (1 - ((j : ℝ) + 2) ^ 2) ≠ 0 := by
      have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
      nlinarith
    field_simp
    ring
  have hvsum : Summable fun j => v (j + 2) := by
    have hb : Summable fun j : ℕ => (1 / (2 * π)) * (|L (j + 2)| * c j) := hsumc.mul_left _
    refine Summable.of_norm_bounded hb fun j => ?_
    have := hvj j
    rw [Real.norm_eq_abs]
    have hv' : v (j + 2) = (1 / (2 * π)) * (-(1 / 2) * (L (j + 2) * c j)) := by
      rw [← this]; field_simp
    have hpos : 0 ≤ |L (j + 2)| * c j := mul_nonneg (abs_nonneg _) (hc0 j)
    calc |v (j + 2)| = (1 / (2 * π)) * ((1 / 2) * (|L (j + 2)| * c j)) := by
          rw [hv', abs_mul, abs_of_pos (by positivity), abs_mul, abs_neg, abs_of_pos (by norm_num),
            abs_mul, abs_of_nonneg (hc0 j)]
      _ ≤ (1 / (2 * π)) * (|L (j + 2)| * c j) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hvs : Summable v := (summable_nat_add_iff 2).mp hvsum
  have hpair : HasSum (fun k : ℤ => |(k : ℝ)| * (fourierCoeffOn (neg_lt_self pi_pos)
      (fun θ => (A.logModulus θ : ℂ)) k * (starRingEnd ℂ) (fourierCoeffOn (neg_lt_self pi_pos)
        (fun θ => ((|Real.sin θ| : ℝ) : ℂ)) k)).re) (∑' n, v n + ∑' n, v (n + 1)) := by
    refine HasSum.of_nat_of_neg_add_one ?_ ?_
    · simpa only [hT, Int.natAbs_natCast] using hvs.hasSum
    · have : ∀ n : ℕ, (-((n : ℤ) + 1)).natAbs = n + 1 := fun n => by omega
      simpa only [hT, this] using ((summable_nat_add_iff 1).mpr hvs).hasSum
  have e1 : ∑' n, v n = ∑' j, v (j + 2) := by
    rw [← hvs.sum_add_tsum_nat_add 2]
    simp [Finset.sum_range_succ, hv0, hv1]
  have e2 : ∑' n, v (n + 1) = ∑' j, v (j + 2) := by
    rw [← ((summable_nat_add_iff 1).mpr hvs).sum_add_tsum_nat_add 1]
    simp [hv1]
  rw [lambdaPairing, hpair.tsum_eq, e1, e2, hΔ, ← tsum_mul_left]
  have : ∀ j, -(1 / 2) * (L (j + 2) * c j) = 2 * π * v (j + 2) := fun j => (hvj j).symm
  simp_rw [this]
  rw [tsum_mul_left]
  ring

end Erdos1131
