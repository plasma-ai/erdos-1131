module

public import Erdos1131.LowerBound.Trigonometric
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Power sums of the node angles (blueprint §6.1)

For nodes `x_j = cos φ_j` in `[-1, 1]`, the polynomial
`h(z) = (1 - z²) ∏_j (z² - 2 x_j z + 1)` has all its roots `±1, e^{±iφ_j}` on the unit circle,
`h(0) = 1`, and `|h(e^{iu})| = 2|sin u| ∏_j 2|cos u - x_j|`. If this is at most `M` on the
circle, then the maximum modulus principle bounds `log |h|` by `log M` inside the disk, and the
Fourier coefficients of `log |h(re^{iu})|` give the one-sided power sum bound

    ∑_j cos(k φ_j) ≤ k log M     for every k ≥ 1     (`sum_cos_le_mul_log`).

This is the bound of `lower_bound.md`, Lemma 4.2, in the one-sided form that the endpoint count
needs. The Fourier coefficients come from the series
`log(1 - 2r cos θ + r²) = -2 ∑ r^k cos kθ / k` (`hasSum_log_one_sub_two_mul_cos`), integrated term
by term against `1 - cos ku ≥ 0`.
-/

@[expose] public section

open Real Finset

namespace Erdos1131

/-! ### The logarithmic series -/

theorem one_sub_two_mul_cos_add_sq_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    0 < 1 - 2 * r * cos θ + r ^ 2 := by
  have := cos_le_one θ
  nlinarith [sq_pos_of_pos (sub_pos.mpr hr1)]

/-- `log(1 - 2r cos θ + r²) = -2 ∑_{k ≥ 1} r^k cos kθ / k` for `0 ≤ r < 1`. -/
theorem hasSum_log_one_sub_two_mul_cos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    HasSum (fun k : ℕ => -2 * (r ^ k * cos (k * θ) / k)) (log (1 - 2 * r * cos θ + r ^ 2)) := by
  set z : ℂ := (r : ℂ) * Complex.exp (θ * Complex.I) with hz
  have hnorm : ‖z‖ = r := by
    rw [hz, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr0]
  have h := Complex.hasSum_taylorSeries_neg_log (z := z) (by rw [hnorm]; exact hr1)
  have hre := Complex.reCLM.hasSum h
  simp only [Complex.reCLM_apply, Complex.neg_re, Complex.log_re] at hre
  have hterm : ∀ k : ℕ, (z ^ k / k).re = r ^ k * cos (k * θ) / k := by
    intro k
    rw [Complex.div_natCast_re, hz, mul_pow, ← Complex.exp_nat_mul, ← Complex.ofReal_pow,
      Complex.re_ofReal_mul,
      show (k : ℂ) * (θ * Complex.I) = ((k * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  simp_rw [hterm] at hre
  have hsq : ‖1 - z‖ ^ 2 = 1 - 2 * r * cos θ + r ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [hz, Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul,
      Complex.exp_ofReal_mul_I_re, Complex.sub_im, Complex.one_im, Complex.im_ofReal_mul,
      Complex.exp_ofReal_mul_I_im]
    linear_combination r ^ 2 * sin_sq_add_cos_sq θ
  rw [← hsq, Real.log_pow]
  convert hre.mul_left (-2) using 1
  push_cast
  ring

/-! ### Integrals over a period -/

/-- `∫_0^{2π} cos(au + c) du` for an integer `a`. -/
theorem integral_cos_int_mul_add (a : ℤ) (c : ℝ) :
    ∫ u in (0 : ℝ)..(2 * π), cos (a * u + c) = if a = 0 then 2 * π * cos c else 0 := by
  split_ifs with ha
  · subst ha
    simp
  · have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
    rw [intervalIntegral.integral_comp_mul_add (fun u => cos u) ha', integral_cos, mul_zero,
      zero_add, show (a : ℝ) * (2 * π) + c = c + a * (2 * π) by ring, sin_add_int_mul_two_pi]
    simp

/-- `∫_0^{2π} cos(j(u - ψ)) (1 - cos ku) du = -π cos kψ` if `j = k`, and `0` otherwise. -/
theorem integral_cos_mul_one_sub_cos {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) (ψ : ℝ) :
    ∫ u in (0 : ℝ)..(2 * π), cos (j * (u - ψ)) * (1 - cos (k * u)) =
      if j = k then -(π * cos (k * ψ)) else 0 := by
  have h : ∀ u : ℝ, cos (j * (u - ψ)) * (1 - cos (k * u)) =
      cos (((j : ℤ) : ℝ) * u + -(j * ψ)) -
        (cos ((((j : ℤ) - k : ℤ) : ℝ) * u + -(j * ψ)) +
          cos ((((j : ℤ) + k : ℤ) : ℝ) * u + -(j * ψ))) / 2 := by
    intro u
    push_cast
    rw [show ((j : ℝ) - k) * u + -(j * ψ) = j * (u - ψ) - k * u by ring,
      show ((j : ℝ) + k) * u + -(j * ψ) = j * (u - ψ) + k * u by ring,
      show (j : ℝ) * u + -(j * ψ) = j * (u - ψ) by ring, cos_sub, cos_add]
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_sub (by interval_integrable) (by interval_integrable),
    intervalIntegral.integral_div,
    intervalIntegral.integral_add (by interval_integrable) (by interval_integrable),
    integral_cos_int_mul_add, integral_cos_int_mul_add, integral_cos_int_mul_add]
  have hj0 : (j : ℤ) ≠ 0 := by omega
  have hjk : ((j : ℤ) + k) ≠ 0 := by omega
  by_cases h' : j = k
  · subst h'
    simp [cos_neg, show j ≠ 0 by omega]
    ring
  · have h'' : ((j : ℤ) - k) ≠ 0 := by omega
    simp [hjk, h'', h', show j ≠ 0 by omega]

theorem continuous_log_one_sub_two_mul_cos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (ψ : ℝ) :
    Continuous fun u => log (1 - 2 * r * cos (u - ψ) + r ^ 2) :=
  Continuous.log (by fun_prop) fun u => (one_sub_two_mul_cos_add_sq_pos hr0 hr1 _).ne'

/-- The Fourier coefficient
`∫_0^{2π} log(1 - 2r cos(u - ψ) + r²) (1 - cos ku) du = (2π/k) r^k cos kψ` for `k ≥ 1`. -/
theorem integral_log_mul_one_sub_cos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (ψ : ℝ) {k : ℕ}
    (hk : 1 ≤ k) :
    ∫ u in (0 : ℝ)..(2 * π), log (1 - 2 * r * cos (u - ψ) + r ^ 2) * (1 - cos (k * u)) =
      2 * π / k * r ^ k * cos (k * ψ) := by
  set F : ℕ → ℝ → ℝ := fun j u => -2 * (r ^ j * cos (j * (u - ψ)) / j) * (1 - cos (k * u))
    with hF_def
  have hFc : ∀ j, Continuous (F j) := fun j => by simp only [hF_def]; fun_prop
  have hlim : ∀ u, HasSum (fun j => F j u)
      (log (1 - 2 * r * cos (u - ψ) + r ^ 2) * (1 - cos (k * u))) :=
    fun u => (hasSum_log_one_sub_two_mul_cos hr0 hr1 (u - ψ)).mul_right _
  have hbound : ∀ j u, ‖F j u‖ ≤ 4 * r ^ j := by
    intro j u
    have h1 : |cos (j * (u - ψ)) / j| ≤ 1 := by
      rcases Nat.eq_zero_or_pos j with h | h
      · simp [h]
      · have hj : (1 : ℝ) ≤ j := by exact_mod_cast h
        rw [abs_div, Nat.abs_cast, div_le_one (by linarith)]
        exact (abs_cos_le_one _).trans hj
    have h2 : |1 - cos (k * u)| ≤ 2 := by
      rw [abs_le]
      constructor <;> linarith [cos_le_one (k * u), neg_one_le_cos (k * u)]
    simp only [hF_def, Real.norm_eq_abs, abs_mul, abs_neg, abs_two]
    rw [mul_div_assoc, abs_mul, abs_pow, abs_of_nonneg hr0]
    have hr : 0 ≤ r ^ j := pow_nonneg hr0 j
    calc 2 * (r ^ j * |cos (j * (u - ψ)) / j|) * |1 - cos (k * u)|
        ≤ 2 * (r ^ j * 1) * 2 := by gcongr
      _ = 4 * r ^ j := by ring
  have hsum := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := MeasureTheory.volume) (a := 0) (b := 2 * π) (F := F)
    (f := fun u => log (1 - 2 * r * cos (u - ψ) + r ^ 2) * (1 - cos (k * u)))
    (fun j _ => 4 * r ^ j) (fun j => (hFc j).aestronglyMeasurable)
    (fun j => Filter.Eventually.of_forall fun u _ => hbound j u)
    (Filter.Eventually.of_forall fun u _ =>
      (summable_geometric_of_lt_one hr0 hr1).mul_left 4)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun u _ => hlim u)
  have hval : ∀ j, ∫ u in (0 : ℝ)..(2 * π), F j u =
      if j = k then 2 * π / k * r ^ k * cos (k * ψ) else 0 := by
    intro j
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h
      have : k ≠ 0 := by omega
      simp [hF_def, Ne.symm this]
    · have hcomm : ∀ u, F j u = -2 * (r ^ j / j) * (cos (j * (u - ψ)) * (1 - cos (k * u))) := by
        intro u
        simp only [hF_def]
        ring
      simp_rw [hcomm]
      rw [intervalIntegral.integral_const_mul, integral_cos_mul_one_sub_cos h hk]
      split_ifs with hjk
      · subst hjk
        ring
      · ring
  simp_rw [hval] at hsum
  exact hsum.unique (hasSum_ite_eq k _)

/-! ### The circle polynomial and the maximum modulus principle -/

/-- The polynomial `h(z) = (1 - z²) ∏_j (z² - 2 x_j z + 1)`, whose roots are `±1` and the
`e^{±iφ_j}` with `x_j = cos φ_j`. -/
noncomputable def circlePoly {n : ℕ} (x : Fin n → ℝ) (z : ℂ) : ℂ :=
  (1 - z ^ 2) * ∏ j, (z ^ 2 - 2 * (x j : ℂ) * z + 1)

theorem normSq_sq_sub_two_mul_add_one (w : ℂ) (x : ℝ) :
    Complex.normSq (w ^ 2 - 2 * (x : ℂ) * w + 1) =
      (1 + Complex.normSq w - 2 * x * w.re) ^ 2 - 4 * w.im ^ 2 * (1 - x ^ 2) := by
  simp only [Complex.normSq_apply, pow_two, Complex.add_re, Complex.sub_re, Complex.mul_re,
    Complex.one_re, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.one_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

theorem normSq_one_sub_sq (w : ℂ) :
    Complex.normSq (1 - w ^ 2) = (1 + Complex.normSq w) ^ 2 - 4 * w.re ^ 2 := by
  simp only [Complex.normSq_apply, pow_two, Complex.sub_re, Complex.mul_re, Complex.one_re,
    Complex.sub_im, Complex.mul_im, Complex.one_im]
  ring

/-- On the unit circle, `|h(w)| = 2|Im w| ∏_j 2|Re w - x_j|`. -/
theorem norm_circlePoly_of_norm_eq_one {n : ℕ} (x : Fin n → ℝ) {w : ℂ} (hw : ‖w‖ = 1) :
    ‖circlePoly x w‖ = 2 * |w.im| * ∏ j, (2 * |w.re - x j|) := by
  have hn : Complex.normSq w = 1 := by
    rw [← Complex.sq_norm, hw, one_pow]
  have hn' : w.im ^ 2 = 1 - w.re ^ 2 := by
    rw [Complex.normSq_apply] at hn
    nlinarith
  have hsq : ‖circlePoly x w‖ ^ 2 = (2 * |w.im| * ∏ j, (2 * |w.re - x j|)) ^ 2 := by
    rw [Complex.sq_norm, circlePoly, map_mul, map_prod, normSq_one_sub_sq, hn, mul_pow,
      ← Finset.prod_pow]
    congr 1
    · rw [mul_pow, sq_abs]
      nlinarith
    · refine Finset.prod_congr rfl fun j _ => ?_
      rw [normSq_sq_sub_two_mul_add_one, hn, hn', mul_pow, sq_abs]
      ring
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

theorem differentiable_circlePoly {n : ℕ} (x : Fin n → ℝ) :
    Differentiable ℂ (circlePoly x) := by
  unfold circlePoly
  fun_prop

/-- The maximum modulus principle for `h`: a bound `2|sin u| ∏_j 2|cos u - x_j| ≤ M` on the
circle bounds `|h|` on the closed disk. -/
theorem norm_circlePoly_le {n : ℕ} (x : Fin n → ℝ) {M : ℝ}
    (H : ∀ u : ℝ, 2 * |sin u| * ∏ j, (2 * |cos u - x j|) ≤ M) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖circlePoly x z‖ ≤ M := by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball (0 : ℂ) 1)
    Metric.isBounded_ball (differentiable_circlePoly x).diffContOnCl
  · intro w hw
    rw [frontier_ball (0 : ℂ) one_ne_zero, mem_sphere_zero_iff_norm] at hw
    have hw0 : w ≠ 0 := by
      intro h
      rw [h, norm_zero] at hw
      exact zero_ne_one hw
    rw [norm_circlePoly_of_norm_eq_one x hw]
    have := H (Complex.arg w)
    rwa [Complex.sin_arg, Complex.cos_arg hw0, hw, div_one, div_one] at this
  · rw [closure_ball (0 : ℂ) one_ne_zero, Metric.mem_closedBall, dist_zero_right]
    exact hz

/-- Inside the disk, `|h(re^{iu})|²` is the product of the factors `1 - 2r cos(u - ψ) + r²`
over the root angles `ψ = ±φ_j, 0, π`. -/
theorem normSq_circlePoly {n : ℕ} {x : Fin n → ℝ} (hx : ∀ j, x j ∈ Set.Icc (-1 : ℝ) 1)
    (r u : ℝ) :
    Complex.normSq (circlePoly x (r * Complex.exp (u * Complex.I))) =
      ((1 - 2 * r * cos (u - 0) + r ^ 2) * (1 - 2 * r * cos (u - π) + r ^ 2)) *
        ∏ j, ((1 - 2 * r * cos (u - arccos (x j)) + r ^ 2) *
          (1 - 2 * r * cos (u - -arccos (x j)) + r ^ 2)) := by
  set z : ℂ := (r : ℂ) * Complex.exp (u * Complex.I) with hz
  have hre : z.re = r * cos u := by
    rw [hz, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have him : z.im = r * sin u := by
    rw [hz, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hn : Complex.normSq z = r ^ 2 := by
    rw [Complex.normSq_apply, hre, him]
    linear_combination r ^ 2 * sin_sq_add_cos_sq u
  rw [circlePoly, map_mul, map_prod, normSq_one_sub_sq, hn, hre]
  congr 1
  · rw [sub_zero, cos_sub_pi]
    ring
  · refine Finset.prod_congr rfl fun j _ => ?_
    rw [normSq_sq_sub_two_mul_add_one, hn, hre, him, sub_neg_eq_add, cos_sub, cos_add,
      cos_arccos (hx j).1 (hx j).2, sin_arccos]
    have h1 : √(1 - x j ^ 2) ^ 2 = 1 - x j ^ 2 := by
      rw [sq_sqrt]
      nlinarith [(hx j).1, (hx j).2]
    linear_combination (4 * r ^ 2 * sin u ^ 2) * h1

/-! ### The power sum bound -/

/-- `V(u) = log |h(re^{iu})|`, written as half the sum of `log(1 - 2r cos(u - ψ) + r²)` over the
root angles `ψ = ±φ_j, 0, π`. -/
noncomputable def logCircle {n : ℕ} (x : Fin n → ℝ) (r u : ℝ) : ℝ :=
  (∑ j, (log (1 - 2 * r * cos (u - arccos (x j)) + r ^ 2) +
      log (1 - 2 * r * cos (u - -arccos (x j)) + r ^ 2)) +
    log (1 - 2 * r * cos (u - 0) + r ^ 2) + log (1 - 2 * r * cos (u - π) + r ^ 2)) / 2

/-- The maximum modulus principle in logarithmic form: `V(u) ≤ log M` inside the disk. -/
theorem logCircle_le {n : ℕ} {x : Fin n → ℝ} (hx : ∀ j, x j ∈ Set.Icc (-1 : ℝ) 1) {M : ℝ}
    (H : ∀ u : ℝ, 2 * |sin u| * ∏ j, (2 * |cos u - x j|) ≤ M) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) (u : ℝ) :
    logCircle x r u ≤ log M := by
  have hpos : ∀ ψ, 0 < 1 - 2 * r * cos (u - ψ) + r ^ 2 :=
    fun ψ => one_sub_two_mul_cos_add_sq_pos hr0 hr1 _
  set z : ℂ := (r : ℂ) * Complex.exp (u * Complex.I) with hz
  have hznorm : ‖z‖ ≤ 1 := by
    rw [hz, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hr0]
    exact hr1.le
  have hmax := norm_circlePoly_le x H hznorm
  have hprod := normSq_circlePoly hx r u
  have hP : 0 < Complex.normSq (circlePoly x z) := by
    rw [hprod]
    apply mul_pos (mul_pos (hpos _) (hpos _))
    exact Finset.prod_pos fun j _ => mul_pos (hpos _) (hpos _)
  have hne : circlePoly x z ≠ 0 := Complex.normSq_pos.mp hP
  have hM : 0 < M := lt_of_lt_of_le (norm_pos_iff.mpr hne) hmax
  have hlog : 2 * logCircle x r u = log (Complex.normSq (circlePoly x z)) := by
    rw [hprod, Real.log_mul (mul_pos (hpos _) (hpos _)).ne'
      (Finset.prod_pos fun j _ => mul_pos (hpos _) (hpos _)).ne',
      Real.log_mul (hpos _).ne' (hpos _).ne',
      Real.log_prod fun j _ => (mul_pos (hpos _) (hpos _)).ne']
    simp only [logCircle]
    rw [show ∑ j, log ((1 - 2 * r * cos (u - arccos (x j)) + r ^ 2) *
        (1 - 2 * r * cos (u - -arccos (x j)) + r ^ 2)) =
        ∑ j, (log (1 - 2 * r * cos (u - arccos (x j)) + r ^ 2) +
          log (1 - 2 * r * cos (u - -arccos (x j)) + r ^ 2)) from
      Finset.sum_congr rfl fun j _ => Real.log_mul (hpos _).ne' (hpos _).ne']
    ring
  have hle : log (Complex.normSq (circlePoly x z)) ≤ 2 * log M := by
    rw [← Complex.sq_norm, Real.log_pow]
    push_cast
    have := Real.log_le_log (norm_pos_iff.mpr hne) hmax
    linarith
  linarith

/-- The Fourier coefficient of `V` against `1 - cos ku`. -/
theorem integral_logCircle_mul_one_sub_cos {n : ℕ} (x : Fin n → ℝ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) {k : ℕ} (hk : 1 ≤ k) :
    ∫ u in (0 : ℝ)..(2 * π), logCircle x r u * (1 - cos (k * u)) =
      π / k * r ^ k * (2 * ∑ j, cos (k * arccos (x j)) + 1 + cos (k * π)) := by
  have hc := continuous_log_one_sub_two_mul_cos hr0 hr1
  have hpt : ∀ u, logCircle x r u * (1 - cos (k * u)) =
      (∑ j, (log (1 - 2 * r * cos (u - arccos (x j)) + r ^ 2) * (1 - cos (k * u)) +
          log (1 - 2 * r * cos (u - -arccos (x j)) + r ^ 2) * (1 - cos (k * u))) +
        log (1 - 2 * r * cos (u - 0) + r ^ 2) * (1 - cos (k * u)) +
          log (1 - 2 * r * cos (u - π) + r ^ 2) * (1 - cos (k * u))) / 2 := by
    intro u
    simp only [logCircle]
    rw [div_mul_eq_mul_div]
    congr 1
    simp only [add_mul, Finset.sum_mul]
  simp_rw [hpt]
  have hcont : ∀ ψ, Continuous fun u =>
      log (1 - 2 * r * cos (u - ψ) + r ^ 2) * (1 - cos (k * u)) :=
    fun ψ => (hc ψ).mul (by fun_prop)
  have hsumc : Continuous fun u =>
      ∑ j, (log (1 - 2 * r * cos (u - arccos (x j)) + r ^ 2) * (1 - cos (k * u)) +
        log (1 - 2 * r * cos (u - -arccos (x j)) + r ^ 2) * (1 - cos (k * u))) :=
    continuous_finsetSum _ fun j _ => (hcont _).add (hcont _)
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_add
      ((hsumc.intervalIntegrable _ _).add ((hcont 0).intervalIntegrable _ _))
      ((hcont π).intervalIntegrable _ _),
    intervalIntegral.integral_add (hsumc.intervalIntegrable _ _)
      ((hcont 0).intervalIntegrable _ _),
    intervalIntegral.integral_finsetSum fun j _ =>
      ((hcont _).intervalIntegrable _ _).add ((hcont _).intervalIntegrable _ _),
    Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => intervalIntegral.integral_add
      ((hcont (arccos (x j))).intervalIntegrable 0 (2 * π))
      ((hcont (-arccos (x j))).intervalIntegrable 0 (2 * π))]
  simp only [integral_log_mul_one_sub_cos hr0 hr1 _ hk]
  have hs : ∑ j, (2 * π / k * r ^ k * cos (k * arccos (x j)) +
      2 * π / k * r ^ k * cos (k * -arccos (x j))) =
        2 * (2 * π / k * r ^ k) * ∑ j, cos (k * arccos (x j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_neg, cos_neg]
    ring
  rw [hs, mul_zero, cos_zero]
  ring

/-- `lower_bound.md`, Lemma 4.2, in one-sided form: if `2|sin u| ∏_j 2|cos u - x_j| ≤ M` for
every `u`, then `∑_j cos(k φ_j) ≤ k log M` for every `k ≥ 1`, where `x_j = cos φ_j`. -/
theorem sum_cos_le_mul_log {n : ℕ} {x : Fin n → ℝ} (hx : ∀ j, x j ∈ Set.Icc (-1 : ℝ) 1)
    {M : ℝ} (H : ∀ u : ℝ, 2 * |sin u| * ∏ j, (2 * |cos u - x j|) ≤ M) {k : ℕ} (hk : 1 ≤ k) :
    ∑ j, cos (k * arccos (x j)) ≤ k * log M := by
  set S := ∑ j, cos (k * arccos (x j)) with hS
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hr : ∀ r : ℝ, 0 ≤ r → r < 1 → r ^ k * S ≤ k * log M := by
    intro r hr0 hr1
    have hc := continuous_log_one_sub_two_mul_cos hr0 hr1
    have hlc : Continuous fun u => logCircle x r u * (1 - cos (k * u)) := by
      unfold logCircle
      exact ((((continuous_finsetSum _ fun j _ => (hc _).add (hc _)).add (hc _)).add
        (hc _)).div_const _).mul (by fun_prop)
    have hle : ∫ u in (0 : ℝ)..(2 * π), logCircle x r u * (1 - cos (k * u)) ≤
        ∫ u in (0 : ℝ)..(2 * π), log M * (1 - cos (k * u)) := by
      apply intervalIntegral.integral_mono_on (by positivity) (hlc.intervalIntegrable _ _)
        (by interval_integrable)
      intro u _
      exact mul_le_mul_of_nonneg_right (logCircle_le hx H hr0 hr1 u)
        (by linarith [cos_le_one (k * u)])
    have hcos : ∫ u in (0 : ℝ)..(2 * π), cos (k * u) = 0 := by
      have := integral_cos_int_mul_add (k : ℤ) 0
      simp only [add_zero, Int.cast_natCast] at this
      rw [this]
      simp [show k ≠ 0 by omega]
    have hM : ∫ u in (0 : ℝ)..(2 * π), log M * (1 - cos (k * u)) = 2 * π * log M := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (by interval_integrable) (by interval_integrable), hcos]
      simp
      ring
    rw [integral_logCircle_mul_one_sub_cos x hr0 hr1 hk, hM] at hle
    have h1 : π / k * r ^ k * (2 * S + 1 + cos (k * π)) =
        π * (r ^ k * (2 * S + 1 + cos (k * π))) / k := by
      ring
    rw [h1, div_le_iff₀ hk'] at hle
    have h2 : r ^ k * (2 * S + 1 + cos (k * π)) ≤ 2 * log M * k :=
      le_of_mul_le_mul_left (by linarith) pi_pos
    have h3 : 0 ≤ r ^ k * (1 + cos (k * π)) :=
      mul_nonneg (pow_nonneg hr0 k) (by linarith [neg_one_le_cos (k * π)])
    have h4 : r ^ k * (2 * S + 1 + cos (k * π)) = 2 * (r ^ k * S) + r ^ k * (1 + cos (k * π)) := by
      ring
    linarith
  have ht : Filter.Tendsto (fun r : ℝ => r ^ k * S) (nhdsWithin 1 (Set.Iio 1)) (nhds S) := by
    have h : Continuous fun r : ℝ => r ^ k * S := by fun_prop
    have := h.tendsto 1
    simp only [one_pow, one_mul] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  apply le_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr'
  exact hr r hr'.1.le hr'.2

end Erdos1131
