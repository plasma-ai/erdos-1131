module

public import Erdos1131.Lower.PhaseLaw
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The reciprocal envelope and the Poisson representation of `log |F|` (lower bound, §7)

The coefficients of `B_n = (1 - z²)/F_n` are
`2 ∑_i b_i T_{n-1+j}(x_i) = 2 Re ∫ t η e^{i(j-1)φ} dν_n`. In the limit, the phase law (P4) turns
them into the Fourier coefficients of `β(φ) = (1 - e^{2iφ})/F*(φ)`, which is square integrable
since `|β| = 2|t|` `ν`-a.e. So
`B = (1 - z²)/F ∈ H²` (Lemma 7.1). Then `AB = (1 - z²)^{3/2}` is outer, so `A` is outer, and
`H = log |F*| ∈ L²` is the boundary function of `log |F|` with Fourier coefficients `L_k/2`
(Lemma 7.2).

Lemma 7.1 takes `[z^j] B` to be the limit `∫ 2 t Re(η e^{i(j-1)φ}) dν`, with `η` clipped to the
unit disc so that the test function grows linearly in `t` (`Outer.recipTest`). Bessel's
inequality for `β` (`Extraction.sum_norm_sq_le_of_memLp`) makes these coefficients
square-summable, and dominated convergence of the coefficients `2 ∑_i b_i T_{n-1+j}(x_i)` of
`B_n` (bounded by `2 ∑_i |b_i|`) gives `B F = 1 - z²` on the disc. The boundary identity follows
from `A* B* = (1 - e^{2iθ})^{3/2}`.

Lemma 7.2 is proved from Lemma 7.1. The Fourier coefficients of `H` come from those of Poisson
integrals, `r^{|k|} Ĥ(k)` (`Outer.fourierCoeffOn_poisson`), compared on a small circle with the
Taylor series of `log F`.
-/

@[expose] public section

open Complex Filter MeasureTheory Polynomial Real Set Topology

namespace Erdos1131

namespace Outer

/-- The coefficients of `log(1 - z²) = -∑_{m ≥ 1} z^{2m}/m`. -/
noncomputable def logOneSubSqCoeff (k : ℕ) : ℝ :=
  if Even k ∧ k ≠ 0 then -(2 / k) else 0

theorem summable_logOneSubSqCoeff_sq : Summable fun k => logOneSubSqCoeff k ^ 2 := by
  refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) (fun k => ?_)
    ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left 4)
  unfold logOneSubSqCoeff
  split_ifs with h
  · rw [neg_sq, div_pow]
    norm_num
    rfl
  · rw [zero_pow two_ne_zero]
    positivity

theorem hasSum_logOneSubSqCoeff {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun k => ((logOneSubSqCoeff k : ℝ) : ℂ) * w ^ k) (Complex.log (1 - w ^ 2)) := by
  have hw2 : ‖w ^ 2‖ < 1 := by
    rw [norm_pow]
    nlinarith [norm_nonneg w]
  have h := (Complex.hasSum_taylorSeries_neg_log hw2).neg
  rw [neg_neg] at h
  refine (Function.Injective.hasSum_iff (g := fun n : ℕ => 2 * n)
    (fun a b hab => by simp only at hab; omega)
    fun k hk => ?_).mp (h.congr_fun fun n => ?_)
  · have : ¬Even k := fun he => hk ⟨k / 2, by obtain ⟨m, rfl⟩ := he; simp only; omega⟩
    simp [logOneSubSqCoeff, this]
  · rcases eq_or_ne n 0 with rfl | hn
    · simp [logOneSubSqCoeff]
    · simp only [Function.comp_apply, logOneSubSqCoeff, even_two_mul, ne_eq, mul_eq_zero,
        OfNat.ofNat_ne_zero, hn, or_self, not_false_eq_true, and_self, ↓reduceIte]
      push_cast
      rw [pow_mul]
      field_simp

/-- If `G(z) = g(z)` on the disc and `g` is continuous at almost every point of the circle, then
`G* = g(e^{iθ})` almost everywhere. -/
theorem ae_boundary_eq (G : HardyFn) {g : ℂ → ℂ} (hG : ∀ z : ℂ, ‖z‖ < 1 → G.eval z = g z)
    (hg : ∀ᵐ θ ∂(volume.restrict (Ioc (-π) π)), ContinuousAt g (circlePoint θ)) :
    ∀ᵐ θ ∂(volume.restrict (Ioc (-π) π)), G.boundary θ = g (circlePoint θ) := by
  obtain ⟨s, hs, hsl, hae⟩ := G.exists_seq_tendsto_ae_dilate (r₀ := 0) one_pos
  filter_upwards [hae, hg] with θ hθ hgθ
  have hs1 : Tendsto (fun n => (s n : ℂ) * circlePoint θ) atTop (𝓝 (circlePoint θ)) := by
    have h := ((Complex.continuous_ofReal.tendsto 1).comp
      (hsl.mono_right nhdsWithin_le_nhds)).mul_const (circlePoint θ)
    rw [Complex.ofReal_one, one_mul] at h
    exact h
  refine tendsto_nhds_unique (hθ.congr fun n => hG _ ?_) (hgθ.tendsto.comp hs1)
  rw [norm_mul, Hardy.norm_circlePoint, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (hs n).2.1]
  exact (hs n).2.2

/-- Almost every `θ ∈ (-π, π]` lies in `(-π, π]` and avoids `0` and `π`. -/
theorem ae_mem_ne : ∀ᵐ θ ∂(volume.restrict (Ioc (-π) π)), θ ∈ Ioc (-π) π ∧ θ ≠ 0 ∧ θ ≠ π := by
  have hnot : ∀ x : ℝ, ∀ᵐ θ ∂(volume.restrict (Ioc (-π) π)), θ ≠ x := fun x =>
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (Real.volume_singleton (a := x)))
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hnot 0, hnot π] with θ h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- `log |1 - e^{2iθ}| ∈ L²(-π, π]`: it is the real part of the boundary function of
`log(1 - z²) ∈ H²`. -/
theorem memLp_log_norm_one_sub_sq :
    MemLp (fun θ => Real.log ‖1 - circlePoint θ ^ 2‖) 2 (volume.restrict (Ioc (-π) π)) := by
  obtain ⟨G, hG⟩ := HardyFn.exists_of_summable summable_logOneSubSqCoeff_sq
  have heval : ∀ z : ℂ, ‖z‖ < 1 → G.eval z = Complex.log (1 - z ^ 2) := fun z hz => by
    rw [HardyFn.eval, hG]
    exact (hasSum_logOneSubSqCoeff hz).tsum_eq
  have hb := ae_boundary_eq G heval (by
    filter_upwards [ae_mem_ne] with θ hθ
    exact (continuousAt_const.sub (continuousAt_id.pow 2)).clog
      (HardyFn.one_sub_circlePoint_sq_mem_slitPlane hθ.1 hθ.2.1 hθ.2.2))
  refine (G.memLp.re).ae_eq ?_
  filter_upwards [hb] with θ hθ
  rw [RCLike.re_to_complex, hθ, Complex.log_re]


/-! ### Fourier coefficients of Poisson integrals -/

theorem circlePoint_add (a b : ℝ) : circlePoint (a + b) = circlePoint a * circlePoint b := by
  simp only [circlePoint]
  rw [← Complex.exp_add]
  push_cast
  ring_nf

theorem circlePoint_neg (a : ℝ) : circlePoint (-a) = (starRingEnd ℂ) (circlePoint a) := by
  simp only [circlePoint, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring_nf

/-- `|e^{iφ} - r e^{iθ}| = |e^{iθ} - r e^{iφ}|`. -/
theorem norm_circlePoint_sub_comm (r θ φ : ℝ) :
    ‖circlePoint φ - r * circlePoint θ‖ = ‖circlePoint θ - r * circlePoint φ‖ := by
  have h1 : circlePoint φ - r * circlePoint θ =
      circlePoint θ * (circlePoint (φ - θ) - r) := by
    rw [mul_sub, ← circlePoint_add, show θ + (φ - θ) = φ by ring, mul_comm]
  have h2 : circlePoint θ - r * circlePoint φ =
      circlePoint φ * (circlePoint (-(φ - θ)) - r) := by
    rw [mul_sub, ← circlePoint_add, show φ + -(φ - θ) = θ by ring, mul_comm]
  rw [h1, h2, norm_mul, norm_mul, Hardy.norm_circlePoint, Hardy.norm_circlePoint, one_mul,
    one_mul, circlePoint_neg, show (starRingEnd ℂ) (circlePoint (φ - θ)) - (r : ℂ) =
      (starRingEnd ℂ) (circlePoint (φ - θ) - r) by rw [map_sub, Complex.conj_ofReal],
    Complex.norm_conj]

/-- The Poisson kernel `P(r e^{iθ}, φ)` is symmetric in `θ` and `φ`. -/
theorem poissonKernel_comm (r θ φ : ℝ) :
    poissonKernel (r * circlePoint θ) φ = poissonKernel (r * circlePoint φ) θ := by
  simp only [poissonKernel, norm_mul, Hardy.norm_circlePoint, norm_circlePoint_sub_comm r θ φ]

/-- A Poisson-weighted average over the unit circle of a complex function, as an integral over
`(-π, π]`. -/
theorem circleAverage_poisson_eq_integral_complex (w : ℂ) (f : ℂ → ℂ) :
    circleAverage (_root_.poissonKernel 0 w • f) 0 1 =
      (2 * π)⁻¹ * ∫ θ in (-π)..π, (poissonKernel w θ : ℂ) * f (circlePoint θ) := by
  rw [circleAverage_def, Complex.real_smul]
  push_cast
  congr 1
  have hper : Function.Periodic (fun θ => (poissonKernel w θ : ℂ) * f (circlePoint θ)) (2 * π) :=
    fun θ => by simp only [poissonKernel, HardyFn.circlePoint_add_two_pi]
  have := hper.intervalIntegral_add_eq 0 (-π)
  rw [zero_add, show -π + 2 * π = π by ring] at this
  rw [← this]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [Pi.smul_apply', circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.real_smul]
  rw [HardyFn.poissonKernel_eq_root]
  rfl

/-- The Poisson integral of `e^{inθ}` is `w^n`. -/
theorem integral_poisson_circlePoint_pow {w : ℂ} (hw : ‖w‖ < 1) (n : ℕ) :
    (2 * π)⁻¹ * ∫ θ in (-π)..π, (poissonKernel w θ : ℂ) * circlePoint θ ^ n = w ^ n := by
  rw [← circleAverage_poisson_eq_integral_complex w (fun ζ => ζ ^ n)]
  exact (differentiable_pow n).diffContOnCl.circleAverage_poissonKernel_smul
    (mem_ball_zero_iff.mpr hw)

/-- `(2π)⁻¹ ∫ P(r e^{iθ}, φ) e^{-ikθ} dθ = r^{|k|} e^{-ikφ}`. -/
theorem integral_poisson_fourier {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℤ) (φ : ℝ) :
    (2 * π)⁻¹ * ∫ θ in (-π)..π, (poissonKernel (r * circlePoint θ) φ : ℂ) *
      circlePoint (-(k * θ)) = (r ^ k.natAbs : ℝ) * circlePoint (-(k * φ)) := by
  have hw : ∀ ψ, ‖(r : ℂ) * circlePoint ψ‖ < 1 := fun ψ => by
    rwa [norm_mul, Hardy.norm_circlePoint, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr0]
  simp_rw [poissonKernel_comm r _ φ]
  rcases le_or_gt k 0 with hk | hk
  · have hcp : ∀ θ, circlePoint (-(k * θ)) = circlePoint θ ^ k.natAbs := fun θ => by
      simp only [circlePoint, ← Complex.exp_nat_mul]
      congr 1
      have hk' : ((k.natAbs : ℕ) : ℂ) = -(k : ℂ) := by
        rw [Nat.cast_natAbs, abs_of_nonpos hk, Int.cast_neg]
      rw [hk']
      push_cast
      ring
    simp_rw [hcp]
    rw [integral_poisson_circlePoint_pow (hw φ), mul_pow, Complex.ofReal_pow]
  · have hcp : ∀ θ, circlePoint (-(k * θ)) = circlePoint (-θ) ^ k.natAbs := fun θ => by
      simp only [circlePoint, ← Complex.exp_nat_mul]
      congr 1
      have hk' : ((k.natAbs : ℕ) : ℂ) = (k : ℂ) := by
        rw [Nat.cast_natAbs, abs_of_pos hk]
      rw [hk']
      push_cast
      ring
    simp_rw [hcp]
    have hsym : ∀ θ, poissonKernel (r * circlePoint φ) θ =
        poissonKernel (r * circlePoint (-φ)) (-θ) := fun θ => by
      simp only [poissonKernel, norm_mul, Hardy.norm_circlePoint]
      congr 2
      rw [circlePoint_neg, circlePoint_neg, show (starRingEnd ℂ) (circlePoint θ) -
        (r : ℂ) * (starRingEnd ℂ) (circlePoint φ) =
          (starRingEnd ℂ) (circlePoint θ - r * circlePoint φ) by
        rw [map_sub, map_mul, Complex.conj_ofReal], Complex.norm_conj]
    simp_rw [hsym]
    rw [intervalIntegral.integral_comp_neg (fun θ => (poissonKernel (r * circlePoint (-φ)) θ : ℂ) *
      circlePoint θ ^ k.natAbs), neg_neg, integral_poisson_circlePoint_pow (hw (-φ)), mul_pow,
      Complex.ofReal_pow]

/-- The Fourier coefficients of the Poisson integral `u(re^{iθ})` of an integrable `h` are
`r^{|k|} ĥ(k)`. -/
theorem fourierCoeffOn_poisson {h : ℝ → ℝ} (hh : IntegrableOn h (Ioc (-π) π)) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℤ) :
    fourierCoeffOn (neg_lt_self pi_pos) (fun θ => (((2 * π)⁻¹ *
        ∫ φ in (-π)..π, poissonKernel (r * circlePoint θ) φ * h φ : ℝ) : ℂ)) k =
      (r ^ k.natAbs : ℝ) * fourierCoeffOn (neg_lt_self pi_pos) (fun φ => (h φ : ℂ)) k := by
  have hw : ∀ ψ, ‖(r : ℂ) * circlePoint ψ‖ ≤ r := fun ψ => by
    rw [norm_mul, Hardy.norm_circlePoint, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr0]
  set K := (1 + r) / (1 - r) with hK
  have hPb : ∀ θ φ, ‖poissonKernel (r * circlePoint θ) φ‖ ≤ K := fun θ φ => by
    have h := HardyFn.poissonKernel_bounds (hw θ) hr1 φ
    rw [Real.norm_eq_abs, abs_of_nonneg
      ((div_nonneg (by linarith) (by linarith)).trans h.1)]
    exact h.2
  have hfour : ∀ (m : ℤ) (θ : ℝ), fourier (-m) (θ : AddCircle (π - -π)) = circlePoint (-(m * θ)) :=
    fun m θ => by
      rw [Hardy.fourier_neg_coe, circlePoint]
      push_cast
      ring_nf
  simp only [fourierCoeffOn_eq_integral, smul_eq_mul, hfour]
  rw [show π - -π = 2 * π by ring]
  -- Fubini
  set F : ℝ → ℝ → ℂ := fun θ φ =>
    circlePoint (-(k * θ)) * (poissonKernel (r * circlePoint θ) φ : ℂ) * (h φ : ℂ) with hF
  have hcont : Continuous fun p : ℝ × ℝ =>
      circlePoint (-(k * p.1)) * (poissonKernel (r * circlePoint p.1) p.2 : ℂ) := by
    have hne : ∀ p : ℝ × ℝ, ‖circlePoint p.2 - r * circlePoint p.1‖ ^ 2 ≠ 0 := fun p => by
      have := norm_sub_norm_le (circlePoint p.2) (r * circlePoint p.1)
      rw [Hardy.norm_circlePoint] at this
      have : 0 < ‖circlePoint p.2 - r * circlePoint p.1‖ := by linarith [hw p.1]
      positivity
    simp only [poissonKernel, circlePoint]
    exact (by fun_prop : Continuous fun p : ℝ × ℝ => Complex.exp ((-(k * p.1) : ℝ) * Complex.I)).mul
      (Complex.continuous_ofReal.comp ((by fun_prop : Continuous fun p : ℝ × ℝ =>
        1 - ‖(r : ℂ) * Complex.exp (p.1 * Complex.I)‖ ^ 2).div (by fun_prop) hne))
  have hint : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc (-π) π)).prod (volume.restrict (Ioc (-π) π))) := by
    have h1 : Integrable (fun p : ℝ × ℝ => K * ‖h p.2‖)
        ((volume.restrict (Ioc (-π) π)).prod (volume.restrict (Ioc (-π) π))) :=
      (integrable_const K).mul_prod hh.norm
    refine h1.mono' ?_ (ae_of_all _ fun p => ?_)
    · exact hcont.aestronglyMeasurable.mul (hh.ofReal.aestronglyMeasurable.comp_snd)
    · show ‖circlePoint (-(k * p.1)) * (poissonKernel (r * circlePoint p.1) p.2 : ℂ) *
        (h p.2 : ℂ)‖ ≤ K * ‖h p.2‖
      rw [norm_mul, norm_mul, Hardy.norm_circlePoint, one_mul, Complex.norm_real,
        Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (hPb p.1 p.2) (norm_nonneg _)
  have h2π : (2 * (π : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr pi_ne_zero)
  have hθint : ∀ φ, ∫ θ in Ioc (-π) π, F θ φ =
      2 * π * ((r ^ k.natAbs : ℝ) * circlePoint (-(k * φ))) * (h φ : ℂ) := fun φ => by
    have e := integral_poisson_fourier hr0 hr1 k φ
    rw [intervalIntegral.integral_of_le (neg_le_self pi_pos.le)] at e
    push_cast at e
    simp only [hF]
    push_cast
    rw [integral_mul_const, ← e, ← mul_assoc, mul_inv_cancel₀ h2π, one_mul]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun θ => mul_comm _ _)
  have hin : ∀ θ, circlePoint (-(k * θ)) * (((2 * π)⁻¹ *
      ∫ φ in (-π)..π, poissonKernel (r * circlePoint θ) φ * h φ : ℝ) : ℂ) =
        (2 * π)⁻¹ * ∫ φ in Ioc (-π) π, F θ φ := fun θ => by
    rw [intervalIntegral.integral_of_le (neg_le_self pi_pos.le), Complex.ofReal_mul,
      ← integral_complex_ofReal, mul_left_comm, ← integral_const_mul]
    push_cast
    congr 1
    exact integral_congr_ae (ae_of_all _ fun φ => by simp only [hF]; ring)
  rw [intervalIntegral.integral_of_le (neg_le_self pi_pos.le),
    intervalIntegral.integral_of_le (neg_le_self pi_pos.le)]
  simp_rw [hin]
  rw [integral_const_mul, integral_integral_swap hint]
  simp_rw [hθint]
  have hfin : ∫ φ in Ioc (-π) π, 2 * (π : ℂ) * ((r ^ k.natAbs : ℝ) * circlePoint (-(k * φ))) *
      (h φ : ℂ) = 2 * π * (r ^ k.natAbs : ℝ) *
        ∫ φ in Ioc (-π) π, circlePoint (-(k * φ)) * (h φ : ℂ) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun φ => by ring)
  rw [hfin, Complex.real_smul, Complex.real_smul]
  push_cast
  field_simp


/-! ### Fourier coefficients of real parts and reflections -/

theorem fourierCoeffOn_add {f g : ℝ → ℂ} (hf : IntegrableOn f (Ioc (-π) π))
    (hg : IntegrableOn g (Ioc (-π) π)) (n : ℤ) :
    fourierCoeffOn (neg_lt_self pi_pos) (fun θ => f θ + g θ) n =
      fourierCoeffOn (neg_lt_self pi_pos) f n + fourierCoeffOn (neg_lt_self pi_pos) g n := by
  have h := Hardy.fourierCoeffOn_sub hf hg.neg n
  simp only [Pi.neg_apply, sub_neg_eq_add] at h
  rw [h, show (-g) = fun θ => (-1 : ℂ) * g θ by ext; simp, fourierCoeffOn.const_mul]
  ring

theorem fourierCoeffOn_conj (f : ℝ → ℂ) (k : ℤ) :
    fourierCoeffOn (neg_lt_self pi_pos) (fun θ => (starRingEnd ℂ) (f θ)) k =
      (starRingEnd ℂ) (fourierCoeffOn (neg_lt_self pi_pos) f (-k)) := by
  simp only [fourierCoeffOn_eq_integral, neg_neg,
    intervalIntegral.integral_of_le (neg_le_self pi_pos.le)]
  rw [Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal, ← integral_conj]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  simp only [smul_eq_mul, map_mul, fourier_neg]

theorem fourierCoeffOn_comp_neg (f : ℝ → ℂ) (k : ℤ) :
    fourierCoeffOn (neg_lt_self pi_pos) (fun θ => f (-θ)) k =
      fourierCoeffOn (neg_lt_self pi_pos) f (-k) := by
  simp only [fourierCoeffOn_eq_integral, neg_neg, Hardy.fourier_neg_coe, smul_eq_mul]
  congr 1
  have h := intervalIntegral.integral_comp_neg (a := -π) (b := π)
    (fun x => Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I) * f x)
  simp only [neg_neg] at h
  have hR : ∀ x : ℝ, fourier k (x : AddCircle (π - -π)) = Complex.exp (k * x * Complex.I) := by
    intro x
    simpa using Hardy.fourier_neg_coe (-k) x
  simp_rw [hR]
  rw [← h]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  push_cast
  ring_nf

/-- The Fourier coefficients of `Re ∑ c_n e^{inθ}`. -/
theorem fourierCoeffOn_re_tsum {c : ℕ → ℂ} (hc : Summable fun n => ‖c n‖) (k : ℤ) :
    fourierCoeffOn (neg_lt_self pi_pos)
      (fun θ => (((∑' n, c n * circlePoint θ ^ n).re : ℝ) : ℂ)) k =
        ((if 0 ≤ k then c k.toNat else 0) +
          (starRingEnd ℂ) (if 0 ≤ -k then c (-k).toNat else 0)) / 2 := by
  have hcont : Continuous fun θ => ∑' n, c n * circlePoint θ ^ n :=
    continuous_tsum (fun n => by unfold circlePoint; fun_prop) hc fun n θ => by
      rw [norm_mul, norm_pow, Hardy.norm_circlePoint, one_pow, mul_one]
  have hint : IntegrableOn (fun θ => ∑' n, c n * circlePoint θ ^ n) (Ioc (-π) π) :=
    hcont.integrableOn_Ioc
  have hintc : IntegrableOn (fun θ => (starRingEnd ℂ) (∑' n, c n * circlePoint θ ^ n))
      (Ioc (-π) π) := (Complex.continuous_conj.comp hcont).integrableOn_Ioc
  simp_rw [Complex.re_eq_add_conj]
  rw [show (fun θ => ((∑' n, c n * circlePoint θ ^ n) +
      (starRingEnd ℂ) (∑' n, c n * circlePoint θ ^ n)) / 2) = fun θ => (1 / 2 : ℂ) *
        ((∑' n, c n * circlePoint θ ^ n) + (starRingEnd ℂ) (∑' n, c n * circlePoint θ ^ n)) by
      ext
      ring, fourierCoeffOn.const_mul, fourierCoeffOn_add hint hintc, fourierCoeffOn_conj,
    Hardy.fourierCoeffOn_tsum_mul_circlePoint_pow hc,
    Hardy.fourierCoeffOn_tsum_mul_circlePoint_pow hc]
  ring

/-- `η` pushed into the closed unit disc, `η / max 1 |η|`. -/
noncomputable def clipUnit (η : ℂ) : ℂ :=
  η / ((max 1 ‖η‖ : ℝ) : ℂ)

theorem continuous_clipUnit : Continuous clipUnit := by
  unfold clipUnit
  refine continuous_id.div (by fun_prop) fun η => ?_
  exact_mod_cast (lt_of_lt_of_le one_pos (le_max_left 1 ‖η‖)).ne'

theorem norm_clipUnit_le (η : ℂ) : ‖clipUnit η‖ ≤ 1 := by
  have h : 0 < max 1 ‖η‖ := lt_of_lt_of_le one_pos (le_max_left 1 ‖η‖)
  unfold clipUnit
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h, div_le_one h]
  exact le_max_right _ _

theorem clipUnit_of_norm_eq_one {η : ℂ} (h : ‖η‖ = 1) : clipUnit η = η := by
  simp [clipUnit, h]

/-- The test function `2 t Re(η e^{i(j-1)φ})` of `[z^j] B_n`, with `η` clipped to the disc so
that it grows at most linearly in `t`. -/
noncomputable def recipTest (j : ℕ) (ω : ℝ × ℝ × ℂ) : ℝ :=
  2 * ω.2.1 * (clipUnit ω.2.2 * circlePoint ω.1 ^ j * (starRingEnd ℂ) (circlePoint ω.1)).re

theorem continuous_recipTest (j : ℕ) : Continuous (recipTest j) := by
  have := continuous_clipUnit
  unfold recipTest circlePoint
  fun_prop

theorem abs_recipTest_le (j : ℕ) (ω : ℝ × ℝ × ℂ) : |recipTest j ω| ≤ 2 * (1 + |ω.2.1|) := by
  have h : |(clipUnit ω.2.2 * circlePoint ω.1 ^ j * (starRingEnd ℂ) (circlePoint ω.1)).re| ≤ 1 := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_conj, Hardy.norm_circlePoint, one_pow,
      mul_one, mul_one]
    exact norm_clipUnit_le _
  unfold recipTest
  rw [abs_mul, abs_mul, abs_two]
  nlinarith [abs_nonneg ω.2.1, abs_nonneg (clipUnit ω.2.2 * circlePoint ω.1 ^ j *
    (starRingEnd ℂ) (circlePoint ω.1)).re]

/-- `[z^j] B_n = 2 ∑_i b_i T_{n-1+j}(x_i) = ∫ 2 t Re(η e^{i(j-1)φ}) dν_n`. -/
theorem integral_recipTest_empiricalLaw {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ}
    (hx : x ∈ nodeSets n) (j : ℕ) :
    ∫ ω, recipTest j ω ∂(empiricalLaw x) =
      2 * ∑ i, baryWeight x i * (Chebyshev.T ℝ ((n - 1 + j : ℕ) : ℤ)).eval (x i) := by
  rw [Extraction.integral_empiricalLaw, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hη : ‖nodePhase x i‖ = 1 := Hardy.norm_circlePoint _
  have hc : (nodePhase x i * circlePoint (nodeAngle x i) ^ j *
      (starRingEnd ℂ) (circlePoint (nodeAngle x i))).re =
        Real.cos (((n - 1 + j : ℕ) : ℝ) * nodeAngle x i) := by
    rw [nodePhase, PhaseLaw.circlePoint_pow, PhaseLaw.conj_circlePoint,
      ← PhaseLaw.circlePoint_add, ← PhaseLaw.circlePoint_add, circlePoint,
      Complex.exp_ofReal_mul_I_re]
    congr 1
    push_cast [Nat.cast_sub hn]
    ring
  simp only [recipTest, nodePoint, clipUnit_of_norm_eq_one hη, hc, scaledWeight]
  rw [← PhaseLaw.cos_nodeAngle hx i, Chebyshev.T_real_cos]
  push_cast
  field_simp

/-- `|2 ∑_i b_i T_m(x_i)| ≤ 2 √C₁`, from `∑_i |b_i| ≤ √C₁` and `|T_m| ≤ 1` on `[-1, 1]`. -/
theorem abs_two_mul_sum_baryWeight_mul_chebyshev_le {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ}
    (hx : x ∈ nodeSets n) (hI : lagrangeIntegral x ≤ 2) (m : ℤ) :
    |2 * ∑ i, baryWeight x i * (Chebyshev.T ℝ m).eval (x i)| ≤ 2 * √25608 := by
  rw [abs_mul, abs_two]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans
    (sum_abs_baryWeight_le hn hx hI))
  rw [abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  rw [← PhaseLaw.cos_nodeAngle hx i, Chebyshev.T_real_cos]
  exact abs_cos_le_one _

/-- The boundary function `β(φ) = (1 - e^{2iφ})/F*(φ)` of `B = (1 - z²)/F`. -/
noncomputable def recipBoundary (A : HardyFn) (φ : ℝ) : ℂ :=
  (1 - circlePoint φ ^ 2) / A.envFb φ

/-- `1 - e^{2iφ} = -2i sin φ e^{iφ}`. -/
theorem one_sub_circlePoint_sq_eq (φ : ℝ) :
    1 - circlePoint φ ^ 2 = -(2 * I * Real.sin φ * circlePoint φ) := by
  rw [PhaseLaw.circlePoint_eq_cos_add_sin]
  have h := Real.sin_sq_add_cos_sq φ
  generalize Real.sin φ = a at h ⊢
  generalize Real.cos φ = b at h ⊢
  apply Complex.ext <;> simp [sq] <;> nlinarith

variable {S : NodeSeq} (L : LowerLimit S)

/-- By the phase law, `ν`-a.e. `2 t Re(η e^{i(j-1)φ}) = Re(β(φ) e^{-ijφ})`. -/
theorem ae_recipTest_eq (j : ℕ) : ∀ᵐ ω ∂L.ν, recipTest j ω =
    (recipBoundary L.A ω.1 * (starRingEnd ℂ) (circlePoint ω.1) ^ j).re := by
  filter_upwards [L.phase_law, L.ae_mem_support, L.ae_of_ae_angle L.ae_envFb_ne_zero]
    with ω hP hsupp hF
  obtain ⟨φ, t, η⟩ := ω
  simp only at hP hsupp hF ⊢
  have hη : η * (starRingEnd ℂ) η = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hsupp.2]
    simp
  have key : recipBoundary L.A φ * (starRingEnd ℂ) (circlePoint φ) ^ j =
      (starRingEnd ℂ)
        (((2 * t : ℝ) : ℂ) * (η * circlePoint φ ^ j * (starRingEnd ℂ) (circlePoint φ))) := by
    rw [recipBoundary, div_mul_eq_mul_div, div_eq_iff hF, one_sub_circlePoint_sq_eq]
    simp only [map_mul, Complex.conj_ofReal, map_pow, Complex.conj_conj, Complex.ofReal_mul,
      Complex.ofReal_ofNat, map_ofNat]
    linear_combination
      (-(2 * (starRingEnd ℂ) η * (starRingEnd ℂ) (circlePoint φ) ^ j * circlePoint φ)) * hP +
        (2 * I * Real.sin φ * circlePoint φ * (starRingEnd ℂ) (circlePoint φ) ^ j) * hη
  rw [key, Complex.conj_re, Complex.re_ofReal_mul, recipTest,
    clipUnit_of_norm_eq_one hsupp.2]

theorem aestronglyMeasurable_recipBoundary :
    AEStronglyMeasurable (recipBoundary L.A) (volume.restrict (Icc 0 π)) := by
  have hF : AEMeasurable L.A.envFb (volume.restrict (Icc 0 π)) :=
    (PhaseLaw.aemeasurable_boundary_Icc L.A).div
      PhaseLaw.measurable_sqrtOneSubSq_circlePoint.aemeasurable
  have hc : Continuous fun φ => 1 - circlePoint φ ^ 2 := by unfold circlePoint; fun_prop
  exact (hc.aemeasurable.div hF).aestronglyMeasurable

/-- `∫_0^π |β|² < ∞`, since `|β| = 2|t|` `ν`-a.e. and `∫ t² dν < ∞`. -/
theorem integrableOn_norm_recipBoundary_sq :
    IntegrableOn (fun φ => ‖recipBoundary L.A φ‖ ^ 2) (Icc 0 π) := by
  have := L.isProbabilityMeasure
  have hae : ∀ᵐ ω ∂L.ν, ‖recipBoundary L.A ω.1‖ ^ 2 = 4 * ω.2.1 ^ 2 := by
    filter_upwards [L.phase_law_consequences, L.ae_of_ae_angle L.ae_envFb_ne_zero] with ω h hF
    have hF2 : ‖L.A.envFb ω.1‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hF)
    rw [recipBoundary, norm_div, div_pow, NodeData.norm_one_sub_circlePoint_sq, mul_pow,
      sq_abs, ← h.1, div_eq_iff hF2]
    ring
  have hν : Integrable (fun ω => ‖recipBoundary L.A ω.1‖ ^ 2) L.ν :=
    (L.integral_sq_le.1.const_mul 4).congr (hae.mono fun ω h => h.symm)
  have hmap : Integrable (fun φ => ‖recipBoundary L.A φ‖ ^ 2) (L.ν.map Prod.fst) := by
    refine (integrable_map_measure ?_ measurable_fst.aemeasurable).2 hν
    have hm2 : AEStronglyMeasurable (fun φ => ‖recipBoundary L.A φ‖ ^ 2)
        (volume.restrict (Icc 0 π)) :=
      (continuous_pow 2).comp_aestronglyMeasurable (aestronglyMeasurable_recipBoundary L).norm
    rw [L.map_fst]
    exact hm2.smul_measure _
  rw [L.map_fst, integrable_smul_measure (ENNReal.ofReal_pos.2 (inv_pos.2 pi_pos)).ne'
    ENNReal.ofReal_ne_top] at hmap
  exact hmap

/-- `∫ 2 t Re(η e^{i(j-1)φ}) dν = π⁻¹ ∫_0^π Re(β(φ) e^{-ijφ}) dφ`. -/
theorem integral_recipTest_eq (j : ℕ) : ∫ ω, recipTest j ω ∂L.ν =
    π⁻¹ * ∫ φ in Icc 0 π, (recipBoundary L.A φ * (starRingEnd ℂ) (circlePoint φ) ^ j).re := by
  have hc : Continuous fun φ => (starRingEnd ℂ) (circlePoint φ) ^ j := by
    unfold circlePoint
    fun_prop
  have hm : AEStronglyMeasurable
      (fun φ => (recipBoundary L.A φ * (starRingEnd ℂ) (circlePoint φ) ^ j).re)
      (volume.restrict (Icc 0 π)) :=
    Complex.continuous_re.comp_aestronglyMeasurable
      ((aestronglyMeasurable_recipBoundary L).mul hc.aestronglyMeasurable)
  rw [integral_congr_ae (ae_recipTest_eq L j), ← integral_map
    (f := fun φ => (recipBoundary L.A φ * (starRingEnd ℂ) (circlePoint φ) ^ j).re)
    measurable_fst.aemeasurable (by rw [L.map_fst]; exact hm.smul_measure _), L.map_fst,
    integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.2 pi_pos.le), smul_eq_mul]

/-- Bessel's inequality for `β`: `∑_j (∫ 2 t Re(η e^{i(j-1)φ}) dν)² < ∞`. -/
theorem summable_integral_recipTest_sq :
    Summable fun j => (∫ ω, recipTest j ω ∂L.ν) ^ 2 := by
  set β := recipBoundary L.A with hβ_def
  set G : ℝ → ℂ := (Icc 0 π).indicator fun φ => (starRingEnd ℂ) (β φ) with hG_def
  have hsub : Icc 0 π ⊆ Ioc (-π) π := fun φ hφ => ⟨by linarith [hφ.1, pi_pos], hφ.2⟩
  have hβ2 : MemLp β 2 (volume.restrict (Icc 0 π)) :=
    (memLp_two_iff_integrable_sq_norm (aestronglyMeasurable_recipBoundary L)).2
      (integrableOn_norm_recipBoundary_sq L)
  have hG : MemLp G 2 (volume.restrict (Ioc (-π) π)) := by
    rw [hG_def, memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet,
      Measure.restrict_restrict measurableSet_Icc, inter_eq_left.2 hsub]
    exact hβ2.star
  have hβ1 : Integrable β (volume.restrict (Icc 0 π)) := hβ2.integrable one_le_two
  have hbound : ∀ j, (∫ ω, recipTest j ω ∂L.ν) ^ 2 ≤
      4 * ‖(2 * π : ℂ)⁻¹ * ∫ θ in Ioc (-π) π, G θ * circlePoint θ ^ j‖ ^ 2 := by
    intro j
    have hc : Continuous fun φ => (starRingEnd ℂ) (circlePoint φ) ^ j := by
      unfold circlePoint
      fun_prop
    have hint : Integrable (fun φ => β φ * (starRingEnd ℂ) (circlePoint φ) ^ j)
        (volume.restrict (Icc 0 π)) := by
      refine hβ1.mul_of_top_left (memLp_top_of_bound hc.aestronglyMeasurable 1
        (Eventually.of_forall fun φ => ?_))
      rw [norm_pow, Complex.norm_conj, Hardy.norm_circlePoint, one_pow]
    have hGI : ∫ θ in Ioc (-π) π, G θ * circlePoint θ ^ j =
        (starRingEnd ℂ) (∫ φ in Icc 0 π, β φ * (starRingEnd ℂ) (circlePoint φ) ^ j) := by
      rw [← integral_conj]
      have : (fun θ => G θ * circlePoint θ ^ j) =
          (Icc 0 π).indicator
            fun θ => (starRingEnd ℂ) (β θ * (starRingEnd ℂ) (circlePoint θ) ^ j) := by
        ext θ
        simp only [hG_def, Set.indicator_apply]
        split_ifs <;> simp
      rw [this, integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
        inter_eq_left.2 hsub]
    have hre : ∫ φ in Icc 0 π, (β φ * (starRingEnd ℂ) (circlePoint φ) ^ j).re =
        (∫ φ in Icc 0 π, β φ * (starRingEnd ℂ) (circlePoint φ) ^ j).re := integral_re hint
    rw [integral_recipTest_eq L j, ← hβ_def, hre, hGI]
    set w := ∫ φ in Icc 0 π, β φ * (starRingEnd ℂ) (circlePoint φ) ^ j
    have hn : ‖(2 * π : ℂ)⁻¹ * (starRingEnd ℂ) w‖ = (2 * π)⁻¹ * ‖w‖ := by
      rw [norm_mul, Complex.norm_conj, norm_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos pi_pos]
      norm_num
    have h1 : w.re ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm w) 2
    rw [hn]
    calc (π⁻¹ * w.re) ^ 2 = π⁻¹ ^ 2 * w.re ^ 2 := by ring
      _ ≤ π⁻¹ ^ 2 * ‖w‖ ^ 2 := by gcongr
      _ = 4 * ((2 * π)⁻¹ * ‖w‖) ^ 2 := by field_simp; ring
  refine summable_of_sum_range_le (c := 4 * ((2 * π)⁻¹ * ∫ θ in Ioc (-π) π, ‖G θ‖ ^ 2))
    (fun j => sq_nonneg _) fun K => ?_
  calc ∑ j ∈ Finset.range K, (∫ ω, recipTest j ω ∂L.ν) ^ 2
      ≤ ∑ j ∈ Finset.range K,
          4 * ‖(2 * π : ℂ)⁻¹ * ∫ θ in Ioc (-π) π, G θ * circlePoint θ ^ j‖ ^ 2 :=
        Finset.sum_le_sum fun j _ => hbound j
    _ = 4 * ∑ j ∈ Finset.range K,
          ‖(2 * π : ℂ)⁻¹ * ∫ θ in Ioc (-π) π, G θ * circlePoint θ ^ j‖ ^ 2 := by
        rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Extraction.sum_norm_sq_le_of_memLp hG K) (by norm_num)

end Outer

namespace LowerLimit

variable {S : NodeSeq} (L : LowerLimit S)

/-- `A B = (1 - z²)^{3/2}` on the disc, for `B` from Lemma 7.1. -/
theorem eval_mul_recip_eq {B : HardyFn}
    (hB : ∀ z : ℂ, ‖z‖ < 1 → B.eval z * L.A.envF z = 1 - z ^ 2) :
    ∀ z : ℂ, ‖z‖ < 1 → L.A.eval z * B.eval z = (1 - z ^ 2) * (1 - z ^ 2) ^ (1 / 2 : ℂ) := by
  intro z hz
  have hw : 1 - z ^ 2 ≠ 0 := fun h => by
    have h1 : ‖z ^ 2‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
    rw [norm_pow] at h1
    nlinarith [norm_nonneg z]
  have hs : (1 - z ^ 2) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    tauto
  have h := hB z hz
  rw [HardyFn.envF, sqrtOneSubSq] at h
  field_simp at h
  linear_combination h

/-- `lower_bound.md`, Lemma 7.1: `B = (1 - z²)/F ∈ H²`, with boundary function
`B* = (1 - e^{2iθ})/F*`. -/
theorem exists_recip : ∃ B : HardyFn, (∀ z : ℂ, ‖z‖ < 1 → B.eval z * L.A.envF z = 1 - z ^ 2) ∧
    ∀ᵐ θ ∂(volume.restrict (Ioc (-π) π)), B.boundary θ * L.A.envFb θ = 1 - circlePoint θ ^ 2 := by
  obtain ⟨B, hB⟩ := HardyFn.exists_of_summable (Outer.summable_integral_recipTest_sq L)
  -- the coefficients `[z^j] B_n` converge to `[z^j] B`
  have hcoef : ∀ j, Tendsto (fun k => 2 * ∑ i, baryWeight (S.x (L.sub k)) i *
      (Chebyshev.T ℝ ((S.n (L.sub k) - 1 + j : ℕ) : ℤ)).eval (S.x (L.sub k) i)) atTop
      (𝓝 (B.coeff j)) := by
    intro j
    rw [hB]
    refine (L.tendsto_law (Outer.recipTest j) (Outer.continuous_recipTest j)
      ⟨2, Outer.abs_recipTest_le j⟩).congr fun k => ?_
    exact Outer.integral_recipTest_empiricalLaw (by linarith [S.two_le (L.sub k)]) (S.mem _) j
  have hev : ∀ z : ℂ, ‖z‖ < 1 → B.eval z * L.A.envF z = 1 - z ^ 2 := by
    intro z hz
    have hF0 : L.A.envF z ≠ 0 :=
      div_ne_zero (L.eval_ne_zero hz) (Extraction.sqrtOneSubSq_ne_zero hz)
    have hlim1 : Tendsto (fun k => ∑' j, (((2 * ∑ i, baryWeight (S.x (L.sub k)) i *
        (Chebyshev.T ℝ ((S.n (L.sub k) - 1 + j : ℕ) : ℤ)).eval (S.x (L.sub k) i) : ℝ) : ℂ) *
          z ^ j)) atTop (𝓝 (B.eval z)) := by
      refine tendsto_tsum_of_dominated_convergence (bound := fun j => 2 * √25608 * ‖z‖ ^ j)
        ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left _)
        (fun j => ((Complex.continuous_ofReal.tendsto _).comp (hcoef j)).mul_const _)
        (Eventually.of_forall fun k j => ?_)
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (Outer.abs_two_mul_sum_baryWeight_mul_chebyshev_le
        (S.two_le _) (S.mem _) (S.le_two _) _) (by positivity)
    have hlim2 : Tendsto (fun k => ∑' j, (((2 * ∑ i, baryWeight (S.x (L.sub k)) i *
        (Chebyshev.T ℝ ((S.n (L.sub k) - 1 + j : ℕ) : ℤ)).eval (S.x (L.sub k) i) : ℝ) : ℂ) *
          z ^ j)) atTop (𝓝 ((1 - z ^ 2) / L.A.envF z)) := by
      have hF := L.tendstoLocallyUniformlyOn_envelope.tendsto_at (mem_ball_zero_iff.2 hz)
      refine (tendsto_const_nhds.div hF hF0).congr fun k => ?_
      exact ((hasSum_one_sub_sq_div_envelope (S.two_le _) (S.mem _) hz).tsum_eq).symm
    rw [tendsto_nhds_unique hlim1 hlim2, div_mul_cancel₀ _ hF0]
  refine ⟨B, hev, ?_⟩
  -- the boundary identity, from `A* B* = (1 - e^{2iθ})^{3/2}`
  have hb := HardyFn.ae_boundary_mul_eq L.A B
    (g := fun z => (1 - z ^ 2) * (1 - z ^ 2) ^ (1 / 2 : ℂ)) (L.eval_mul_recip_eq hev)
    (Eventually.of_forall fun θ => (continuousAt_const.sub (continuousAt_id.pow 2)).mul
      (NodeData.continuousAt_one_sub_sq_cpow_half (Hardy.norm_circlePoint θ).le))
  filter_upwards [hb, Outer.ae_mem_ne] with θ hθ hθm
  have hw : 1 - circlePoint θ ^ 2 ≠ 0 := Complex.slitPlane_ne_zero
    (HardyFn.one_sub_circlePoint_sq_mem_slitPlane hθm.1 hθm.2.1 hθm.2.2)
  have hs : sqrtOneSubSq (circlePoint θ) ≠ 0 := by
    rw [sqrtOneSubSq, Ne, Complex.cpow_eq_zero_iff]
    tauto
  rw [HardyFn.envFb, mul_div_assoc', mul_comm (B.boundary θ), hθ, div_eq_iff hs, sqrtOneSubSq]

/-- `lower_bound.md`, Lemma 7.2, step 3: `H = log |F*| ∈ L²(-π, π)`, from `log⁺ |A*| ≤ |A*|` and
`log⁻ |A*| ≤ |B*| + (3/2) |log |1 - e^{2iθ}||`. -/
theorem logModulus_memLp : MemLp L.A.logModulus 2 (volume.restrict (Ioc (-π) π)) := by
  obtain ⟨B, -, hB⟩ := L.exists_recip
  have hsum : MemLp (fun θ => ‖L.A.boundary θ‖ + ‖B.boundary θ‖ +
      2 * |Real.log ‖1 - circlePoint θ ^ 2‖|) 2 (volume.restrict (Ioc (-π) π)) :=
    (L.A.memLp.norm.add B.memLp.norm).add (Outer.memLp_log_norm_one_sub_sq.abs.const_mul 2)
  have hsqm : Measurable fun θ : ℝ => sqrtOneSubSq (circlePoint θ) := by
    unfold sqrtOneSubSq circlePoint
    fun_prop
  have hmeas : AEStronglyMeasurable L.A.logModulus (volume.restrict (Ioc (-π) π)) :=
    (Real.measurable_log.comp_aemeasurable
      ((L.A.memLp.aestronglyMeasurable.aemeasurable.div
        hsqm.aemeasurable).norm)).aestronglyMeasurable
  refine hsum.of_le hmeas ?_
  filter_upwards [hB, Outer.ae_mem_ne] with θ hθ hθm
  have hw : 1 - circlePoint θ ^ 2 ≠ 0 := Complex.slitPlane_ne_zero
    (HardyFn.one_sub_circlePoint_sq_mem_slitPlane hθm.1 hθm.2.1 hθm.2.2)
  have hwpos : 0 < ‖1 - circlePoint θ ^ 2‖ := norm_pos_iff.mpr hw
  have hsq : ‖sqrtOneSubSq (circlePoint θ)‖ = ‖1 - circlePoint θ ^ 2‖ ^ (1 / 2 : ℝ) := by
    rw [sqrtOneSubSq, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_real]
  have hq : 0 < ‖1 - circlePoint θ ^ 2‖ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hwpos _
  have hnorm := congr_arg norm hθ
  rw [norm_mul, HardyFn.envFb, norm_div, hsq] at hnorm
  have hA0 : 0 < ‖L.A.boundary θ‖ := by
    rcases (norm_nonneg (L.A.boundary θ)).eq_or_lt with h | h
    · rw [← h, zero_div, mul_zero] at hnorm
      linarith
    · exact h
  have hB0 : 0 < ‖B.boundary θ‖ := by
    rcases (norm_nonneg (B.boundary θ)).eq_or_lt with h | h
    · rw [← h, zero_mul] at hnorm
      linarith
    · exact h
  have hlogq : Real.log (‖1 - circlePoint θ ^ 2‖ ^ (1 / 2 : ℝ)) =
      1 / 2 * Real.log ‖1 - circlePoint θ ^ 2‖ := Real.log_rpow hwpos _
  have hmod : L.A.logModulus θ =
      Real.log ‖L.A.boundary θ‖ - 1 / 2 * Real.log ‖1 - circlePoint θ ^ 2‖ := by
    rw [HardyFn.logModulus, HardyFn.envFb, norm_div, hsq, Real.log_div hA0.ne' hq.ne', hlogq]
  have hrel : Real.log ‖B.boundary θ‖ +
      (Real.log ‖L.A.boundary θ‖ - 1 / 2 * Real.log ‖1 - circlePoint θ ^ 2‖) =
        Real.log ‖1 - circlePoint θ ^ 2‖ := by
    rw [← hlogq, ← Real.log_div hA0.ne' hq.ne', ← Real.log_mul hB0.ne' (div_pos hA0 hq).ne',
      hnorm]
  have h1 := Real.log_le_sub_one_of_pos hA0
  have h2 := Real.log_le_sub_one_of_pos hB0
  have h3 := le_abs_self (Real.log ‖1 - circlePoint θ ^ 2‖)
  have h4 := neg_abs_le (Real.log ‖1 - circlePoint θ ^ 2‖)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ ‖L.A.boundary θ‖ +
    ‖B.boundary θ‖ + 2 * |Real.log ‖1 - circlePoint θ ^ 2‖| by positivity), abs_le, hmod]
  constructor <;> linarith

/-- `log |A*| ∈ L²(-π, π]`. -/
theorem memLp_log_norm_boundary :
    MemLp (fun θ => Real.log ‖L.A.boundary θ‖) 2 (volume.restrict (Ioc (-π) π)) := by
  obtain ⟨B, -, hB⟩ := L.exists_recip
  refine (L.logModulus_memLp.add (Outer.memLp_log_norm_one_sub_sq.const_mul (1 / 2))).ae_eq ?_
  filter_upwards [hB, Outer.ae_mem_ne] with θ hθ hθm
  have hw : 1 - circlePoint θ ^ 2 ≠ 0 := Complex.slitPlane_ne_zero
    (HardyFn.one_sub_circlePoint_sq_mem_slitPlane hθm.1 hθm.2.1 hθm.2.2)
  have hwpos : 0 < ‖1 - circlePoint θ ^ 2‖ := norm_pos_iff.mpr hw
  have hF : L.A.envFb θ ≠ 0 := fun h => hw (by rw [← hθ, h, mul_zero])
  have hA : L.A.boundary θ ≠ 0 := fun h => hF (by rw [HardyFn.envFb, h, zero_div])
  have hsq : ‖sqrtOneSubSq (circlePoint θ)‖ = ‖1 - circlePoint θ ^ 2‖ ^ (1 / 2 : ℝ) := by
    rw [sqrtOneSubSq, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_real]
  simp only [Pi.add_apply]
  rw [HardyFn.logModulus, HardyFn.envFb, norm_div, hsq,
    Real.log_div (norm_ne_zero_iff.mpr hA) (Real.rpow_pos_of_pos hwpos _).ne',
    Real.log_rpow hwpos]
  ring

/-- `log |1 - w²| = log |w - 1| + log |w + 1|` for `w ≠ ±1`. -/
theorem _root_.Erdos1131.Outer.log_norm_one_sub_sq {w : ℂ} (hw : 1 - w ^ 2 ≠ 0) :
    Real.log ‖1 - w ^ 2‖ = Real.log ‖w - 1‖ + Real.log ‖w - (-1)‖ := by
  have h1 : w - 1 ≠ 0 := fun h => hw (by rw [sub_eq_zero.mp h]; ring)
  have h2 : w - (-1) ≠ 0 := fun h => hw (by rw [sub_eq_zero.mp h]; ring)
  rw [← Real.log_mul (norm_ne_zero_iff.mpr h1) (norm_ne_zero_iff.mpr h2), ← norm_mul, ← norm_neg]
  congr 2
  ring

/-- `H = log |A*| - ½ (log |e^{iθ} - 1| + log |e^{iθ} + 1|)` almost everywhere. -/
theorem logModulus_ae_eq : ∀ᵐ θ ∂(volume.restrict (Ioc (-π) π)), L.A.logModulus θ =
    Real.log ‖L.A.boundary θ‖ -
      1 / 2 * (Real.log ‖circlePoint θ - 1‖ + Real.log ‖circlePoint θ - (-1)‖) := by
  obtain ⟨B, -, hB⟩ := L.exists_recip
  filter_upwards [hB, Outer.ae_mem_ne] with θ hθ hθm
  have hw : 1 - circlePoint θ ^ 2 ≠ 0 := Complex.slitPlane_ne_zero
    (HardyFn.one_sub_circlePoint_sq_mem_slitPlane hθm.1 hθm.2.1 hθm.2.2)
  have hwpos : 0 < ‖1 - circlePoint θ ^ 2‖ := norm_pos_iff.mpr hw
  have hF : L.A.envFb θ ≠ 0 := fun h => hw (by rw [← hθ, h, mul_zero])
  have hA : L.A.boundary θ ≠ 0 := fun h => hF (by rw [HardyFn.envFb, h, zero_div])
  have hsq : ‖sqrtOneSubSq (circlePoint θ)‖ = ‖1 - circlePoint θ ^ 2‖ ^ (1 / 2 : ℝ) := by
    rw [sqrtOneSubSq, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_real]
  rw [HardyFn.logModulus, HardyFn.envFb, norm_div, hsq,
    Real.log_div (norm_ne_zero_iff.mpr hA) (Real.rpow_pos_of_pos hwpos _).ne',
    Real.log_rpow hwpos, Outer.log_norm_one_sub_sq hw]

/-- `lower_bound.md`, Lemma 7.2(2, 3): `log |F| = P[H]`, so the Fourier coefficients of `H` are
`Ĥ(±k) = L_k/2` for `k ≥ 1` and `Ĥ(0) = 0`, where `log F = ∑ L_k z^k`. Uses that `A` is outer
(`HardyFn.log_norm_eval_eq_poisson` with `B` from Lemma 7.1). -/
theorem logModulus_fourier (k : ℤ) :
    fourierCoeffOn (neg_lt_self pi_pos) (fun θ => (L.A.logModulus θ : ℂ)) k =
      if k = 0 then 0 else ((L.A.logCoeff k.natAbs / 2 : ℝ) : ℂ) := by
  obtain ⟨B, hB, -⟩ := L.exists_recip
  have hAB := L.eval_mul_recip_eq hB
  have hw1 : ∀ z : ℂ, ‖z‖ < 1 → 1 - z ^ 2 ∈ Complex.slitPlane := fun z hz => by
    rw [Complex.mem_slitPlane_iff]
    left
    have h1 : (z ^ 2).re ≤ ‖z ^ 2‖ := Complex.re_le_norm _
    rw [norm_pow] at h1
    simp only [Complex.sub_re, Complex.one_re]
    nlinarith [norm_nonneg z]
  have hsq0 : ∀ z : ℂ, ‖z‖ < 1 → sqrtOneSubSq z ≠ 0 := fun z hz => by
    rw [sqrtOneSubSq, Ne, Complex.cpow_eq_zero_iff]
    exact fun h => Complex.slitPlane_ne_zero (hw1 z hz) h.1
  -- `F` is differentiable on the disc, with `F(0) = 1`
  have hFd : DifferentiableOn ℂ L.A.envF (Metric.ball 0 1) := fun z hz => by
    have hz' := mem_ball_zero_iff.mp hz
    have hsd : DifferentiableAt ℂ sqrtOneSubSq z := by
      unfold sqrtOneSubSq
      exact ((differentiableAt_const _).sub (differentiableAt_pow 2)).cpow
        (differentiableAt_const _) (hw1 z hz')
    exact ((L.A.differentiableOn_eval_and_norm_le.1.differentiableAt
      (Metric.isOpen_ball.mem_nhds hz)).div hsd (hsq0 z hz')).differentiableWithinAt
  have hF0 : L.A.envF 0 = 1 := by
    simp [HardyFn.envF, sqrtOneSubSq, HardyFn.eval_zero, L.coeff_zero]
  obtain ⟨δ, hδ, hδF⟩ := Metric.continuousAt_iff.mp
    (hFd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos)))
    (1 / 2) (by norm_num)
  set ρ := min δ (1 / 2) with hρ
  have hρ0 : 0 < ρ := lt_min hδ (by norm_num)
  have hρ1 : ρ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hFs : ∀ z : ℂ, ‖z‖ < ρ → L.A.envF z ∈ Complex.slitPlane := fun z hz => by
    have h1 := hδF (show dist z 0 < δ by
      rw [dist_zero_right]
      exact hz.trans_le (min_le_left _ _))
    rw [dist_eq_norm, hF0] at h1
    rw [Complex.mem_slitPlane_iff]
    left
    have h2 := Complex.abs_re_le_norm (L.A.envF z - 1)
    rw [Complex.sub_re, Complex.one_re] at h2
    linarith [(abs_le.mp h2).1]
  set g : ℂ → ℂ := fun z => Complex.log (L.A.envF z) with hg
  have hgd : DifferentiableOn ℂ g (Metric.ball 0 ρ) := fun z hz => by
    have hz' := mem_ball_zero_iff.mp hz
    have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hz'.trans hρ1)
    exact (DifferentiableAt.clog ((hFd z hz1).differentiableAt (Metric.isOpen_ball.mem_nhds hz1))
      (hFs z hz')).differentiableWithinAt
  set c : ℕ → ℂ := fun n => iteratedDeriv n g 0 / (n.factorial : ℂ) with hc
  have htaylor : ∀ z : ℂ, ‖z‖ < ρ → HasSum (fun n => c n * z ^ n) (g z) := fun z hz => by
    have h := Complex.hasSum_taylorSeries_on_ball hgd (mem_ball_zero_iff.mpr hz)
    refine h.congr_fun fun n => ?_
    simp only [hc, sub_zero, smul_eq_mul]
    ring
  -- absolute convergence on the circle of radius `r = ρ/4`
  set r := ρ / 4 with hr
  have hr0 : 0 < r := by positivity
  have hrρ : r < ρ := by linarith
  have hr1 : r < 1 := by linarith
  have hsumm : Summable fun n => ‖c n * (r : ℂ) ^ n‖ := by
    have hconv := htaylor ((ρ / 2 : ℝ) : ℂ) (by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith)
    obtain ⟨M, hM⟩ := hconv.summable.tendsto_atTop_zero.norm.bddAbove_range
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (summable_geometric_two.mul_left M)
    have hn : ‖c n * ((ρ / 2 : ℝ) : ℂ) ^ n‖ ≤ M := hM ⟨n, rfl⟩
    calc ‖c n * (r : ℂ) ^ n‖ = ‖c n * ((ρ / 2 : ℝ) : ℂ) ^ n‖ * (1 / 2) ^ n := by
          rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr0,
            abs_of_pos (by positivity : (0 : ℝ) < ρ / 2), mul_assoc, ← mul_pow, hr]
          congr 2
          ring
      _ ≤ M * (1 / 2) ^ n := mul_le_mul_of_nonneg_right hn (by positivity)
  have hwr : ∀ θ, ‖(r : ℂ) * circlePoint θ‖ = r := fun θ => by
    rw [norm_mul, Hardy.norm_circlePoint, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr0]
  set w : ℝ → ℝ := fun θ => Real.log ‖L.A.envF (r * circlePoint θ)‖ with hwdef
  -- `w = Re ∑ c_n r^n e^{inθ}`
  have hw_series : ∀ θ, w θ = (∑' n, (c n * (r : ℂ) ^ n) * circlePoint θ ^ n).re := fun θ => by
    have h := (htaylor _ ((hwr θ).trans_lt hrρ)).tsum_eq
    show Real.log ‖L.A.envF (r * circlePoint θ)‖ = _
    rw [← Complex.log_re]
    change (g (r * circlePoint θ)).re = _
    rw [← h]
    congr 1
    exact tsum_congr fun n => by ring
  -- `w` is even
  have hw_even : (fun θ => (w (-θ) : ℂ)) = fun θ => (w θ : ℂ) := by
    funext θ
    have hconj : (r : ℂ) * circlePoint (-θ) = (starRingEnd ℂ) ((r : ℂ) * circlePoint θ) := by
      rw [map_mul, Complex.conj_ofReal, Outer.circlePoint_neg]
    have hA : ∀ z : ℂ, L.A.eval ((starRingEnd ℂ) z) = (starRingEnd ℂ) (L.A.eval z) := fun z => by
      rw [HardyFn.eval, HardyFn.eval, Complex.conj_tsum]
      exact tsum_congr fun n => by rw [map_mul, map_pow, Complex.conj_ofReal]
    have hS : ∀ z : ℂ, ‖sqrtOneSubSq ((starRingEnd ℂ) z)‖ = ‖sqrtOneSubSq z‖ := fun z => by
      simp only [sqrtOneSubSq]
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_cpow_real,
        Complex.norm_cpow_real, show 1 - (starRingEnd ℂ) z ^ 2 = (starRingEnd ℂ) (1 - z ^ 2) by
          rw [map_sub, map_one, map_pow], Complex.norm_conj]
    simp only [hwdef, HardyFn.envF]
    rw [hconj, norm_div, norm_div, hA, Complex.norm_conj, hS]
  -- the Poisson representation of `w`
  have hHint : IntegrableOn L.A.logModulus (Ioc (-π) π) :=
    L.logModulus_memLp.integrable one_le_two
  have hP : ∀ θ, w θ = (2 * π)⁻¹ *
      ∫ φ in (-π)..π, poissonKernel (r * circlePoint θ) φ * L.A.logModulus φ := fun θ => by
    have hz := (hwr θ).trans_lt hr1
    set z := (r : ℂ) * circlePoint θ with hzdef
    have hK : ∀ φ, ‖poissonKernel z φ‖ ≤ (1 + ‖z‖) / (1 - ‖z‖) := fun φ => by
      have h := HardyFn.poissonKernel_bounds le_rfl hz φ
      rw [Real.norm_eq_abs, abs_of_nonneg
        ((div_nonneg (by linarith [norm_nonneg z]) (by linarith [norm_nonneg z])).trans h.1)]
      exact h.2
    have hint0 : IntegrableOn (fun φ => poissonKernel z φ * Real.log ‖L.A.boundary φ‖)
        (Ioc (-π) π) :=
      (L.memLp_log_norm_boundary.integrable one_le_two).bdd_mul
        (HardyFn.continuous_poissonKernel hz).aestronglyMeasurable (Eventually.of_forall hK)
    obtain ⟨hi1, hv1⟩ := HardyFn.poisson_log_norm_sub hz (u := 1) norm_one
    obtain ⟨hi2, hv2⟩ := HardyFn.poisson_log_norm_sub hz (u := -1) (by simp)
    have hA := HardyFn.log_norm_eval_eq_poisson L.A B hAB hz
    have hw2 : 1 - z ^ 2 ≠ 0 := Complex.slitPlane_ne_zero (hw1 z hz)
    have hlogF : w θ = Real.log ‖L.A.eval z‖ - 1 / 2 * Real.log ‖1 - z ^ 2‖ := by
      have hsq : ‖sqrtOneSubSq z‖ = ‖1 - z ^ 2‖ ^ (1 / 2 : ℝ) := by
        rw [sqrtOneSubSq, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_cpow_real]
      have hAz : L.A.eval z ≠ 0 := fun h0 => by
        have := hAB z hz
        rw [h0, zero_mul] at this
        exact mul_ne_zero hw2 (hsq0 z hz) this.symm
      simp only [hwdef, HardyFn.envF]
      rw [← hzdef, norm_div, hsq, Real.log_div (norm_ne_zero_iff.mpr hAz)
        (Real.rpow_pos_of_pos (norm_pos_iff.mpr hw2) _).ne', Real.log_rpow (norm_pos_iff.mpr hw2)]
    rw [hlogF, hA, Outer.log_norm_one_sub_sq hw2,
      intervalIntegral.integral_of_le (neg_le_self pi_pos.le),
      intervalIntegral.integral_of_le (neg_le_self pi_pos.le)]
    have hcongr : ∫ φ in Ioc (-π) π, poissonKernel z φ * L.A.logModulus φ =
        ∫ φ in Ioc (-π) π, (poissonKernel z φ * Real.log ‖L.A.boundary φ‖ -
          1 / 2 * (poissonKernel z φ * Real.log ‖circlePoint φ - 1‖ +
            poissonKernel z φ * Real.log ‖circlePoint φ - (-1)‖)) := by
      refine integral_congr_ae ?_
      filter_upwards [L.logModulus_ae_eq] with φ hφ
      rw [hφ]
      ring
    rw [hcongr, integral_sub hint0 ((hi1.fun_add hi2).const_mul _), integral_const_mul,
      integral_add hi1 hi2, hv1, hv2]
    field_simp
  -- the two computations of `ŵ(k)`
  have hfour : ∀ m : ℤ, (r ^ m.natAbs : ℝ) *
      fourierCoeffOn (neg_lt_self pi_pos) (fun θ => (L.A.logModulus θ : ℂ)) m =
        ((if 0 ≤ m then c m.toNat * (r : ℂ) ^ m.toNat else 0) + (starRingEnd ℂ)
          (if 0 ≤ -m then c (-m).toNat * (r : ℂ) ^ (-m).toNat else 0)) / 2 := fun m => by
    rw [← Outer.fourierCoeffOn_poisson hHint hr0.le hr1]
    have h1 : (fun θ => (((2 * π)⁻¹ * ∫ φ in (-π)..π, poissonKernel (r * circlePoint θ) φ *
        L.A.logModulus φ : ℝ) : ℂ)) =
          fun θ => (((∑' n, (c n * (r : ℂ) ^ n) * circlePoint θ ^ n).re : ℝ) : ℂ) := by
      funext θ
      rw [← hP, hw_series]
    rw [h1, Outer.fourierCoeffOn_re_tsum hsumm]
  -- the Taylor coefficients of `log F` are real
  have hreal : ∀ n : ℕ, 1 ≤ n → (starRingEnd ℂ) (c n) = c n := fun n hn => by
    have he : fourierCoeffOn (neg_lt_self pi_pos) (fun θ => (w θ : ℂ)) n =
        fourierCoeffOn (neg_lt_self pi_pos) (fun θ => (w θ : ℂ)) (-n) := by
      rw [← Outer.fourierCoeffOn_comp_neg, hw_even]
    have hwf : ∀ m : ℤ, fourierCoeffOn (neg_lt_self pi_pos) (fun θ => (w θ : ℂ)) m =
        ((if 0 ≤ m then c m.toNat * (r : ℂ) ^ m.toNat else 0) + (starRingEnd ℂ)
          (if 0 ≤ -m then c (-m).toNat * (r : ℂ) ^ (-m).toNat else 0)) / 2 := fun m => by
      simp_rw [hw_series]
      exact Outer.fourierCoeffOn_re_tsum hsumm m
    rw [hwf, hwf] at he
    simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast, neg_nonneg, Nat.cast_nonpos,
      neg_neg, map_zero, add_zero, zero_add, show n ≠ 0 by omega] at he
    have hrn : (r : ℂ) ^ n ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr0.ne')
    have he' : c n * (r : ℂ) ^ n = (starRingEnd ℂ) (c n) * (r : ℂ) ^ n := by
      rw [map_mul, map_pow, Complex.conj_ofReal] at he
      linear_combination 2 * he
    exact (mul_right_cancel₀ hrn he').symm
  have hc0 : c 0 = 0 := by simp [hc, hg, hF0]
  have h := hfour k
  push_cast at h
  split_ifs with hk
  · subst hk
    simpa [hc0] using h
  · have hn : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hk
    have hcr := Complex.conj_eq_iff_re.mp (hreal k.natAbs hn)
    have hrn : (r : ℂ) ^ k.natAbs ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr0.ne')
    have hlog : L.A.logCoeff k.natAbs = (c k.natAbs).re := rfl
    refine mul_left_cancel₀ hrn (h.trans ?_)
    rcases lt_or_gt_of_ne hk with hneg | hpos
    · simp only [show ¬(0 ≤ k) by omega, show 0 ≤ -k by omega, ↓reduceIte,
        show (-k).toNat = k.natAbs by omega, zero_add, map_mul, map_pow,
        Complex.conj_ofReal, hreal _ hn, hlog]
      rw [← hcr]
      simp only [Complex.ofReal_re]
      push_cast
      ring
    · simp only [show 0 ≤ k by omega, show ¬(0 ≤ -k) by omega, ↓reduceIte,
        show k.toNat = k.natAbs by omega, map_zero, add_zero, hlog]
      rw [← hcr]
      simp only [Complex.ofReal_re]
      push_cast
      ring

/-- `lower_bound.md`, Lemma 7.2(4): `log |A(r·)| → log |A*|` in `L²` as `r ↑ 1`, since
`log |A(r·)| = P_r * log |A*|` for the outer function `A`. -/
theorem tendsto_log_dilate :
    Tendsto (fun r : ℝ => ∫ θ in (-π)..π,
      (Real.log ‖L.A.eval (r * circlePoint θ)‖ - Real.log ‖L.A.boundary θ‖) ^ 2)
      (𝓝[<] 1) (𝓝 0) := by
  obtain ⟨B, hB, -⟩ := L.exists_recip
  have hAB := L.eval_mul_recip_eq hB
  set h : ℝ → ℝ := fun θ => Real.log ‖L.A.boundary θ‖ with hh
  have hh2 : MemLp h 2 (volume.restrict (Ioc (-π) π)) := L.memLp_log_norm_boundary
  have hh1 : IntegrableOn h (Ioc (-π) π) := hh2.integrable one_le_two
  have hhc : MemLp (fun θ => (h θ : ℂ)) 2 (volume.restrict (Ioc (-π) π)) := hh2.ofReal
  have hA0 : ∀ z : ℂ, ‖z‖ < 1 → L.A.eval z ≠ 0 := fun z hz h0 => by
    have := hAB z hz
    rw [h0, zero_mul] at this
    have hw : 1 - z ^ 2 ≠ 0 := fun h => by
      have h1 : ‖z ^ 2‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
      rw [norm_pow] at h1
      nlinarith [norm_nonneg z]
    exact mul_ne_zero hw (by rw [Ne, Complex.cpow_eq_zero_iff]; tauto) this.symm
  -- `‖ĥ(k)‖²` is summable (Parseval)
  have hpar := hasSum_sq_fourierCoeffOn (neg_lt_self pi_pos) hhc
  -- the key identity for `0 < r < 1`
  have hkey : ∀ r ∈ Ioo (0 : ℝ) 1, ∫ θ in (-π)..π,
      (Real.log ‖L.A.eval (r * circlePoint θ)‖ - Real.log ‖L.A.boundary θ‖) ^ 2 =
        2 * π * ∑' k : ℤ, ‖((r ^ k.natAbs : ℝ) - 1 : ℂ) *
          fourierCoeffOn (neg_lt_self pi_pos) (fun φ => (h φ : ℂ)) k‖ ^ 2 := by
    intro r hr
    have hwr : ∀ θ, ‖(r : ℂ) * circlePoint θ‖ < 1 := fun θ => by
      rw [norm_mul, Hardy.norm_circlePoint, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr.1]
      exact hr.2
    -- `u_r = P_r * h`
    have hu : ∀ θ, Real.log ‖L.A.eval (r * circlePoint θ)‖ = (2 * π)⁻¹ *
        ∫ φ in (-π)..π, poissonKernel (r * circlePoint θ) φ * h φ := fun θ =>
      HardyFn.log_norm_eval_eq_poisson L.A B hAB (hwr θ)
    have hcont : Continuous fun θ => Real.log ‖L.A.eval (r * circlePoint θ)‖ :=
      (L.A.continuous_dilate hr.1.le hr.2).norm.log fun θ => norm_ne_zero_iff.mpr (hA0 _ (hwr θ))
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := -π) (b := π)).exists_bound_of_continuousOn
      hcont.continuousOn
    have hum : MemLp (fun θ => (Real.log ‖L.A.eval (r * circlePoint θ)‖ : ℂ)) 2
        (volume.restrict (Ioc (-π) π)) := by
      refine MemLp.of_bound (Complex.continuous_ofReal.comp hcont).aestronglyMeasurable C ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
      rw [Complex.norm_real]
      exact hC θ (Ioc_subset_Icc_self hθ)
    have hcoef : ∀ k : ℤ, fourierCoeffOn (neg_lt_self pi_pos)
        (fun θ => (Real.log ‖L.A.eval (r * circlePoint θ)‖ : ℂ) - (h θ : ℂ)) k =
          ((r ^ k.natAbs : ℝ) - 1 : ℂ) *
            fourierCoeffOn (neg_lt_self pi_pos) (fun φ => (h φ : ℂ)) k := fun k => by
      rw [Hardy.fourierCoeffOn_sub (hum.integrable one_le_two) (hhc.integrable one_le_two)]
      simp_rw [hu]
      rw [Outer.fourierCoeffOn_poisson hh1 hr.1.le hr.2]
      ring
    have hp := hasSum_sq_fourierCoeffOn
      (f := fun θ => (Real.log ‖L.A.eval (r * circlePoint θ)‖ : ℂ) - (h θ : ℂ))
      (neg_lt_self pi_pos) (hum.sub hhc)
    simp_rw [hcoef] at hp
    rw [hp.tsum_eq, show π - -π = 2 * π by ring, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (by positivity), one_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hlim : Tendsto (fun r : ℝ => 2 * π * ∑' k : ℤ, ‖((r ^ k.natAbs : ℝ) - 1 : ℂ) *
      fourierCoeffOn (neg_lt_self pi_pos) (fun φ => (h φ : ℂ)) k‖ ^ 2) (𝓝[<] 1)
        (𝓝 (2 * π * ∑' k : ℤ, (0 : ℝ))) := by
    refine (tendsto_tsum_of_dominated_convergence hpar.summable (fun k => ?_) ?_).const_mul _
    · have : Tendsto (fun r : ℝ => r ^ k.natAbs) (𝓝[<] 1) (𝓝 1) := by
        simpa using ((continuous_pow k.natAbs).tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
      have h2 := (((Complex.continuous_ofReal.tendsto _).comp this).sub_const 1).mul_const
        (fourierCoeffOn (neg_lt_self pi_pos) (fun φ => (h φ : ℂ)) k)
      simpa using (h2.norm.pow 2)
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr k
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_mul, mul_pow]
      refine mul_le_of_le_one_left (by positivity) ?_
      have h1 : r ^ k.natAbs ≤ 1 := pow_le_one₀ hr.1.le hr.2.le
      have h0 : 0 ≤ r ^ k.natAbs := pow_nonneg hr.1.le _
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        sq_abs]
      nlinarith
  rw [tsum_zero, mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
  exact (hkey r hr).symm

end LowerLimit

end Erdos1131
