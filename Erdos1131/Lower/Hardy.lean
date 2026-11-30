module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Erdos1131.Lower.HardyJensen

/-!
# Hardy-space facts on the unit disc as concrete statements (lower bound, [E5]–[E8])

A function in the Hardy space `H²` of the disc is represented by its real Taylor coefficients
`a_k` with `∑ a_k² < ∞`, together with a boundary function `A*` on the circle whose Fourier
coefficients are `a_k` for `k ≥ 0` and `0` for `k < 0` (`HardyFn`). The analytic function is
`A(z) = ∑ a_k z^k` on `|z| < 1`. No radial limits are used: every statement about `A*` is an
integral or an almost-everywhere statement, so a boundary function determined up to null sets is
enough.

The facts of `lower_bound.md` used about such functions are stated here as concrete lemmas:

* existence of the boundary function (Riesz–Fischer) and Parseval;
* `A(r e^{iθ}) → A*(θ)` in `L²` as `r ↑ 1` ([E6]);
* weak sequential compactness of bounded coefficient sequences, and locally uniform convergence of
  the power series (Lemma 5.2(1, 2));
* Hurwitz's theorem ([E5]);
* `A* ≠ 0` a.e. for `A ≢ 0` ([E6]);
* the inequality `log |A(z)| ≤ P[log |A*|](z)` and the outer-function property it gives for
  factors of `(1 - z²)^{3/2}` (Lemma 7.2, in place of [E7]);
* products in `H¹` with `L²` boundary values lie in `H²` ([E8]).

The circular operator `Λ` (multiplier `|k|`) enters only through the pairing
`∫_{-π}^{π} f Λg = 2π ∑_k |k| f̂(k) conj(ĝ(k))`, defined here as `lambdaPairing`.

The Fourier facts come from Mathlib's Fourier basis on the circle. The boundary facts come from
the Poisson–Jensen inequality for `A(r·)` on the closed disc (`Lower/HardyJensen.lean`), passed
to the limit `r ↑ 1` along radii where `A(r·) → A*` almost everywhere (`HardyFn.poisson_core`).
-/

@[expose] public section

open Complex Filter MeasureTheory Real Set Topology

namespace Erdos1131

/-- The point `e^{iθ}` of the unit circle. -/
noncomputable def circlePoint (θ : ℝ) : ℂ :=
  Complex.exp (θ * Complex.I)

/-- The Poisson kernel `P(z, θ) = (1 - |z|²) / |e^{iθ} - z|²`, normalized so that
`(2π)⁻¹ ∫_{-π}^{π} P(z, θ) dθ = 1`. -/
noncomputable def poissonKernel (z : ℂ) (θ : ℝ) : ℝ :=
  (1 - ‖z‖ ^ 2) / ‖circlePoint θ - z‖ ^ 2

/-- A function in the Hardy space `H²` of the unit disc with real Taylor coefficients `coeff`,
together with a boundary function on the circle, `2π`-periodic and square integrable, whose
Fourier coefficients on `(-π, π]` are `coeff k` for `k ≥ 0` and `0` for `k < 0`. -/
structure HardyFn where
  /-- The Taylor coefficients `a_k`. -/
  coeff : ℕ → ℝ
  /-- The boundary function `A*(θ)`. -/
  boundary : ℝ → ℂ
  summable_sq : Summable fun k => coeff k ^ 2
  periodic : Function.Periodic boundary (2 * π)
  memLp : MemLp boundary 2 (volume.restrict (Ioc (-π) π))
  fourierCoeffOn_eq : ∀ k : ℤ, fourierCoeffOn (neg_lt_self pi_pos) boundary k =
    if 0 ≤ k then ((coeff k.toNat : ℝ) : ℂ) else 0

/-! ### Square-summable coefficient sequences -/

namespace Hardy

/-- Each term of a square-summable sequence is at most the root of the sum of squares. -/
theorem abs_le_sqrt_tsum_sq {a : ℕ → ℝ} (ha : Summable fun k => a k ^ 2) (k : ℕ) :
    |a k| ≤ √(∑' j, a j ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (ha.le_tsum k fun j _ => sq_nonneg (a j))

theorem norm_coeff_mul_pow_le {a : ℕ → ℝ} (ha : Summable fun k => a k ^ 2) (z : ℂ) (k : ℕ) :
    ‖((a k : ℝ) : ℂ) * z ^ k‖ ≤ √(∑' j, a j ^ 2) * ‖z‖ ^ k := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_le_sqrt_tsum_sq ha k) (by positivity)

theorem summable_norm_coeff_mul_pow {a : ℕ → ℝ} (ha : Summable fun k => a k ^ 2) {z : ℂ}
    (hz : ‖z‖ < 1) : Summable fun k => ‖((a k : ℝ) : ℂ) * z ^ k‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_coeff_mul_pow_le ha z)
    ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left _)

/-- `|∑ a_k z^k|² ≤ (∑ a_k²) / (1 - |z|²)`, by Cauchy–Schwarz on the partial sums. -/
theorem norm_tsum_sq_le {a : ℕ → ℝ} (ha : Summable fun k => a k ^ 2) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖∑' k, ((a k : ℝ) : ℂ) * z ^ k‖ ^ 2 ≤ (∑' k, a k ^ 2) / (1 - ‖z‖ ^ 2) := by
  have hs := summable_norm_coeff_mul_pow ha hz
  have hz2 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
  have hgeo := summable_geometric_of_lt_one (by positivity) hz2
  have hN : ∀ N, (∑ k ∈ Finset.range N, ‖((a k : ℝ) : ℂ) * z ^ k‖) ^ 2 ≤
      (∑' k, a k ^ 2) / (1 - ‖z‖ ^ 2) := by
    intro N
    calc (∑ k ∈ Finset.range N, ‖((a k : ℝ) : ℂ) * z ^ k‖) ^ 2
        = (∑ k ∈ Finset.range N, |a k| * ‖z‖ ^ k) ^ 2 := by
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ (∑ k ∈ Finset.range N, |a k| ^ 2) * ∑ k ∈ Finset.range N, (‖z‖ ^ k) ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ (∑' k, a k ^ 2) * ∑' k : ℕ, (‖z‖ ^ 2) ^ k := by
          refine mul_le_mul ?_ ?_ (by positivity) (tsum_nonneg fun k => sq_nonneg (a k))
          · simp_rw [sq_abs]
            exact ha.sum_le_tsum _ fun k _ => sq_nonneg _
          · simp_rw [← pow_mul, mul_comm _ 2, pow_mul]
            exact hgeo.sum_le_tsum _ fun k _ => by positivity
      _ = _ := by rw [tsum_geometric_of_lt_one (by positivity) hz2, div_eq_mul_inv]
  calc ‖∑' k, ((a k : ℝ) : ℂ) * z ^ k‖ ^ 2 ≤ (∑' k, ‖((a k : ℝ) : ℂ) * z ^ k‖) ^ 2 := by
        gcongr
        exact norm_tsum_le_tsum_norm hs
    _ ≤ _ := le_of_tendsto' ((hs.hasSum.tendsto_sum_nat).pow 2) hN


/-! ### Fourier coefficients on `(-π, π]` -/

/-- `∫_{-π}^{π} e^{imθ} dθ = 2π` if `m = 0` and `0` otherwise. -/
theorem integral_exp_int_mul_I (m : ℤ) :
    ∫ θ in (-π)..π, Complex.exp ((m : ℂ) * θ * Complex.I) = if m = 0 then 2 * (π : ℂ) else 0 := by
  split_ifs with hm
  · subst hm
    simp only [Int.cast_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      Complex.real_smul, mul_one]
    push_cast
    ring
  · have hc : (m : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hm) Complex.I_ne_zero
    have h := integral_exp_mul_complex (a := -π) (b := π) hc
    simp only [mul_right_comm _ _ Complex.I] at h ⊢
    rw [h, div_eq_zero_iff, sub_eq_zero]
    left
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨m, by push_cast; ring⟩

/-- `e^{-inθ}`, the kernel in `fourierCoeffOn` on `(-π, π]`. -/
theorem fourier_neg_coe (n : ℤ) (θ : ℝ) :
    fourier (-n) (θ : AddCircle (π - -π)) = Complex.exp ((-n : ℤ) * θ * Complex.I) := by
  rw [fourier_coe_apply]
  congr 1
  have : ((π - -π : ℝ) : ℂ) = 2 * π := by push_cast; ring
  rw [this]
  field_simp [Complex.ofReal_ne_zero.mpr pi_ne_zero]

/-- The Fourier coefficients of an absolutely convergent power series on the circle. -/
theorem fourierCoeffOn_tsum_mul_circlePoint_pow {c : ℕ → ℂ} (hc : Summable fun k => ‖c k‖)
    (n : ℤ) :
    fourierCoeffOn (neg_lt_self pi_pos) (fun θ => ∑' k, c k * circlePoint θ ^ k) n =
      if 0 ≤ n then c n.toNat else 0 := by
  rw [fourierCoeffOn_eq_integral]
  have hterm : ∀ θ : ℝ, fourier (-n) (θ : AddCircle (π - -π)) • ∑' k, c k * circlePoint θ ^ k =
      ∑' k : ℕ, c k * Complex.exp (((k - n : ℤ) : ℂ) * θ * Complex.I) := by
    intro θ
    rw [fourier_neg_coe, smul_eq_mul, ← tsum_mul_left]
    congr 1
    ext k
    rw [circlePoint, ← Complex.exp_nat_mul, mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp_rw [hterm]
  let F : ℕ → C(ℝ, ℂ) := fun k =>
    ⟨fun θ => c k * Complex.exp (((k - n : ℤ) : ℂ) * θ * Complex.I), by fun_prop⟩
  have hnorm : ∀ k θ, ‖F k θ‖ = ‖c k‖ := fun k θ => by
    simp only [F, ContinuousMap.coe_mk, norm_mul]
    rw [show ((k - n : ℤ) : ℂ) * θ * Complex.I = (((k - n : ℤ) * θ : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hF : Summable fun k =>
      ‖(F k).restrict (⟨uIcc (-π) π, isCompact_uIcc⟩ : TopologicalSpace.Compacts ℝ)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun θ => (hnorm k θ).le) hc
  have h := intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm hF
  simp only [F, ContinuousMap.coe_mk, intervalIntegral.integral_const_mul,
    integral_exp_int_mul_I, sub_eq_zero] at h
  rw [← h, show π - -π = 2 * π by ring]
  split_ifs with hn
  · rw [tsum_eq_single n.toNat fun k hk => by
      rw [ite_eq_right_iff.mpr fun h => absurd h (by omega), mul_zero],
      ite_eq_left_iff.mpr fun h => absurd (by omega) h, Complex.real_smul]
    push_cast
    field_simp
  · have : ∀ k : ℕ, ¬((k : ℤ) = n) := fun k => by omega
    simp [this]


theorem norm_circlePoint (θ : ℝ) : ‖circlePoint θ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I θ

/-- `fourierCoeffOn` on `(-π, π]` is additive on integrable functions. -/
theorem fourierCoeffOn_sub {f g : ℝ → ℂ} (hf : IntegrableOn f (Ioc (-π) π))
    (hg : IntegrableOn g (Ioc (-π) π)) (n : ℤ) :
    fourierCoeffOn (neg_lt_self pi_pos) (fun θ => f θ - g θ) n =
      fourierCoeffOn (neg_lt_self pi_pos) f n - fourierCoeffOn (neg_lt_self pi_pos) g n := by
  simp only [fourierCoeffOn_eq_integral, smul_eq_mul]
  have hc : ContinuousOn (fun θ : ℝ => fourier (-n) (θ : AddCircle (π - -π))) (uIcc (-π) π) :=
    ((fourier (-n)).continuous.comp (AddCircle.continuous_mk' _)).continuousOn
  have hfi := ((intervalIntegrable_iff_integrableOn_Ioc_of_le (neg_le_self pi_pos.le)).mpr
    hf).continuousOn_mul hc
  have hgi := ((intervalIntegrable_iff_integrableOn_Ioc_of_le (neg_le_self pi_pos.le)).mpr
    hg).continuousOn_mul hc
  rw [← smul_sub, ← intervalIntegral.integral_sub hfi hgi]
  simp_rw [mul_sub]

/-- Parseval for a square-integrable function whose Fourier coefficients vanish at negative
indices: `∑_{k ≥ 0} |b_k|² = (2π)⁻¹ ∫_{-π}^{π} |f|²`. -/
theorem hasSum_sq_of_fourierCoeffOn {f : ℝ → ℂ} {b : ℕ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc (-π) π)))
    (hb : ∀ n : ℤ, fourierCoeffOn (neg_lt_self pi_pos) f n = if 0 ≤ n then b n.toNat else 0) :
    HasSum (fun k => ‖b k‖ ^ 2) ((2 * π)⁻¹ * ∫ θ in (-π)..π, ‖f θ‖ ^ 2) := by
  have h := hasSum_sq_fourierCoeffOn (neg_lt_self pi_pos) hf
  rw [show π - -π = 2 * π by ring, smul_eq_mul] at h
  simp_rw [hb] at h
  refine (Function.Injective.hasSum_iff (g := (Nat.cast : ℕ → ℤ)) Nat.cast_injective
    fun i hi => ?_).mpr h |>.congr_fun fun k => ?_
  · have : ¬0 ≤ i := fun h0 => hi ⟨i.toNat, Int.toNat_of_nonneg h0⟩
    simp [this]
  · simp

/-! ### Fourier coefficients of a product -/

open scoped ComplexConjugate in
/-- Parseval's identity for inner products on `AddCircle T`. -/
theorem hasSum_conj_fourierCoeff_mul {T : ℝ} [hT : Fact (0 < T)]
    (f g : Lp ℂ 2 (@AddCircle.haarAddCircle T hT)) :
    HasSum (fun i => conj (fourierCoeff f i) * fourierCoeff g i)
      (∫ t, conj (f t) * g t ∂AddCircle.haarAddCircle) := by
  simp_rw [mul_comm (conj _)]
  refine HasSum.congr_fun (fourierBasis.hasSum_inner_mul_inner f g) fun n => ?_
  simp only [← fourierBasis_repr, HilbertBasis.repr_apply_apply, inner_conj_symm,
    mul_comm (inner ℂ f _)]

open scoped ComplexConjugate in
/-- The Fourier coefficients of a product of two square-integrable functions on `(-π, π]` are the
convolution of their Fourier coefficients. -/
theorem hasSum_fourierCoeffOn_mul {f g : ℝ → ℂ} (hf : MemLp f 2 (volume.restrict (Ioc (-π) π)))
    (hg : MemLp g 2 (volume.restrict (Ioc (-π) π))) (n : ℤ) :
    HasSum (fun m : ℤ => fourierCoeffOn (neg_lt_self pi_pos) f (n - m) *
        fourierCoeffOn (neg_lt_self pi_pos) g m)
      (fourierCoeffOn (neg_lt_self pi_pos) (fun θ => f θ * g θ) n) := by
  have hT : Fact (0 < π - -π) := ⟨by linarith [pi_pos]⟩
  have hI : Ioc (-π) π = Ioc (-π) (-π + (π - -π)) := by rw [show -π + (π - -π) = π by ring]
  rw [hI] at hf hg
  set F := AddCircle.liftIoc (π - -π) (-π) f with hFdef
  set G := AddCircle.liftIoc (π - -π) (-π) g with hGdef
  have hF : MemLp F 2 AddCircle.haarAddCircle := hf.memLp_liftIoc.haarAddCircle
  have hG : MemLp G 2 AddCircle.haarAddCircle := hg.memLp_liftIoc.haarAddCircle
  set U : AddCircle (π - -π) → ℂ := fun y => conj (F y) * fourier n y with hUdef
  have hU : MemLp U 2 AddCircle.haarAddCircle :=
    hF.of_le ((Complex.continuous_conj.comp_aestronglyMeasurable hF.aestronglyMeasurable).mul
      (fourier n).continuous.aestronglyMeasurable) (ae_of_all _ fun y => by simp [U])
  have h := hasSum_conj_fourierCoeff_mul (hU.toLp U) (hG.toLp G)
  rw [fourierCoeff_congr_ae hU.coeFn_toLp, fourierCoeff_congr_ae hG.coeFn_toLp] at h
  have hval : ∫ t, conj (hU.toLp U t) * hG.toLp G t ∂AddCircle.haarAddCircle =
      fourierCoeff (fun y => F y * G y) n := by
    rw [fourierCoeff]
    refine integral_congr_ae ?_
    filter_upwards [hU.coeFn_toLp, hG.coeFn_toLp] with y hyU hyG
    rw [hyU, hyG, smul_eq_mul, hUdef, map_mul, Complex.conj_conj, ← fourier_neg]
    ring
  rw [hval] at h
  refine h.congr_fun fun i => ?_
  have hconj : conj (fourierCoeff U i) = fourierCoeff F (n - i) := by
    simp only [fourierCoeff, ← integral_conj]
    congr 1
    ext y
    rw [hUdef, smul_eq_mul, smul_eq_mul, map_mul, map_mul, Complex.conj_conj, fourier_neg,
      Complex.conj_conj, show -(n - i) = i + -n by ring, fourier_add, fourier_neg]
    ring
  rw [hconj]
  rfl

/-- `log⁺ a ≤ log⁺ b + |a - b|` for `a, b ≥ 0`. -/
theorem posLog_le_posLog_add_abs_sub {a b : ℝ} (ha : 0 ≤ a) :
    Real.posLog a ≤ Real.posLog b + |a - b| := by
  show max 0 (Real.log a) ≤ max 0 (Real.log b) + |a - b|
  refine max_le (by positivity) ?_
  rcases ha.eq_or_lt with rfl | ha0
  · simp only [Real.log_zero]
    positivity
  rcases le_or_gt a b with hab | hab
  · exact (Real.log_le_log ha0 hab).trans
      ((le_max_right _ _).trans (le_add_of_nonneg_right (abs_nonneg _)))
  · rw [abs_of_pos (sub_pos.mpr hab)]
    rcases le_or_gt 1 b with hb1 | hb1
    · have hb0 : 0 < b := by linarith
      have h1 : Real.log a - Real.log b ≤ a - b := by
        rw [← Real.log_div ha0.ne' hb0.ne']
        have h2 := Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
        have h3 : a / b - 1 ≤ a - b := by
          rw [div_sub_one hb0.ne', div_le_iff₀ hb0]
          nlinarith
        linarith
      linarith [le_max_right 0 (Real.log b)]
    · have := Real.log_le_sub_one_of_pos ha0
      linarith [le_max_left 0 (Real.log b)]

/-- On `(-π, π]`, convergence to `0` in `L²` implies convergence to `0` in `L¹`. -/
theorem tendsto_integral_norm_of_tendsto_integral_sq {f : ℕ → ℝ → ℂ}
    (hf : ∀ n, MemLp (f n) 2 (volume.restrict (Ioc (-π) π)))
    (h : Tendsto (fun n => ∫ θ in Ioc (-π) π, ‖f n θ‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ θ in Ioc (-π) π, ‖f n θ‖) atTop (𝓝 0) := by
  have hint1 : ∀ n, IntegrableOn (fun θ => ‖f n θ‖) (Ioc (-π) π) := fun n =>
    ((hf n).integrable one_le_two).norm
  have hint2 : ∀ n, IntegrableOn (fun θ => ‖f n θ‖ ^ 2) (Ioc (-π) π) := fun n =>
    (hf n).integrable_norm_pow two_ne_zero
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n =>
    ha.trans_le (setIntegral_nonneg measurableSet_Ioc fun θ _ => norm_nonneg _), fun ε hε => ?_⟩
  set η := ε / (4 * π) with hη
  have hη0 : 0 < η := by positivity
  filter_upwards [(tendsto_order.mp h).2 (η * (ε / 2)) (by positivity)] with n hn
  have hpt : ∀ θ, ‖f n θ‖ ≤ η + η⁻¹ * ‖f n θ‖ ^ 2 := fun θ => by
    rcases le_or_gt ‖f n θ‖ η with h1 | h1
    · have : 0 ≤ η⁻¹ * ‖f n θ‖ ^ 2 := by positivity
      linarith
    · have h2 : η⁻¹ * ‖f n θ‖ ^ 2 = ‖f n θ‖ * (‖f n θ‖ / η) := by
        field_simp
      have h3 : 1 < ‖f n θ‖ / η := (one_lt_div hη0).mpr h1
      rw [h2]
      nlinarith [norm_nonneg (f n θ)]
  calc ∫ θ in Ioc (-π) π, ‖f n θ‖ ≤ ∫ θ in Ioc (-π) π, (η + η⁻¹ * ‖f n θ‖ ^ 2) :=
        setIntegral_mono (hint1 n) ((integrable_const η).fun_add ((hint2 n).const_mul _)) hpt
    _ = 2 * π * η + η⁻¹ * ∫ θ in Ioc (-π) π, ‖f n θ‖ ^ 2 := by
        rw [integral_add (integrable_const _) ((hint2 n).const_mul _), integral_const_mul,
          setIntegral_const]
        simp only [measureReal_def, Real.volume_Ioc, smul_eq_mul]
        rw [ENNReal.toReal_ofReal (by linarith [pi_pos])]
        ring
    _ < ε := by
        have h4 : η⁻¹ * ∫ θ in Ioc (-π) π, ‖f n θ‖ ^ 2 < ε / 2 := by
          rw [inv_mul_lt_iff₀ hη0]
          linarith
        have h5 : 2 * π * η = ε / 2 := by
          rw [hη]
          field_simp
          ring
        linarith

end Hardy

namespace HardyFn

/-- The analytic function `A(z) = ∑ a_k z^k`, for `|z| < 1`. -/
noncomputable def eval (A : HardyFn) (z : ℂ) : ℂ :=
  ∑' k, ((A.coeff k : ℝ) : ℂ) * z ^ k

/-- Riesz–Fischer: every square-summable real sequence is the coefficient sequence of some
`HardyFn`. -/
theorem exists_of_summable {a : ℕ → ℝ} (ha : Summable fun k => a k ^ 2) :
    ∃ A : HardyFn, A.coeff = a := by
  have hT : Fact (0 < π - -π) := ⟨by linarith [pi_pos]⟩
  set v : ℤ → ℂ := fun i => if 0 ≤ i then ((a i.toNat : ℝ) : ℂ) else 0 with hv
  have hv2 : Memℓp v 2 := by
    refine memℓp_gen ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    refine (Function.Injective.summable_iff (g := (Nat.cast : ℕ → ℤ)) Nat.cast_injective
      fun i hi => ?_).mp (ha.congr fun k => ?_)
    · have : ¬0 ≤ i := fun h0 => hi ⟨i.toNat, Int.toNat_of_nonneg h0⟩
      simp [v, this]
    · simp [v, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  set F : Lp ℂ 2 (@AddCircle.haarAddCircle (π - -π) hT) := fourierBasis.repr.symm ⟨v, hv2⟩ with hF
  refine ⟨⟨a, fun θ => F (θ : AddCircle (π - -π)), ha, fun θ => ?_, ?_, fun k => ?_⟩, rfl⟩
  · simp only
    rw [show 2 * π = π - -π by ring, AddCircle.coe_add_period]
  · have h1 : MemLp F 2 (volume : Measure (AddCircle (π - -π))) := by
      rw [AddCircle.volume_eq_smul_haarAddCircle]
      exact (Lp.memLp F).smul_measure ENNReal.ofReal_ne_top
    have h2 := AddCircle.measurePreserving_mk (π - -π) (-π)
    rw [show -π + (π - -π) = π by ring] at h2
    exact h1.comp_measurePreserving h2
  · have hlift : AddCircle.liftIoc (π - -π) (-π) (fun θ : ℝ => F (θ : AddCircle (π - -π))) = F := by
      funext y
      simp [AddCircle.liftIoc]
    show fourierCoeff (AddCircle.liftIoc (π - -π) (-π) _) k = _
    rw [hlift, ← fourierBasis_repr, hF, LinearIsometryEquiv.apply_symm_apply]

/-- Parseval: `∑ a_k² = (2π)⁻¹ ∫_{-π}^{π} |A*|²`. -/
theorem hasSum_coeff_sq (A : HardyFn) :
    HasSum (fun k => A.coeff k ^ 2) ((2 * π)⁻¹ * ∫ θ in (-π)..π, ‖A.boundary θ‖ ^ 2) := by
  simpa [Complex.norm_real, Real.norm_eq_abs, sq_abs] using
    Hardy.hasSum_sq_of_fourierCoeffOn A.memLp (b := fun k => ((A.coeff k : ℝ) : ℂ))
      A.fourierCoeffOn_eq

/-- `A` is analytic on the disc, with `|A(z)|² ≤ (∑ a_k²) / (1 - |z|²)`. -/
theorem differentiableOn_eval_and_norm_le (A : HardyFn) :
    DifferentiableOn ℂ A.eval (Metric.ball 0 1) ∧
      ∀ z : ℂ, ‖z‖ < 1 → ‖A.eval z‖ ^ 2 ≤ (∑' k, A.coeff k ^ 2) / (1 - ‖z‖ ^ 2) := by
  refine ⟨fun z hz => ?_, fun z hz => Hardy.norm_tsum_sq_le A.summable_sq hz⟩
  rw [mem_ball_zero_iff] at hz
  have hr1 : (‖z‖ + 1) / 2 < 1 := by linarith
  have hzr : ‖z‖ < (‖z‖ + 1) / 2 := by linarith
  have hd : DifferentiableOn ℂ A.eval (Metric.ball 0 ((‖z‖ + 1) / 2)) :=
    Complex.differentiableOn_tsum_of_summable_norm
      ((summable_geometric_of_lt_one (by positivity) hr1).mul_left (√(∑' j, A.coeff j ^ 2)))
      (fun k => ((differentiable_const _).mul (differentiable_pow k)).differentiableOn)
      Metric.isOpen_ball fun k w hw =>
        (Hardy.norm_coeff_mul_pow_le A.summable_sq w k).trans
          (by gcongr; exact (mem_ball_zero_iff.mp hw).le)
  exact (hd.differentiableAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hzr)))
    |>.differentiableWithinAt

/-- `lower_bound.md` [E6]: `A(r e^{iθ}) → A*(θ)` in `L²(-π, π)` as `r ↑ 1`. -/
theorem tendsto_dilate (A : HardyFn) :
    Tendsto (fun r : ℝ => ∫ θ in (-π)..π, ‖A.eval (r * circlePoint θ) - A.boundary θ‖ ^ 2)
      (𝓝[<] 1) (𝓝 0) := by
  have hkey : ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ θ in (-π)..π, ‖A.eval (r * circlePoint θ) - A.boundary θ‖ ^ 2 =
        2 * π * ∑' k, A.coeff k ^ 2 * (r ^ k - 1) ^ 2 := by
    intro r hr
    set c : ℕ → ℂ := fun k => ((A.coeff k * r ^ k : ℝ) : ℂ) with hc
    have hcs : Summable fun k => ‖c k‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
          rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hr.1]
          exact mul_le_mul_of_nonneg_right (Hardy.abs_le_sqrt_tsum_sq A.summable_sq k)
            (pow_nonneg hr.1.le k))
        ((summable_geometric_of_lt_one hr.1.le hr.2).mul_left _)
    have heval : ∀ θ, A.eval (r * circlePoint θ) = ∑' k, c k * circlePoint θ ^ k := fun θ => by
      simp only [eval, c, mul_pow]
      congr 1
      ext k
      push_cast
      ring
    have hterm : ∀ k θ, ‖c k * circlePoint θ ^ k‖ = ‖c k‖ := fun k θ => by
      rw [norm_mul, norm_pow, Hardy.norm_circlePoint, one_pow, mul_one]
    have hcont : Continuous fun θ => A.eval (r * circlePoint θ) := by
      simp_rw [heval]
      exact continuous_tsum (fun k => by unfold circlePoint; fun_prop) hcs
        fun k θ => (hterm k θ).le
    have hmem : MemLp (fun θ => A.eval (r * circlePoint θ)) 2 (volume.restrict (Ioc (-π) π)) :=
      MemLp.of_bound hcont.aestronglyMeasurable (∑' k, ‖c k‖) (ae_of_all _ fun θ => by
        rw [heval]
        exact (norm_tsum_le_tsum_norm ((hcs.congr fun k => (hterm k θ).symm))).trans
          (le_of_eq (tsum_congr fun k => hterm k θ)))
    have hb : ∀ n : ℤ, fourierCoeffOn (neg_lt_self pi_pos)
        (fun θ => A.eval (r * circlePoint θ) - A.boundary θ) n =
          if 0 ≤ n then c n.toNat - ((A.coeff n.toNat : ℝ) : ℂ) else 0 := fun n => by
      rw [Hardy.fourierCoeffOn_sub (hmem.integrable one_le_two) (A.memLp.integrable one_le_two),
        A.fourierCoeffOn_eq]
      simp_rw [heval]
      rw [Hardy.fourierCoeffOn_tsum_mul_circlePoint_pow hcs]
      split_ifs <;> simp
    have h := Hardy.hasSum_sq_of_fourierCoeffOn
      (f := fun θ => A.eval (r * circlePoint θ) - A.boundary θ)
      (b := fun k => c k - ((A.coeff k : ℝ) : ℂ)) (hmem.sub A.memLp) hb
    rw [← mul_right_inj' (inv_ne_zero (by positivity : (2 * π) ≠ 0)), ← mul_assoc,
      inv_mul_cancel₀ (by positivity), one_mul, ← h.tsum_eq]
    refine tsum_congr fun k => ?_
    rw [hc, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  have hlim : Tendsto (fun r : ℝ => 2 * π * ∑' k, A.coeff k ^ 2 * (r ^ k - 1) ^ 2) (𝓝[<] 1)
      (𝓝 (2 * π * ∑' k : ℕ, (0 : ℝ))) := by
    refine (tendsto_tsum_of_dominated_convergence A.summable_sq (fun k => ?_) ?_).const_mul _
    · have : Tendsto (fun r : ℝ => r ^ k) (𝓝[<] 1) (𝓝 1) := by
        simpa using ((continuous_pow k).tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
      simpa using ((this.sub_const 1).pow 2).const_mul (A.coeff k ^ 2)
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr k
      rw [Real.norm_eq_abs,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ A.coeff k ^ 2 * (r ^ k - 1) ^ 2)]
      have h1 : r ^ k ≤ 1 := pow_le_one₀ hr.1.le hr.2.le
      have h0 : 0 ≤ r ^ k := pow_nonneg hr.1.le k
      exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith)
  rw [tsum_zero, mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
  exact (hkey r hr).symm

/-! ### Dilations and the Poisson–Jensen inequality for `H²` -/

theorem continuous_dilate (A : HardyFn) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous fun θ => A.eval (r * circlePoint θ) :=
  A.differentiableOn_eval_and_norm_le.1.continuousOn.comp_continuous
    (by unfold circlePoint; fun_prop) fun θ => by
      rw [mem_ball_zero_iff, norm_mul, Hardy.norm_circlePoint, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hr0]
      exact hr1

theorem memLp_dilate (A : HardyFn) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    MemLp (fun θ => A.eval (r * circlePoint θ)) 2 (volume.restrict (Ioc (-π) π)) :=
  MemLp.of_bound (A.continuous_dilate hr0 hr1).aestronglyMeasurable
    (√((∑' k, A.coeff k ^ 2) / (1 - ‖(r : ℂ)‖ ^ 2))) (ae_of_all _ fun θ => by
      have hz : ‖(r : ℂ) * circlePoint θ‖ = ‖(r : ℂ)‖ := by
        rw [norm_mul, Hardy.norm_circlePoint, mul_one]
      have hr : ‖(r : ℂ)‖ < 1 := by
        rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
      have h := A.differentiableOn_eval_and_norm_le.2 _ (hz ▸ hr)
      rw [hz] at h
      have := Real.abs_le_sqrt h
      rwa [abs_of_nonneg (norm_nonneg _)] at this)

theorem analyticOnNhd_dilate (A : HardyFn) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    AnalyticOnNhd ℂ (fun ζ => A.eval (r * ζ)) (Metric.closedBall 0 1) := by
  intro ζ hζ
  have hmem : (r : ℂ) * ζ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
    calc r * ‖ζ‖ ≤ r * 1 := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hζ) hr0
      _ < 1 := by linarith
  exact (A.differentiableOn_eval_and_norm_le.1.analyticAt (Metric.isOpen_ball.mem_nhds hmem)).comp
    (analyticAt_const.mul analyticAt_id)

theorem circlePoint_add_two_pi (θ : ℝ) : circlePoint (θ + 2 * π) = circlePoint θ := by
  simp only [circlePoint]
  rw [show ((θ + 2 * π : ℝ) : ℂ) * Complex.I = θ * Complex.I + 2 * π * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem poissonKernel_eq_root (w : ℂ) (θ : ℝ) :
    poissonKernel w θ = _root_.poissonKernel 0 w (circlePoint θ) := by
  rw [_root_.poissonKernel_def]
  simp [poissonKernel, Hardy.norm_circlePoint]

/-- A Poisson-weighted average over the unit circle as an integral over `(-π, π]`. -/
theorem circleAverage_poisson_eq_integral (w : ℂ) (f : ℂ → ℝ) :
    circleAverage (_root_.poissonKernel 0 w • f) 0 1 =
      (2 * π)⁻¹ * ∫ θ in (-π)..π, poissonKernel w θ * f (circlePoint θ) := by
  rw [circleAverage_def, smul_eq_mul]
  congr 1
  have hper : Function.Periodic (fun θ => poissonKernel w θ * f (circlePoint θ)) (2 * π) :=
    fun θ => by simp only [poissonKernel, circlePoint_add_two_pi]
  have := hper.intervalIntegral_add_eq 0 (-π)
  rw [zero_add, show -π + 2 * π = π by ring] at this
  rw [← this]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [Pi.smul_apply', smul_eq_mul, circleMap, zero_add, Complex.ofReal_one, one_mul]
  rw [poissonKernel_eq_root]
  rfl

/-- A function integrable on the unit circle is interval integrable on `(-π, π]` in the angle. -/
theorem intervalIntegrable_of_circleIntegrable {g : ℂ → ℝ} (hg : CircleIntegrable g 0 1) :
    IntervalIntegrable (fun θ => g (circlePoint θ)) volume (-π) π := by
  unfold CircleIntegrable at hg
  have hfun : (fun θ => g (circleMap 0 1 θ)) = fun θ => g (circlePoint θ) := by
    funext θ
    simp [circleMap, circlePoint]
  rw [hfun] at hg
  have hper : Function.Periodic (fun θ => g (circlePoint θ)) (2 * π) := fun θ => by
    simp only [circlePoint_add_two_pi]
  exact hper.intervalIntegrable two_pi_pos.ne' (t := 0) (by rwa [zero_add]) (-π) π

/-- `(1 - ρ)/(1 + ρ) ≤ P(w, θ) ≤ (1 + ρ)/(1 - ρ)` for `|w| ≤ ρ < 1`. -/
theorem poissonKernel_bounds {w : ℂ} {ρ : ℝ} (hw : ‖w‖ ≤ ρ) (hρ : ρ < 1) (θ : ℝ) :
    (1 - ρ) / (1 + ρ) ≤ poissonKernel w θ ∧ poissonKernel w θ ≤ (1 + ρ) / (1 - ρ) := by
  have hlo : 1 - ‖w‖ ≤ ‖circlePoint θ - w‖ := by
    have := norm_sub_norm_le (circlePoint θ) w
    rw [Hardy.norm_circlePoint] at this
    linarith
  have hhi : ‖circlePoint θ - w‖ ≤ 1 + ‖w‖ :=
    (norm_sub_le _ _).trans (by rw [Hardy.norm_circlePoint])
  have hpos : 0 < 1 - ‖w‖ := by linarith
  have hd0 : 0 < ‖circlePoint θ - w‖ := hpos.trans_le hlo
  have hw0 := norm_nonneg w
  unfold poissonKernel
  constructor
  · calc (1 - ρ) / (1 + ρ) ≤ (1 - ‖w‖) / (1 + ‖w‖) := by
          rw [div_le_div_iff₀ (by linarith) (by positivity)]
          nlinarith
      _ = (1 - ‖w‖ ^ 2) / (1 + ‖w‖) ^ 2 := by
          field_simp
          ring
      _ ≤ (1 - ‖w‖ ^ 2) / ‖circlePoint θ - w‖ ^ 2 :=
          div_le_div_of_nonneg_left (by nlinarith) (by positivity)
            (pow_le_pow_left₀ hd0.le hhi 2)
  · calc (1 - ‖w‖ ^ 2) / ‖circlePoint θ - w‖ ^ 2 ≤ (1 - ‖w‖ ^ 2) / (1 - ‖w‖) ^ 2 :=
          div_le_div_of_nonneg_left (by nlinarith) (by positivity)
            (pow_le_pow_left₀ hpos.le hlo 2)
      _ = (1 + ‖w‖) / (1 - ‖w‖) := by
          field_simp
          ring
      _ ≤ (1 + ρ) / (1 - ρ) := by
          rw [div_le_div_iff₀ hpos (by linarith)]
          nlinarith

theorem continuous_poissonKernel {w : ℂ} (hw : ‖w‖ < 1) : Continuous (poissonKernel w) := by
  have hne : ∀ θ, ‖circlePoint θ - w‖ ^ 2 ≠ 0 := fun θ => by
    have := norm_sub_norm_le (circlePoint θ) w
    rw [Hardy.norm_circlePoint] at this
    have : 0 < ‖circlePoint θ - w‖ := by linarith
    positivity
  unfold poissonKernel circlePoint
  exact continuous_const.div (by fun_prop) hne

theorem continuousAt_poissonKernel {w : ℂ} (hw : ‖w‖ < 1) (θ : ℝ) :
    ContinuousAt (fun v => poissonKernel v θ) w := by
  have hne : ‖circlePoint θ - w‖ ^ 2 ≠ 0 := by
    have := norm_sub_norm_le (circlePoint θ) w
    rw [Hardy.norm_circlePoint] at this
    have : 0 < ‖circlePoint θ - w‖ := by linarith
    positivity
  unfold poissonKernel
  exact (continuousAt_const.sub (continuous_norm.continuousAt.pow 2)).div
    ((continuousAt_const.sub continuousAt_id).norm.pow 2) hne

/-- The Poisson–Jensen inequality for the dilation `A(r·)`, on `(-π, π]`. -/
theorem log_norm_eval_le_integral_dilate (A : HardyFn) {r : ℝ} {z : ℂ} (hzr : ‖z‖ < r)
    (hr1 : r < 1) (hAz : A.eval z ≠ 0) :
    Real.log ‖A.eval z‖ ≤ (2 * π)⁻¹ *
      ∫ θ in (-π)..π, poissonKernel (z / r) θ * Real.log ‖A.eval (r * circlePoint θ)‖ := by
  have hr0 : 0 < r := (norm_nonneg z).trans_lt hzr
  have hr0' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have hw : z / r ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
      div_lt_one hr0]
    exact hzr
  have hfw : A.eval (r * (z / r)) ≠ 0 := by rwa [mul_div_cancel₀ _ hr0']
  have h := Hardy.log_norm_le_circleAverage_poisson (A.analyticOnNhd_dilate hr0.le hr1) hw hfw
  rw [mul_div_cancel₀ _ hr0'] at h
  exact h.trans_eq (circleAverage_poisson_eq_integral _ _)

/-- For `A(z) ≠ 0` and `|z| < r < 1`, the dilation `A(r·)` vanishes only on a null set of the
circle. -/
theorem ae_eval_dilate_ne_zero (A : HardyFn) {r : ℝ} {z : ℂ} (hzr : ‖z‖ < r) (hr1 : r < 1)
    (hAz : A.eval z ≠ 0) :
    ∀ᵐ θ ∂(volume.restrict (Ioc (-π) π)), A.eval (r * circlePoint θ) ≠ 0 := by
  have hr0 : 0 < r := (norm_nonneg z).trans_lt hzr
  have hr0' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have hw : z / r ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
      div_le_one hr0]
    exact hzr.le
  have hfw : A.eval (r * (z / r)) ≠ 0 := by rwa [mul_div_cancel₀ _ hr0']
  have h1 := (A.analyticOnNhd_dilate hr0.le hr1).preimage_zero_mem_codiscreteWithin hfw hw
    ((convex_closedBall 0 1).isConnected (Metric.nonempty_closedBall.mpr zero_le_one))
  have h2 : (fun ζ => A.eval (r * ζ)) ⁻¹' {0}ᶜ ∈ codiscreteWithin (Metric.sphere (0 : ℂ) |1|) :=
    codiscreteWithin_mono (by rw [abs_one]; exact Metric.sphere_subset_closedBall) h1
  have h3 := ae_restrict_le_codiscreteWithin (μ := volume) (measurableSet_Ioc (a := -π) (b := π))
    (codiscreteWithin_mono (subset_univ _) (circleMap_preimage_codiscrete one_ne_zero h2))
  filter_upwards [h3] with θ hθ
  simpa [circleMap, circlePoint] using hθ

/-- `A(r·) → A*` in measure on `(-π, π]` as `r ↑ 1`. -/
theorem tendstoInMeasure_dilate (A : HardyFn) :
    TendstoInMeasure (volume.restrict (Ioc (-π) π))
      (fun (r : ℝ) θ => A.eval (r * circlePoint θ)) (𝓝[<] 1) A.boundary := by
  refine tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero ?_
  have h2 := ENNReal.tendsto_ofReal
    ((Real.continuousAt_rpow_const 0 (2 : ℝ)⁻¹ (Or.inr (by norm_num))).tendsto.comp
      A.tendsto_dilate)
  rw [Real.zero_rpow (by norm_num), ENNReal.ofReal_zero] at h2
  refine h2.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
  rw [MemLp.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top
    ((A.memLp_dilate hr.1.le hr.2).sub A.memLp), Function.comp_apply,
    intervalIntegral.integral_of_le (neg_le_self pi_pos.le)]
  simp

/-- A sequence of radii `s_n ↑ 1` along which `A(s_n e^{iθ}) → A*(θ)` for almost every `θ`. -/
theorem exists_seq_tendsto_ae_dilate (A : HardyFn) {r₀ : ℝ} (hr₀ : r₀ < 1) :
    ∃ s : ℕ → ℝ, (∀ n, r₀ < s n ∧ 0 < s n ∧ s n < 1) ∧ Tendsto s atTop (𝓝[<] 1) ∧
      ∀ᵐ θ ∂(volume.restrict (Ioc (-π) π)),
        Tendsto (fun n => A.eval (s n * circlePoint θ)) atTop (𝓝 (A.boundary θ)) := by
  have hev : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Ioo (max r₀ 0) 1 :=
    Ioo_mem_nhdsLT (max_lt hr₀ one_pos)
  obtain ⟨ns, hns, hae⟩ := A.tendstoInMeasure_dilate.exists_seq_tendsto_ae'
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hns.eventually hev)
  refine ⟨fun n => ns (n + N), fun n => ?_, hns.comp (tendsto_add_atTop_nat N), ?_⟩
  · have h := hN (n + N) (by omega)
    exact ⟨(le_max_left _ _).trans_lt h.1, (le_max_right _ _).trans_lt h.1, h.2⟩
  · filter_upwards [hae] with θ hθ
    exact hθ.comp (tendsto_add_atTop_nat N)

/-- The core of [E6] and of the Poisson–Jensen inequality for `H²`. If `A(z) ≠ 0`, then
`A* ≠ 0` almost everywhere, `P(z, ·) log⁺ |1/A*|` is integrable, and
`2π log |A(z)| ≤ ∫ P(z, θ) log⁺ |A*(θ)| dθ - ∫ P(z, θ) log⁺ |1/A*(θ)| dθ`. The inequality holds
for the dilations `A(s_n ·)` (`log_norm_eval_le_integral_dilate`); the `log⁺` part converges
since `A(s_n ·) → A*` in `L¹`, and Fatou's lemma bounds the `log⁺ |1/·|` part, which tends to
`+∞` wherever `A* = 0`. -/
theorem poisson_core (A : HardyFn) {z : ℂ} (hz : ‖z‖ < 1) (hAz : A.eval z ≠ 0) :
    (∀ᵐ θ ∂(volume.restrict (Ioc (-π) π)), A.boundary θ ≠ 0) ∧
      IntegrableOn (fun θ => poissonKernel z θ * Real.posLog ‖A.boundary θ‖⁻¹) (Ioc (-π) π) ∧
      2 * π * Real.log ‖A.eval z‖ ≤
        (∫ θ in Ioc (-π) π, poissonKernel z θ * Real.posLog ‖A.boundary θ‖) -
          ∫ θ in Ioc (-π) π, poissonKernel z θ * Real.posLog ‖A.boundary θ‖⁻¹ := by
  set μ := volume.restrict (Ioc (-π) π) with hμ
  set ρ := (‖z‖ + 1) / 2 with hρ
  have hρ1 : ρ < 1 := by linarith
  have hzρ : ‖z‖ < ρ := by linarith
  have hρ0 : 0 < ρ := (norm_nonneg z).trans_lt hzρ
  set K := (1 + ρ) / (1 - ρ) with hK
  have hK0 : 0 < K := div_pos (by linarith) (by linarith)
  have hc0 : 0 < (1 - ρ) / (1 + ρ) := div_pos (by linarith) (by linarith)
  obtain ⟨s, hs, hsl, hae⟩ := A.exists_seq_tendsto_ae_dilate ((div_lt_one hρ0).mpr hzρ)
  have hzs' : ∀ n, ‖z‖ < s n * ρ := fun n => (div_lt_iff₀ hρ0).mp (hs n).1
  have hzs : ∀ n, ‖z‖ < s n := fun n => by nlinarith [hzs' n, (hs n).2.1]
  have hws : ∀ n, ‖z / (s n : ℂ)‖ ≤ ρ := fun n => by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hs n).2.1,
      div_le_iff₀ (hs n).2.1]
    linarith [hzs' n, mul_comm ρ (s n)]
  set An : ℕ → ℝ → ℂ := fun n θ => A.eval (s n * circlePoint θ) with hAn
  set P : ℕ → ℝ → ℝ := fun n θ => poissonKernel (z / s n) θ with hP
  set L := 2 * π * Real.log ‖A.eval z‖ with hL
  have hPb : ∀ n θ, (1 - ρ) / (1 + ρ) ≤ P n θ ∧ P n θ ≤ K := fun n θ =>
    poissonKernel_bounds (hws n) hρ1 θ
  have hP0 : ∀ n θ, 0 ≤ P n θ := fun n θ => hc0.le.trans (hPb n θ).1
  have hPzb : ∀ θ, (1 - ρ) / (1 + ρ) ≤ poissonKernel z θ ∧ poissonKernel z θ ≤ K := fun θ =>
    poissonKernel_bounds hzρ.le hρ1 θ
  have hPcont : ∀ n, Continuous (P n) := fun n => continuous_poissonKernel ((hws n).trans_lt hρ1)
  have hPzcont : Continuous (poissonKernel z) := continuous_poissonKernel hz
  have hs1 : Tendsto (fun n => (s n : ℂ)) atTop (𝓝 1) := by
    have h := (Complex.continuous_ofReal.tendsto 1).comp (hsl.mono_right nhdsWithin_le_nhds)
    rw [Complex.ofReal_one] at h
    exact h
  have hPlim : ∀ θ, Tendsto (fun n => P n θ) atTop (𝓝 (poissonKernel z θ)) := fun θ => by
    have hzn : Tendsto (fun n => z / (s n : ℂ)) atTop (𝓝 z) := by
      have h := ((continuousAt_const (y := z)).div continuousAt_id
        (one_ne_zero (α := ℂ))).tendsto.comp hs1
      simp only [Function.comp_def, Pi.div_apply, id, div_one] at h
      exact h
    exact (continuousAt_poissonKernel hz θ).tendsto.comp hzn
  have hAncont : ∀ n, Continuous (An n) := fun n => A.continuous_dilate (hs n).2.1.le (hs n).2.2
  have hbm : AEStronglyMeasurable A.boundary μ := A.memLp.aestronglyMeasurable
  -- the Poisson–Jensen inequality at each radius
  have hlogint : ∀ n, Integrable (fun θ => Real.log ‖An n θ‖) μ := by
    intro n
    have hmer : MeromorphicOn (fun ζ => A.eval (s n * ζ)) (Metric.sphere 0 |1|) :=
      ((A.analyticOnNhd_dilate (hs n).2.1.le (hs n).2.2).mono
        (by rw [abs_one]; exact Metric.sphere_subset_closedBall)).meromorphicOn
    have hci := hmer.circleIntegrable_log_norm
    unfold CircleIntegrable at hci
    have hfun : (fun θ => Real.log ‖A.eval (s n * circleMap 0 1 θ)‖) =
        fun θ => Real.log ‖An n θ‖ := by
      funext θ
      simp [hAn, circleMap, circlePoint]
    rw [hfun] at hci
    have hper : Function.Periodic (fun θ => Real.log ‖An n θ‖) (2 * π) := fun θ => by
      simp only [hAn, circlePoint_add_two_pi]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (neg_le_self pi_pos.le)).mp
      (hper.intervalIntegrable two_pi_pos.ne' (t := 0) (by rwa [zero_add]) (-π) π)
  have hint_pos : ∀ n, Integrable (fun θ => P n θ * Real.posLog ‖An n θ‖) μ := fun n =>
    ((hPcont n).mul (Real.continuous_posLog.comp (hAncont n).norm)).integrableOn_Ioc
  have hint_neg : ∀ n, Integrable (fun θ => P n θ * Real.posLog ‖An n θ‖⁻¹) μ := fun n => by
    have h1 : Integrable (fun θ => P n θ * Real.log ‖An n θ‖) μ :=
      (hlogint n).bdd_mul (hPcont n).aestronglyMeasurable
        (Eventually.of_forall fun θ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hP0 n θ)]
          exact (hPb n θ).2)
    refine ((hint_pos n).sub h1).congr (ae_of_all _ fun θ => ?_)
    simp only [Pi.sub_apply]
    rw [← mul_sub, ← Real.posLog_sub_posLog_inv, sub_sub_cancel]
  have hstep : ∀ n, L ≤ (∫ θ, P n θ * Real.posLog ‖An n θ‖ ∂μ) -
      ∫ θ, P n θ * Real.posLog ‖An n θ‖⁻¹ ∂μ := fun n => by
    have h := A.log_norm_eval_le_integral_dilate (hzs n) (hs n).2.2 hAz
    rw [intervalIntegral.integral_of_le (neg_le_self pi_pos.le)] at h
    rw [← integral_sub (hint_pos n) (hint_neg n)]
    have hfun : (fun θ => P n θ * Real.posLog ‖An n θ‖ - P n θ * Real.posLog ‖An n θ‖⁻¹) =
        fun θ => P n θ * Real.log ‖An n θ‖ := by
      funext θ
      rw [← mul_sub, Real.posLog_sub_posLog_inv]
    rw [hfun, hL]
    have h2π : 0 < 2 * π := by positivity
    have := mul_le_mul_of_nonneg_left h h2π.le
    rwa [← mul_assoc, mul_inv_cancel₀ h2π.ne', one_mul] at this
  -- the `log⁺` part converges
  set α := ∫ θ, poissonKernel z θ * Real.posLog ‖A.boundary θ‖ ∂μ with hα
  have hbint : Integrable (fun θ => ‖A.boundary θ‖) μ := (A.memLp.integrable one_le_two).norm
  have hbnd : ∀ n θ, ‖P n θ * Real.posLog ‖A.boundary θ‖‖ ≤ K * ‖A.boundary θ‖ := fun n θ => by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hP0 n θ) Real.posLog_nonneg)]
    exact mul_le_mul (hPb n θ).2 ((Real.posLog_le_abs _).trans (abs_norm _).le)
      Real.posLog_nonneg hK0.le
  have hmeas_pos : ∀ n, AEStronglyMeasurable (fun θ => P n θ * Real.posLog ‖A.boundary θ‖) μ :=
    fun n => (hPcont n).aestronglyMeasurable.mul
      (Real.continuous_posLog.comp_aestronglyMeasurable hbm.norm)
  have hDCT : Tendsto (fun n => ∫ θ, P n θ * Real.posLog ‖A.boundary θ‖ ∂μ) atTop (𝓝 α) :=
    tendsto_integral_of_dominated_convergence (fun θ => K * ‖A.boundary θ‖) hmeas_pos
      (hbint.const_mul _) (fun n => ae_of_all _ (hbnd n))
      (ae_of_all _ fun θ => (hPlim θ).mul_const _)
  have hL1 : Tendsto (fun n => ∫ θ, ‖An n θ - A.boundary θ‖ ∂μ) atTop (𝓝 0) := by
    refine Hardy.tendsto_integral_norm_of_tendsto_integral_sq
      (f := fun n θ => An n θ - A.boundary θ)
      (fun n => (A.memLp_dilate (hs n).2.1.le (hs n).2.2).sub A.memLp) ?_
    refine (A.tendsto_dilate.comp hsl).congr fun n => ?_
    simp only [Function.comp_apply, hAn]
    rw [intervalIntegral.integral_of_le (neg_le_self pi_pos.le)]
  have hU : ∀ ε > 0, ∀ᶠ n in atTop, ∫ θ, P n θ * Real.posLog ‖An n θ‖ ∂μ ≤ α + ε := by
    intro ε hε
    filter_upwards [(tendsto_order.mp hDCT).2 (α + ε / 2) (by linarith),
      (tendsto_order.mp hL1).2 (ε / 2 / K) (by positivity)] with n hn1 hn2
    have hle : ∀ θ, P n θ * Real.posLog ‖An n θ‖ ≤
        P n θ * Real.posLog ‖A.boundary θ‖ + K * ‖An n θ - A.boundary θ‖ := fun θ => by
      have h1 := Hardy.posLog_le_posLog_add_abs_sub (norm_nonneg (An n θ)) (b := ‖A.boundary θ‖)
      have h2 : |‖An n θ‖ - ‖A.boundary θ‖| ≤ ‖An n θ - A.boundary θ‖ := abs_norm_sub_norm_le _ _
      calc P n θ * Real.posLog ‖An n θ‖
          ≤ P n θ * (Real.posLog ‖A.boundary θ‖ + ‖An n θ - A.boundary θ‖) :=
            mul_le_mul_of_nonneg_left (h1.trans (by linarith)) (hP0 n θ)
        _ ≤ P n θ * Real.posLog ‖A.boundary θ‖ + K * ‖An n θ - A.boundary θ‖ := by
            rw [mul_add]
            gcongr
            exact (hPb n θ).2
    have hint3 : Integrable (fun θ => P n θ * Real.posLog ‖A.boundary θ‖) μ :=
      (hbint.const_mul K).mono' (hmeas_pos n) (ae_of_all _ (hbnd n))
    have hint4 : Integrable (fun θ => ‖An n θ - A.boundary θ‖) μ :=
      (((A.memLp_dilate (hs n).2.1.le (hs n).2.2).sub A.memLp).integrable one_le_two).norm
    calc ∫ θ, P n θ * Real.posLog ‖An n θ‖ ∂μ
        ≤ ∫ θ, (P n θ * Real.posLog ‖A.boundary θ‖ + K * ‖An n θ - A.boundary θ‖) ∂μ :=
          integral_mono (hint_pos n) (hint3.fun_add (hint4.const_mul _)) hle
      _ = ∫ θ, P n θ * Real.posLog ‖A.boundary θ‖ ∂μ + K * ∫ θ, ‖An n θ - A.boundary θ‖ ∂μ := by
          rw [integral_add hint3 (hint4.const_mul _), integral_const_mul]
      _ ≤ α + ε := by
          have := (lt_div_iff₀ hK0).mp hn2
          nlinarith
  -- Fatou's lemma for the `log⁺ |1/·|` part
  set F : ℕ → ℝ → ENNReal := fun n θ => ENNReal.ofReal (P n θ * Real.posLog ‖An n θ‖⁻¹) with hF
  have hFmeas : ∀ n, Measurable (F n) := fun n =>
    ENNReal.measurable_ofReal.comp ((hPcont n).measurable.mul
      (Real.continuous_posLog.measurable.comp (hAncont n).measurable.norm.inv))
  have hlint : ∀ n, ∫⁻ θ, F n θ ∂μ = ENNReal.ofReal (∫ θ, P n θ * Real.posLog ‖An n θ‖⁻¹ ∂μ) :=
    fun n => (ofReal_integral_eq_lintegral_ofReal (hint_neg n)
      (ae_of_all _ fun θ => mul_nonneg (hP0 n θ) Real.posLog_nonneg)).symm
  have hfatou := lintegral_liminf_le' (μ := μ) (u := atTop) fun n => (hFmeas n).aemeasurable
  have hbound : ∀ ε > 0,
      ∫⁻ θ, liminf (fun n => F n θ) atTop ∂μ ≤ ENNReal.ofReal (α + ε - L) := by
    intro ε hε
    refine hfatou.trans (liminf_le_of_frequently_le' ((hU ε hε).mono fun n hn => ?_).frequently)
    rw [hlint]
    exact ENNReal.ofReal_le_ofReal (by linarith [hstep n])
  have hfin : ∫⁻ θ, liminf (fun n => F n θ) atTop ∂μ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbound 1 one_pos)
  have hFae := ae_lt_top (Measurable.liminf hFmeas) hfin
  have hnz : ∀ᵐ θ ∂μ, ∀ n, An n θ ≠ 0 :=
    ae_all_iff.mpr fun n => A.ae_eval_dilate_ne_zero (hzs n) (hs n).2.2 hAz
  have hne : ∀ᵐ θ ∂μ, A.boundary θ ≠ 0 := by
    filter_upwards [hFae, hae, hnz] with θ hθF hθ hθn
    intro h0
    rw [h0] at hθ
    have hnorm : Tendsto (fun n => ‖An n θ‖) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using hθ.norm,
        Eventually.of_forall fun n => norm_pos_iff.mpr (hθn n)⟩
    have hinv : Tendsto (fun n => Real.posLog ‖An n θ‖⁻¹) atTop atTop :=
      tendsto_atTop_mono (fun n => le_max_right _ _)
        (Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp hnorm))
    have htop : Tendsto (fun n => F n θ) atTop (𝓝 ⊤) :=
      ENNReal.tendsto_ofReal_atTop.comp (tendsto_atTop_mono
        (fun n => mul_le_mul_of_nonneg_right (hPb n θ).1 Real.posLog_nonneg)
        (hinv.const_mul_atTop hc0))
    rw [htop.liminf_eq] at hθF
    exact lt_irrefl _ hθF
  have hlim : ∀ᵐ θ ∂μ, ENNReal.ofReal (poissonKernel z θ * Real.posLog ‖A.boundary θ‖⁻¹) ≤
      liminf (fun n => F n θ) atTop := by
    filter_upwards [hae, hne] with θ hθ hθ0
    have : Tendsto (fun n => F n θ) atTop
        (𝓝 (ENNReal.ofReal (poissonKernel z θ * Real.posLog ‖A.boundary θ‖⁻¹))) :=
      ENNReal.tendsto_ofReal ((hPlim θ).mul ((Real.continuous_posLog.tendsto _).comp
        ((tendsto_inv₀ (norm_ne_zero_iff.mpr hθ0)).comp hθ.norm)))
    rw [this.liminf_eq]
  have hmeasG : AEStronglyMeasurable
      (fun θ => poissonKernel z θ * Real.posLog ‖A.boundary θ‖⁻¹) μ :=
    hPzcont.aestronglyMeasurable.mul (Real.continuous_posLog.measurable.comp_aemeasurable
      hbm.aemeasurable.norm.inv).aestronglyMeasurable
  have hGnn : ∀ θ, 0 ≤ poissonKernel z θ * Real.posLog ‖A.boundary θ‖⁻¹ := fun θ =>
    mul_nonneg (hc0.le.trans (hPzb θ).1) Real.posLog_nonneg
  have hGint : Integrable (fun θ => poissonKernel z θ * Real.posLog ‖A.boundary θ‖⁻¹) μ :=
    ⟨hmeasG, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hGnn)).mpr
      ((lintegral_mono_ae hlim).trans_lt (lt_top_iff_ne_top.mpr hfin))⟩
  refine ⟨hne, hGint, ?_⟩
  have hβ : ∀ ε > 0, ∫ θ, poissonKernel z θ * Real.posLog ‖A.boundary θ‖⁻¹ ∂μ ≤ α + ε - L := by
    intro ε hε
    have hnn : 0 ≤ α + ε - L := by
      obtain ⟨n, hn⟩ := (hU ε hε).exists
      have h1 := hstep n
      have h2 : 0 ≤ ∫ θ, P n θ * Real.posLog ‖An n θ‖⁻¹ ∂μ :=
        integral_nonneg fun θ => mul_nonneg (hP0 n θ) Real.posLog_nonneg
      linarith
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hGnn) hmeasG]
    exact ENNReal.toReal_le_of_le_ofReal hnn ((lintegral_mono_ae hlim).trans (hbound ε hε))
  have := le_of_forall_pos_le_add (a := L + ∫ θ, poissonKernel z θ *
    Real.posLog ‖A.boundary θ‖⁻¹ ∂μ) (b := α) fun ε hε => by linarith [hβ ε hε]
  linarith

theorem eval_zero (A : HardyFn) : A.eval 0 = A.coeff 0 := by
  rw [eval, tsum_eq_single 0 fun k hk => by rw [zero_pow hk, mul_zero]]
  simp

theorem poissonKernel_zero (θ : ℝ) : poissonKernel 0 θ = 1 := by
  simp [poissonKernel, Hardy.norm_circlePoint]

theorem integrableOn_posLog_norm_boundary (A : HardyFn) :
    IntegrableOn (fun θ => Real.posLog ‖A.boundary θ‖) (Ioc (-π) π) :=
  (A.memLp.integrable one_le_two).norm.mono'
    (Real.continuous_posLog.comp_aestronglyMeasurable A.memLp.aestronglyMeasurable.norm)
    (ae_of_all _ fun θ => by
      rw [Real.norm_eq_abs, abs_of_nonneg Real.posLog_nonneg]
      exact (Real.posLog_le_abs _).trans (abs_norm _).le)

/-- `A(z) / z^m ∈ H²` when `a_k = 0` for `k < m`: its coefficients are `a_{k+m}` and its boundary
function `e^{-imθ} A*(θ)` has the same modulus as `A*`. -/
theorem exists_shift (A : HardyFn) (m : ℕ) (hm : ∀ k < m, A.coeff k = 0) :
    ∃ B : HardyFn, B.coeff 0 = A.coeff m ∧ ∀ θ, ‖B.boundary θ‖ = ‖A.boundary θ‖ := by
  refine ⟨⟨fun k => A.coeff (k + m), fun θ => circlePoint (-(m * θ)) * A.boundary θ,
    (summable_nat_add_iff m).mpr A.summable_sq, fun θ => ?_, ?_, fun n => ?_⟩, by simp,
    fun θ => by rw [norm_mul, Hardy.norm_circlePoint, one_mul]⟩
  · simp only [circlePoint]
    rw [A.periodic θ]
    congr 1
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨-m, by push_cast; ring⟩
  · refine A.memLp.of_le (((by unfold circlePoint; fun_prop : Continuous fun θ : ℝ =>
      circlePoint (-(m * θ)))).aestronglyMeasurable.mul A.memLp.aestronglyMeasurable)
      (ae_of_all _ fun θ => ?_)
    rw [norm_mul, Hardy.norm_circlePoint, one_mul]
  · have h : fourierCoeffOn (neg_lt_self pi_pos)
        (fun θ => circlePoint (-(m * θ)) * A.boundary θ) n =
          fourierCoeffOn (neg_lt_self pi_pos) A.boundary (n + m) := by
      rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral]
      congr 1
      refine intervalIntegral.integral_congr fun θ _ => ?_
      simp only [smul_eq_mul, Hardy.fourier_neg_coe, circlePoint]
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [h, A.fourierCoeffOn_eq]
    split_ifs with h1 h2 h2
    · congr 3
      omega
    · rw [hm _ (by omega)]
      simp
    · omega
    · rfl

/-- `lower_bound.md` [E6]: if `A ≢ 0` then `log |A*| ∈ L¹`, in particular `A* ≠ 0` almost
everywhere. -/
theorem ae_boundary_ne_zero (A : HardyFn) (hA : ∃ k, A.coeff k ≠ 0) :
    IntegrableOn (fun θ => Real.log ‖A.boundary θ‖) (Ioc (-π) π) ∧
      ∀ᵐ θ ∂(volume.restrict (Ioc (-π) π)), A.boundary θ ≠ 0 := by
  classical
  have hm : ∀ k < Nat.find hA, A.coeff k = 0 := fun k hk => not_not.mp (Nat.find_min hA hk)
  obtain ⟨B, hB0, hBn⟩ := A.exists_shift (Nat.find hA) hm
  have hB0' : B.eval 0 ≠ 0 := by
    rw [eval_zero, hB0]
    exact_mod_cast Nat.find_spec hA
  obtain ⟨hne, hint, -⟩ := B.poisson_core (z := 0) (by simp) hB0'
  simp only [poissonKernel_zero, one_mul, hBn] at hint
  refine ⟨((A.integrableOn_posLog_norm_boundary.sub hint).congr (ae_of_all _ fun θ => ?_)), ?_⟩
  · simp only [Pi.sub_apply]
    rw [Real.posLog_sub_posLog_inv]
  · filter_upwards [hne] with θ hθ
    rwa [← norm_ne_zero_iff, ← hBn, norm_ne_zero_iff]

/-! ### The outer factor `(1 - z²)^{3/2}` -/

/-- `log |(1 - w²)(1 - w²)^{1/2}| = (3/2)(log |w - 1| + log |w + 1|)` for `w ≠ ±1`. -/
theorem log_norm_outer {w : ℂ} (hw : 1 - w ^ 2 ≠ 0) :
    Real.log ‖(1 - w ^ 2) * (1 - w ^ 2) ^ (1 / 2 : ℂ)‖ =
      3 / 2 * (Real.log ‖w - 1‖ + Real.log ‖w - (-1)‖) := by
  have h1 : w - 1 ≠ 0 := fun h => hw (by rw [sub_eq_zero.mp h]; ring)
  have h2 : w - (-1) ≠ 0 := fun h => hw (by rw [sub_eq_zero.mp h]; ring)
  have hn : ‖1 - w ^ 2‖ = ‖w - 1‖ * ‖w - (-1)‖ := by
    rw [← norm_mul, ← norm_neg]
    congr 1
    ring
  have hpos : 0 < ‖1 - w ^ 2‖ := norm_pos_iff.mpr hw
  rw [norm_mul, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_cpow_real,
    Real.log_mul hpos.ne' (Real.rpow_pos_of_pos hpos _).ne', Real.log_rpow hpos, hn,
    Real.log_mul (norm_ne_zero_iff.mpr h1) (norm_ne_zero_iff.mpr h2)]
  ring

/-- `1 - e^{2iθ}` lies in the slit plane for `θ ∈ (-π, π]` other than `0, π`. -/
theorem one_sub_circlePoint_sq_mem_slitPlane {θ : ℝ} (hθ : θ ∈ Ioc (-π) π) (h0 : θ ≠ 0)
    (hπ : θ ≠ π) : 1 - circlePoint θ ^ 2 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have hre : (1 - circlePoint θ ^ 2).re = 1 - Real.cos (2 * θ) := by
    rw [circlePoint, ← Complex.exp_nat_mul, Complex.sub_re, Complex.one_re,
      show ((2 : ℕ) : ℂ) * (θ * Complex.I) = ((2 * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  rw [hre]
  have hcos : Real.cos (2 * θ) ≠ 1 := fun h => by
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp h
    have h1 : (n : ℝ) * π = θ := by linarith
    have hn1 : (-1 : ℝ) < n := by nlinarith [pi_pos, hθ.1]
    have hn2 : (n : ℝ) ≤ 1 := by nlinarith [pi_pos, hθ.2]
    have hn1' : -1 < n := by exact_mod_cast hn1
    have hn2' : n ≤ 1 := by exact_mod_cast hn2
    interval_cases n
    · simp at h1
      exact h0 h1.symm
    · simp at h1
      exact hπ h1.symm
  linarith [lt_of_le_of_ne (Real.cos_le_one (2 * θ)) hcos]

/-- The Poisson integral of `log |e^{iθ} - u|` for `|u| = 1`. -/
theorem poisson_log_norm_sub {w u : ℂ} (hw : ‖w‖ < 1) (hu : ‖u‖ = 1) :
    IntegrableOn (fun θ => poissonKernel w θ * Real.log ‖circlePoint θ - u‖) (Ioc (-π) π) ∧
      ∫ θ in Ioc (-π) π, poissonKernel w θ * Real.log ‖circlePoint θ - u‖ =
        2 * π * Real.log ‖w - u‖ := by
  have hw' : w ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hw
  have hfun : (fun θ => (_root_.poissonKernel 0 w • fun ζ => Real.log ‖ζ - u‖) (circlePoint θ)) =
      fun θ => poissonKernel w θ * Real.log ‖circlePoint θ - u‖ := by
    funext θ
    simp only [Pi.smul_apply', smul_eq_mul]
    rw [poissonKernel_eq_root]
  have hint := HardyFn.intervalIntegrable_of_circleIntegrable
    ((circleIntegrable_log_norm_sub_const (a := u) 1).continuousOn_smul
      (Hardy.continuousOn_poissonKernel_sphere hw'))
  rw [hfun] at hint
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le (neg_le_self pi_pos.le)).mp hint, ?_⟩
  have h := HardyFn.circleAverage_poisson_eq_integral w (fun ζ => Real.log ‖ζ - u‖)
  rw [Hardy.circleAverage_poisson_log_norm_sub_of_norm_eq_one hu hw',
    intervalIntegral.integral_of_le (neg_le_self pi_pos.le)] at h
  rw [h]
  field_simp

/-- If `A(z) B(z) = g(z)` on the disc and `g` is continuous at almost every point of the circle,
then `A* B* = g(e^{iθ})` almost everywhere. -/
theorem ae_boundary_mul_eq (A B : HardyFn) {g : ℂ → ℂ}
    (hAB : ∀ z : ℂ, ‖z‖ < 1 → A.eval z * B.eval z = g z)
    (hg : ∀ᵐ θ ∂(volume.restrict (Ioc (-π) π)), ContinuousAt g (circlePoint θ)) :
    ∀ᵐ θ ∂(volume.restrict (Ioc (-π) π)),
      A.boundary θ * B.boundary θ = g (circlePoint θ) := by
  obtain ⟨s, hs, hsl, haeA⟩ := A.exists_seq_tendsto_ae_dilate (r₀ := 0) one_pos
  have hmB : TendstoInMeasure (volume.restrict (Ioc (-π) π))
      (fun n θ => B.eval (s n * circlePoint θ)) atTop B.boundary :=
    fun ε hε => (B.tendstoInMeasure_dilate ε hε).comp hsl
  obtain ⟨ns, hns, haeB⟩ := hmB.exists_seq_tendsto_ae
  filter_upwards [haeA, haeB, hg] with θ hA hB hgθ
  have h1 := (hA.comp hns.tendsto_atTop).mul hB
  have hs1 : Tendsto (fun i => (s (ns i) : ℂ) * circlePoint θ) atTop (𝓝 (circlePoint θ)) := by
    have h := ((Complex.continuous_ofReal.tendsto 1).comp
      ((hsl.comp hns.tendsto_atTop).mono_right nhdsWithin_le_nhds)).mul_const (circlePoint θ)
    rw [Complex.ofReal_one, one_mul] at h
    exact h
  refine tendsto_nhds_unique (h1.congr fun i => hAB _ ?_) (hgθ.tendsto.comp hs1)
  rw [norm_mul, Hardy.norm_circlePoint, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (hs (ns i)).2.1]
  exact (hs (ns i)).2.2

end HardyFn

/-- The sub-mean-value inequality behind Lemma 7.2 of `lower_bound.md`: for `A ∈ H²` with
`log |A*| ∈ L¹` and `|z| < 1` with `A(z) ≠ 0`, `log |A(z)| ≤ (2π)⁻¹ ∫ P(z, θ) log |A*(θ)| dθ`.
(At a zero of `A` the left side would be the junk value `log 0 = 0`.) The paper uses the
canonical factorization [E7]; this inequality, applied to both factors of
`A B = (1 - z²)^{3/2}`, replaces it (see `HardyFn.log_norm_eval_eq_poisson`). -/
theorem HardyFn.log_norm_eval_le_poisson (A : HardyFn)
    (hlog : IntegrableOn (fun θ => Real.log ‖A.boundary θ‖) (Ioc (-π) π)) {z : ℂ}
    (hz : ‖z‖ < 1) (hAz : A.eval z ≠ 0) :
    Real.log ‖A.eval z‖ ≤
      (2 * π)⁻¹ * ∫ θ in (-π)..π, poissonKernel z θ * Real.log ‖A.boundary θ‖ := by
  -- `log |A*| ∈ L¹` is not needed: `poisson_core` proves the integrability it uses
  have _ := hlog
  obtain ⟨-, hint, hle⟩ := A.poisson_core hz hAz
  have hpos : IntegrableOn (fun θ => poissonKernel z θ * Real.posLog ‖A.boundary θ‖)
      (Ioc (-π) π) :=
    A.integrableOn_posLog_norm_boundary.bdd_mul
      (HardyFn.continuous_poissonKernel hz).aestronglyMeasurable
      (Eventually.of_forall fun θ => by
        have h := HardyFn.poissonKernel_bounds le_rfl hz θ
        rw [Real.norm_eq_abs, abs_of_nonneg
          ((div_nonneg (by linarith [norm_nonneg z]) (by linarith [norm_nonneg z])).trans h.1)]
        exact h.2)
  rw [← integral_sub hpos hint] at hle
  have hfun : (fun θ => poissonKernel z θ * Real.posLog ‖A.boundary θ‖ -
      poissonKernel z θ * Real.posLog ‖A.boundary θ‖⁻¹) =
        fun θ => poissonKernel z θ * Real.log ‖A.boundary θ‖ := by
    funext θ
    rw [← mul_sub, Real.posLog_sub_posLog_inv]
  rw [hfun] at hle
  rw [intervalIntegral.integral_of_le (neg_le_self pi_pos.le), le_inv_mul_iff₀ (by positivity)]
  exact hle

/-- `lower_bound.md`, Lemma 7.2(1) (steps 1–2): if `A, B ∈ H²` and `A(z) B(z) = (1 - z²)^{3/2}`
on the disc, then `A` is outer: `log |A(z)| = P[log |A*|](z)`. The function `(1 - z²)^{3/2}` is
outer, so equality holds for the product, while `log |A| ≤ P[log |A*|]` and
`log |B| ≤ P[log |B*|]`. -/
theorem HardyFn.log_norm_eval_eq_poisson (A B : HardyFn)
    (hAB : ∀ z : ℂ, ‖z‖ < 1 → A.eval z * B.eval z = (1 - z ^ 2) * (1 - z ^ 2) ^ (1 / 2 : ℂ))
    {z : ℂ} (hz : ‖z‖ < 1) :
    Real.log ‖A.eval z‖ =
      (2 * π)⁻¹ * ∫ θ in (-π)..π, poissonKernel z θ * Real.log ‖A.boundary θ‖ := by
  have hO0 : ∀ w : ℂ, ‖w‖ < 1 → 1 - w ^ 2 ≠ 0 := fun w hw h => by
    have h1 : ‖w ^ 2‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
    rw [norm_pow] at h1
    nlinarith [norm_nonneg w]
  have hOne : ∀ w : ℂ, ‖w‖ < 1 → (1 - w ^ 2) * (1 - w ^ 2) ^ (1 / 2 : ℂ) ≠ 0 := fun w hw =>
    mul_ne_zero (hO0 w hw) (by rw [Ne, Complex.cpow_eq_zero_iff]; tauto)
  have hA0 : ∀ w : ℂ, ‖w‖ < 1 → A.eval w ≠ 0 := fun w hw h =>
    hOne w hw (by rw [← hAB w hw, h, zero_mul])
  have hB0 : ∀ w : ℂ, ‖w‖ < 1 → B.eval w ≠ 0 := fun w hw h =>
    hOne w hw (by rw [← hAB w hw, h, mul_zero])
  have hc : ∀ C : HardyFn, C.eval 0 ≠ 0 → ∃ k, C.coeff k ≠ 0 := fun C hC =>
    ⟨0, fun h => hC (by rw [C.eval_zero, h, Complex.ofReal_zero])⟩
  obtain ⟨hlogA, hneA⟩ := A.ae_boundary_ne_zero (hc A (hA0 0 (by simp)))
  obtain ⟨hlogB, hneB⟩ := B.ae_boundary_ne_zero (hc B (hB0 0 (by simp)))
  have hleA := A.log_norm_eval_le_poisson hlogA hz (hA0 z hz)
  have hleB := B.log_norm_eval_le_poisson hlogB hz (hB0 z hz)
  rw [intervalIntegral.integral_of_le (neg_le_self pi_pos.le)] at hleA hleB ⊢
  -- almost every `θ` avoids `0` and `π`
  have hnot : ∀ x : ℝ, ∀ᵐ θ ∂(volume.restrict (Ioc (-π) π)), θ ≠ x := fun x =>
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (Real.volume_singleton (a := x)))
  have hmem : ∀ᵐ θ ∂(volume.restrict (Ioc (-π) π)), θ ∈ Ioc (-π) π :=
    ae_restrict_mem measurableSet_Ioc
  have hprod := HardyFn.ae_boundary_mul_eq A B
      (g := fun w => (1 - w ^ 2) * (1 - w ^ 2) ^ (1 / 2 : ℂ)) hAB (by
    filter_upwards [hmem, hnot 0, hnot π] with θ hθ h0 hπ
    exact (continuousAt_const.sub (continuousAt_id.pow 2)).mul
      ((continuousAt_const.sub (continuousAt_id.pow 2)).cpow continuousAt_const
        (HardyFn.one_sub_circlePoint_sq_mem_slitPlane hθ h0 hπ)))
  -- integrability
  have hK : ∀ θ, ‖poissonKernel z θ‖ ≤ (1 + ‖z‖) / (1 - ‖z‖) := fun θ => by
    have h := HardyFn.poissonKernel_bounds le_rfl hz θ
    rw [Real.norm_eq_abs, abs_of_nonneg
      ((div_nonneg (by linarith [norm_nonneg z]) (by linarith [norm_nonneg z])).trans h.1)]
    exact h.2
  have hPint : ∀ f : ℝ → ℝ, IntegrableOn f (Ioc (-π) π) →
      IntegrableOn (fun θ => poissonKernel z θ * f θ) (Ioc (-π) π) := fun f hf =>
    hf.bdd_mul (HardyFn.continuous_poissonKernel hz).aestronglyMeasurable
      (Eventually.of_forall hK)
  obtain ⟨hi1, hv1⟩ := HardyFn.poisson_log_norm_sub hz (u := 1) norm_one
  obtain ⟨hi2, hv2⟩ := HardyFn.poisson_log_norm_sub hz (u := -1) (by simp)
  -- `∫ P log |A*| + ∫ P log |B*| = ∫ P log |O*| = 2π log |O(z)|`
  have hsum : (∫ θ in Ioc (-π) π, poissonKernel z θ * Real.log ‖A.boundary θ‖) +
      ∫ θ in Ioc (-π) π, poissonKernel z θ * Real.log ‖B.boundary θ‖ =
        2 * π * (Real.log ‖A.eval z‖ + Real.log ‖B.eval z‖) := by
    rw [← integral_add (hPint _ hlogA) (hPint _ hlogB)]
    have hcongr : ∫ θ in Ioc (-π) π, (poissonKernel z θ * Real.log ‖A.boundary θ‖ +
          poissonKernel z θ * Real.log ‖B.boundary θ‖) =
        ∫ θ in Ioc (-π) π, (3 / 2 * (poissonKernel z θ * Real.log ‖circlePoint θ - 1‖) +
          3 / 2 * (poissonKernel z θ * Real.log ‖circlePoint θ - (-1)‖)) := by
      refine integral_congr_ae ?_
      filter_upwards [hmem, hnot 0, hnot π, hneA, hneB, hprod] with θ hθ h0 hπ hA hB hp
      have hs := HardyFn.one_sub_circlePoint_sq_mem_slitPlane hθ h0 hπ
      rw [← mul_add, ← Real.log_mul (norm_ne_zero_iff.mpr hA) (norm_ne_zero_iff.mpr hB),
        ← norm_mul, hp, HardyFn.log_norm_outer (Complex.slitPlane_ne_zero hs)]
      ring
    rw [hcongr, integral_add (hi1.const_mul _) (hi2.const_mul _), integral_const_mul,
      integral_const_mul, hv1, hv2, ← Real.log_mul (norm_ne_zero_iff.mpr (hA0 z hz))
        (norm_ne_zero_iff.mpr (hB0 z hz)), ← norm_mul, hAB z hz,
      HardyFn.log_norm_outer (hO0 z hz)]
    ring
  have h2π : 0 < 2 * π := by positivity
  have hfin : (2 * π)⁻¹ * (∫ θ in Ioc (-π) π, poissonKernel z θ * Real.log ‖A.boundary θ‖) +
      (2 * π)⁻¹ * ∫ θ in Ioc (-π) π, poissonKernel z θ * Real.log ‖B.boundary θ‖ =
        Real.log ‖A.eval z‖ + Real.log ‖B.eval z‖ := by
    rw [← mul_add, hsum, ← mul_assoc, inv_mul_cancel₀ h2π.ne', one_mul]
  linarith

/-- `lower_bound.md` [E8], in the form used in Lemma 11.1: if `A, B ∈ H²` and the product
`A* B*` of the boundary functions is square integrable, then the product `AB` is in `H²`: there
is a `HardyFn` whose coefficients are the Cauchy product of the coefficients and whose boundary
function is `A* B*`. -/
theorem HardyFn.exists_mul (A B : HardyFn)
    (h : MemLp (fun θ => A.boundary θ * B.boundary θ) 2 (volume.restrict (Ioc (-π) π))) :
    ∃ C : HardyFn,
      (∀ k, C.coeff k = ∑ p ∈ Finset.range (k + 1), A.coeff p * B.coeff (k - p)) ∧
      ∀ᵐ θ ∂(volume.restrict (Ioc (-π) π)), C.boundary θ = A.boundary θ * B.boundary θ := by
  set c : ℕ → ℝ := fun k => ∑ p ∈ Finset.range (k + 1), A.coeff p * B.coeff (k - p) with hc
  have hfc : ∀ n : ℤ, fourierCoeffOn (neg_lt_self pi_pos)
      (fun θ => A.boundary θ * B.boundary θ) n = if 0 ≤ n then ((c n.toNat : ℝ) : ℂ) else 0 := by
    intro n
    have h := Hardy.hasSum_fourierCoeffOn_mul A.memLp B.memLp n
    simp_rw [A.fourierCoeffOn_eq, B.fourierCoeffOn_eq] at h
    rw [← h.tsum_eq]
    split_ifs with hn
    · lift n to ℕ using hn
      set s := (Finset.range (n + 1)).image fun p : ℕ => ((n - p : ℕ) : ℤ)
      rw [tsum_eq_sum (s := s) fun m hm => by
        by_cases h0 : 0 ≤ m
        · by_cases h1 : 0 ≤ (n : ℤ) - m
          · exfalso
            refine hm (Finset.mem_image.mpr ⟨n - m.toNat, Finset.mem_range.mpr (by omega), ?_⟩)
            omega
          · simp only [h1, ↓reduceIte, zero_mul]
        · simp only [h0, ↓reduceIte, mul_zero]]
      rw [Finset.sum_image fun p hp q hq hpq => by
        simp only [Finset.coe_range, Set.mem_Iio] at hp hq
        omega]
      simp only [hc, Int.toNat_natCast]
      push_cast
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mem_range] at hp
      simp only [show 0 ≤ (n : ℤ) - ((n - p : ℕ) : ℤ) by omega, show (0 : ℤ) ≤ ((n - p : ℕ) : ℤ)
        by omega, ↓reduceIte, show ((n : ℤ) - ((n - p : ℕ) : ℤ)).toNat = p by omega]
    · refine (tsum_congr fun m => ?_).trans tsum_zero
      by_cases h0 : 0 ≤ m
      · simp only [show ¬0 ≤ n - m by omega, ↓reduceIte, zero_mul]
      · simp only [h0, ↓reduceIte, mul_zero]
  have hsum := Hardy.hasSum_sq_of_fourierCoeffOn (b := fun k => ((c k : ℝ) : ℂ)) h hfc
  refine ⟨⟨c, fun θ => A.boundary θ * B.boundary θ,
    hsum.summable.congr fun k => by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs],
    fun θ => by simp only [A.periodic θ, B.periodic θ], h, hfc⟩, fun k => rfl,
    ae_of_all _ fun θ => rfl⟩

/-- Weak sequential compactness in `ℓ²` (`lower_bound.md`, Lemma 5.2(1)): a sequence of real
sequences with `∑_j c_k(j)² ≤ M` has a subsequence converging coefficientwise to a sequence `a`
with `∑ a_j² ≤ M`. -/
theorem exists_subseq_tendsto_coeff {c : ℕ → ℕ → ℝ} {M : ℝ}
    (hc : ∀ k, Summable (fun j => c k j ^ 2) ∧ ∑' j, c k j ^ 2 ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ a : ℕ → ℝ, Summable (fun j => a j ^ 2) ∧
      ∑' j, a j ^ 2 ≤ M ∧ ∀ j, Tendsto (fun k => c (φ k) j) atTop (𝓝 (a j)) := by
  have hb : ∀ k, c k ∈ Set.pi univ fun _ : ℕ => Icc (-√M) √M := fun k =>
    Set.mem_univ_pi.mpr fun j =>
      abs_le.mp ((Hardy.abs_le_sqrt_tsum_sq (hc k).1 j).trans (Real.sqrt_le_sqrt (hc k).2))
  obtain ⟨a, -, φ, hφ, hlim⟩ := (isCompact_univ_pi fun _ => isCompact_Icc).tendsto_subseq hb
  have hj : ∀ j, Tendsto (fun k => c (φ k) j) atTop (𝓝 (a j)) := fun j =>
    ((continuous_apply j).tendsto a).comp hlim
  have hN : ∀ N, ∑ j ∈ Finset.range N, a j ^ 2 ≤ M := fun N =>
    le_of_tendsto' (tendsto_finsetSum _ fun j _ => (hj j).pow 2) fun k =>
      ((hc (φ k)).1.sum_le_tsum _ fun j _ => sq_nonneg _).trans (hc (φ k)).2
  exact ⟨φ, hφ, a, summable_of_sum_range_le (fun j => sq_nonneg _) hN,
    Real.tsum_le_of_sum_range_le (fun j => sq_nonneg _) hN, hj⟩

/-- `lower_bound.md`, Lemma 5.2(2): coefficientwise convergence of `ℓ²`-bounded coefficient
sequences gives locally uniform convergence of the power series on the disc, by the bound
`|f(z)| ≤ ‖f‖_{H²} (1 - |z|²)^{-1/2}`. -/
theorem tendstoLocallyUniformlyOn_of_tendsto_coeff {c : ℕ → ℕ → ℝ} {a : ℕ → ℝ} {M : ℝ}
    (hc : ∀ k, Summable (fun j => c k j ^ 2) ∧ ∑' j, c k j ^ 2 ≤ M)
    (ha : ∀ j, Tendsto (fun k => c k j) atTop (𝓝 (a j))) :
    TendstoLocallyUniformlyOn (fun k (z : ℂ) => ∑' j, ((c k j : ℝ) : ℂ) * z ^ j)
      (fun z => ∑' j, ((a j : ℝ) : ℂ) * z ^ j) atTop (Metric.ball 0 1) := by
  have hcb : ∀ k j, |c k j| ≤ √M := fun k j =>
    (Hardy.abs_le_sqrt_tsum_sq (hc k).1 j).trans (Real.sqrt_le_sqrt (hc k).2)
  have hab : ∀ j, |a j| ≤ √M := fun j =>
    le_of_tendsto' ((ha j).abs) fun k => hcb k j
  refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun x hx => ?_
  rw [mem_ball_zero_iff] at hx
  set r := (‖x‖ + 1) / 2 with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by linarith
  refine ⟨Metric.ball 0 r, mem_nhdsWithin_of_mem_nhds
    (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by linarith))), ?_⟩
  have hgeo := summable_geometric_of_lt_one hr0 hr1
  -- `s_k = ∑ |c_k j - a_j| r^j → 0` by dominated convergence
  have hs : Tendsto (fun k => ∑' j, |c k j - a j| * r ^ j) atTop (𝓝 0) := by
    have := tendsto_tsum_of_dominated_convergence (f := fun k j => |c k j - a j| * r ^ j)
      (g := fun _ => (0 : ℝ)) (hgeo.mul_left (2 * √M))
      (fun j => by
        simpa using (((ha j).const_sub (a j)).abs.mul_const (r ^ j)).congr fun k => by
          rw [abs_sub_comm])
      (Eventually.of_forall fun k j => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_assoc, two_mul, ← add_mul]
        exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add (hcb k j) (hab j)))
          (by positivity))
    simpa using this
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(tendsto_order.mp hs).2 ε hε] with k hk w hw
  rw [mem_ball_zero_iff] at hw
  have hw1 : ‖w‖ < 1 := hw.trans hr1
  have hsum : ∀ b : ℕ → ℝ, (∀ j, |b j| ≤ √M) → Summable fun j => ((b j : ℝ) : ℂ) * w ^ j :=
    fun b hb => Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (norm_nonneg w) hw1).mul_left √M) fun j => by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hb j) (by positivity)
  have hterm : ∀ j, ‖((a j : ℝ) : ℂ) * w ^ j - ((c k j : ℝ) : ℂ) * w ^ j‖ ≤
      |c k j - a j| * r ^ j := fun j => by
    rw [← sub_mul, norm_mul, norm_pow, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_sub_comm]
    gcongr
  have hdiff : Summable fun j => |c k j - a j| * r ^ j :=
    Summable.of_nonneg_of_le (fun j => by positivity)
      (fun j => mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add (hcb k j) (hab j)))
        (by positivity)) (hgeo.mul_left (√M + √M))
  rw [dist_eq_norm, ← (hsum a hab).tsum_sub (hsum (c k) (hcb k))]
  exact ((norm_tsum_le_tsum_norm
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hdiff)).trans
    (Summable.tsum_le_tsum hterm
      (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hdiff) hdiff)).trans_lt hk

/-- Hurwitz's theorem (`lower_bound.md` [E5]) on the disc: a locally uniform limit of zero-free
holomorphic functions that does not vanish at `0` is zero-free. -/
theorem ne_zero_of_tendstoLocallyUniformlyOn {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hf : ∀ k, DifferentiableOn ℂ (f k) (Metric.ball 0 1))
    (hf0 : ∀ k, ∀ z ∈ Metric.ball (0 : ℂ) 1, f k z ≠ 0)
    (hfg : TendstoLocallyUniformlyOn f g atTop (Metric.ball 0 1)) (hg0 : g 0 ≠ 0) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, g z ≠ 0 := by
  have hg : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    hfg.differentiableOn (Eventually.of_forall hf) Metric.isOpen_ball
  have han : AnalyticOnNhd ℂ g (Metric.ball 0 1) := hg.analyticOnNhd Metric.isOpen_ball
  intro z₀ hz₀ hgz
  rcases (han z₀ hz₀).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact hg0 (han.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball 0 1).isPreconnected
      hz₀ h (Metric.mem_ball_self one_pos))
  -- a closed disc around `z₀` inside the unit disc on which `z₀` is the only zero of `g`
  obtain ⟨ε, hε, hεg⟩ := Metric.eventually_nhds_iff_ball.mp (eventually_nhdsWithin_iff.mp h)
  obtain ⟨ε', hε', hε'b⟩ := Metric.isOpen_ball.mem_nhds hz₀ |> Metric.mem_nhds_iff.mp
  set ρ := min ε ε' / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρε : ρ < ε := by have := min_le_left ε ε'; linarith
  have hρε' : ρ < ε' := by have := min_le_right ε ε'; linarith
  have hsub : Metric.closedBall z₀ ρ ⊆ Metric.ball 0 1 :=
    (Metric.closedBall_subset_ball hρε').trans hε'b
  have hsph : ∀ w ∈ Metric.sphere z₀ ρ, g w ≠ 0 := fun w hw =>
    hεg w (Metric.closedBall_subset_ball hρε (Metric.sphere_subset_closedBall hw))
      (fun hwz => by rw [Set.mem_singleton_iff.mp hwz] at hw; simp at hw; linarith)
  -- `δ = min |g|` on the circle `|w - z₀| = ρ`
  obtain ⟨w₀, hw₀, hmin⟩ := (isCompact_sphere z₀ ρ).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hρ0.le)
    (hg.continuousOn.mono (Metric.sphere_subset_closedBall.trans hsub)).norm
  set δ := ‖g w₀‖ with hδ
  have hδ0 : 0 < δ := norm_pos_iff.mpr (hsph w₀ hw₀)
  -- for large `k`, `|f_k - g| < δ/2` on the closed disc
  have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball).mp hfg _ hsub
    (isCompact_closedBall z₀ ρ)
  obtain ⟨k, hk⟩ := (Metric.tendstoUniformlyOn_iff.mp hunif (δ / 2) (by positivity)).exists
  have hfk0 : ‖f k z₀‖ < δ / 2 := by
    simpa [hgz, dist_eq_norm] using hk z₀ (Metric.mem_closedBall_self hρ0.le)
  -- the maximum modulus principle for `1 / f_k` gives `|f_k(z₀)| ≥ δ/2`
  have hdiff : DiffContOnCl ℂ (fun z => (f k z)⁻¹) (Metric.ball z₀ ρ) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball z₀ hρ0.ne']
    exact ((hf k).mono hsub).inv fun z hz => hf0 k z (hsub hz)
  have hle := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdiff
    (C := (δ / 2)⁻¹) (fun w hw => by
      rw [frontier_ball z₀ hρ0.ne'] at hw
      have hgw : δ ≤ ‖g w‖ := hmin hw
      have hkw : ‖g w - f k w‖ < δ / 2 := by
        simpa [dist_eq_norm] using hk w (Metric.sphere_subset_closedBall hw)
      have : δ / 2 ≤ ‖f k w‖ := by
        have := norm_sub_norm_le (g w) (g w - f k w)
        rw [sub_sub_cancel] at this
        linarith
      rw [norm_inv]
      exact inv_anti₀ (by positivity) this)
    (subset_closure (Metric.mem_ball_self hρ0))
  rw [norm_inv] at hle
  have hpos : 0 < ‖f k z₀‖ := norm_pos_iff.mpr (hf0 k z₀ hz₀)
  have := (inv_le_inv₀ hpos (by positivity)).mp hle
  linarith

/-- The pairing `∫_{-π}^{π} f Λg = 2π ∑_k |k| Re(f̂(k) conj(ĝ(k)))` of real functions on the
circle, where `Λ` multiplies `e^{ikθ}` by `|k|` and `f̂` is the Fourier coefficient on
`(-π, π]`. -/
noncomputable def lambdaPairing (f g : ℝ → ℝ) : ℝ :=
  2 * π * ∑' k : ℤ, |(k : ℝ)| *
    (fourierCoeffOn (neg_lt_self pi_pos) (fun θ => (f θ : ℂ)) k *
      (starRingEnd ℂ) (fourierCoeffOn (neg_lt_self pi_pos) (fun θ => (g θ : ℂ)) k)).re

end Erdos1131
