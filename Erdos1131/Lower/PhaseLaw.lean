module

public import Erdos1131.Lower.Extraction
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# The modulated weak limit and the phase law (lower bound, §6)

On `ℝ × (ℝ × ℝ × ℂ)`, with points `p = (θ, φ, t, η)`, let `μ_n = (sin θ dθ on (0, π)) ⊗ ν_n` and
`μ = (sin θ dθ) ⊗ ν`. By (P1) the residuals satisfy `n u_{n,i}(θ) = U_n(θ, φ_i, t_i, η_i)` with

    U_n = (t W_n(cos θ) + sin((θ + φ)/2) Im(e^{inθ} η̄ e^{i(θ-φ)/2})) / (cos θ - cos φ),

so `∫ U_n² dμ_n = n ∑ ‖u_{n,i}‖² ≤ 1600`. Testing against `e^{inθ} q` with `q` continuous and
compactly supported in `Ω = {θ, φ ∈ (0, π), θ ≠ φ}` gives the modulated weak limit
`∫ U_n e^{inθ} q dμ_n → ½ ∫ Z q dμ` (P2) with

    Z = (t F*(θ) + i sin((θ + φ)/2) η e^{-i(θ-φ)/2}) / (cos θ - cos φ),

lower semicontinuity `½ ∫_Ω |Z|² dμ ≤ 1600` (P3), and, by a Lebesgue-point argument, the phase law
`t F*(φ) = -i sin φ · η` for `ν`-a.e. `(φ, t, η)` (P4).

(P2) uses dominated convergence of the angle slices and the modulated weak limit.
(P3) tests the residual energy against a cutoff of an `L²` approximation, then exhausts `Ω`.
-/

@[expose] public section

open Complex Filter MeasureTheory Metric Polynomial Real Set Topology
open scoped ENNReal NNReal

namespace Erdos1131

/-! ### Helpers: points of the circle and node angles -/

namespace PhaseLaw

theorem circlePoint_add (a b : ℝ) : circlePoint (a + b) = circlePoint a * circlePoint b := by
  simp only [circlePoint, ← Complex.exp_add]
  push_cast
  ring_nf

theorem circlePoint_pow (θ : ℝ) (p : ℕ) : circlePoint θ ^ p = circlePoint (p * θ) := by
  simp only [circlePoint, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

theorem conj_circlePoint (θ : ℝ) : (starRingEnd ℂ) (circlePoint θ) = circlePoint (-θ) := by
  simp only [circlePoint, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring_nf

theorem ofReal_mul_circlePoint_im (r θ : ℝ) :
    ((r : ℂ) * circlePoint θ).im = r * Real.sin θ := by
  simp [circlePoint, Complex.exp_ofReal_mul_I_im]

theorem norm_circlePoint (θ : ℝ) : ‖circlePoint θ‖ = 1 := by
  simp [circlePoint, Complex.norm_exp_ofReal_mul_I]

/-- `sin((n + 1/2)(θ - φ)) = Im(e^{inθ} conj(e^{inφ}) e^{i(θ-φ)/2})`. -/
theorem im_circlePoint_mul_conj_mul (n : ℕ) (θ φ : ℝ) :
    (circlePoint (n * θ) * (starRingEnd ℂ) (circlePoint (n * φ)) *
      circlePoint ((θ - φ) / 2)).im = Real.sin ((n + 1 / 2) * (θ - φ)) := by
  rw [conj_circlePoint, ← circlePoint_add, ← circlePoint_add, circlePoint,
    Complex.exp_ofReal_mul_I_im]
  ring_nf

theorem circlePoint_eq_cos_add_sin (x : ℝ) :
    circlePoint x = (Real.cos x : ℂ) + (Real.sin x : ℂ) * I := by
  rw [circlePoint, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- (5.1): `(1 - e^{2iφ})^{1/2} = √(2 sin φ) e^{i(φ/2 - π/4)}` for `φ ∈ (0, π)`. -/
theorem sqrtOneSubSq_circlePoint {φ : ℝ} (hφ : φ ∈ Ioo 0 π) :
    sqrtOneSubSq (circlePoint φ) = (√(2 * Real.sin φ) : ℂ) * circlePoint (φ / 2 - π / 4) := by
  have hs : 0 < 2 * Real.sin φ := by linarith [Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2]
  have h1 : 1 - circlePoint φ ^ 2 =
      Complex.exp ((Real.log (2 * Real.sin φ) : ℂ) + (φ - π / 2 : ℝ) * I) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hs, circlePoint_pow,
      ← circlePoint]
    rw [circlePoint_eq_cos_add_sin, circlePoint_eq_cos_add_sin, Real.cos_sub_pi_div_two,
      Real.sin_sub_pi_div_two, Nat.cast_ofNat, Real.cos_two_mul, Real.sin_two_mul, Real.cos_sq']
    generalize Real.sin φ = a
    generalize Real.cos φ = b
    apply Complex.ext <;> simp [sq]
    ring
  unfold sqrtOneSubSq
  rw [h1, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _), Complex.log_exp]
  · rw [add_mul, Complex.exp_add, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hs,
      Complex.ofReal_exp, circlePoint]
    congr 2
    · push_cast; ring
    · push_cast; ring
  · simp; linarith [hφ.1, pi_pos]
  · simp; linarith [hφ.2, pi_pos]

theorem circlePoint_ne_zero (x : ℝ) : circlePoint x ≠ 0 := Complex.exp_ne_zero _

theorem I_mul_ofReal_mul_re (r : ℝ) (w : ℂ) : (I * (r : ℂ) * w).re = -(r * w.im) := by
  simp [Complex.mul_re, Complex.mul_im]

theorem aemeasurable_boundary_Icc (A : HardyFn) :
    AEMeasurable A.boundary (volume.restrict (Icc 0 π)) :=
  (A.memLp.aestronglyMeasurable.mono_measure (Measure.restrict_mono (fun φ (hφ : φ ∈ Icc 0 π) =>
    (⟨by linarith [hφ.1, pi_pos], hφ.2⟩ : φ ∈ Ioc (-π) π)) le_rfl)).aemeasurable

theorem cos_nodeAngle {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ nodeSets n) (i : Fin n) :
    Real.cos (nodeAngle x i) = x i :=
  Real.cos_arccos (hx.2 i).1 (hx.2 i).2

theorem nodeAngle_mem_Icc {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : nodeAngle x i ∈ Icc 0 π :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

/-- `1 - e^{2iφ} ≠ 0` for `φ ∈ (0, π)`. -/
theorem sqrtOneSubSq_circlePoint_ne_zero {φ : ℝ} (hφ : φ ∈ Ioo 0 π) :
    sqrtOneSubSq (circlePoint φ) ≠ 0 := by
  unfold sqrtOneSubSq
  rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]
  left
  rw [sub_eq_zero, eq_comm, circlePoint, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  rintro ⟨k, hk⟩
  have hk' : (2 * φ : ℝ) = k * (2 * π) := by
    have := congrArg Complex.im hk
    simpa using this
  have h1 : (0 : ℝ) < k := by
    by_contra hneg
    nlinarith [hφ.1, pi_pos, not_lt.mp hneg]
  have h2 : (k : ℝ) < 1 := by
    by_contra hneg
    nlinarith [hφ.2, pi_pos, not_lt.mp hneg]
  have : (0 : ℤ) < k := by exact_mod_cast h1
  have : k < (1 : ℤ) := by exact_mod_cast h2
  omega

end PhaseLaw

open PhaseLaw

/-- The measure `sin θ dθ` on `(0, π)`. -/
noncomputable def sinMeasure : Measure ℝ :=
  (volume.restrict (Ioo 0 π)).withDensity fun θ => ENNReal.ofReal (Real.sin θ)

/-- The open set `Ω = {(θ, φ, t, η) : θ, φ ∈ (0, π), θ ≠ φ}`. -/
def phaseDomain : Set (ℝ × ℝ × ℝ × ℂ) :=
  {p | p.1 ∈ Ioo 0 π ∧ p.2.1 ∈ Ioo 0 π ∧ p.1 ≠ p.2.1}

/-- The residual field `U_n(θ, φ, t, η)` of a node set of size `n`. -/
noncomputable def residualField {n : ℕ} (x : Fin n → ℝ) (p : ℝ × ℝ × ℝ × ℂ) : ℝ :=
  (p.2.2.1 * (nodeW x).eval (Real.cos p.1) + Real.sin ((p.1 + p.2.1) / 2) *
      (circlePoint (n * p.1) * (starRingEnd ℂ) p.2.2.2 * circlePoint ((p.1 - p.2.1) / 2)).im) /
    (Real.cos p.1 - Real.cos p.2.1)

/-- The limit field `Z(θ, φ, t, η)` of an envelope `A`. -/
noncomputable def residualLimit (A : HardyFn) (p : ℝ × ℝ × ℝ × ℂ) : ℂ :=
  (p.2.2.1 * A.envFb p.1 + I * Real.sin ((p.1 + p.2.1) / 2) * p.2.2.2 *
      circlePoint (-((p.1 - p.2.1) / 2))) /
    (Real.cos p.1 - Real.cos p.2.1)

/-! ### Helpers: the measures `sin θ dθ` and `μ_n`, and two uniformity estimates -/

namespace PhaseLaw

theorem sinMeasure_eq_withDensity_nnreal : sinMeasure =
    (volume.restrict (Ioo 0 π)).withDensity fun θ => ((Real.sin θ).toNNReal : ℝ≥0∞) := rfl

theorem measurable_sin_toNNReal : Measurable fun θ => (Real.sin θ).toNNReal :=
  Real.continuous_sin.measurable.real_toNNReal

theorem sin_toNNReal_ae_eq :
    ∀ᵐ θ ∂(volume.restrict (Ioo 0 π)), ((Real.sin θ).toNNReal : ℝ) = Real.sin θ := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  exact Real.coe_toNNReal _ (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le

theorem integral_sinMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → E) :
    ∫ θ, g θ ∂sinMeasure = ∫ θ in Ioo 0 π, Real.sin θ • g θ := by
  rw [sinMeasure_eq_withDensity_nnreal,
    integral_withDensity_eq_integral_smul measurable_sin_toNNReal]
  refine integral_congr_ae ?_
  filter_upwards [sin_toNNReal_ae_eq] with θ hθ
  rw [NNReal.smul_def, hθ]

theorem integrable_sinMeasure_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} :
    Integrable g sinMeasure ↔ IntegrableOn (fun θ => Real.sin θ • g θ) (Ioo 0 π) := by
  rw [sinMeasure_eq_withDensity_nnreal, integrable_withDensity_iff_integrable_smul
    measurable_sin_toNNReal]
  refine integrable_congr ?_
  filter_upwards [sin_toNNReal_ae_eq] with θ hθ
  rw [NNReal.smul_def, hθ]

instance : IsFiniteMeasure sinMeasure := by
  refine ⟨?_⟩
  rw [sinMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  refine (setLIntegral_mono_ae (g := fun _ => 1) measurable_const.aemeasurable ?_).trans_lt ?_
  · exact Filter.Eventually.of_forall fun θ _ => ENNReal.ofReal_le_one.mpr (Real.sin_le_one θ)
  · simp

/-- Integrals against `μ_n = (sin θ dθ) ⊗ ν_n` are averages over the atoms of `ν_n`. -/
theorem integral_sinMeasure_prod_empiricalLaw {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) {f : ℝ × ℝ × ℝ × ℂ → E}
    (hf : ∀ i, Integrable (fun θ => f (θ, nodePoint x i)) sinMeasure) :
    Integrable f (sinMeasure.prod (empiricalLaw x)) ∧
      ∫ p, f p ∂(sinMeasure.prod (empiricalLaw x)) =
        (n : ℝ)⁻¹ • ∑ i, ∫ θ, f (θ, nodePoint x i) ∂sinMeasure := by
  have hmeas : sinMeasure.prod (empiricalLaw x) =
      (n : ℝ≥0∞)⁻¹ • ∑ i, sinMeasure.map (fun θ => (θ, nodePoint x i)) := by
    rw [empiricalLaw, Measure.prod_smul_right, ← Measure.sum_fintype, Measure.prod_sum_right,
      Measure.sum_fintype]
    simp only [Measure.prod_dirac]
  have hemb : ∀ i, MeasurableEmbedding fun θ : ℝ => (θ, nodePoint x i) :=
    fun i => measurableEmbedding_prod_mk_right _
  have hint : ∀ i, Integrable f (sinMeasure.map fun θ => (θ, nodePoint x i)) := fun i =>
    ((hemb i).integrable_map_iff).mpr (hf i)
  rw [hmeas]
  refine ⟨(integrable_finsetSum_measure.mpr fun i _ => hint i).smul_measure (by simp; omega), ?_⟩
  rw [integral_smul_measure, integral_finsetSum_measure fun i _ => hint i]
  simp only [(hemb _).integral_map, ENNReal.toReal_inv, ENNReal.toReal_natCast]
theorem ae_ne_restrict (φ : ℝ) (s : Set ℝ) : ∀ᵐ θ ∂(volume.restrict s), θ ≠ φ :=
  ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (measure_singleton φ))

/-- On `(0, π)` off the node angle, `U_n(θ, φ_i, t_i, η_i) = n u_{n,i}(θ)` (P1). -/
theorem residualField_nodePoint {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : x ∈ nodeSets n)
    (i : Fin n) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) (hθi : θ ≠ nodeAngle x i) :
    residualField x (θ, nodePoint x i) = n * residual x i θ := by
  have hcos : Real.cos θ - Real.cos (nodeAngle x i) ≠ 0 := sub_ne_zero.mpr fun h =>
    hθi (injOn_cos ⟨hθ.1.le, hθ.2.le⟩ (nodeAngle_mem_Icc x i) h)
  unfold residualField
  simp only [nodePoint, nodePhase]
  rw [im_circlePoint_mul_conj_mul, div_eq_iff hcos, ← mul_sub_mul_residual hn hx,
    cos_nodeAngle hx]
  ring

theorem abs_integral_sub_le_dist {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] (f g : BoundedContinuousFunction Y ℝ) :
    |∫ y, f y ∂μ - ∫ y, g y ∂μ| ≤ dist f g := by
  rw [← integral_sub (f.integrable μ) (g.integrable μ)]
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ y, |f y - g y| ∂μ ≤ ∫ _y, dist f g ∂μ :=
        integral_mono ((f - g).integrable μ).abs (integrable_const _) fun y =>
          (Real.dist_eq _ _) ▸ BoundedContinuousFunction.dist_coe_le_dist y
    _ = dist f g := by simp


/-- The shift trick behind the Riemann–Lebesgue lemma: shifting by `h = π/N` flips the sign of
`e^{iNθ}`, so `2 ∫_0^π g e^{iNθ}` is at most `π sup |g(θ) - g(θ + h)| + 2 h sup |g|`. -/
theorem norm_integral_mul_circlePoint_le {g : ℝ → ℂ} (hg : Continuous g) {N : ℕ} (hN : 0 < N)
    {M η : ℝ} (hM : ∀ θ, ‖g θ‖ ≤ M) (hη : ∀ θ, ‖g θ - g (θ + π / N)‖ ≤ η) :
    ‖∫ θ in (0 : ℝ)..π, g θ * circlePoint (N * θ)‖ ≤ (π * η + 2 * (π / N) * M) / 2 := by
  obtain ⟨h, hh⟩ : ∃ h, h = π / N := ⟨_, rfl⟩
  rw [← hh] at hη ⊢
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hh0 : 0 ≤ h := hh ▸ by positivity
  have hce : Continuous fun θ : ℝ => circlePoint (N * θ) := by
    unfold circlePoint
    fun_prop
  have hcont : Continuous fun θ => g θ * circlePoint (N * θ) := by fun_prop
  have hii : ∀ a b : ℝ, IntervalIntegrable (fun θ => g θ * circlePoint (N * θ)) volume a b :=
    fun a b => hcont.intervalIntegrable a b
  -- `J = ∫_h^{π+h} g e = -∫_0^π g(θ + h) e`
  have hshift : ∫ θ in (0 : ℝ)..π, g (θ + h) * circlePoint (N * θ) =
      -∫ θ in h..π + h, g θ * circlePoint (N * θ) := by
    have e := intervalIntegral.integral_comp_add_right
      (fun θ => g θ * circlePoint (N * θ)) h (a := 0) (b := π)
    rw [zero_add] at e
    rw [← e, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [show (N : ℝ) * (θ + h) = N * θ + π by rw [hh]; field_simp, circlePoint_add]
    rw [show circlePoint π = -1 by simp [circlePoint, Complex.exp_pi_mul_I]]
    ring
  -- `I - J = ∫_0^h g e - ∫_π^{π+h} g e`
  have hdiff : (∫ θ in (0 : ℝ)..π, g θ * circlePoint (N * θ)) -
      ∫ θ in h..π + h, g θ * circlePoint (N * θ) =
      (∫ θ in (0 : ℝ)..h, g θ * circlePoint (N * θ)) -
        ∫ θ in π..π + h, g θ * circlePoint (N * θ) := by
    have e1 := intervalIntegral.integral_add_adjacent_intervals (hii 0 h) (hii h π)
    have e2 := intervalIntegral.integral_add_adjacent_intervals (hii h π) (hii π (π + h))
    linear_combination e2 - e1
  have hbd : ∀ a b : ℝ, ‖∫ θ in a..b, g θ * circlePoint (N * θ)‖ ≤ M * |b - a| :=
    fun a b => intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => by
      rw [norm_mul, norm_circlePoint, mul_one]; exact hM θ
  have hmain : ‖∫ θ in (0 : ℝ)..π, (g θ - g (θ + h)) * circlePoint (N * θ)‖ ≤ η * |π - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => by
      rw [norm_mul, norm_circlePoint, mul_one]; exact hη θ
  have h2 : 2 * ∫ θ in (0 : ℝ)..π, g θ * circlePoint (N * θ) =
      (∫ θ in (0 : ℝ)..π, (g θ - g (θ + h)) * circlePoint (N * θ)) +
        ((∫ θ in (0 : ℝ)..h, g θ * circlePoint (N * θ)) -
          ∫ θ in π..π + h, g θ * circlePoint (N * θ)) := by
    have hsplit : ∫ θ in (0 : ℝ)..π, (g θ - g (θ + h)) * circlePoint (N * θ) =
        (∫ θ in (0 : ℝ)..π, g θ * circlePoint (N * θ)) -
          ∫ θ in (0 : ℝ)..π, g (θ + h) * circlePoint (N * θ) := by
      rw [← intervalIntegral.integral_sub (hii 0 π)
        ((by fun_prop : Continuous fun θ => g (θ + h) * circlePoint (N * θ)).intervalIntegrable
          _ _)]
      congr 1
      ext θ
      ring
    rw [hsplit, hshift, ← hdiff]
    ring
  have := congrArg norm h2
  rw [norm_mul, Complex.norm_two] at this
  have e1 := hbd 0 h
  have e2 := hbd π (π + h)
  rw [sub_zero, abs_of_nonneg hh0] at e1
  rw [add_sub_cancel_left, abs_of_nonneg hh0] at e2
  rw [sub_zero, abs_of_pos pi_pos] at hmain
  have := this ▸ (norm_add_le _ _).trans (add_le_add hmain (norm_sub_le _ _))
  linarith

theorem sinMeasure_ac : sinMeasure ≪ volume.restrict (Ioo 0 π) :=
  withDensity_absolutelyContinuous _ _

theorem ae_sinMeasure_mem : ∀ᵐ θ ∂sinMeasure, θ ∈ Ioo 0 π :=
  sinMeasure_ac.ae_le (ae_restrict_mem measurableSet_Ioo)

theorem measurable_sqrtOneSubSq_circlePoint : Measurable fun θ => sqrtOneSubSq (circlePoint θ) := by
  unfold sqrtOneSubSq circlePoint
  fun_prop

theorem aemeasurable_envFb (A : HardyFn) : AEMeasurable A.envFb sinMeasure := by
  have hb : AEMeasurable A.boundary (volume.restrict (Ioo 0 π)) :=
    (A.memLp.aestronglyMeasurable.mono_measure (Measure.restrict_mono (fun φ (hφ : φ ∈ Ioo 0 π) =>
      (⟨by linarith [hφ.1, pi_pos], hφ.2.le⟩ : φ ∈ Ioc (-π) π)) le_rfl)).aemeasurable
  exact (hb.mono_ac sinMeasure_ac).div measurable_sqrtOneSubSq_circlePoint.aemeasurable

theorem measurableSet_phaseDomain : MeasurableSet phaseDomain := by
  unfold phaseDomain
  refine (measurable_fst measurableSet_Ioo).inter
    ((measurable_snd.fst measurableSet_Ioo).inter ?_)
  exact (measurableSet_eq_fun measurable_fst measurable_snd.fst).compl

theorem ofReal_integral_le_lintegral {s : Set ℝ} {g : ℝ → ℝ} (hg : IntegrableOn g s) :
    ENNReal.ofReal (∫ θ in s, g θ) ≤ ∫⁻ θ in s, ENNReal.ofReal (g θ) := by
  calc ENNReal.ofReal (∫ θ in s, g θ) ≤ ENNReal.ofReal (∫ θ in s, max (g θ) 0) :=
        ENNReal.ofReal_le_ofReal (integral_mono hg (hg.sup (integrableOn_zero)) fun θ =>
          le_max_left _ _)
    _ = ∫⁻ θ in s, ENNReal.ofReal (max (g θ) 0) :=
        ofReal_integral_eq_lintegral_ofReal (hg.sup integrableOn_zero)
          (Eventually.of_forall fun θ => le_max_right _ _)
    _ = ∫⁻ θ in s, ENNReal.ofReal (g θ) := by
        congr 1; ext θ; rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]

/-- The Lebesgue-point step of Proposition 6.7: if `N = t g + h` with `g` integrable, `h`
continuous and `φ` a Lebesgue point of `g`, and `∫ |N(θ)|² / (θ - φ)² dθ < ∞`, then
`N(φ) = 0`. -/
theorem eq_zero_of_lintegral_lt_top {g h : ℝ → ℂ} (hg : Integrable g) (hh : Continuous h)
    (t : ℝ) {φ : ℝ}
    (hleb : Tendsto (fun r => ⨍ y in closedBall φ r, ‖g y - g φ‖) (𝓝[>] 0) (𝓝 0))
    {ρ : ℝ} (hρ : 0 < ρ) {W : ℝ → ℝ≥0∞}
    (hW : ∀ θ ∈ closedBall φ ρ, θ ≠ φ →
      ENNReal.ofReal (‖t * g θ + h θ‖ ^ 2 / (θ - φ) ^ 2) ≤ W θ)
    (hfin : ∫⁻ θ, W θ ≠ ⊤) : t * g φ + h φ = 0 := by
  by_contra hne
  set N : ℝ → ℂ := fun θ => t * g θ + h θ with hN
  set c := ‖N φ‖ with hc
  have hc0 : 0 < c := norm_pos_iff.mpr hne
  set M := (∫⁻ θ, W θ).toReal with hM
  -- choose a small radius
  have e1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ⨍ y in closedBall φ r, ‖g y - g φ‖ ≤ c / (8 * (|t| + 1)) :=
    hleb.eventually (Iic_mem_nhds (by positivity))
  obtain ⟨δ, hδ, hδh⟩ := Metric.continuousAt_iff.mp hh.continuousAt (c / 8) (by positivity)
  have e2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < δ := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr using hr.2
  have e3 : ∀ᶠ r in 𝓝[>] (0 : ℝ), c ^ 2 / (M + 1) > r := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < c ^ 2 / (M + 1) by
      have : 0 ≤ M := ENNReal.toReal_nonneg; positivity)] with r hr using hr.2
  have e4 : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  have e5 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < ρ := by
    filter_upwards [Ioo_mem_nhdsGT hρ] with r hr using hr.2
  obtain ⟨r, hr1, hr2, hr3, hr0, hr5⟩ := (e1.and (e2.and (e3.and (e4.and e5)))).exists
  set B := closedBall φ r with hB
  have hvolB : volume.real B = 2 * r := by
    rw [measureReal_def, hB, Real.volume_closedBall, ENNReal.toReal_ofReal (by positivity)]
  have hBfin : volume B ≠ ⊤ := by rw [hB, Real.volume_closedBall]; exact ENNReal.ofReal_ne_top
  have hgB : IntegrableOn g B := hg.integrableOn
  have hhB : IntegrableOn h B :=
    hh.continuousOn.integrableOn_compact (isCompact_closedBall φ r)
  have hNB : IntegrableOn N B := (hgB.const_mul (t : ℂ)).add hhB
  -- `∫_B |g - g φ| ≤ 2r c / (8 (|t| + 1))`
  have hg1 : ∫ y in B, ‖g y - g φ‖ ≤ 2 * r * (c / (8 * (|t| + 1))) := by
    rw [setAverage_eq, hvolB, smul_eq_mul, inv_mul_le_iff₀ (by positivity)] at hr1
    exact hr1
  have hh1 : ∫ y in B, ‖h y - h φ‖ ≤ 2 * r * (c / 8) := by
    have := norm_setIntegral_le_of_norm_le_const (C := c / 8) (s := B)
      (f := fun y => ‖h y - h φ‖) (by rw [hB, Real.volume_closedBall]; exact ENNReal.ofReal_lt_top)
      fun y hy => by
        rw [norm_norm, ← dist_eq_norm]
        exact (hδh (lt_of_le_of_lt (mem_closedBall.mp hy) hr2)).le
    rw [hvolB] at this
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun y => norm_nonneg _)] at this
    linarith
  have hgd : IntegrableOn (fun y => ‖g y - g φ‖) B := (hgB.sub (integrableOn_const hBfin)).norm
  have hhd : IntegrableOn (fun y => ‖h y - h φ‖) B := (hhB.sub (integrableOn_const hBfin)).norm
  -- `∫_B |N - N φ| ≤ r c / 2`
  have hNd : ∫ y in B, ‖N y - N φ‖ ≤ r * c / 2 := by
    have hle : ∫ y in B, ‖N y - N φ‖ ≤ ∫ y in B, (|t| * ‖g y - g φ‖ + ‖h y - h φ‖) := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun y => norm_nonneg _)
        ((hgd.const_mul |t|).add hhd) (Eventually.of_forall fun y => ?_)
      calc ‖N y - N φ‖ = ‖(t : ℂ) * (g y - g φ) + (h y - h φ)‖ := by rw [hN]; ring_nf
        _ ≤ |t| * ‖g y - g φ‖ + ‖h y - h φ‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [integral_add (hgd.const_mul |t|) hhd, integral_const_mul] at hle
    have ht1 : |t| * (2 * r * (c / (8 * (|t| + 1)))) ≤ 2 * r * (c / 8) := by
      have : |t| / (|t| + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      have e : |t| * (2 * r * (c / (8 * (|t| + 1)))) = 2 * r * (c / 8) * (|t| / (|t| + 1)) := by
        field_simp
      rw [e]
      exact mul_le_of_le_one_right (by positivity) this
    nlinarith [mul_le_mul_of_nonneg_left hg1 (abs_nonneg t)]
  -- `∫_B |N| ≥ 3 r c / 2`
  have hcB : IntegrableOn (fun _ => c) B := integrableOn_const hBfin
  have hNdi : IntegrableOn (fun y => ‖N y - N φ‖) B := (hNB.sub (integrableOn_const hBfin)).norm
  have hNl : 3 * r * c / 2 ≤ ∫ y in B, ‖N y‖ := by
    have hle : ∫ y in B, (c - ‖N y - N φ‖) ≤ ∫ y in B, ‖N y‖ :=
      integral_mono (hcB.sub hNdi) hNB.norm fun y => by
          have := norm_sub_norm_le (N φ) (N y)
          rw [norm_sub_rev] at this
          simp only [hc]
          linarith
    rw [integral_sub hcB hNdi, setIntegral_const, hvolB, smul_eq_mul] at hle
    linarith
  -- the lower bound `∫ W ≥ c² / r`
  have hlow : ENNReal.ofReal (c ^ 2 / r) ≤ ∫⁻ θ, W θ := by
    have hc2B : IntegrableOn (fun _ => c ^ 2) B := integrableOn_const hBfin
    have hint : IntegrableOn (fun θ => (2 * c * ‖N θ‖ - c ^ 2) / r ^ 2) B :=
      ((hNB.norm.const_mul (2 * c)).sub hc2B).div_const _
    calc ENNReal.ofReal (c ^ 2 / r)
        ≤ ENNReal.ofReal (∫ θ in B, (2 * c * ‖N θ‖ - c ^ 2) / r ^ 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [integral_div, integral_sub (hNB.norm.const_mul (2 * c)) hc2B,
            integral_const_mul, setIntegral_const, hvolB, smul_eq_mul, le_div_iff₀ (by positivity)]
          have e : c ^ 2 / r * r ^ 2 = c ^ 2 * r := by field_simp
          have := mul_le_mul_of_nonneg_left hNl (by positivity : (0 : ℝ) ≤ 2 * c)
          nlinarith
      _ ≤ ∫⁻ θ in B, ENNReal.ofReal ((2 * c * ‖N θ‖ - c ^ 2) / r ^ 2) :=
          ofReal_integral_le_lintegral hint
      _ ≤ ∫⁻ θ in B, W θ := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_closedBall,
            ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (measure_singleton φ))]
            with θ hθ hθφ
          refine le_trans (ENNReal.ofReal_le_ofReal ?_)
            (hW θ (closedBall_subset_closedBall hr5.le hθ) hθφ)
          have hd : 0 < (θ - φ) ^ 2 := by
            have : θ - φ ≠ 0 := sub_ne_zero.mpr hθφ
            positivity
          have hdr : (θ - φ) ^ 2 ≤ r ^ 2 := by
            have := mem_closedBall.mp hθ
            rw [Real.dist_eq] at this
            nlinarith [abs_nonneg (θ - φ), sq_abs (θ - φ)]
          calc (2 * c * ‖N θ‖ - c ^ 2) / r ^ 2 ≤ ‖N θ‖ ^ 2 / r ^ 2 := by
                gcongr
                nlinarith [sq_nonneg (‖N θ‖ - c)]
            _ ≤ ‖N θ‖ ^ 2 / (θ - φ) ^ 2 := by gcongr
      _ ≤ ∫⁻ θ, W θ := setLIntegral_le_lintegral _ _
  have := ENNReal.toReal_mono hfin hlow
  rw [ENNReal.toReal_ofReal (by positivity), ← hM] at this
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  rw [gt_iff_lt, lt_div_iff₀ (by positivity)] at hr3
  rw [div_le_iff₀ hr0] at this
  nlinarith

end PhaseLaw

/-- `lower_bound.md`, Lemma 6.1 (uniform weak convergence): if `∫ f dμ_k → ∫ f dμ` for every
bounded continuous `f`, the convergence is uniform over a compact family of bounded continuous
functions. -/
theorem tendsto_integral_uniformly {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μs : ℕ → Measure Y} {μ' : Measure Y} [∀ k, IsProbabilityMeasure (μs k)]
    [IsProbabilityMeasure μ']
    (h : ∀ f : BoundedContinuousFunction Y ℝ,
      Tendsto (fun k => ∫ y, f y ∂(μs k)) atTop (𝓝 (∫ y, f y ∂μ')))
    {K : Set (BoundedContinuousFunction Y ℝ)} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ f ∈ K, |∫ y, f y ∂(μs k) - ∫ y, f y ∂μ'| ≤ ε := by
  obtain ⟨t, -, htf, hKt⟩ := finite_cover_balls_of_compact hK (by positivity : 0 < ε / 3)
  have hev : ∀ᶠ k in atTop, ∀ g ∈ t, |∫ y, g y ∂(μs k) - ∫ y, g y ∂μ'| ≤ ε / 3 :=
    (htf.eventually_all).mpr fun g _ => by
      have := (h g).sub_const (∫ y, g y ∂μ')
      rw [sub_self] at this
      have := this.abs
      rw [abs_zero] at this
      exact this.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < ε / 3))
  filter_upwards [hev] with k hk f hf
  obtain ⟨g, hg, hfg⟩ := Set.mem_iUnion₂.mp (hKt hf)
  have h1 := abs_integral_sub_le_dist (μs k) f g
  have h2 := abs_integral_sub_le_dist μ' f g
  have h3 := hk g hg
  rw [Metric.mem_ball] at hfg
  calc |∫ y, f y ∂(μs k) - ∫ y, f y ∂μ'|
      ≤ |∫ y, f y ∂(μs k) - ∫ y, g y ∂(μs k)| + |∫ y, g y ∂(μs k) - ∫ y, g y ∂μ'| +
          |∫ y, f y ∂μ' - ∫ y, g y ∂μ'| := by
        have := abs_sub_le (∫ y, f y ∂(μs k)) (∫ y, g y ∂(μs k)) (∫ y, f y ∂μ')
        have := abs_sub_le (∫ y, g y ∂(μs k)) (∫ y, g y ∂μ') (∫ y, f y ∂μ')
        rw [abs_sub_comm (∫ y, g y ∂μ')] at this
        linarith
    _ ≤ ε := by linarith

/-- `lower_bound.md`, Lemma 6.2 with Corollary 6.3 (uniform Riemann–Lebesgue): for `k`
continuous with compact support on `ℝ × (ℝ × ℝ × ℂ)`, `∫_0^π k(θ, ω) e^{iNθ} dθ → 0` uniformly
in `ω` as `N → ∞`. -/
theorem tendsto_integral_mul_circlePoint_uniformly {k : ℝ × ℝ × ℝ × ℂ → ℂ} (hk : Continuous k)
    (hks : HasCompactSupport k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ ω : ℝ × ℝ × ℂ,
      ‖∫ θ in (0 : ℝ)..π, k (θ, ω) * circlePoint (N * θ)‖ ≤ ε := by
  obtain ⟨M, hM⟩ := hk.bounded_above_of_compact_support hks
  have huc := hks.uniformContinuous_of_continuous hk
  obtain ⟨δ, hδ, hδk⟩ := Metric.uniformContinuous_iff.mp huc (ε / π) (by positivity)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  -- `π/N < δ` and `2 (π/N) M ≤ ε` for large `N`
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (π / δ + 2 * π * M / ε)
  filter_upwards [eventually_ge_atTop (N₀ + 1)] with N hN ω
  have hN' : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNbig : π / δ + 2 * π * M / ε < N := hN₀.trans_le (by exact_mod_cast (show N₀ ≤ N by omega))
  have hsmall : π / N < δ := by
    rw [div_lt_iff₀ hN']
    have : π / δ < N := by
      linarith [div_nonneg (mul_nonneg (mul_nonneg zero_le_two pi_pos.le) hM0) hε.le]
    rw [div_lt_iff₀ hδ] at this; linarith
  have hsmall2 : 2 * (π / N) * M ≤ ε := by
    have : 2 * π * M / ε ≤ N := by linarith [div_nonneg pi_pos.le hδ.le]
    rw [div_le_iff₀ hε] at this
    rw [mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ hN']; linarith
  have hb := norm_integral_mul_circlePoint_le (g := fun θ => k (θ, ω))
    (hk.comp (Continuous.prodMk_left ω)) (show 0 < N by omega) (fun θ => hM _)
    (η := ε / π) (fun θ => by
      rw [← dist_eq_norm]
      refine (hδk ?_).le
      rw [Prod.dist_eq, Real.dist_eq, dist_self]
      simp only [sub_add_cancel_left, abs_neg]
      rw [abs_of_pos (by positivity), max_eq_left (by positivity)]
      exact hsmall)
  calc _ ≤ (π * (ε / π) + 2 * (π / N) * M) / 2 := hb
    _ ≤ ε := by rw [mul_div_cancel₀ _ pi_pos.ne']; linarith

/-- `lower_bound.md`, §6.2: `∫ U_n² dμ_n = n ∑_i ‖u_{n,i}‖² ≤ C₀ = 1600`. -/
theorem integral_residualField_sq_le {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ} (hx : x ∈ nodeSets n)
    (hI : lagrangeIntegral x ≤ 2) :
    Integrable (fun p => residualField x p ^ 2) (sinMeasure.prod (empiricalLaw x)) ∧
      ∫ p, residualField x p ^ 2 ∂(sinMeasure.prod (empiricalLaw x)) ≤ 1600 := by
  have hn1 : 1 ≤ n := by omega
  have hae : ∀ i, (fun θ => Real.sin θ • residualField x (θ, nodePoint x i) ^ 2) =ᵐ[
      volume.restrict (Ioo 0 π)] fun θ => (n : ℝ) ^ 2 * (residual x i θ ^ 2 * Real.sin θ) := by
    intro i
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_ne_restrict (nodeAngle x i) _]
      with θ hθ hθi
    rw [residualField_nodePoint hn1 hx i hθ hθi, smul_eq_mul]
    ring
  have hcont : ∀ i, Continuous fun θ => (n : ℝ) ^ 2 * (residual x i θ ^ 2 * Real.sin θ) := by
    intro i
    unfold residual
    have := continuous_dirichlet n
    fun_prop
  have hint : ∀ i, Integrable (fun θ => residualField x (θ, nodePoint x i) ^ 2) sinMeasure :=
    fun i => integrable_sinMeasure_iff.mpr <|
      (((hcont i).integrableOn_Icc).mono_set Ioo_subset_Icc_self).congr (hae i).symm
  obtain ⟨h1, h2⟩ := integral_sinMeasure_prod_empiricalLaw hn1 x
    (f := fun p => residualField x p ^ 2)
    hint
  refine ⟨h1, ?_⟩
  rw [h2]
  have hi : ∀ i, ∫ θ, residualField x (θ, nodePoint x i) ^ 2 ∂sinMeasure =
      (n : ℝ) ^ 2 * angleSqNorm (residual x i) := by
    intro i
    rw [integral_sinMeasure, integral_congr_ae (hae i), integral_const_mul, angleSqNorm,
      intervalIntegral.integral_of_le pi_pos.le, integral_Ioc_eq_integral_Ioo]
  simp only [hi, smul_eq_mul, ← Finset.mul_sum]
  have := residual_energy_le hn hx hI
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
  calc (n : ℝ)⁻¹ * ((n : ℝ) ^ 2 * ∑ i, angleSqNorm (residual x i))
      = n * ∑ i, angleSqNorm (residual x i) := by field_simp
    _ ≤ 1600 := this

namespace PhaseLaw

variable {S : NodeSeq} (L : LowerLimit S)

private theorem isProbabilityMeasure_nodes (j : ℕ) :
    IsProbabilityMeasure (empiricalLaw (L.nodes j)) :=
  (empiricalLaw_facts ((by decide : 1 ≤ 2).trans (S.two_le (L.sub j))) (L.nodes j)).1

/-- Convergence of the empirical laws extends to bounded continuous complex tests. -/
private theorem tendsto_integral_law_complex {g : ℝ × ℝ × ℂ → ℂ} (hg : Continuous g)
    (hB : ∃ C, ∀ ω, ‖g ω‖ ≤ C) :
    Tendsto (fun j => ∫ ω, g ω ∂empiricalLaw (L.nodes j)) atTop (𝓝 (∫ ω, g ω ∂L.ν)) := by
  obtain ⟨C, hC⟩ := hB
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hle (ω : ℝ × ℝ × ℂ) : ‖g ω‖ ≤ C * (1 + |ω.2.1|) := by
    calc ‖g ω‖ ≤ C := hC ω
      _ ≤ C * (1 + |ω.2.1|) := by nlinarith [abs_nonneg ω.2.1]
  have hr := L.tendsto_law (fun ω => (g ω).re) (continuous_re.comp hg)
    ⟨C, fun ω => (abs_re_le_norm _).trans (hle ω)⟩
  have hi := L.tendsto_law (fun ω => (g ω).im) (continuous_im.comp hg)
    ⟨C, fun ω => (abs_im_le_norm _).trans (hle ω)⟩
  have hgi (μ : Measure (ℝ × ℝ × ℂ)) [IsFiniteMeasure μ] : Integrable g μ :=
    Integrable.of_bound hg.aestronglyMeasurable C (Eventually.of_forall hC)
  have := L.isProbabilityMeasure
  have (j : ℕ) : IsProbabilityMeasure (empiricalLaw (L.nodes j)) :=
    isProbabilityMeasure_nodes L j
  change Tendsto (fun j => ∫ ω, (g ω).re ∂empiricalLaw (L.nodes j)) _ _ at hr
  change Tendsto (fun j => ∫ ω, (g ω).im ∂empiricalLaw (L.nodes j)) _ _ at hi
  have h := (continuous_ofReal.continuousAt.tendsto.comp hr).add
    ((continuous_ofReal.continuousAt.tendsto.comp hi).mul_const I)
  have heq (μ : Measure (ℝ × ℝ × ℂ)) [IsFiniteMeasure μ] :
      ((∫ ω, (g ω).re ∂μ : ℝ) : ℂ) + (∫ ω, (g ω).im ∂μ) * I =
        ∫ ω, g ω ∂μ :=
    integral_re_add_im (hgi μ)
  simpa only [Function.comp_apply, heq] using h

/-- A continuous compactly supported test on the product can be integrated in the angle first. -/
private theorem tendsto_integral_compact {k : ℝ × ℝ × ℝ × ℂ → ℂ} (hk : Continuous k)
    (hkc : HasCompactSupport k) :
    Tendsto (fun j => ∫ p, k p ∂(sinMeasure.prod (empiricalLaw (L.nodes j)))) atTop
      (𝓝 (∫ p, k p ∂(sinMeasure.prod L.ν))) := by
  obtain ⟨M, hM⟩ := hk.bounded_above_of_compact_support hkc
  let g (ω : ℝ × ℝ × ℂ) := ∫ θ, k (θ, ω) ∂sinMeasure
  have hg : Continuous g := by
    rw [← continuousOn_univ]
    apply continuousOn_integral_of_compact_support (k := Prod.fst '' tsupport k)
      (hkc.isCompact.image continuous_fst)
    · exact (hk.comp (continuous_snd.prodMk continuous_fst)).continuousOn
    · intro ω θ _ hθ
      exact image_eq_zero_of_notMem_tsupport (fun h => hθ ⟨(θ, ω), h, rfl⟩)
  have h := tendsto_integral_law_complex L hg
    ⟨M * (sinMeasure Set.univ).toReal, fun ω =>
      norm_integral_le_of_norm_le_const (Eventually.of_forall fun θ => hM (θ, ω))⟩
  have hint (μ : Measure (ℝ × ℝ × ℂ)) [IsFiniteMeasure μ] : Integrable k (sinMeasure.prod μ) :=
    hk.integrable_of_hasCompactSupport hkc
  have := L.isProbabilityMeasure
  have (j : ℕ) : IsProbabilityMeasure (empiricalLaw (L.nodes j)) :=
    isProbabilityMeasure_nodes L j
  simpa only [integral_prod_symm k (hint _), g] using h

/-- The uniform oscillatory estimate also holds after averaging against the empirical laws. -/
private theorem tendsto_integral_oscillatory {k : ℝ × ℝ × ℝ × ℂ → ℂ} (hk : Continuous k)
    (hkc : HasCompactSupport k) :
    Tendsto (fun j => ∫ p, k p * circlePoint (2 * (L.size j : ℝ) * p.1)
        ∂(sinMeasure.prod (empiricalLaw (L.nodes j)))) atTop (𝓝 0) := by
  have hsize : Tendsto (fun j => 2 * L.size j) atTop atTop :=
    (strictMono_nat_of_lt_succ fun n => by omega :
      StrictMono (fun n : ℕ => 2 * n)).tendsto_atTop.comp
      (S.mono.tendsto_atTop.comp L.sub_mono.tendsto_atTop)
  let k' (p : ℝ × ℝ × ℝ × ℂ) := (Real.sin p.1 : ℂ) * k p
  have hk' : Continuous k' :=
    (continuous_ofReal.comp (Real.continuous_sin.comp continuous_fst)).mul hk
  have hkc' : HasCompactSupport k' := hkc.mul_left
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hsize.eventually (tendsto_integral_mul_circlePoint_uniformly hk' hkc'
    (half_pos hε))] with j hj
  have : IsProbabilityMeasure (empiricalLaw (L.nodes j)) :=
    isProbabilityMeasure_nodes L j
  let f (p : ℝ × ℝ × ℝ × ℂ) := k p * circlePoint (2 * (L.size j : ℝ) * p.1)
  have hf : Continuous f := hk.mul (by unfold circlePoint; fun_prop)
  have hfi := hf.integrable_of_hasCompactSupport (μ := sinMeasure.prod (empiricalLaw (L.nodes j)))
    (hkc.mul_right : HasCompactSupport f)
  change dist (∫ p, f p ∂(sinMeasure.prod (empiricalLaw (L.nodes j)))) 0 < ε
  rw [dist_zero_right, integral_prod_symm f hfi]
  refine (norm_integral_le_of_norm_le_const (C := ε / 2)
    (Eventually.of_forall fun ω => ?_)).trans_lt (by
    simp only [probReal_univ, mul_one]; linarith)
  rw [integral_sinMeasure, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le pi_pos.le]
  simpa only [f, k', Nat.cast_mul, Nat.cast_ofNat, smul_eq_mul, Complex.real_smul,
    mul_assoc] using hj ω


private theorem continuous_div_cos_sub {q : ℝ × ℝ × ℝ × ℂ → ℂ}
    (hq : Continuous q) (hqΩ : tsupport q ⊆ phaseDomain) :
    Continuous fun p => q p / ((Real.cos p.1 - Real.cos p.2.1 : ℝ) : ℂ) := by
  have hd : Continuous fun p : ℝ × ℝ × ℝ × ℂ =>
      ((Real.cos p.1 - Real.cos p.2.1 : ℝ) : ℂ) := by fun_prop
  refine continuous_iff_continuousAt.mpr fun p => ?_
  by_cases hp : p ∈ tsupport q
  · obtain ⟨hθ, hφ, hne⟩ := hqΩ hp
    have hd₀ : Real.cos p.1 - Real.cos p.2.1 ≠ 0 := sub_ne_zero.mpr fun h =>
      hne (injOn_cos ⟨hθ.1.le, hθ.2.le⟩ ⟨hφ.1.le, hφ.2.le⟩ h)
    exact hq.continuousAt.div hd.continuousAt (by exact_mod_cast hd₀)
  · refine (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq ?_
    have hopen : IsOpen (tsupport q)ᶜ := isClosed_closure.isOpen_compl
    filter_upwards [hopen.mem_nhds hp] with y hy
    simp [image_eq_zero_of_notMem_tsupport (show y ∉ tsupport q from hy)]

private theorem hasCompactSupport_div_cos_sub {q : ℝ × ℝ × ℝ × ℂ → ℂ}
    (hqs : HasCompactSupport q) :
    HasCompactSupport fun p => q p / ((Real.cos p.1 - Real.cos p.2.1 : ℝ) : ℂ) := by
  let invDenom (p : ℝ × ℝ × ℝ × ℂ) : ℂ :=
    (((Real.cos p.1 - Real.cos p.2.1 : ℝ) : ℂ))⁻¹
  simp_rw [div_eq_mul_inv]
  change HasCompactSupport (q * invDenom)
  exact hqs.mul_right

private theorem modulated_im_eq (x : ℝ) (z : ℂ) :
    ((circlePoint x * (starRingEnd ℂ) z).im : ℂ) * circlePoint x =
    I / 2 * z - I / 2 * (circlePoint (2 * x) * (starRingEnd ℂ) z) := by
  have him (w : ℂ) : (w.im : ℂ) = I / 2 * ((starRingEnd ℂ) w - w) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    ring
  have hunit : circlePoint (-x) * circlePoint x = 1 := by
    rw [← circlePoint_add, neg_add_cancel]
    simp [circlePoint]
  have hsq : circlePoint x * circlePoint x = circlePoint (2 * x) := by
    rw [← circlePoint_add, two_mul]
  rw [him, map_mul, conj_circlePoint, starRingEnd_self_apply]
  calc I / 2 * (circlePoint (-x) * z - circlePoint x * (starRingEnd ℂ) z) * circlePoint x
      = I / 2 * (circlePoint (-x) * circlePoint x) * z -
          I / 2 * ((circlePoint x * circlePoint x) * (starRingEnd ℂ) z) := by ring
    _ = _ := by rw [hunit, hsq, mul_one]

private theorem integral_sinMeasure_eq_interval (f : ℝ → ℂ) :
    ∫ θ, f θ ∂sinMeasure = ∫ θ in (0 : ℝ)..π, f θ * Real.sin θ := by
  rw [integral_sinMeasure, intervalIntegral.integral_of_le pi_pos.le, integral_Ioc_eq_integral_Ioo]
  simp_rw [Complex.real_smul, mul_comm]

private theorem integral_prod_mul_slice {ν : Measure (ℝ × ℝ × ℂ)} [IsFiniteMeasure ν]
    {f : ℝ → ℂ} (hf : Integrable f sinMeasure) {k : ℝ × ℝ × ℝ × ℂ → ℂ} (hk : Continuous k)
    {C : ℝ} (hC : ∀ p, ‖k p‖ ≤ C) :
    (∫ p, f p.1 * k p ∂(sinMeasure.prod ν)) =
      ∫ θ, f θ * (∫ ω, k (θ, ω) ∂ν) ∂sinMeasure := by
  rw [integral_prod _ ((hf.comp_fst ν).mul_bdd hk.aestronglyMeasurable (ae_of_all _ hC))]
  simp_rw [integral_const_mul]

private theorem envFb_memLp_sinMeasure {S : NodeSeq} (L : LowerLimit S) :
    MemLp L.A.envFb 2 sinMeasure := by
  refine (memLp_two_iff_integrable_sq_norm (aemeasurable_envFb L.A).aestronglyMeasurable).mpr ?_
  refine integrable_sinMeasure_iff.mpr ?_
  simpa only [smul_eq_mul, mul_comm (Real.sin _)] using L.integrableOn_envFb_sq

/-- Test the modulated polynomial against a continuous compactly supported function
on the product. The slice averages converge in weighted L² by dominated convergence. -/
private theorem tendsto_modulated_compact_test {S : NodeSeq} (L : LowerLimit S)
    {k : ℝ × ℝ × ℝ × ℂ → ℂ} (hk : Continuous k) (hkc : HasCompactSupport k) :
    Tendsto (fun j => ∫ p,
        (circlePoint (L.size j * p.1) * (nodeW (L.nodes j)).eval (Real.cos p.1)) *
        k p ∂(sinMeasure.prod (empiricalLaw (L.nodes j)))) atTop
      (𝓝 ((1 / 2) * ∫ p, L.A.envFb p.1 * k p ∂(sinMeasure.prod L.ν))) := by
  let νn : ℕ → Measure (ℝ × ℝ × ℂ) := fun j => empiricalLaw (L.nodes j)
  have : ∀ j, IsProbabilityMeasure (νn j) := isProbabilityMeasure_nodes L
  have : IsProbabilityMeasure L.ν := L.isProbabilityMeasure
  let W : ℕ → ℝ → ℂ := fun j θ => circlePoint (L.size j * θ) *
    (nodeW (L.nodes j)).eval (Real.cos θ)
  let avg (ν : Measure (ℝ × ℝ × ℂ)) (θ : ℝ) : ℂ := ∫ ω, k (θ, ω) ∂ν
  obtain ⟨C, hC⟩ := hk.bounded_above_of_compact_support hkc
  have havg_cont (ν : Measure (ℝ × ℝ × ℂ)) [IsFiniteMeasure ν] : Continuous (avg ν) :=
    continuous_of_dominated (fun θ => (hk.comp (Continuous.prodMk_right θ)).aestronglyMeasurable)
      (fun θ => ae_of_all _ fun ω => hC (θ, ω)) (integrable_const C)
      (ae_of_all _ fun ω => hk.comp (Continuous.prodMk_left ω))
  have havg_bound (ν : Measure (ℝ × ℝ × ℂ)) [IsProbabilityMeasure ν] (θ : ℝ) :
      ‖avg ν θ‖ ≤ C := by
    simpa [avg, probReal_univ] using
      (norm_integral_le_of_norm_le_const (μ := ν) (ae_of_all ν fun ω => hC (θ, ω)))
  have havg_sq : IntegrableOn (fun θ => ‖avg L.ν θ‖ ^ 2 * Real.sin θ) (Ioo 0 π) :=
    (((havg_cont L.ν).norm.pow 2).mul Real.continuous_sin).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have havg_tendsto θ : Tendsto (fun j => avg (νn j) θ) atTop (𝓝 (avg L.ν θ)) :=
    tendsto_integral_law_complex L (hk.comp (Continuous.prodMk_right θ)) ⟨C, fun ω => hC (θ, ω)⟩
  let e (j : ℕ) (θ : ℝ) : ℂ := avg (νn j) θ - avg L.ν θ
  have he_cont j : Continuous (e j) := (havg_cont (νn j)).sub (havg_cont L.ν)
  have he_bound j θ : ‖e j θ‖ ≤ 2 * C := by
    have h := norm_sub_le (avg (νn j) θ) (avg L.ν θ)
    dsimp only [e]
    linarith [havg_bound (νn j) θ, havg_bound L.ν θ]
  have he_norm_sq : Tendsto (fun j => ∫ θ, ‖e j θ‖ ^ 2 ∂sinMeasure) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      (tendsto_integral_of_dominated_convergence (μ := sinMeasure)
        (F := fun j θ => ‖e j θ‖ ^ 2) (f := fun _ => (0 : ℝ))
        (fun _ => (2 * C) ^ 2) (fun j => ((he_cont j).norm.pow 2).aestronglyMeasurable)
        (integrable_const _) (fun j => ae_of_all _ fun θ => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (he_bound j θ) 2)
        (ae_of_all _ fun θ => by
          simpa only [e, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
            ((havg_tendsto θ).sub_const (avg L.ν θ)).norm.pow 2))
  have hW_cont j : Continuous (W j) := by
    dsimp [W, circlePoint]
    fun_prop
  have hW_norm j θ : ‖W j θ‖ ^ 2 = (nodeW (L.nodes j)).eval (Real.cos θ) ^ 2 := by
    simp [W, norm_circlePoint, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hW_sq j : Integrable (fun θ => ‖W j θ‖ ^ 2) sinMeasure := by
    refine integrable_sinMeasure_iff.mpr ?_
    exact (Real.continuous_sin.smul ((hW_cont j).norm.pow 2)).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hW_L2 j : MemLp (W j) 2 sinMeasure :=
    (memLp_two_iff_integrable_sq_norm (hW_cont j).aestronglyMeasurable).mpr (hW_sq j)
  have hW_bound j : ∫ θ, ‖W j θ‖ ^ 2 ∂sinMeasure ≤ 51216 := by
    rw [integral_sinMeasure]
    simp_rw [hW_norm, smul_eq_mul, mul_comm (Real.sin _)]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le pi_pos.le,
      ← integral_eq_integral_comp_cos (g := fun t => (nodeW (L.nodes j)).eval t ^ 2) (by fun_prop)]
    exact integral_nodeW_sq_le (S.two_le _) (S.mem _) (S.le_two _)
  have he_L2 j : MemLp (e j) 2 sinMeasure :=
    MemLp.of_bound (he_cont j).aestronglyMeasurable _ (ae_of_all _ (he_bound j))
  have herror : Tendsto (fun j => ∫ θ, W j θ * e j θ ∂sinMeasure) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (g := fun j => √51216 * √(∫ θ, ‖e j θ‖ ^ 2 ∂sinMeasure))
      (fun j => norm_nonneg _) (fun j => ?_) ?_
    · have hholder := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
        (f := W j) (g := e j) (by simpa using hW_L2 j) (by simpa using he_L2 j)
      simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hholder
      calc ‖∫ θ, W j θ * e j θ ∂sinMeasure‖
          ≤ ∫ θ, ‖W j θ‖ * ‖e j θ‖ ∂sinMeasure := by
            simpa only [norm_mul] using norm_integral_le_integral_norm (fun θ => W j θ * e j θ)
        _ ≤ √(∫ θ, ‖W j θ‖ ^ 2 ∂sinMeasure) * √(∫ θ, ‖e j θ‖ ^ 2 ∂sinMeasure) := hholder
        _ ≤ √51216 * √(∫ θ, ‖e j θ‖ ^ 2 ∂sinMeasure) :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hW_bound j)) (Real.sqrt_nonneg _)
    · simpa only [Real.sqrt_zero, mul_zero, Function.comp_apply] using
        ((Real.continuous_sqrt.tendsto 0).comp he_norm_sq).const_mul (√51216)
  have hfixed := L.tendsto_modulated (h := avg L.ν) (havg_cont L.ν).aestronglyMeasurable havg_sq
  have hfixed' : Tendsto (fun j => ∫ θ, W j θ * avg L.ν θ ∂sinMeasure) atTop
      (𝓝 ((1 / 2) * ∫ θ, L.A.envFb θ * avg L.ν θ ∂sinMeasure)) := by
    simpa only [integral_sinMeasure_eq_interval, W] using hfixed
  let hW_int j := (hW_L2 j).integrable one_le_two
  have havg_int (ν : Measure (ℝ × ℝ × ℂ)) [IsProbabilityMeasure ν] (j : ℕ) :
      Integrable (fun θ => W j θ * avg ν θ) sinMeasure :=
    (hW_int j).mul_bdd (havg_cont ν).aestronglyMeasurable (ae_of_all _ (havg_bound ν))
  have hsplit j : (∫ θ, W j θ * avg (νn j) θ ∂sinMeasure) =
      (∫ θ, W j θ * avg L.ν θ ∂sinMeasure) + ∫ θ, W j θ * e j θ ∂sinMeasure := by
    rw [show (fun θ => W j θ * e j θ) =
      (fun θ => W j θ * avg (νn j) θ - W j θ * avg L.ν θ) from funext fun θ => mul_sub ..,
      integral_sub (havg_int _ _) (havg_int _ _)]
    ring
  rw [show (fun j => ∫ p, W j p.1 * k p ∂(sinMeasure.prod (νn j))) =
      (fun j => ∫ θ, W j θ * avg (νn j) θ ∂sinMeasure) from
    funext fun j => integral_prod_mul_slice (hW_int j) hk hC,
    integral_prod_mul_slice ((envFb_memLp_sinMeasure L).integrable one_le_two) hk hC]
  simpa only [hsplit, add_zero] using hfixed'.add herror

end PhaseLaw

namespace LowerLimit

variable {S : NodeSeq} (L : LowerLimit S)

/-- A property of almost every angle in `(0, π)` holds for `ν`-almost every `(φ, t, η)`, since the
`φ`-marginal of `ν` is `dφ/π`. -/
theorem ae_of_ae_angle {p : ℝ → Prop} (h : ∀ᵐ φ ∂(volume.restrict (Ioo 0 π)), p φ) :
    ∀ᵐ ω ∂L.ν, p ω.1 := by
  refine ae_of_ae_map measurable_fst.aemeasurable ?_
  rw [L.map_fst, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  exact Measure.ae_smul_measure h _

/-- `F*(φ) ≠ 0` for almost every `φ ∈ (0, π)`. -/
theorem ae_envFb_ne_zero : ∀ᵐ φ ∂(volume.restrict (Ioo 0 π)), L.A.envFb φ ≠ 0 := by
  have h := ae_restrict_of_ae_restrict_of_subset
    (fun φ (hφ : φ ∈ Ioo 0 π) => (⟨by linarith [hφ.1, pi_pos], hφ.2.le⟩ : φ ∈ Ioc (-π) π))
    L.ae_boundary_ne_zero
  filter_upwards [h, ae_restrict_mem measurableSet_Ioo] with φ hb hφ
  exact div_ne_zero hb (sqrtOneSubSq_circlePoint_ne_zero hφ)

/-- `sin φ ≠ 0` for `ν`-almost every `(φ, t, η)`. -/
theorem ae_sin_ne_zero : ∀ᵐ ω ∂L.ν, Real.sin ω.1 ≠ 0 :=
  L.ae_of_ae_angle <| by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with φ hφ
    exact (Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2).ne'

/-- `lower_bound.md`, Lemma 6.4: `Z ∈ L²(K, μ)` for compact `K ⊆ Ω`, and `μ(Ωᶜ) = 0`. -/
theorem integrableOn_residualLimit_sq {K : Set (ℝ × ℝ × ℝ × ℂ)} (hK : IsCompact K)
    (hKΩ : K ⊆ phaseDomain) :
    IntegrableOn (fun p => ‖residualLimit L.A p‖ ^ 2) K (sinMeasure.prod L.ν) ∧
      sinMeasure.prod L.ν phaseDomainᶜ = 0 := by
  have := L.isProbabilityMeasure
  refine ⟨?_, ?_⟩
  · rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp
    -- `|cos θ - cos φ| ≥ c > 0` and `‖(t, η)‖ ≤ R` on `K`
    obtain ⟨p₀, hp₀K, hp₀⟩ := hK.exists_isMinOn hKne
      (f := fun p : ℝ × ℝ × ℝ × ℂ => |Real.cos p.1 - Real.cos p.2.1|) (by fun_prop)
    obtain ⟨c, hc⟩ : ∃ c, c = |Real.cos p₀.1 - Real.cos p₀.2.1| := ⟨_, rfl⟩
    have hc0 : 0 < c := by
      rw [hc]
      obtain ⟨h1, h2, h3⟩ := hKΩ hp₀K
      refine abs_pos.mpr (sub_ne_zero.mpr fun h => h3 ?_)
      exact injOn_cos ⟨h1.1.le, h1.2.le⟩ ⟨h2.1.le, h2.2.le⟩ h
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR p₀ hp₀K)
    have hFint : Integrable (fun θ => ‖L.A.envFb θ‖ ^ 2) sinMeasure := by
      refine integrable_sinMeasure_iff.mpr ?_
      refine L.integrableOn_envFb_sq.congr_fun (fun θ _ => ?_) measurableSet_Ioo
      rw [smul_eq_mul, mul_comm]
    have hg : Integrable (fun p : ℝ × ℝ × ℝ × ℂ =>
        2 * R ^ 2 * (‖L.A.envFb p.1‖ ^ 2 + 1) / c ^ 2) (sinMeasure.prod L.ν) :=
      (((hFint.add (integrable_const 1)).const_mul (2 * R ^ 2)).div_const (c ^ 2)).comp_fst L.ν
    refine Integrable.mono' hg.integrableOn ?_ ?_
    · refine (AEMeasurable.aestronglyMeasurable ?_).restrict
      refine AEMeasurable.pow_const (AEMeasurable.norm ?_) 2
      unfold residualLimit
      refine AEMeasurable.div (AEMeasurable.add ?_ ?_) ?_
      · exact (measurable_snd.snd.fst.complex_ofReal.aemeasurable).mul
          ((aemeasurable_envFb L.A).comp_fst)
      · unfold circlePoint; fun_prop
      · fun_prop
    · filter_upwards [ae_restrict_mem hK.measurableSet] with p hp
      obtain ⟨θ, φ, t, η⟩ := p
      have hp' := hR _ hp
      simp only [Prod.norm_def, max_le_iff, Real.norm_eq_abs] at hp'
      obtain ⟨-, -, ht, hη⟩ := hp'
      have hden : c ≤ |Real.cos θ - Real.cos φ| := by
        have h := isMinOn_iff.mp hp₀ _ hp
        rw [← hc] at h
        exact h
      have hnum : ‖(t : ℂ) * L.A.envFb θ + I * Real.sin ((θ + φ) / 2) * η *
          circlePoint (-((θ - φ) / 2))‖ ≤ R * (‖L.A.envFb θ‖ + 1) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_circlePoint, Complex.norm_I,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        have := Real.abs_sin_le_one ((θ + φ) / 2)
        have := abs_nonneg (Real.sin ((θ + φ) / 2))
        nlinarith [norm_nonneg (L.A.envFb θ), norm_nonneg η]
      have hZ : ‖residualLimit L.A (θ, φ, t, η)‖ ≤ R * (‖L.A.envFb θ‖ + 1) / c := by
        unfold residualLimit
        simp only
        rw [norm_div, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs]
        exact div_le_div₀ (by positivity) hnum hc0 hden
      rw [norm_pow, norm_norm]
      calc ‖residualLimit L.A (θ, φ, t, η)‖ ^ 2 ≤ (R * (‖L.A.envFb θ‖ + 1) / c) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hZ 2
        _ ≤ 2 * R ^ 2 * (‖L.A.envFb θ‖ ^ 2 + 1) / c ^ 2 := by
          rw [div_pow]
          gcongr
          nlinarith [sq_nonneg (‖L.A.envFb θ‖ - 1), sq_nonneg R]
  · rw [← compl_mem_ae_iff, compl_compl]
    refine (Measure.ae_prod_mem_iff_ae_ae_mem measurableSet_phaseDomain).mpr ?_
    filter_upwards [ae_sinMeasure_mem] with θ hθ
    filter_upwards [L.ae_of_ae_angle (ae_restrict_mem measurableSet_Ioo),
      L.ae_of_ae_angle (ae_ne_restrict θ (Ioo 0 π))] with ω h1 h2
    exact ⟨hθ, h1, fun h => h2 h.symm⟩

/-- `lower_bound.md`, Proposition 6.5 (P2): for `q` continuous with compact support in `Ω`,
`∫ U_n e^{inθ} q dμ_n → ½ ∫ Z q dμ`. -/
theorem tendsto_integral_residualField_mul {q : ℝ × ℝ × ℝ × ℂ → ℂ} (hq : Continuous q)
    (hqs : HasCompactSupport q) (hqΩ : tsupport q ⊆ phaseDomain) :
    Tendsto (fun k => ∫ p, (residualField (L.nodes k) p : ℂ) * circlePoint (L.size k * p.1) * q p
        ∂(sinMeasure.prod (empiricalLaw (L.nodes k))))
      atTop (𝓝 ((1 / 2) * ∫ p, residualLimit L.A p * q p ∂(sinMeasure.prod L.ν))) := by
  let d (p : ℝ × ℝ × ℝ × ℂ) : ℂ := ((Real.cos p.1 - Real.cos p.2.1 : ℝ) : ℂ)
  let r (p : ℝ × ℝ × ℝ × ℂ) : ℂ := q p / d p
  let s (p : ℝ × ℝ × ℝ × ℂ) : ℂ := (Real.sin ((p.1 + p.2.1) / 2) : ℂ)
  let z (p : ℝ × ℝ × ℝ × ℂ) : ℂ := p.2.2.2 * circlePoint (-((p.1 - p.2.1) / 2))
  let k₁ (p : ℝ × ℝ × ℝ × ℂ) : ℂ := (p.2.2.1 : ℂ) * r p
  let k₂ (p : ℝ × ℝ × ℝ × ℂ) : ℂ := I / 2 * s p * z p * r p
  let k₃ (p : ℝ × ℝ × ℝ × ℂ) : ℂ := -(I / 2) * s p * (starRingEnd ℂ) (z p) * r p
  have hr : Continuous r := continuous_div_cos_sub hq hqΩ
  have hrs : HasCompactSupport r := hasCompactSupport_div_cos_sub hqs
  have hk₁ : Continuous k₁ := (continuous_ofReal.comp continuous_snd.snd.fst).mul hr
  have hs : Continuous s := by dsimp [s]; fun_prop
  have hz : Continuous z := by dsimp [z, circlePoint]; fun_prop
  have hzconj : Continuous fun p => (starRingEnd ℂ) (z p) := Complex.continuous_conj.comp hz
  have hk₂ : Continuous k₂ := ((continuous_const.mul hs).mul hz).mul hr
  have hk₃ : Continuous k₃ := ((continuous_const.mul hs).mul hzconj).mul hr
  have hk₁s : HasCompactSupport k₁ := hrs.mul_left
  have hk₂s : HasCompactSupport k₂ := hrs.mul_left
  have hk₃s : HasCompactSupport k₃ := hrs.mul_left
  let W (j : ℕ) (θ : ℝ) : ℂ := circlePoint (L.size j * θ) * (nodeW (L.nodes j)).eval (Real.cos θ)
  let osc (j : ℕ) (p : ℝ × ℝ × ℝ × ℂ) : ℂ := k₃ p * circlePoint (2 * (L.size j : ℝ) * p.1)
  have hW j : Continuous (W j) := by dsimp [W, circlePoint]; fun_prop
  have hosc j : Continuous (osc j) := hk₃.mul (by unfold circlePoint; fun_prop)
  -- Separate the polynomial, stationary, and oscillatory terms.
  have hsplit j p :
      (residualField (L.nodes j) p : ℂ) * circlePoint (L.size j * p.1) * q p =
        W j p.1 * k₁ p + k₂ p + osc j p := by
    have hconj : (starRingEnd ℂ) (z p) =
        (starRingEnd ℂ) p.2.2.2 * circlePoint ((p.1 - p.2.1) / 2) := by
      change (starRingEnd ℂ) (p.2.2.2 * circlePoint (-((p.1 - p.2.1) / 2))) = _
      rw [map_mul, conj_circlePoint, neg_neg]
    have him := modulated_im_eq ((L.size j : ℝ) * p.1) (z p)
    rw [hconj] at him
    simp only [z, div_eq_mul_inv, mul_assoc] at him
    simp only [residualField, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_inv,
      W, k₁, k₂, k₃, osc, r, d, s, div_eq_mul_inv, mul_assoc]
    rw [hconj]
    simp only [z, div_eq_mul_inv, mul_assoc]
    have hscale := congrArg (fun w : ℂ => s p * q p * (d p)⁻¹ * w) him
    dsimp only [s, d] at hscale
    simp only [div_eq_mul_inv, mul_assoc] at hscale
    linear_combination hscale
  have hsplit_limit p : (1 / 2 : ℂ) * (residualLimit L.A p * q p) =
      (1 / 2 : ℂ) * (L.A.envFb p.1 * k₁ p) + k₂ p := by
    simp only [residualLimit, ← Complex.ofReal_sub, k₁, k₂, r, d, s, z, div_eq_mul_inv]
    ring
  have hμ j :
      (∫ p, (residualField (L.nodes j) p : ℂ) * circlePoint (L.size j * p.1) * q p
        ∂(sinMeasure.prod (empiricalLaw (L.nodes j)))) =
      (∫ p, W j p.1 * k₁ p ∂(sinMeasure.prod (empiricalLaw (L.nodes j)))) +
      (∫ p, k₂ p ∂(sinMeasure.prod (empiricalLaw (L.nodes j)))) +
      (∫ p, osc j p ∂(sinMeasure.prod (empiricalLaw (L.nodes j)))) := by
    have : IsProbabilityMeasure (empiricalLaw (L.nodes j)) :=
      isProbabilityMeasure_nodes L j
    rw [integral_congr_ae (ae_of_all _ (hsplit j))]
    have h₁ : Integrable (fun p => W j p.1 * k₁ p)
        (sinMeasure.prod (empiricalLaw (L.nodes j))) :=
      ((hW j).comp continuous_fst |>.mul hk₁).integrable_of_hasCompactSupport hk₁s.mul_left
    have h₂ := hk₂.integrable_of_hasCompactSupport hk₂s
      (μ := sinMeasure.prod (empiricalLaw (L.nodes j)))
    have h₃ := (hosc j).integrable_of_hasCompactSupport (hk₃s.mul_right : HasCompactSupport (osc j))
      (μ := sinMeasure.prod (empiricalLaw (L.nodes j)))
    have h₁₂ : Integrable (fun p => W j p.1 * k₁ p + k₂ p)
        (sinMeasure.prod (empiricalLaw (L.nodes j))) := h₁.add h₂
    simp only [integral_add h₁₂ h₃, integral_add h₁ h₂]
  have hν : (1 / 2) * (∫ p, residualLimit L.A p * q p ∂(sinMeasure.prod L.ν)) =
      (1 / 2) * (∫ p, L.A.envFb p.1 * k₁ p ∂(sinMeasure.prod L.ν)) +
      (∫ p, k₂ p ∂(sinMeasure.prod L.ν)) := by
    have : IsProbabilityMeasure L.ν := L.isProbabilityMeasure
    obtain ⟨B, hB⟩ := hk₁.bounded_above_of_compact_support hk₁s
    have hFk := (((envFb_memLp_sinMeasure L).integrable one_le_two).comp_fst L.ν).mul_bdd
      hk₁.aestronglyMeasurable (ae_of_all _ hB)
    rw [← integral_const_mul, integral_congr_ae (ae_of_all _ hsplit_limit),
      integral_add (hFk.const_mul _) (hk₂.integrable_of_hasCompactSupport hk₂s),
      integral_const_mul]
  have h₁ := tendsto_modulated_compact_test L hk₁ hk₁s
  have h₂ := tendsto_integral_compact L hk₂ hk₂s
  have h₃ := tendsto_integral_oscillatory L hk₃ hk₃s
  rw [hν]
  simpa only [hμ, add_zero] using (h₁.add h₂).add h₃

end LowerLimit

namespace PhaseLaw

variable {S : NodeSeq} (L : LowerLimit S)

set_option maxHeartbeats 800000 in
/-- The residual energy bound controls the quadratic expression in a compactly supported test. -/
private theorem residualLimit_test_bound {q : ℝ × ℝ × ℝ × ℂ → ℂ} (hq : Continuous q)
    (hqs : HasCompactSupport q) (hqΩ : tsupport q ⊆ phaseDomain) :
    2 * (∫ p, residualLimit L.A p * q p ∂(sinMeasure.prod L.ν)).re -
      2 * (∫ p, ‖q p‖ ^ 2 ∂(sinMeasure.prod L.ν)) ≤ 1600 := by
  let μ (j : ℕ) := sinMeasure.prod (empiricalLaw (L.nodes j))
  let u (j : ℕ) := residualField (L.nodes j)
  let z (j : ℕ) (p : ℝ × ℝ × ℝ × ℂ) := circlePoint (L.size j * p.1) * q p
  let b (p : ℝ × ℝ × ℝ × ℂ) := ‖q p‖ ^ 2
  let f (j : ℕ) (p : ℝ × ℝ × ℝ × ℂ) := (u j p : ℂ) * circlePoint (L.size j * p.1) * q p
  have hz (j : ℕ) : Continuous (z j) := (by unfold circlePoint; fun_prop : Continuous _).mul hq
  have hzs (j : ℕ) : HasCompactSupport (z j) := hqs.mul_left
  have hsq (j : ℕ) (p : ℝ × ℝ × ℝ × ℂ) : z j p ^ 2 =
      q p ^ 2 * circlePoint (2 * (L.size j : ℝ) * p.1) := by
    simp only [z, mul_pow, circlePoint_pow, Nat.cast_ofNat, mul_assoc, mul_comm (circlePoint _)]
  have hb : Continuous b := hq.norm.pow 2
  have hbs : HasCompactSupport b := by
    refine HasCompactSupport.mono hqs fun p hp => ?_
    exact Function.mem_support.mpr (fun h => hp (by simp [b, h]))
  -- The three pairings converge by (P2), weak convergence and the oscillatory estimate.
  have hA := L.tendsto_integral_residualField_mul hq hqs hqΩ
  have hB := tendsto_integral_compact L (continuous_ofReal.comp hb)
    (show HasCompactSupport (fun p => (b p : ℂ)) from hbs.comp_left (g := Complex.ofReal) (by simp))
  have hB' : Tendsto (fun j => ∫ p, b p ∂μ j) atTop
      (𝓝 (∫ p, b p ∂(sinMeasure.prod L.ν))) := by
    simpa only [Function.comp_def, integral_complex_ofReal, Complex.ofReal_re, μ] using
      continuous_re.continuousAt.tendsto.comp hB
  have hC : Tendsto (fun j => ∫ p, z j p ^ 2 ∂μ j) atTop (𝓝 0) := by
    simpa only [μ, hsq] using tendsto_integral_oscillatory L (k := fun p => q p ^ 2) (hq.pow 2) (by
      change HasCompactSupport (q ^ 2)
      rw [pow_two]
      exact hqs.mul_right)
  have hlim : Tendsto (fun j => 4 * (∫ p, f j p ∂μ j).re - 2 * (∫ p, b p ∂μ j) -
      2 * (∫ p, z j p ^ 2 ∂μ j).re) atTop
      (𝓝 (2 * (∫ p, residualLimit L.A p * q p ∂(sinMeasure.prod L.ν)).re -
        2 * (∫ p, b p ∂(sinMeasure.prod L.ν)))) := by
    convert (((continuous_re.continuousAt.tendsto.comp hA).const_mul 4).sub (hB'.const_mul 2)).sub
      ((continuous_re.continuousAt.tendsto.comp hC).const_mul 2) using 2
    · rfl
    · have hhalf (a : ℂ) : ((1 / 2 : ℂ) * a).re = a.re / 2 := by
        norm_num [Complex.mul_re, Complex.div_re]
        ring
      let a : ℂ := ∫ p, residualLimit L.A p * q p ∂(sinMeasure.prod L.ν)
      change 2 * a.re - 2 * (∫ p, b p ∂(sinMeasure.prod L.ν)) =
        4 * ((1 / 2 : ℂ) * a).re - 2 * (∫ p, b p ∂(sinMeasure.prod L.ν)) - 2 * (0 : ℂ).re
      rw [hhalf, Complex.zero_re]
      ring
  apply le_of_tendsto' hlim
  intro j
  have : IsProbabilityMeasure (empiricalLaw (L.nodes j)) :=
    isProbabilityMeasure_nodes L j
  have hμ : IsFiniteMeasure (μ j) := by dsimp [μ]; infer_instance
  obtain ⟨hu, hu_le⟩ := integral_residualField_sq_le (S.two_le (L.sub j))
    (S.mem (L.sub j)) (S.le_two (L.sub j))
  change Integrable (fun p => u j p ^ 2) (μ j) at hu
  have hum : Measurable (u j) := by unfold u residualField circlePoint; fun_prop
  have hu₁ : Integrable (u j) (μ j) := by
    refine Integrable.mono' ((hu.add (integrable_const (μ := μ j) 1)).div_const 2)
      hum.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (|u j p| - 1), sq_abs (u j p)]
  obtain ⟨M, hM⟩ := hq.bounded_above_of_compact_support hqs
  have hf : Integrable (f j) (μ j) := by
    refine Integrable.mono' (hu₁.norm.mul_const M)
      ((hum.complex_ofReal.mul (by unfold circlePoint; fun_prop)).mul
        hq.measurable).aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    simp only [f, norm_mul, norm_circlePoint, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hM p) (abs_nonneg _)
  have hbint : Integrable b (μ j) := hb.integrable_of_hasCompactSupport hbs
  have hzint : Integrable (fun p => z j p ^ 2) (μ j) :=
    ((hz j).pow 2).integrable_of_hasCompactSupport (by simpa only [pow_two] using (hzs j).mul_right)
  -- Expand the nonnegative square of the real residual minus `2 Re z`.
  have hle (p : ℝ × ℝ × ℝ × ℂ) :
      4 * (f j p).re - 2 * b p - 2 * (z j p ^ 2).re ≤ u j p ^ 2 := by
    have hfn : (f j p).re = u j p * (z j p).re := by
      simp only [f, mul_assoc]
      simp only [z, Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    have hzn : b p = ‖z j p‖ ^ 2 := by simp [z, b, norm_circlePoint]
    have hre (w : ℂ) : (w ^ 2).re = w.re ^ 2 - w.im ^ 2 := by
      rw [pow_two, Complex.mul_re]
      ring
    rw [hfn, hzn, hre]
    nlinarith [sq_nonneg (u j p - 2 * (z j p).re), Complex.sq_norm_sub_sq_re (z j p)]
  have hfre : Integrable (fun p => (f j p).re) (μ j) := hf.re
  have hzre : Integrable (fun p => (z j p ^ 2).re) (μ j) := hzint.re
  have hi := integral_mono (((hfre.const_mul 4).sub (hbint.const_mul 2)).sub
    (hzre.const_mul 2)) hu hle
  have hre_f : (∫ p, (f j p).re ∂μ j) = (∫ p, f j p ∂μ j).re := integral_re hf
  have hre_z : (∫ p, (z j p ^ 2).re ∂μ j) = (∫ p, z j p ^ 2 ∂μ j).re := integral_re hzint
  rw [integral_sub' ((hfre.const_mul 4).sub (hbint.const_mul 2)) (hzre.const_mul 2),
    integral_sub' (hfre.const_mul 4) (hbint.const_mul 2), integral_const_mul,
    integral_const_mul, integral_const_mul, hre_f, hre_z] at hi
  exact hi.trans hu_le

private theorem isOpen_phaseDomain : IsOpen phaseDomain := by
  unfold phaseDomain
  exact (continuous_fst.isOpen_preimage _ isOpen_Ioo).inter
    ((continuous_snd.fst.isOpen_preimage _ isOpen_Ioo).inter
      (isClosed_eq continuous_fst continuous_snd.fst).isOpen_compl)

private theorem cutoff_test_le (z g : ℂ) {a : ℝ} (ha : a ∈ Icc 0 1) :
    a * (‖z‖ ^ 2 - ‖z - g‖ ^ 2) ≤
      2 * (2 * (z * (↑(a / 2) * (starRingEnd ℂ) g)).re -
        2 * ‖(↑(a / 2) * (starRingEnd ℂ) g : ℂ)‖ ^ 2) := by
  have h : 0 ≤ a * (1 - a) * ‖g‖ ^ 2 :=
    mul_nonneg (mul_nonneg ha.1 (sub_nonneg.mpr ha.2)) (sq_nonneg _)
  simp only [Complex.sq_norm, normSq_apply, mul_re, mul_im, ofReal_re, ofReal_im,
    conj_re, conj_im, sub_re, sub_im] at h ⊢
  linarith only [h]

private theorem lintegral_phaseDomain_le_of_compacts
    {μ : Measure (ℝ × ℝ × ℝ × ℂ)} {f : (ℝ × ℝ × ℝ × ℂ) → ℝ≥0∞} {C : ℝ≥0∞}
    (h : ∀ K, IsCompact K → K ⊆ phaseDomain → ∫⁻ p in K, f p ∂μ ≤ C) :
    (∫⁻ p in phaseDomain, f p ∂μ) ≤ C := by
  let : LocallyCompactSpace phaseDomain := isOpen_phaseDomain.locallyCompactSpace
  let K : ℕ → Set (ℝ × ℝ × ℝ × ℂ) := fun n => Subtype.val '' compactCovering phaseDomain n
  have hK : ∀ n, IsCompact (K n) :=
    fun n => (isCompact_compactCovering phaseDomain n).image continuous_subtype_val
  have hsub : ∀ n, K n ⊆ phaseDomain := by
    rintro n _ ⟨p, -, rfl⟩
    exact p.property
  have hmono : Monotone K := fun _ _ hmn => image_mono (compactCovering_subset _ hmn)
  have hcover : ⋃ n, K n = phaseDomain := by
    simp only [K, ← image_iUnion, iUnion_compactCovering, image_univ, Subtype.range_coe]
  rw [← hcover, setLIntegral_iUnion_of_directed f hmono.directed_le]
  exact iSup_le fun n => h _ (hK n) (hsub n)

private theorem lintegral_residualLimit_sq_le_on_compact {S : NodeSeq} (L : LowerLimit S)
    {K : Set (ℝ × ℝ × ℝ × ℂ)} (hK : IsCompact K) (hKΩ : K ⊆ phaseDomain) :
    ∫⁻ p in K, ‖residualLimit L.A p‖ₑ ^ 2 ∂(sinMeasure.prod L.ν) ≤ 3200 := by
  have := L.isProbabilityMeasure
  let μ := sinMeasure.prod L.ν
  let Z := residualLimit L.A
  obtain ⟨χ, hχK, hK', hK'Ω, hχ⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK isOpen_phaseDomain hKΩ
  let K' := tsupport χ
  have hKK : K ⊆ K' := fun p hp => subset_tsupport χ (by simp [hχK hp])
  have hK'closed : IsClosed K' := isClosed_tsupport χ
  have hZasm : AEStronglyMeasurable Z μ := by
    refine AEMeasurable.aestronglyMeasurable ?_
    unfold Z residualLimit
    refine AEMeasurable.div (AEMeasurable.add ?_ ?_) ?_
    · exact measurable_snd.snd.fst.complex_ofReal.aemeasurable.mul
        ((aemeasurable_envFb L.A).comp_fst)
    · unfold circlePoint
      fun_prop
    · fun_prop
  have hZsq : IntegrableOn (fun p => ‖Z p‖ ^ 2) K' μ :=
    (L.integrableOn_residualLimit_sq hK' hK'Ω).1
  have hZmem : MemLp Z 2 (μ.restrict K') :=
    (memLp_two_iff_integrable_sq_norm hZasm.restrict).mpr hZsq
  -- Approximate the residual on the cutoff's support, then use the cutoff in the test.
  have hbound : ∫ p in K, ‖Z p‖ ^ 2 ∂μ ≤ 3200 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hZmem' : MemLp Z (ENNReal.ofReal (2 : ℝ)) (μ.restrict K') := by simpa using hZmem
    obtain ⟨g, -, hgerr, hg, hgmem⟩ :=
      hZmem'.exists_hasCompactSupport_integral_rpow_sub_le (by norm_num) hε
    have hgerr' : ∫ p in K', ‖Z p - g p‖ ^ 2 ∂μ ≤ ε := by
      simpa [Real.rpow_natCast] using hgerr
    have hgmem' : MemLp g 2 (μ.restrict K') := by simpa using hgmem
    let q : ℝ × ℝ × ℝ × ℂ → ℂ := fun p => ↑(χ p / 2) * (starRingEnd ℂ) (g p)
    have hq : Continuous q := by
      dsimp only [q]
      exact (Complex.continuous_ofReal.comp (χ.continuous.div_const _)).mul
        (Complex.continuous_conj.comp hg)
    have hq₀ : ∀ p ∉ K', q p = 0 := by
      intro p hp
      have : χ p = 0 := image_eq_zero_of_notMem_tsupport hp
      simp [q, this]
    have hqs : Function.support q ⊆ K' := fun p hp => by
      by_contra h
      exact hp (hq₀ p h)
    have hqt : tsupport q ⊆ K' := closure_minimal hqs hK'closed
    have hqc : HasCompactSupport q := hK'.of_isClosed_subset isClosed_closure hqt
    have hqmem : MemLp q 2 (μ.restrict K') := hq.memLp_of_hasCompactSupport hqc
    have hprod : IntegrableOn (fun p => Z p * q p) K' μ := hZmem.integrable_mul hqmem
    have hprod_eq : (∫ p, Z p * q p ∂μ) = ∫ p in K', Z p * q p ∂μ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by simp [hq₀ p hp]).symm
    have hqsq_eq : (∫ p, ‖q p‖ ^ 2 ∂μ) = ∫ p in K', ‖q p‖ ^ 2 ∂μ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by simp [hq₀ p hp]).symm
    have hqbound := residualLimit_test_bound L hq hqc (hqt.trans hK'Ω)
    change 2 * (∫ p, Z p * q p ∂μ).re - 2 * (∫ p, ‖q p‖ ^ 2 ∂μ) ≤ 1600 at hqbound
    have hprod_re_eq : (∫ p in K', (Z p * q p).re ∂μ) = (∫ p in K', Z p * q p ∂μ).re :=
      integral_re hprod
    rw [hprod_eq, hqsq_eq, ← hprod_re_eq] at hqbound
    let f : (ℝ × ℝ × ℝ × ℂ) → ℝ := fun p => ‖Z p‖ ^ 2
    have hf_ind : Integrable (K.indicator f) (μ.restrict K') := by
      exact hZsq.indicator hK.measurableSet
    have hdiff : Integrable (fun p => ‖Z p - g p‖ ^ 2) (μ.restrict K') :=
      (hZmem.sub hgmem').integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
    have hq_sq : Integrable (fun p => ‖q p‖ ^ 2) (μ.restrict K') :=
      hqmem.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
    -- Complete the square and keep the energy on the set where the cutoff equals one.
    have hpoint : ∀ p, K.indicator f p - ‖Z p - g p‖ ^ 2 ≤
        2 * (2 * (Z p * q p).re - 2 * ‖q p‖ ^ 2) := by
      intro p
      refine le_trans ?_ (cutoff_test_le (Z p) (g p) (hχ p))
      by_cases hp : p ∈ K
      · rw [indicator_of_mem hp, show χ p = 1 from hχK hp, one_mul]
      · have hχp := hχ p
        have h1 := mul_nonneg hχp.1 (sq_nonneg ‖Z p‖)
        have h2 := mul_nonneg (sub_nonneg.mpr hχp.2) (sq_nonneg ‖Z p - g p‖)
        rw [indicator_of_notMem hp, zero_sub]
        linarith only [h1, h2]
    have hprod_re : Integrable (fun p => (Z p * q p).re) (μ.restrict K') := hprod.re
    have hint : (∫ p in K', K.indicator f p - ‖Z p - g p‖ ^ 2 ∂μ) ≤
        ∫ p in K', 2 * (2 * (Z p * q p).re - 2 * ‖q p‖ ^ 2) ∂μ :=
      integral_mono (hf_ind.sub hdiff)
        (((hprod_re.const_mul 2).sub (hq_sq.const_mul 2)).const_mul 2) hpoint
    rw [integral_sub hf_ind hdiff, integral_const_mul,
      integral_sub (hprod_re.const_mul 2) (hq_sq.const_mul 2)] at hint
    simp only [integral_const_mul] at hint
    rw [integral_indicator hK.measurableSet, Measure.restrict_restrict hK.measurableSet,
      inter_eq_self_of_subset_left hKK] at hint
    dsimp only [f] at hint
    linarith only [hint, hqbound, hgerr']
  have hZK : IntegrableOn (fun p => ‖Z p‖ ^ 2) K μ := hZsq.mono_set hKK
  calc ∫⁻ p in K, ‖Z p‖ₑ ^ 2 ∂μ = ENNReal.ofReal (∫ p in K, ‖Z p‖ ^ 2 ∂μ) := by
        rw [ofReal_integral_eq_lintegral_ofReal hZK (Eventually.of_forall fun p => sq_nonneg ‖Z p‖)]
        simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    _ ≤ 3200 := by exact_mod_cast ENNReal.ofReal_le_ofReal hbound

end PhaseLaw

namespace LowerLimit

variable {S : NodeSeq} (L : LowerLimit S)

/-- `lower_bound.md`, Proposition 6.6 (P3): the global bound `∫_Ω |Z|² dμ ≤ 3200`. -/
theorem lintegral_residualLimit_sq_le :
    ∫⁻ p in phaseDomain, ‖residualLimit L.A p‖ₑ ^ 2 ∂(sinMeasure.prod L.ν) ≤ 3200 := by
  exact PhaseLaw.lintegral_phaseDomain_le_of_compacts fun _ hK hKΩ =>
    PhaseLaw.lintegral_residualLimit_sq_le_on_compact L hK hKΩ

/-- `lower_bound.md`, Proposition 6.7 (P4), the phase law: `t F*(φ) = -i sin φ · η` for `ν`-a.e.
`(φ, t, η)`. -/
theorem phase_law :
    ∀ᵐ ω ∂L.ν, (ω.2.1 : ℂ) * L.A.envFb ω.1 = -(I * Real.sin ω.1 * ω.2.2) := by
  have := L.isProbabilityMeasure
  -- a measurable version `F'` of `F*`
  have hFae : AEMeasurable L.A.envFb (volume.restrict (Ioo 0 π)) :=
    ((L.A.memLp.aestronglyMeasurable.mono_measure (Measure.restrict_mono
      (fun φ (hφ : φ ∈ Ioo 0 π) => (⟨by linarith [hφ.1, pi_pos], hφ.2.le⟩ : φ ∈ Ioc (-π) π))
      le_rfl)).aemeasurable).div measurable_sqrtOneSubSq_circlePoint.aemeasurable
  set F' := hFae.mk _ with hF'
  have hF'm : Measurable F' := hFae.measurable_mk
  have hFF' : L.A.envFb =ᵐ[volume.restrict (Ioo 0 π)] F' := hFae.ae_eq_mk
  set Z' : ℝ × ℝ × ℝ × ℂ → ℂ := fun p => (p.2.2.1 * F' p.1 + I * Real.sin ((p.1 + p.2.1) / 2) *
      p.2.2.2 * circlePoint (-((p.1 - p.2.1) / 2))) / (Real.cos p.1 - Real.cos p.2.1) with hZ'
  have hZ'm : Measurable Z' := by
    simp only [hZ', circlePoint]
    fun_prop
  have hZZ' : ∀ᵐ p ∂(sinMeasure.prod L.ν), residualLimit L.A p = Z' p := by
    have h1 : ∀ᵐ θ ∂sinMeasure, L.A.envFb θ = F' θ := sinMeasure_ac.ae_le hFF'
    have h2 : ∀ᵐ p ∂(sinMeasure.prod L.ν), L.A.envFb p.1 = F' p.1 := by
      refine ae_of_ae_map (p := fun θ => L.A.envFb θ = F' θ)
        (measurable_fst (α := ℝ) (β := ℝ × ℝ × ℂ)).aemeasurable ?_
      rw [Measure.map_fst_prod]
      exact Measure.ae_smul_measure h1 _
    filter_upwards [h2] with p hp
    simp only [residualLimit, hZ', hp]
  -- `∫⁻_Ω |Z'|² dμ < ∞`, then Tonelli
  set f : ℝ × ℝ × ℝ × ℂ → ℝ≥0∞ := phaseDomain.indicator fun p => ‖Z' p‖ₑ ^ 2 with hf
  have hfm : Measurable f := (hZ'm.enorm.pow_const 2).indicator measurableSet_phaseDomain
  have hfint : ∫⁻ p, f p ∂(sinMeasure.prod L.ν) ≤ 3200 := by
    rw [hf, lintegral_indicator measurableSet_phaseDomain]
    calc ∫⁻ p in phaseDomain, ‖Z' p‖ₑ ^ 2 ∂(sinMeasure.prod L.ν)
        = ∫⁻ p in phaseDomain, ‖residualLimit L.A p‖ₑ ^ 2 ∂(sinMeasure.prod L.ν) :=
          lintegral_congr_ae (ae_restrict_of_ae (hZZ'.mono fun p hp => by simp only [hp]))
      _ ≤ 3200 := L.lintegral_residualLimit_sq_le
  rw [lintegral_prod_symm _ hfm.aemeasurable] at hfint
  have hinner : ∀ᵐ ω ∂L.ν, ∫⁻ θ, f (θ, ω) ∂sinMeasure < ⊤ :=
    ae_lt_top hfm.lintegral_prod_left' (ne_top_of_le_ne_top (by norm_num) hfint)
  -- Lebesgue points of `G' = 1_{(0, π)} sin F'`
  set G' : ℝ → ℂ := (Ioo 0 π).indicator fun θ => (Real.sin θ : ℂ) * F' θ with hG'
  have hG'int : Integrable G' := by
    rw [hG', integrable_indicator_iff measurableSet_Ioo]
    have hsq : IntegrableOn (fun θ => ‖F' θ‖ ^ 2 * Real.sin θ) (Ioo 0 π) :=
      L.integrableOn_envFb_sq.congr_fun_ae (hFF'.mono fun θ hθ => by simp only [hθ])
    have hsin : IntegrableOn (fun θ => Real.sin θ) (Ioo 0 π) :=
      Real.continuous_sin.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    refine Integrable.mono' ((hsq.add hsin).div_const 2)
      ((Complex.continuous_ofReal.comp Real.continuous_sin).aestronglyMeasurable.mul
        hF'm.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    have hs := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    simp only [Pi.add_apply]
    nlinarith [mul_nonneg hs.le (sq_nonneg (‖F' θ‖ - 1))]
  have hleb : ∀ᵐ φ ∂volume,
      Tendsto (fun r => ⨍ y in closedBall φ r, ‖G' y - G' φ‖) (𝓝[>] 0) (𝓝 0) := by
    filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub (μ := volume)
      hG'int.locallyIntegrable 1] with φ hφ
    exact hφ (fun _ => φ) id tendsto_id (eventually_mem_nhdsWithin.mono fun r hr => by
      simpa using (Set.mem_Ioi.mp hr).le)
  filter_upwards [hinner, L.ae_mem_support, L.ae_of_ae_angle (ae_restrict_of_ae hleb),
    L.ae_of_ae_angle hFF', L.ae_of_ae_angle (ae_restrict_mem measurableSet_Ioo)]
    with ω hfin hsupp hlebω hFω hφ
  obtain ⟨φ, t, η⟩ := ω
  simp only at hfin hsupp hlebω hFω hφ ⊢
  set hfun : ℝ → ℂ := fun θ => I * Real.sin θ * Real.sin ((θ + φ) / 2) * η *
    circlePoint (-((θ - φ) / 2)) with hhfun
  have hhc : Continuous hfun := by
    simp only [hhfun, circlePoint]
    fun_prop
  set ρ := min φ (π - φ) / 2 with hρ
  have hρ0 : 0 < ρ := by
    have : 0 < min φ (π - φ) := lt_min hφ.1 (by linarith [hφ.2])
    positivity
  have hρsub : ∀ θ ∈ closedBall φ ρ, θ ∈ Ioo 0 π := fun θ hθ => by
    have h1 := mem_closedBall.mp hθ
    rw [Real.dist_eq, abs_le] at h1
    have h2 := min_le_left φ (π - φ)
    have h3 := min_le_right φ (π - φ)
    constructor <;> linarith
  set W : ℝ → ℝ≥0∞ := (Ioo 0 π).indicator fun θ => ENNReal.ofReal (Real.sin θ) * f (θ, (φ, t, η))
    with hW
  have hWint : ∫⁻ θ, W θ ≠ ⊤ := by
    rw [hW, lintegral_indicator measurableSet_Ioo]
    have := lintegral_withDensity_eq_lintegral_mul (volume.restrict (Ioo 0 π))
      (f := fun θ => ENNReal.ofReal (Real.sin θ)) Real.continuous_sin.measurable.ennreal_ofReal
      (g := fun θ => f (θ, (φ, t, η))) (hfm.comp measurable_prodMk_right)
    rw [← sinMeasure] at this
    rw [show (fun θ => ENNReal.ofReal (Real.sin θ) * f (θ, (φ, t, η))) =
      (fun θ => ENNReal.ofReal (Real.sin θ)) * fun θ => f (θ, (φ, t, η)) from rfl, ← this]
    exact hfin.ne
  have hWb : ∀ θ ∈ closedBall φ ρ, θ ≠ φ →
      ENNReal.ofReal (‖t * G' θ + hfun θ‖ ^ 2 / (θ - φ) ^ 2) ≤ W θ := by
    intro θ hθ hθφ
    have hθI := hρsub θ hθ
    have hs := Real.sin_pos_of_pos_of_lt_pi hθI.1 hθI.2
    have hcos : Real.cos θ - Real.cos φ ≠ 0 := sub_ne_zero.mpr fun h =>
      hθφ (injOn_cos ⟨hθI.1.le, hθI.2.le⟩ ⟨hφ.1.le, hφ.2.le⟩ h)
    have hmem : (θ, (φ, t, η)) ∈ phaseDomain := ⟨hθI, hφ, hθφ⟩
    rw [hW, indicator_of_mem hθI, hf, indicator_of_mem hmem]
    simp only [hZ']
    set num := (t : ℂ) * F' θ + I * Real.sin ((θ + φ) / 2) * η * circlePoint (-((θ - φ) / 2))
    have hN : t * G' θ + hfun θ = (Real.sin θ : ℂ) * num := by
      rw [hG', indicator_of_mem hθI, hhfun]; ring
    rw [hN, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul hs.le, norm_div,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    have hd : 0 < |Real.cos θ - Real.cos φ| := abs_pos.mpr hcos
    have hcd : |Real.cos θ - Real.cos φ| ≤ |θ - φ| := Real.abs_cos_sub_cos_le θ φ
    have hs1 := Real.sin_le_one θ
    rw [div_pow, ← sq_abs (θ - φ)]
    have h2 : |Real.cos θ - Real.cos φ| ^ 2 ≤ |θ - φ| ^ 2 := pow_le_pow_left₀ hd.le hcd 2
    have hθφ' : 0 < |θ - φ| ^ 2 := by positivity
    rw [div_le_iff₀ hθφ', mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have hn := sq_nonneg ‖num‖
    calc (Real.sin θ * ‖num‖) ^ 2 * |Real.cos θ - Real.cos φ| ^ 2
        ≤ Real.sin θ * ‖num‖ ^ 2 * |Real.cos θ - Real.cos φ| ^ 2 := by
          have : (Real.sin θ * ‖num‖) ^ 2 ≤ Real.sin θ * ‖num‖ ^ 2 := by
            rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by nlinarith) hn
          exact mul_le_mul_of_nonneg_right this (by positivity)
      _ ≤ Real.sin θ * ‖num‖ ^ 2 * |θ - φ| ^ 2 :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
  have key := eq_zero_of_lintegral_lt_top hG'int hhc t hlebω hρ0 hWb hWint
  rw [hG', indicator_of_mem hφ, hhfun] at key
  simp only [add_self_div_two, sub_self, zero_div, neg_zero] at key
  have hs := Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
  rw [hFω]
  have hc0 : circlePoint 0 = 1 := by simp [circlePoint]
  rw [hc0] at key
  have hsne : (Real.sin φ : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have : (Real.sin φ : ℂ) * ((t : ℂ) * F' φ + I * Real.sin φ * η) = 0 := by
    rw [← key]; ring
  have := (mul_eq_zero.mp this).resolve_left hsne
  linear_combination this

/-- `lower_bound.md`, Proposition 6.7, consequences: `ν`-a.e., `t² |F*(φ)|² = sin² φ` and
`η² = -F*(φ)² / |F*(φ)|²`. -/
theorem phase_law_consequences :
    ∀ᵐ ω ∂L.ν, ω.2.1 ^ 2 * ‖L.A.envFb ω.1‖ ^ 2 = Real.sin ω.1 ^ 2 ∧
      ω.2.2 ^ 2 = -(L.A.envFb ω.1 ^ 2 / ((‖L.A.envFb ω.1‖ ^ 2 : ℝ) : ℂ)) := by
  filter_upwards [L.phase_law, L.ae_mem_support, L.ae_of_ae_angle L.ae_envFb_ne_zero,
    L.ae_sin_ne_zero] with ω hP hsupp hF hs
  obtain ⟨φ, t, η⟩ := ω
  simp only at hP hsupp hF hs ⊢
  have hnorm : |t| * ‖L.A.envFb φ‖ = |Real.sin φ| := by
    have := congrArg norm hP
    simpa [norm_mul, hsupp.2, ← Complex.ofReal_sin, Complex.norm_real] using this
  have h1 : t ^ 2 * ‖L.A.envFb φ‖ ^ 2 = Real.sin φ ^ 2 := by
    rw [← sq_abs t, ← sq_abs (Real.sin φ), ← hnorm]
    ring
  refine ⟨h1, ?_⟩
  -- solve the phase law for `η` and square
  have hη : η = I * t * L.A.envFb φ / Real.sin φ := by
    rw [eq_div_iff (by exact_mod_cast hs), mul_assoc, hP]
    ring_nf
    rw [I_sq]
    ring
  have hF' : ((‖L.A.envFb φ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (pow_pos (norm_pos_iff.mpr hF) 2).ne'
  have h1' : ((t : ℂ) ^ 2 * ((‖L.A.envFb φ‖ ^ 2 : ℝ) : ℂ)) = (Real.sin φ : ℂ) ^ 2 := by
    exact_mod_cast h1
  rw [hη, div_pow, eq_neg_iff_add_eq_zero, div_add_div _ _ (pow_ne_zero 2 (by exact_mod_cast hs))
    hF', div_eq_zero_iff]
  left
  rw [← h1']
  ring_nf
  rw [I_sq]
  ring

end LowerLimit

end Erdos1131
