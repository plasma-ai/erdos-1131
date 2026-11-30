module

public import Erdos1131.Lower.CutoffPower
public import Erdos1131.Lower.CutoffProfiles
public import Erdos1131.Lower.CutoffQuarterEnergy
public import Erdos1131.Lower.CutoffSeminorm
public import Erdos1131.Upper.HilbertTransform
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Removing the endpoint cutoff; the constant (lower bound, §12)

Fix the smooth step `χ₁(u) = smoothTransition(u - 1)` (`0` on `(-∞, 1]`, `1` on `[2, ∞)`), and for
`δ > 0` put `χ_δ(θ) = χ₁(min(θ, π - θ)/δ)`, which vanishes outside `(δ, π - δ)`, and
`β_δ = χ_δ²`; on the circle `β_δ s` means `β_δ(|θ|) |sin θ|`. With `g(x) = (1 - x²)_+^{1/4}`,
`√b_δ = χ_δ(arccos x) g(x)`. Then as `δ → 0`:

* `∫_0^π H Λ(β_δ s) → ∫_0^π H Λs = Δ`, since `‖Λ((β_δ - 1)s)‖_{L²} → 0` (Lemma 12.1);
* `c[β_δ] → (4π)⁻¹ [g]²`, by an `H^{1/2}` bound for power profiles and scaling (Lemmas 12.2, 12.3).

The constant: `(4π)⁻¹ [g]² = c*` (Lemma 12.4). The paper evaluates it with Bessel functions. Here
it is split as `[g]² = -2 ∫ g' 𝓗_{1/4}` (integration by parts on a box) and
`-(2π)⁻¹ ∫ g' 𝓗_{1/4} = c(5/4)`, which is the upper-bound limit `(1/4)/π · Λ_{3/4}` of
`upper_bound.md`, §6. Combining with (S6) gives `lowerFunctional A ≤ c*` for every admissible
envelope (Proposition 12.5).

Lemma 12.1 is proved through `∑ k² |ĥ(k)|² ≤ (2π)⁻¹ ∫ h'²` for `h = (β_δ - 1)s`, where the
derivative is bounded uniformly in `δ` and tends to `0` off `{0, ±π}`. Lemma 12.2 is proved in
`CutoffPower`. Lemma 12.3 applies it to the rescaled errors from `CutoffProfiles` and uses the
`L²` triangle inequality. The integration by parts for Lemma 12.4 is in `CutoffQuarterEnergy`.
-/

@[expose] public section

open Complex Filter MeasureTheory Real Set Topology
open scoped ContDiff Interval

namespace Erdos1131

/-- The cutoff `χ_δ(θ) = χ₁(min(θ, π - θ)/δ)` with `χ₁(u) = smoothTransition(u - 1)`. -/
noncomputable def cutoffChi (δ θ : ℝ) : ℝ :=
  Real.smoothTransition (min θ (π - θ) / δ - 1)

/-- `β_δ = χ_δ²`. -/
noncomputable def cutoffBeta (δ θ : ℝ) : ℝ :=
  cutoffChi δ θ ^ 2

/-- For `δ < 1/8` the minimum in `χ_δ` can be split into a product of two smooth factors, since
each factor is `1` on the half of `[0, π]` where the other one is active. -/
theorem cutoffChi_eq_mul {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 8) (θ : ℝ) :
    cutoffChi δ θ =
      Real.smoothTransition (θ / δ - 1) * Real.smoothTransition ((π - θ) / δ - 1) := by
  have hπ : 3 < π := pi_gt_three
  have key : ∀ φ, π / 2 ≤ φ → Real.smoothTransition (φ / δ - 1) = 1 := by
    intro φ hφ
    apply Real.smoothTransition.one_of_one_le
    rw [le_sub_iff_add_le, le_div_iff₀ hδ₀]
    linarith
  rcases le_total θ (π - θ) with h | h
  · rw [cutoffChi, min_eq_left h, key (π - θ) (by linarith), mul_one]
  · rw [cutoffChi, min_eq_right h, key θ (by linarith), one_mul]

/-- `β_δ ∈ C_c^∞((0, π))` with `0 ≤ β_δ ≤ 1`, for `0 < δ < 1/8`. -/
theorem cutoffBeta_props {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 8) :
    ContDiff ℝ ∞ (cutoffBeta δ) ∧ tsupport (cutoffBeta δ) ⊆ Ioo 0 π ∧
      0 ≤ cutoffBeta δ ∧ cutoffBeta δ ≤ 1 := by
  have hπ : 3 < π := pi_gt_three
  refine ⟨?_, ?_, fun θ => sq_nonneg _, fun θ => ?_⟩
  · have h : cutoffBeta δ = fun θ =>
        (Real.smoothTransition (θ / δ - 1) * Real.smoothTransition ((π - θ) / δ - 1)) ^ 2 := by
      ext θ
      rw [cutoffBeta, cutoffChi_eq_mul hδ₀ hδ₁]
    rw [h]
    fun_prop
  · -- the support lies in `[δ, π - δ]`
    refine (closure_minimal (fun θ hθ => ?_) isClosed_Icc).trans
      (Icc_subset_Ioo (by linarith) (by linarith) : Icc δ (π - δ) ⊆ Ioo 0 π)
    by_contra hmem
    have hmin : min θ (π - θ) ≤ δ := by
      rcases not_and_or.mp hmem with h | h
      · exact (min_le_left _ _).trans (not_le.mp h).le
      · exact (min_le_right _ _).trans (by linarith [not_le.mp h])
    have : min θ (π - θ) / δ - 1 ≤ 0 := by
      rw [sub_nonpos, div_le_one hδ₀]
      exact hmin
    exact hθ (by simp [cutoffBeta, cutoffChi, Real.smoothTransition.zero_of_nonpos this])
  · exact pow_le_one₀ (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)

/-- `β_δ → 1` pointwise on `(0, π)` as `δ → 0`. -/
theorem tendsto_cutoffBeta {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    Tendsto (fun δ => cutoffBeta δ θ) (𝓝[>] 0) (𝓝 1) := by
  have hm : 0 < min θ (π - θ) := lt_min hθ.1 (sub_pos.mpr hθ.2)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (half_pos hm)] with δ hδ
  have : 1 ≤ min θ (π - θ) / δ - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hδ.1]
    linarith [hδ.2]
  rw [cutoffBeta, cutoffChi, Real.smoothTransition.one_of_one_le this, one_pow]

namespace Cutoff

/-- `χ₁' ` is bounded and vanishes outside `[0, 1]`. -/
theorem exists_deriv_smoothTransition_bound :
    ∃ D, 0 ≤ D ∧ ∀ u, |deriv Real.smoothTransition u| ≤ D ∧
      (deriv Real.smoothTransition u ≠ 0 → 0 ≤ u ∧ u ≤ 1) := by
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).continuousOn
  have hout : ∀ u, u ∉ Icc (0 : ℝ) 1 → deriv Real.smoothTransition u = 0 := by
    intro u hu
    rcases not_and_or.mp hu with h | h
    · have hev : Real.smoothTransition =ᶠ[𝓝 u] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds (not_le.mp h)] with v hv
        exact Real.smoothTransition.zero_of_nonpos hv.le
      rw [hev.deriv_eq, deriv_const]
    · have hev : Real.smoothTransition =ᶠ[𝓝 u] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds (not_le.mp h)] with v hv
        exact Real.smoothTransition.one_of_one_le hv.le
      rw [hev.deriv_eq, deriv_const]
  refine ⟨max D 0, le_max_right _ _, fun u => ⟨?_, fun h => ?_⟩⟩
  · by_cases hu : u ∈ Icc (0 : ℝ) 1
    · exact (Real.norm_eq_abs _ ▸ hD u hu).trans (le_max_left _ _)
    · rw [hout u hu, abs_zero]
      exact le_max_right _ _
  · by_contra hu
    exact h (hout u hu)

/-- `|β_δ'(φ)| sin φ ≤ 8D` on `[0, π]`: the derivative of `χ_δ` is `O(1/δ)` and lives where
`sin φ ≤ 2δ`. -/
theorem abs_deriv_cutoffBeta_mul_sin_le {D : ℝ}
    (hD : ∀ u, |deriv Real.smoothTransition u| ≤ D ∧
      (deriv Real.smoothTransition u ≠ 0 → 0 ≤ u ∧ u ≤ 1))
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 8) {φ : ℝ} (hφ : φ ∈ Icc 0 π) :
    |deriv (cutoffBeta δ) φ| * Real.sin φ ≤ 8 * D := by
  set st := Real.smoothTransition
  have hst : Differentiable ℝ st := Real.smoothTransition.contDiff (n := 1).differentiable
    one_ne_zero
  set u := fun φ : ℝ => st (φ / δ - 1)
  set v := fun φ : ℝ => st ((π - φ) / δ - 1)
  set u' := deriv st (φ / δ - 1) * (1 / δ)
  set v' := deriv st ((π - φ) / δ - 1) * (-1 / δ)
  have hu : HasDerivAt u u' φ := by
    have := (hst (φ / δ - 1)).hasDerivAt.comp φ (((hasDerivAt_id φ).div_const δ).sub_const 1)
    exact this
  have hv : HasDerivAt v v' φ := by
    have := (hst ((π - φ) / δ - 1)).hasDerivAt.comp φ
      ((((hasDerivAt_id φ).const_sub π).div_const δ).sub_const 1)
    exact this
  have heq : cutoffBeta δ = fun φ => (u φ * v φ) ^ 2 := by
    ext φ
    rw [cutoffBeta, cutoffChi_eq_mul hδ₀ hδ₁]
  have hd : HasDerivAt (fun φ => (u φ * v φ) ^ 2)
      (((2 : ℕ) : ℝ) * (u φ * v φ) ^ (2 - 1) * (u' * v φ + u φ * v')) φ := (hu.mul hv).pow 2
  rw [heq, hd.deriv]
  have hs : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 hφ.2
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0).1
  have hu0 := Real.smoothTransition.nonneg (φ / δ - 1)
  have hu1 : |u φ| ≤ 1 := abs_le.mpr ⟨by linarith, Real.smoothTransition.le_one _⟩
  have hv0 := Real.smoothTransition.nonneg ((π - φ) / δ - 1)
  have hv1 : |v φ| ≤ 1 := abs_le.mpr ⟨by linarith, Real.smoothTransition.le_one _⟩
  -- each factor's derivative is small where it is nonzero
  have hu' : |u'| * Real.sin φ ≤ 2 * D := by
    by_cases h0 : deriv st (φ / δ - 1) = 0
    · rw [show u' = 0 by simp [u', h0], abs_zero, zero_mul]
      linarith [(abs_nonneg _).trans (hD 0).1]
    · have h1 := (hD _).2 h0
      have hφδ : φ ≤ 2 * δ := by
        have := h1.2
        rw [sub_le_iff_le_add, div_le_iff₀ hδ₀] at this
        linarith
      have hsin : Real.sin φ ≤ 2 * δ := (Real.sin_le hφ.1).trans hφδ
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / δ)]
      calc |deriv st (φ / δ - 1)| * (1 / δ) * Real.sin φ ≤ D * (1 / δ) * (2 * δ) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (hD _).1 (by positivity)) hsin hs
              (mul_nonneg hD0 (by positivity))
        _ = 2 * D := by field_simp
  have hv' : |v'| * Real.sin φ ≤ 2 * D := by
    by_cases h0 : deriv st ((π - φ) / δ - 1) = 0
    · rw [show v' = 0 by simp [v', h0], abs_zero, zero_mul]
      linarith [(abs_nonneg _).trans (hD 0).1]
    · have h1 := (hD _).2 h0
      have hφδ : π - φ ≤ 2 * δ := by
        have := h1.2
        rw [sub_le_iff_le_add, div_le_iff₀ hδ₀] at this
        linarith
      have hsin : Real.sin φ ≤ 2 * δ := by
        rw [← Real.sin_pi_sub]
        exact (Real.sin_le (by linarith [hφ.2])).trans hφδ
      rw [abs_mul, abs_div, abs_neg, abs_one, abs_of_pos hδ₀]
      calc |deriv st ((π - φ) / δ - 1)| * (1 / δ) * Real.sin φ ≤ D * (1 / δ) * (2 * δ) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (hD _).1 (by positivity)) hsin hs
              (mul_nonneg hD0 (by positivity))
        _ = 2 * D := by field_simp
  have e : ((2 : ℕ) : ℝ) * (u φ * v φ) ^ (2 - 1) * (u' * v φ + u φ * v') =
      2 * (u φ * v φ) * (u' * v φ + u φ * v') := by norm_num
  rw [e, abs_mul, abs_mul, abs_mul, abs_two]
  have hsum : |u' * v φ + u φ * v'| * Real.sin φ ≤ 4 * D := by
    calc |u' * v φ + u φ * v'| * Real.sin φ
        ≤ (|u'| * |v φ| + |u φ| * |v'|) * Real.sin φ := by
          gcongr
          exact (abs_add_le _ _).trans (le_of_eq (by rw [abs_mul u' (v φ), abs_mul (u φ) v']))
      _ ≤ (|u'| * 1 + 1 * |v'|) * Real.sin φ := by gcongr
      _ = |u'| * Real.sin φ + |v'| * Real.sin φ := by ring
      _ ≤ 4 * D := by linarith
  calc 2 * (|u φ| * |v φ|) * |u' * v φ + u φ * v'| * Real.sin φ
      ≤ 2 * (1 * 1) * |u' * v φ + u φ * v'| * Real.sin φ := by gcongr
    _ = 2 * (|u' * v φ + u φ * v'| * Real.sin φ) := by ring
    _ ≤ 2 * (4 * D) := by gcongr
    _ = 8 * D := by ring

/-- For `φ ∈ (0, π)`, eventually `β_δ = 1` near `φ`. -/
theorem cutoffBeta_eventuallyEq_one {φ : ℝ} (hφ : φ ∈ Ioo 0 π) :
    ∀ᶠ δ in 𝓝[>] 0, cutoffBeta δ =ᶠ[𝓝 φ] fun _ => 1 := by
  set m := min φ (π - φ) with hm
  have hm0 : 0 < m := lt_min hφ.1 (sub_pos.mpr hφ.2)
  filter_upwards [Ioo_mem_nhdsGT (show 0 < m / 4 by positivity)] with δ hδ
  filter_upwards [Metric.ball_mem_nhds φ (show 0 < m / 2 by positivity)] with y hy
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
  have h1 : m ≤ φ := min_le_left _ _
  have h2 : m ≤ π - φ := min_le_right _ _
  have hmy : 2 * δ ≤ min y (π - y) := le_min (by linarith [hδ.2]) (by linarith [hδ.2])
  have : 1 ≤ min y (π - y) / δ - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hδ.1]
    linarith
  rw [cutoffBeta, cutoffChi, Real.smoothTransition.one_of_one_le this, one_pow]

/-- `g'` vanishes where `β` vanishes to first order at `|θ|`. -/
theorem evenSinDeriv_eq_zero {β : ℝ → ℝ} {θ : ℝ} (h1 : deriv β |θ| = 0) (h2 : β |θ| = 0) :
    Smoothing.evenSinDeriv β θ = 0 := by
  unfold Smoothing.evenSinDeriv
  split_ifs with h
  · rw [abs_of_nonneg h] at h1 h2
    rw [h1, h2]
    ring
  · rw [abs_of_neg (not_le.mp h)] at h1 h2
    rw [h1, h2]
    ring

/-- `∫_{-π}^{π} ((β_δ - 1)s)'² → 0`: the derivative is bounded uniformly in `δ` and tends to
`0` off `{0, ±π}`. -/
theorem tendsto_integral_evenSinDeriv_cutoffBeta :
    Tendsto (fun δ => ∫ θ in (-π)..π,
      Smoothing.evenSinDeriv (fun φ => cutoffBeta δ φ - 1) θ ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have hπ := Real.pi_pos
  obtain ⟨D, hD0, hD⟩ := exists_deriv_smoothTransition_bound
  have h0 : ∫ θ in (-π)..π, (0 : ℝ) = 0 := by simp
  have hmeas : ∀ᶠ δ in 𝓝[>] (0 : ℝ), AEStronglyMeasurable
      (fun θ => Smoothing.evenSinDeriv (fun φ => cutoffBeta δ φ - 1) θ ^ 2)
      (volume.restrict (Ι (-π) π)) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num)] with δ hδ
    exact ((Smoothing.measurable_evenSinDeriv
      ((cutoffBeta_props hδ.1 hδ.2).1.continuous.sub continuous_const)).pow_const
        2).aestronglyMeasurable
  have hbound : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᵐ θ ∂volume, θ ∈ Ι (-π) π →
      ‖Smoothing.evenSinDeriv (fun φ => cutoffBeta δ φ - 1) θ ^ 2‖ ≤
        (fun _ => (8 * D + 1) ^ 2) θ := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num)] with δ hδ
    refine Eventually.of_forall fun θ hθ => ?_
    rw [uIoc_of_le (by linarith)] at hθ
    obtain ⟨-, -, hb0, hb1⟩ := cutoffBeta_props hδ.1 hδ.2
    have habs : |θ| ∈ Icc 0 π := ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩⟩
    have hsin : |Real.sin θ| = Real.sin |θ| := by
      rcases le_or_gt 0 θ with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h hθ.2)]
      · rw [abs_of_neg h, Real.sin_neg, abs_of_neg (Real.sin_neg_of_neg_of_neg_pi_lt h hθ.1)]
    have hderiv : deriv (fun φ => cutoffBeta δ φ - 1) |θ| = deriv (cutoffBeta δ) |θ| :=
      deriv_sub_const _
    have h1 := abs_deriv_cutoffBeta_mul_sin_le hD hδ.1 hδ.2 habs
    have e0 : 0 ≤ cutoffBeta δ |θ| := hb0 |θ|
    have e1 : cutoffBeta δ |θ| ≤ 1 := hb1 |θ|
    have h2 : |cutoffBeta δ |θ| - 1| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    have h3 := Smoothing.abs_evenSinDeriv_le (fun φ => cutoffBeta δ φ - 1) θ
    rw [hderiv, hsin] at h3
    have h4 : |Smoothing.evenSinDeriv (fun φ => cutoffBeta δ φ - 1) θ| ≤ 8 * D + 1 := by
      linarith
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h4 2
  have hlim : ∀ᵐ θ ∂volume, θ ∈ Ι (-π) π → Tendsto
      (fun δ => Smoothing.evenSinDeriv (fun φ => cutoffBeta δ φ - 1) θ ^ 2) (𝓝[>] 0)
      (𝓝 ((fun _ => (0 : ℝ)) θ)) := by
    have hnot : ∀ x : ℝ, ∀ᵐ θ ∂volume, θ ≠ x := fun x =>
      compl_mem_ae_iff.mpr (measure_singleton x)
    filter_upwards [hnot 0, hnot π] with θ h0 hπθ hθ
    rw [uIoc_of_le (by linarith)] at hθ
    have habs : |θ| ∈ Ioo 0 π := ⟨abs_pos.mpr h0, by
      rcases le_or_gt 0 θ with h | h
      · rw [abs_of_nonneg h]
        exact lt_of_le_of_ne hθ.2 hπθ
      · rw [abs_of_neg h]
        linarith [hθ.1]⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [cutoffBeta_eventuallyEq_one habs] with δ hδ
    have hev : (fun φ => cutoffBeta δ φ - 1) =ᶠ[𝓝 |θ|] fun _ => 0 := by
      filter_upwards [hδ] with φ hφ
      rw [hφ, sub_self]
    rw [evenSinDeriv_eq_zero (by rw [hev.deriv_eq, deriv_const]) hev.eq_of_nhds]
    simp
  have key := intervalIntegral.tendsto_integral_filter_of_dominated_convergence _ hmeas hbound
    intervalIntegrable_const hlim
  rwa [h0] at key

end Cutoff

/-- `lower_bound.md`, Lemma 12.1: for `H ∈ L²(-π, π)`, `∫ H Λ(β_δ s) → ∫ H Λs` as `δ → 0`, with
`s = |sin|`. (The admissible case gives `Δ` by Lemma 9.3.) -/
theorem tendsto_lambdaPairing_cutoffBeta {H : ℝ → ℝ}
    (hH : MemLp H 2 (volume.restrict (Ioc (-π) π))) :
    Tendsto (fun δ => lambdaPairing H fun θ => cutoffBeta δ |θ| * |Real.sin θ|) (𝓝[>] 0)
      (𝓝 (lambdaPairing H fun θ => |Real.sin θ|)) := by
  have hπ := Real.pi_pos
  have hX := (Smoothing.hasSum_norm_fc_sq hH).summable
  have hs1 : (fun θ => |Real.sin θ|) = fun θ => (fun _ : ℝ => (1 : ℝ)) |θ| * |Real.sin θ| := by
    funext θ
    rw [one_mul]
  have hYs := Smoothing.summable_sq_mul_fc_evenSin (β := fun _ : ℝ => (1 : ℝ)) contDiff_const
  rw [← hs1] at hYs
  have hcont : ∀ β : ℝ → ℝ, Continuous β →
      IntervalIntegrable (fun θ => β |θ| * |Real.sin θ|) volume (-π) π := fun β hβ =>
    ((hβ.comp continuous_abs).mul Real.continuous_sin.abs).intervalIntegrable _ _
  rw [← tendsto_sub_nhds_zero_iff]
  refine Smoothing.tendsto_zero_of_forall_pos_le (M := π * ∑' k, ‖Smoothing.fc H k‖ ^ 2)
    (((Cutoff.tendsto_integral_evenSinDeriv_cutoffBeta.const_mul (2 * π)⁻¹).const_mul π).trans
      (by simp)) ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num)] with δ hδ t ht
  have hβ := (cutoffBeta_props hδ.1 hδ.2).1
  have hβ1 : ContDiff ℝ 1 (fun φ => cutoffBeta δ φ - 1) := (hβ.of_le (by simp)).sub contDiff_const
  obtain ⟨hYδ, -⟩ := Smoothing.summable_sq_mul_fc_evenSin (hβ.of_le (by simp))
  obtain ⟨hYd, hYdle⟩ := Smoothing.summable_sq_mul_fc_evenSin hβ1
  have hdiff : (fun θ => cutoffBeta δ |θ| * |Real.sin θ| - |Real.sin θ|) =
      fun θ => (fun φ => cutoffBeta δ φ - 1) |θ| * |Real.sin θ| := by
    funext θ
    ring
  rw [Smoothing.lambdaPairing_sub_right (Smoothing.summable_lambdaTerm hX hYδ)
    (Smoothing.summable_lambdaTerm hX hYs.1)
    (Smoothing.fc_sub (hcont _ hβ.continuous)
      (Real.continuous_sin.abs.intervalIntegrable _ _)), hdiff]
  refine (Smoothing.abs_lambdaPairing_le hX hYd ht).trans ?_
  have : π * ((∑' k : ℤ, ((k : ℝ) * ‖Smoothing.fc
      (fun θ => (fun φ => cutoffBeta δ φ - 1) |θ| * |Real.sin θ|) k‖) ^ 2) / t) ≤
      π * ((2 * π)⁻¹ * ∫ θ in (-π)..π,
        Smoothing.evenSinDeriv (fun φ => cutoffBeta δ φ - 1) θ ^ 2) / t := by
    rw [mul_div_assoc]
    gcongr
  calc π * (t * ∑' k, ‖Smoothing.fc H k‖ ^ 2 + (∑' k : ℤ, ((k : ℝ) * ‖Smoothing.fc
        (fun θ => (fun φ => cutoffBeta δ φ - 1) |θ| * |Real.sin θ|) k‖) ^ 2) / t)
      = t * (π * ∑' k, ‖Smoothing.fc H k‖ ^ 2) + π * ((∑' k : ℤ, ((k : ℝ) * ‖Smoothing.fc
        (fun θ => (fun φ => cutoffBeta δ φ - 1) |θ| * |Real.sin θ|) k‖) ^ 2) / t) := by ring
    _ ≤ _ := by linarith

/-- `lower_bound.md`, Lemma 12.2 (`H^{1/2}` bound for power profiles): if `ρ` is continuous,
vanishes on `(-∞, 0] ∪ [2, ∞)`, is `C¹` on `(0, 2)` with `|ρ(u)| ≤ K u^{1/4}` and
`|ρ'(u)| ≤ K u^{-3/4}` there, then `[ρ]² ≤ 50 K²`. -/
theorem hHalfSq_le_of_power_profile {ρ : ℝ → ℝ} {K : ℝ} (hρ : Continuous ρ)
    (hρ0 : ∀ u, u ≤ 0 → ρ u = 0) (hρ2 : ∀ u, 2 ≤ u → ρ u = 0) (hρd : ContDiffOn ℝ 1 ρ (Ioo 0 2))
    (hbound : ∀ u ∈ Ioo (0 : ℝ) 2,
      |ρ u| ≤ K * u ^ (1 / 4 : ℝ) ∧ |deriv ρ u| ≤ K * u ^ (-(3 / 4) : ℝ)) :
    hHalfSq ρ ≤ ENNReal.ofReal (50 * K ^ 2) := by
  exact Cutoff.hHalfSq_le_of_power_profile hρ hρ0 hρ2 hρd hbound

namespace Cutoff

/-- The two rescaled endpoint errors reconstruct the cutoff of the quarter profile. -/
theorem sqrt_cutoffProfile_eq {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 / 8)) (x : ℝ) :
    √(cutoffProfile (cutoffBeta δ) x) = quarterProfile x +
      δ ^ (1 / 2 : ℝ) * endpointErrorProfile δ ((1 - x) / δ ^ 2) +
      δ ^ (1 / 2 : ℝ) * endpointErrorProfile δ ((1 + x) / δ ^ 2) := by
  have hsqrt : √(cutoffProfile (cutoffBeta δ) x) =
      cutoffChi δ (Real.arccos x) * quarterProfile x := by
    by_cases hx : |x| < 1
    · have hxs := abs_lt.mp hx
      have hs : 0 ≤ 1 - x ^ 2 := by nlinarith [hxs.1, hxs.2]
      have hc : 0 ≤ cutoffChi δ (Real.arccos x) := Real.smoothTransition.nonneg _
      rw [cutoffProfile, ite_eq_left hx, cutoffBeta, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq hc, quarterProfile, ite_eq_left hx,
        Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hs]
      norm_num
    · simp [cutoffProfile, quarterProfile, hx]
  rw [hsqrt, cutoffChi_eq_mul hδ.1 hδ.2]
  exact cutoff_mul_quarterProfile_eq hδ x

/-- Finiteness follows by partitioning the full profile into two one-sided power profiles. -/
theorem hHalfSq_quarterProfile_ne_top : hHalfSq quarterProfile ≠ ⊤ := by
  obtain ⟨K, hcont, hzero, htwo, hdiff, hbound⟩ := exists_baseProfile_bound
  have hfin : hHalfSq baseProfile ≠ ⊤ :=
    ((hHalfSq_le_of_power_profile hcont hzero htwo hdiff hbound).trans_lt
      ENNReal.ofReal_lt_top).ne
  have hshift (a : ℝ) (ha : a ≠ 0) : hHalfSq (fun x => baseProfile (a * x + 1)) ≠ ⊤ := by
    have h := hHalfSq_affine hcont.measurable ha 1 1
    norm_num at h
    exact h.trans_ne hfin
  have hdecomp : quarterProfile =
      (fun x => baseProfile ((-1) * x + 1)) + (fun x => baseProfile (1 * x + 1)) := by
    funext x
    simpa [sub_eq_add_neg, add_comm] using quarterProfile_eq_add_baseProfile x
  rw [hdecomp]
  have hc : Measurable baseProfile := hcont.measurable
  exact hHalfSq_add_ne_top (by fun_prop) (by fun_prop)
    (hshift (-1) (by norm_num)) (hshift 1 (by norm_num))

end Cutoff

/-- `lower_bound.md`, Lemma 12.3: `c[β_δ] → (4π)⁻¹ [g]²` as `δ → 0`, `[g]² < ∞`, and
`[√b_δ]² < ∞` for `0 < δ < 1/8` (by the triangle inequality `[√b_δ] ≤ [g] + [e⁺_δ] + [e⁻_δ]`). -/
theorem tendsto_cutoffEnergy_cutoffBeta :
    hHalfSq quarterProfile ≠ ⊤ ∧
      (∀ δ ∈ Ioo (0 : ℝ) (1 / 8), hHalfSq (fun x => √(cutoffProfile (cutoffBeta δ) x)) ≠ ⊤) ∧
      Tendsto (fun δ => cutoffEnergy (cutoffBeta δ)) (𝓝[>] 0)
        (𝓝 ((hHalfSq quarterProfile).toReal / (4 * π))) := by
  obtain ⟨D, hD, hderiv⟩ := Cutoff.exists_deriv_smoothTransition_bound
  let C : ℝ := 50 * (2 + 2 * D) ^ 2
  let err (δ a : ℝ) : ℝ → ℝ := fun x =>
    δ ^ (1 / 2 : ℝ) * Cutoff.endpointErrorProfile δ ((1 + a * x) / δ ^ 2)
  have herror (δ : ℝ) (hδ : δ ∈ Ioo (0 : ℝ) (1 / 8)) (a : ℝ) (ha : a ≠ 0) :
      Measurable (err δ a) ∧ hHalfSq (err δ a) ≤ ENNReal.ofReal (δ * C) := by
    obtain ⟨hcont, hzero, htwo, hdiff, hbound⟩ :=
      Cutoff.endpointErrorProfile_bound hD (fun u => (hderiv u).1) δ hδ
    have hm : Measurable (Cutoff.endpointErrorProfile δ) := hcont.measurable
    refine ⟨by dsimp [err]; fun_prop, ?_⟩
    have heq : err δ a = fun x =>
        δ ^ (1 / 2 : ℝ) * Cutoff.endpointErrorProfile δ ((a / δ ^ 2) * x + 1 / δ ^ 2) := by
      funext x
      dsimp [err]
      congr 2
      ring
    rw [heq, Cutoff.hHalfSq_affine hm (div_ne_zero ha (pow_ne_zero _ hδ.1.ne')) _ _,
      ← Real.sqrt_eq_rpow, Real.sq_sqrt hδ.1.le, ENNReal.ofReal_mul hδ.1.le]
    gcongr
    exact hHalfSq_le_of_power_profile hcont hzero htwo hdiff hbound
  let f (δ : ℝ) : ℝ → ℝ := fun x => √(cutoffProfile (cutoffBeta δ) x)
  have hsplit (δ : ℝ) (hδ : δ ∈ Ioo (0 : ℝ) (1 / 8)) :
      f δ = quarterProfile + (err δ (-1) + err δ 1) := by
    funext x
    simp only [f, Pi.add_apply, err, neg_one_mul, one_mul]
    rw [Cutoff.sqrt_cutoffProfile_eq hδ, sub_eq_add_neg, add_assoc]
  have hmg : Measurable quarterProfile := Cutoff.continuous_quarterProfile.measurable
  have hg : hHalfSq quarterProfile ≠ ⊤ := Cutoff.hHalfSq_quarterProfile_ne_top
  have hgLp := (Cutoff.memLp_differenceQuotient_iff hmg).mpr hg
  have hfin (δ : ℝ) (hδ : δ ∈ Ioo (0 : ℝ) (1 / 8)) :
      Measurable (f δ) ∧ hHalfSq (f δ) ≠ ⊤ := by
    obtain ⟨hm, hb⟩ := herror δ hδ (-1) (by norm_num)
    obtain ⟨hm', hb'⟩ := herror δ hδ 1 (by norm_num)
    rw [hsplit δ hδ]
    exact ⟨hmg.add (hm.add hm'), Cutoff.hHalfSq_add_ne_top hmg (hm.add hm') hg
      (Cutoff.hHalfSq_add_ne_top hm hm' (hb.trans_lt ENNReal.ofReal_lt_top).ne
        (hb'.trans_lt ENNReal.ofReal_lt_top).ne)⟩
  refine ⟨hg, fun δ hδ => (hfin δ hδ).2, ?_⟩
  have hnorm (δ : ℝ) (hδ : δ ∈ Ioo (0 : ℝ) (1 / 8)) (a : ℝ) (ha : a ≠ 0) :
      lpNorm (Cutoff.differenceQuotient (err δ a)) 2 volume ≤ √(δ * C) := by
    obtain ⟨hm, hb⟩ := herror δ hδ a ha
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
    rw [ENNReal.toReal_ofReal (mul_nonneg hδ.1.le (by dsimp [C]; positivity))] at hreal
    exact (Cutoff.lpNorm_differenceQuotient hm).le.trans (Real.sqrt_le_sqrt hreal)
  have hlim : Tendsto (fun δ => lpNorm (Cutoff.differenceQuotient (f δ)) 2 volume)
      (𝓝[>] 0) (𝓝 (lpNorm (Cutoff.differenceQuotient quarterProfile) 2 volume)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hr : Tendsto (fun δ : ℝ => 2 * √(δ * C)) (𝓝[>] 0) (𝓝 0) := by
      have h : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using ((h.mul_const C).sqrt.const_mul 2)
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hr
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num)] with δ hδ
    rw [Real.dist_eq]
    have hδLp := (Cutoff.memLp_differenceQuotient_iff (hfin δ hδ).1).mpr (hfin δ hδ).2
    have he := Cutoff.abs_lpNorm_sub_le_lpNorm_sub hδLp hgLp
    obtain ⟨hm, hb⟩ := herror δ hδ (-1) (by norm_num)
    have hemLp := (Cutoff.memLp_differenceQuotient_iff hm).mpr
      (hb.trans_lt ENNReal.ofReal_lt_top).ne
    refine he.trans ?_
    rw [hsplit δ hδ, Cutoff.differenceQuotient_add, Cutoff.differenceQuotient_add,
      add_sub_cancel_left]
    exact (lpNorm_add_le hemLp (by norm_num)).trans
      (by linarith [hnorm δ hδ (-1) (by norm_num), hnorm δ hδ 1 (by norm_num)])
  have hsq := (hlim.pow 2).div_const (4 * π)
  rw [Cutoff.lpNorm_differenceQuotient_sq hmg] at hsq
  refine hsq.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num)] with δ hδ
  rw [Cutoff.lpNorm_differenceQuotient_sq (hfin δ hδ).1]
  rfl

/-- `lower_bound.md`, Lemma 12.4 (the energy identity): `[g]² = -2 ∫_{-1}^{1} g'(t) 𝓗_{1/4}(t) dt`,
where `𝓗_{1/4}(t) = PV ∫ g(x)/(t - x) dx`. The integration by parts on `[-2, 2]²` produces
boundary terms which cancel the energy outside the box after the Hilbert transform is
substituted. -/
theorem hHalfSq_quarterProfile_eq :
    (hHalfSq quarterProfile).toReal =
      -2 * ∫ t in (-1 : ℝ)..1, deriv quarterProfile t * finiteHilbert (1 / 4) t := by
  exact Cutoff.hHalfSq_quarterProfile_eq_of_ne_top Cutoff.hHalfSq_quarterProfile_ne_top

/-- `lower_bound.md`, Lemma 12.4 via `upper_bound.md`, §6 and Remark 7.5:
`-(2π)⁻¹ ∫_{-1}^{1} g' 𝓗_{1/4} = (4π)⁻¹ Λ_{3/4} = c(5/4)`, using `g'(t) = -t u(t)^{-3/4}/2`,
`G_{3/4} = 𝓗_{1/4}` (Lemma 6.2) and `(1/4)/π · Λ_{3/4} = c(5/4)` ((5.3)). -/
theorem integral_deriv_quarterProfile_mul_finiteHilbert :
    -(2 * π)⁻¹ * ∫ t in (-1 : ℝ)..1, deriv quarterProfile t * finiteHilbert (1 / 4) t =
      jacobiConstant (5 / 4) := by
  have hπ := Real.pi_pos
  have h : ∫ t in (-1 : ℝ)..1, deriv quarterProfile t * finiteHilbert (1 / 4) t =
      -(1 / 2) * lambdaK (3 / 4) := by
    rw [lambdaK, ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le
      (by norm_num), intervalIntegral.integral_of_le (by norm_num),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    rw [(hasDerivAt_quarterProfile ht).deriv, kernelG_eq_finiteHilbert (by norm_num)
      (by norm_num) ht]
    norm_num
    ring
  have hc := lambdaK_two_sub_eq_jacobiConstant (a := 5 / 4) (by norm_num) (by norm_num)
  rw [h, ← hc]
  norm_num
  field_simp
  ring

/-- `lower_bound.md`, Lemma 12.4: `(4π)⁻¹ [g]² = c* = Γ(1/4)⁴ / (16π²)`. -/
theorem cStar_eq_hHalfSq :
    (hHalfSq quarterProfile).toReal / (4 * π) = Real.Gamma (1 / 4) ^ 4 / (16 * π ^ 2) := by
  have hπ := Real.pi_pos
  rw [← jacobiConstant_five_fourths, ← integral_deriv_quarterProfile_mul_finiteHilbert,
    hHalfSq_quarterProfile_eq]
  field_simp
  ring

/-- The boundary envelope `F*` is a.e. strongly measurable on `(-π, π]`. -/
theorem Cutoff.aestronglyMeasurable_envFb (A : HardyFn) :
    AEStronglyMeasurable A.envFb (volume.restrict (Ioc (-π) π)) := by
  have hs : Measurable fun θ : ℝ => sqrtOneSubSq (circlePoint θ) := by
    unfold sqrtOneSubSq circlePoint
    fun_prop
  exact (A.memLp.aestronglyMeasurable.aemeasurable.div hs.aemeasurable).aestronglyMeasurable

/-- `lower_bound.md`, Proposition 12.5: for every admissible envelope,
`Δ + ½ ∫_0^π Re(F*²/|F*|²) - 𝓔 ≤ c*`. Apply (S6) with `β = β_δ`, then let `δ → 0` with Lemmas 9.3,
12.1, 12.3, 12.4 and dominated convergence in the phase term. -/
theorem HardyFn.Admissible.lowerFunctional_le {A : HardyFn} (hA : A.Admissible) :
    A.lowerFunctional ≤ Real.Gamma (1 / 4) ^ 4 / (16 * π ^ 2) := by
  have hπ := Real.pi_pos
  have hPle : ∀ θ, |(A.envFb θ ^ 2 / ((‖A.envFb θ‖ ^ 2 : ℝ) : ℂ)).re| ≤ 1 := fun θ =>
    Smoothing.abs_phase_le_one _
  -- the phase term: dominated convergence, `|β_δ Re(F*²/|F*|²)| ≤ 1`
  have hphase : Tendsto (fun δ => ∫ θ in (0 : ℝ)..π,
        cutoffBeta δ θ * (A.envFb θ ^ 2 / ((‖A.envFb θ‖ ^ 2 : ℝ) : ℂ)).re) (𝓝[>] 0)
      (𝓝 (∫ θ in (0 : ℝ)..π, (A.envFb θ ^ 2 / ((‖A.envFb θ‖ ^ 2 : ℝ) : ℂ)).re)) := by
    have hPm : AEStronglyMeasurable (fun θ => (A.envFb θ ^ 2 / ((‖A.envFb θ‖ ^ 2 : ℝ) : ℂ)).re)
        (volume.restrict (Ι 0 π)) := by
      have hsub : Ι 0 π ⊆ Ioc (-π) π := by
        rw [uIoc_of_le hπ.le]
        exact Ioc_subset_Ioc_left (by linarith)
      have h := (Cutoff.aestronglyMeasurable_envFb A).mono_measure
        (Measure.restrict_mono hsub le_rfl)
      exact Complex.continuous_re.comp_aestronglyMeasurable
        (((h.pow 2).aemeasurable.div (Complex.continuous_ofReal.comp_aestronglyMeasurable
          (h.norm.pow 2)).aemeasurable).aestronglyMeasurable)
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_
      intervalIntegrable_const ?_
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num)] with δ hδ
      exact ((cutoffBeta_props hδ.1 hδ.2).1.continuous.aestronglyMeasurable).mul hPm
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num)] with δ hδ
      refine Eventually.of_forall fun θ _ => ?_
      obtain ⟨-, -, h0, h1⟩ := cutoffBeta_props hδ.1 hδ.2
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h0 θ)]
      simpa using mul_le_mul (h1 θ) (hPle θ) (abs_nonneg _) zero_le_one
    · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton π)] with θ hθ hθI
      rw [uIoc_of_le hπ.le] at hθI
      have := (tendsto_cutoffBeta ⟨hθI.1, lt_of_le_of_ne hθI.2 hθ⟩).mul_const
        (A.envFb θ ^ 2 / ((‖A.envFb θ‖ ^ 2 : ℝ) : ℂ)).re
      rwa [one_mul] at this
  -- the bound of (S6) for `β_δ`, rearranged, has limit `c*` (Lemmas 9.3, 12.1, 12.3, 12.4)
  have hlim := ((tendsto_const_nhds (x := A.sineDeficit)).sub
    ((tendsto_lambdaPairing_cutoffBeta hA.logModulus_memLp).const_mul (1 / 2))).add
      (((tendsto_const_nhds (x := ∫ θ in (0 : ℝ)..π,
        (A.envFb θ ^ 2 / ((‖A.envFb θ‖ ^ 2 : ℝ) : ℂ)).re)).sub hphase).const_mul (1 / 2)) |>.add
      tendsto_cutoffEnergy_cutoffBeta.2.2
  rw [hA.sineDeficit_eq, cStar_eq_hHalfSq, sub_self, sub_self, mul_zero, zero_add,
    zero_add] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num)] with δ hδ
  obtain ⟨hs, hsupp, h0, h1⟩ := cutoffBeta_props hδ.1 hδ.2
  obtain ⟨hE₁, hE₂⟩ := hA.topEnergy_ge hs hsupp h0 h1 (tendsto_cutoffEnergy_cutoffBeta.2.1 δ hδ)
  rw [HardyFn.lowerFunctional, HardyFn.phaseTerm, hA.sineDeficit_eq]
  linarith

end Erdos1131
