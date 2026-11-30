module

public import Erdos1131.Lower.CutoffExterior
public import Erdos1131.Upper.HilbertTransform
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Integration by parts for the quarter-profile energy

Work on `[-2, 2]²` so that the endpoints lie outside the support of the profile. The quarter-power
Hölder bound gives absolute integrability of the product of the derivative and the divided
difference. After integrating by parts and swapping the integrals, the logarithm in the finite
Hilbert transform combines with the two tails inside the box. The derivative of the resulting
smooth logarithm supplies the remaining exterior correction.
-/

@[expose] public section

open Filter Function MeasureTheory Real Set Topology
open scoped Interval

namespace Erdos1131.Cutoff

private theorem quarter_zero {x : ℝ} (hx : x ∉ Ioo (-1 : ℝ) 1) :
    quarterProfile x = 0 := by
  rw [quarterProfile, ite_eq_right (fun h => hx (abs_lt.mp h))]

private theorem quarter_formula {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    quarterProfile x = (1 - x ^ 2) ^ (1 / 4 : ℝ) := by
  simp [quarterProfile, abs_lt, hx.1, hx.2]

private theorem quarter_diff_outside {x : ℝ} (hx : x ∉ Icc (-1 : ℝ) 1) :
    HasDerivAt quarterProfile 0 x := by
  refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy
  exact quarter_zero (fun hy' => hy (Ioo_subset_Icc_self hy'))

private theorem quarter_diff {x : ℝ} (hneg : x ≠ -1) (hpos : x ≠ 1) :
    DifferentiableAt ℝ quarterProfile x := by
  by_cases hx : x ∈ Icc (-1 : ℝ) 1
  · exact (hasDerivAt_quarterProfile ⟨lt_of_le_of_ne hx.1 hneg.symm,
      lt_of_le_of_ne hx.2 hpos⟩).differentiableAt
  · exact (quarter_diff_outside hx).differentiableAt

private theorem quarter_deriv_integrable :
    IntegrableOn (deriv quarterProfile) (Icc (-2 : ℝ) 2) := by
  have hi : IntegrableOn (fun x : ℝ => (1 - x ^ 2) ^ (-(3 / 4) : ℝ)) (Ioo (-1) 1) := by
    have h := HilbertTransform.intervalIntegrable_one_sub_sq_rpow
      (γ := -(3 / 4 : ℝ)) (by norm_num)
    exact h.def'.mono_set (by rw [uIoc_of_le (by norm_num)]; exact Ioo_subset_Ioc_self)
  have hi' : IntegrableOn (deriv quarterProfile) (Ioo (-1 : ℝ) 1) := by
    refine (hi.const_mul (1 / 2)).mono' (measurable_deriv _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [(hasDerivAt_quarterProfile hx).deriv, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (rpow_nonneg (by nlinarith [hx.1, hx.2]) _)]
    norm_num only [abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hn : 0 ≤ (1 - x ^ 2) ^ (-(3 / 4) : ℝ) :=
      rpow_nonneg (by nlinarith [hx.1, hx.2]) _
    calc (1 / 2 : ℝ) * (|x| * (1 - x ^ 2) ^ (-(3 / 4) : ℝ))
        ≤ (1 / 2 : ℝ) * (1 * (1 - x ^ 2) ^ (-(3 / 4) : ℝ)) := by
          gcongr
          exact (abs_lt.mpr hx).le
      _ = _ := by ring
  have hzero : IntegrableOn (deriv quarterProfile) ((Icc (-1 : ℝ) 1)ᶜ) := by
    refine (show IntegrableOn (fun _ : ℝ => (0 : ℝ)) ((Icc (-1 : ℝ) 1)ᶜ) from
      integrable_zero _ _ _).congr_fun ?_ isClosed_Icc.measurableSet.compl
    intro x hx
    exact (quarter_diff_outside hx).deriv.symm
  have hi'' : IntegrableOn (deriv quarterProfile) (Icc (-1 : ℝ) 1) :=
    (integrableOn_Icc_iff_integrableOn_Ioo (by norm_num) (by norm_num)).2 hi'
  have h := hi''.union hzero
  rw [union_compl_self] at h
  exact h.mono_set (subset_univ _)

private noncomputable abbrev slopeKernel (x y : ℝ) : ℝ :=
  (quarterProfile x - quarterProfile y) / (x - y)

private noncomputable abbrev pairing (p : ℝ × ℝ) : ℝ :=
  2 * deriv quarterProfile p.2 * slopeKernel p.1 p.2

private theorem pairing_measurable : Measurable pairing := by
  unfold pairing slopeKernel
  exact (measurable_const.mul ((measurable_deriv _).comp measurable_snd)).mul
    (((continuous_quarterProfile.measurable.comp measurable_fst).sub
      (continuous_quarterProfile.measurable.comp measurable_snd)).div
        (measurable_fst.sub measurable_snd))

private theorem slopeKernel_symm (x y : ℝ) : slopeKernel x y = slopeKernel y x := by
  unfold slopeKernel
  rw [show quarterProfile x - quarterProfile y = -(quarterProfile y - quarterProfile x) by ring,
    show x - y = -(y - x) by ring, neg_div_neg_eq]

private theorem slopeKernel_eq_dslope {x y : ℝ} (hy : y ≠ x) :
    slopeKernel x y = dslope quarterProfile x y := by
  rw [slopeKernel_symm, dslope_of_ne _ hy, slope_def_field]

private theorem dslope_cont {x : ℝ} (hx : DifferentiableAt ℝ quarterProfile x) :
    Continuous (dslope quarterProfile x) := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  by_cases hy : y = x
  · subst y
    exact continuousAt_dslope_same.mpr hx
  · exact (continuousAt_dslope_of_ne hy).mpr continuous_quarterProfile.continuousAt

private theorem abs_rpow_sub_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |u ^ (1 / 4 : ℝ) - v ^ (1 / 4 : ℝ)| ≤ |u - v| ^ (1 / 4 : ℝ) := by
  wlog huv : v ≤ u generalizing u v
  · simpa only [abs_sub_comm] using this hv hu (le_of_not_ge huv)
  rw [abs_of_nonneg (sub_nonneg.mpr huv),
    abs_of_nonneg (sub_nonneg.mpr (rpow_le_rpow hv huv (by norm_num)))]
  have h := Real.rpow_add_le_add_rpow hv (sub_nonneg.mpr huv)
    (p := 1 / 4) (by norm_num) (by norm_num)
  rw [add_sub_cancel, add_comm] at h
  linarith

private theorem quarter_holder {x y : ℝ} (hx : x ∈ Icc (-2 : ℝ) 2)
    (hy : y ∈ Icc (-2 : ℝ) 2) :
    |quarterProfile x - quarterProfile y| ≤ 4 ^ (1 / 4 : ℝ) * |x - y| ^ (1 / 4 : ℝ) := by
  rw [quarterProfile_eq_rpow_max, quarterProfile_eq_rpow_max,
    ← mul_rpow (by norm_num) (abs_nonneg _)]
  refine (abs_rpow_sub_le (le_max_left _ _) (le_max_left _ _)).trans ?_
  apply rpow_le_rpow (abs_nonneg _) _ (by norm_num)
  calc |max 0 (1 - x ^ 2) - max 0 (1 - y ^ 2)| ≤ |(1 - x ^ 2) - (1 - y ^ 2)| := by
          simpa only [Real.dist_eq, NNReal.coe_one, one_mul, id_eq] using
            (LipschitzWith.const_max (Kf := 1) (f := id) LipschitzWith.id (0 : ℝ)).dist_le_mul
              (1 - x ^ 2) (1 - y ^ 2)
    _ = |x + y| * |x - y| := by
      rw [show (1 - x ^ 2) - (1 - y ^ 2) = -(x + y) * (x - y) by ring, abs_mul, abs_neg]
    _ ≤ 4 * |x - y| :=
      mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩)
        (abs_nonneg _)

private theorem slopeKernel_bound {x y : ℝ} (hx : x ∈ Icc (-2 : ℝ) 2)
    (hy : y ∈ Icc (-2 : ℝ) 2) :
    |slopeKernel x y| ≤ 4 ^ (1 / 4 : ℝ) * |x - y| ^ (-(3 / 4) : ℝ) := by
  by_cases h : x = y
  · simp [h, slopeKernel, zero_rpow]
  have hp : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr h)
  rw [slopeKernel, abs_div]
  calc |quarterProfile x - quarterProfile y| / |x - y|
      ≤ (4 ^ (1 / 4 : ℝ) * |x - y| ^ (1 / 4 : ℝ)) / |x - y| :=
        div_le_div_of_nonneg_right (quarter_holder hx hy) hp.le
    _ = 4 ^ (1 / 4 : ℝ) * |x - y| ^ (-(3 / 4) : ℝ) := by
      rw [mul_div_assoc, ← rpow_sub_one hp.ne']
      norm_num


private noncomputable abbrev boxMeasure : Measure ℝ :=
  volume.restrict (Icc (-2 : ℝ) 2)

private theorem intervalIntegrable_abs_power :
    IntervalIntegrable (fun x : ℝ => |x| ^ (-(3 / 4) : ℝ)) volume (-4) 4 := by
  have hi : IntervalIntegrable (fun x : ℝ => |x| ^ (-(3 / 4) : ℝ)) volume 0 4 := by
    refine (intervalIntegral.intervalIntegrable_rpow' (r := -(3 / 4 : ℝ))
      (by norm_num)).congr ?_
    intro x hx
    rw [uIoc_of_le (by norm_num)] at hx
    change x ^ (-(3 / 4) : ℝ) = |x| ^ (-(3 / 4) : ℝ)
    rw [abs_of_nonneg hx.1.le]
  have hn : IntervalIntegrable (fun x : ℝ => |x| ^ (-(3 / 4) : ℝ)) volume (-4) 0 := by
    rw [IntervalIntegrable.iff_comp_neg]
    simpa only [neg_neg, neg_zero, abs_neg] using hi.symm
  exact hn.trans hi

private theorem slopeKernel_integral_bound {y : ℝ} (hy : y ∈ Icc (-2 : ℝ) 2) :
    Integrable (fun x => slopeKernel x y) boxMeasure ∧
      (∫ x, ‖slopeKernel x y‖ ∂boxMeasure) ≤
        4 ^ (1 / 4 : ℝ) * ∫ z in (-4 : ℝ)..4, |z| ^ (-(3 / 4) : ℝ) := by
  let f : ℝ → ℝ := fun z => |z| ^ (-(3 / 4) : ℝ)
  have hf : IntervalIntegrable f volume (-4) 4 := intervalIntegrable_abs_power
  have hsmall : IntervalIntegrable f volume (-2 - y) (2 - y) := by
    apply hf.mono_set
    rw [uIcc_of_le (by linarith), uIcc_of_le (by norm_num)]
    exact Icc_subset_Icc (by linarith [hy.2]) (by linarith [hy.1])
  have hshift : IntervalIntegrable (fun x => f (x - y)) volume (-2) 2 := by
    convert hsmall.comp_sub_right y using 1 <;> ring
  have hbound : Integrable (fun x => 4 ^ (1 / 4 : ℝ) * f (x - y)) boxMeasure :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).1 (hshift.const_mul _)
  have hms : Measurable (fun x => slopeKernel x y) :=
    (continuous_quarterProfile.measurable.sub measurable_const).div
      (measurable_id.sub measurable_const)
  have hle : ∀ᵐ x ∂boxMeasure, ‖slopeKernel x y‖ ≤ 4 ^ (1 / 4 : ℝ) * f (x - y) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx
    simpa only [Real.norm_eq_abs] using slopeKernel_bound hx hy
  have hsi := hbound.mono' hms.aestronglyMeasurable hle
  refine ⟨hsi, (integral_mono_ae hsi.norm hbound hle).trans ?_⟩
  change (∫ x in Icc (-2 : ℝ) 2, 4 ^ (1 / 4 : ℝ) * f (x - y)) ≤ _
  rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_comp_sub_right]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [intervalIntegral.integral_of_le (by linarith : (-2 : ℝ) - y ≤ 2 - y),
    intervalIntegral.integral_of_le (by norm_num : (-4 : ℝ) ≤ 4)]
  exact setIntegral_mono_set hf.1 (ae_of_all _ (fun _ => rpow_nonneg (abs_nonneg _) _))
    (ae_of_all _ (Ioc_subset_Ioc (by linarith [hy.2]) (by linarith [hy.1])))

private theorem pairing_integrable : Integrable pairing (boxMeasure.prod boxMeasure) := by
  rw [integrable_prod_iff' pairing_measurable.aestronglyMeasurable]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with y hy
    change Integrable (fun x => 2 * deriv quarterProfile y * slopeKernel x y) boxMeasure
    exact (slopeKernel_integral_bound hy).1.const_mul _
  · let C : ℝ := 4 ^ (1 / 4 : ℝ) * ∫ z in (-4 : ℝ)..4, |z| ^ (-(3 / 4) : ℝ)
    have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => ‖pairing (p.2, p.1)‖)
        (boxMeasure.prod boxMeasure) :=
      (pairing_measurable.comp measurable_swap).norm.aestronglyMeasurable
    refine (quarter_deriv_integrable.norm.const_mul (2 * C)).mono' hm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with y hy
    change ‖∫ x, ‖2 * deriv quarterProfile y * slopeKernel x y‖ ∂boxMeasure‖ ≤
      2 * C * ‖deriv quarterProfile y‖
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    simp_rw [norm_mul, norm_ofNat]
    rw [integral_const_mul]
    calc 2 * ‖deriv quarterProfile y‖ * (∫ x, ‖slopeKernel x y‖ ∂boxMeasure)
        ≤ 2 * ‖deriv quarterProfile y‖ * C :=
          mul_le_mul_of_nonneg_left (slopeKernel_integral_bound hy).2 (by positivity)
      _ = _ := by ring

private theorem boundary_integrable : Integrable quarterExterior boxMeasure := by
  have hc : ContinuousOn quarterExterior (Icc (-1 : ℝ) 1) := by
    apply continuous_quarterProfile.continuousOn.pow 2 |>.mul
    apply ContinuousOn.add
    · refine (continuousOn_const.sub continuousOn_id).inv₀ ?_
      intro x hx
      change 2 - x ≠ 0
      linarith [hx.2]
    · refine (continuousOn_const.add continuousOn_id).inv₀ ?_
      intro x hx
      change 2 + x ≠ 0
      linarith [hx.1]
  have h : IntegrableOn quarterExterior (Icc (-1 : ℝ) 1) volume :=
    hc.integrableOn_compact isCompact_Icc
  have hout : IntegrableOn quarterExterior ((Icc (-1 : ℝ) 1)ᶜ) := by
    refine (show IntegrableOn (fun _ : ℝ => (0 : ℝ)) ((Icc (-1 : ℝ) 1)ᶜ) from
      integrable_zero _ _ _).congr_fun ?_ isClosed_Icc.measurableSet.compl
    intro x hx
    simp [quarterExterior, quarter_zero (fun h => hx (Ioo_subset_Icc_self h))]
  have h' := h.union hout
  rw [union_compl_self] at h'
  exact h'.mono_set (subset_univ _)

/-- Integrate the derivative of `(x - y) * (dslope g x y)²`, using the continuous extension of the
slope at `x`. Split the integration interval where `g` can fail to be differentiable. -/
private theorem integral_energy_section {x : ℝ} (hx : x ∈ Ioo (-2 : ℝ) 2)
    (hx₁ : x ≠ -1) (hx₂ : x ≠ 1) :
    (∫ y, quarterEnergyKernel (x, y) ∂boxMeasure) =
      -quarterExterior x + ∫ y, pairing (x, y) ∂boxMeasure := by
  let d := dslope quarterProfile x
  let F : ℝ → ℝ := fun y => (x - y) * d y ^ 2
  let D : ℝ → ℝ := fun y => d y ^ 2 - 2 * deriv quarterProfile y * d y
  have hdc : Continuous d := dslope_cont (quarter_diff hx₁ hx₂)
  have hFc : Continuous F := (continuous_const.sub continuous_id).mul (hdc.pow 2)
  have hEd : Integrable (fun y => d y ^ 2) boxMeasure :=
    (hdc.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have hd' : Integrable (fun y => 2 * deriv quarterProfile y * d y) boxMeasure := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hdc.continuousOn
      (s := Icc (-2 : ℝ) 2)
    refine (quarter_deriv_integrable.norm.const_mul (2 * C)).mono' ?_ ?_
    · exact (measurable_const.mul (measurable_deriv _)).mul hdc.measurable |>.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with y hy
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      calc 2 * ‖deriv quarterProfile y‖ * ‖d y‖ ≤
          2 * ‖deriv quarterProfile y‖ * C := by gcongr; exact hC y hy
        _ = _ := by ring
  have hD : IntervalIntegrable D volume (-2) 2 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).2 (hEd.sub hd')
  have hFb {y : ℝ} (hy : y ≠ x) :
      F y = (quarterProfile x - quarterProfile y) ^ 2 / (x - y) := by
    dsimp [F, d]
    rw [← slopeKernel_eq_dslope hy, slopeKernel]
    field_simp [sub_ne_zero.mpr (Ne.symm hy)]
  have hFd : ∀ y, y ≠ -1 → y ≠ 1 → HasDerivAt F (D y) y := by
    intro y hy₁ hy₂
    by_cases hy : y = x
    · subst y
      apply hasDerivAt_iff_tendsto_slope.mpr
      have ht : Tendsto (fun y => -(d y ^ 2)) (𝓝[≠] x) (𝓝 (D x)) := by
        have hc := ((hdc.pow 2).neg.continuousAt : ContinuousAt (fun y => -(d y ^ 2)) x)
        convert hc.tendsto.mono_left nhdsWithin_le_nhds using 1
        simp [D, d, dslope_same]
        ring
      refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin (a := x) (s := {x}ᶜ)] with y hy
      have hne : y ≠ x := hy
      rw [slope_def_field]
      dsimp [F]
      field_simp [sub_ne_zero.mpr hne]
      ring
    · have hv := (((quarter_diff hy₁ hy₂).hasDerivAt.const_sub
        (quarterProfile x)).pow 2).div ((hasDerivAt_id y).const_sub x)
          (sub_ne_zero.mpr (Ne.symm hy))
      refine (hv.congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards [isOpen_ne.mem_nhds hy] with z hz
        exact hFb hz
      · dsimp [D, d]
        rw [← slopeKernel_eq_dslope hy, slopeKernel]
        simp only [pow_one]
        field_simp [sub_ne_zero.mpr (Ne.symm hy)]
        ring
  have hFTC {a b : ℝ} (hab : a ≤ b) (ha : -2 ≤ a) (hb : b ≤ 2)
      (hh : ∀ y ∈ Ioo a b, y ≠ -1 ∧ y ≠ 1) :
      (∫ y in a..b, D y) = F b - F a := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hFc.continuousOn
      (fun y hy => hFd y (hh y hy).1 (hh y hy).2)
    apply hD.mono_set
    rw [uIcc_of_le hab, uIcc_of_le (by norm_num)]
    exact Icc_subset_Icc ha hb
  have hpart {a b : ℝ} (hab : a ≤ b) (ha : -2 ≤ a) (hb : b ≤ 2) :
      IntervalIntegrable D volume a b := by
    apply hD.mono_set
    rw [uIcc_of_le hab, uIcc_of_le (by norm_num)]
    exact Icc_subset_Icc ha hb
  have hmain : (∫ y in (-2 : ℝ)..2, D y) = F 2 - F (-2) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hpart (a := -2) (b := 1) (by norm_num) le_rfl (by norm_num))
        (hpart (a := 1) (b := 2) (by norm_num) (by norm_num) le_rfl),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hpart (a := -2) (b := -1) (by norm_num) le_rfl (by norm_num))
        (hpart (a := -1) (b := 1) (by norm_num) (by norm_num) (by norm_num)),
      hFTC (a := -2) (b := -1) (by norm_num) le_rfl (by norm_num)
        (fun y hy => ⟨by linarith [hy.2], by linarith [hy.2]⟩),
      hFTC (a := -1) (b := 1) (by norm_num) (by norm_num) (by norm_num)
        (fun y hy => ⟨hy.1.ne', hy.2.ne⟩),
      hFTC (a := 1) (b := 2) (by norm_num) (by norm_num) le_rfl
        (fun y hy => ⟨by linarith [hy.1], hy.1.ne'⟩)]
    ring
  have hQ : (fun y => d y ^ 2) =ᵐ[boxMeasure] (fun y => quarterEnergyKernel (x, y)) := by
    filter_upwards [ae_restrict_of_ae ((countable_singleton x).ae_notMem volume)] with y hy
    dsimp [d, quarterEnergyKernel]
    rw [← slopeKernel_eq_dslope hy, slopeKernel, div_pow]
  have hP : (fun y => 2 * deriv quarterProfile y * d y) =ᵐ[boxMeasure]
      (fun y => pairing (x, y)) := by
    filter_upwards [ae_restrict_of_ae ((countable_singleton x).ae_notMem volume)] with y hy
    simp [pairing, d, ← slopeKernel_eq_dslope hy]
  rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc] at hmain
  change (∫ y, D y ∂boxMeasure) = F 2 - F (-2) at hmain
  rw [show (fun y => D y) = (fun y => d y ^ 2 - 2 * deriv quarterProfile y * d y) by rfl,
    integral_sub hEd hd', integral_congr_ae hQ, integral_congr_ae hP,
    hFb (by linarith [hx.2] : (2 : ℝ) ≠ x), hFb (by linarith [hx.1] : (-2 : ℝ) ≠ x),
    quarter_zero (x := 2) (by norm_num), quarter_zero (x := -2) (by norm_num)] at hmain
  simp only [sub_zero] at hmain
  calc (∫ y, quarterEnergyKernel (x, y) ∂boxMeasure) =
        (quarterProfile x ^ 2 / (x - 2) - quarterProfile x ^ 2 / (x - -2)) +
          ∫ y, pairing (x, y) ∂boxMeasure := by linarith
    _ = _ := by
      rw [quarterExterior, show x - 2 = -(2 - x) by ring, div_neg,
        show x - -2 = 2 + x by ring]
      simp only [div_eq_mul_inv]
      ring

private theorem energy_box (hfin : hHalfSq quarterProfile ≠ ⊤) :
    (∫ p, quarterEnergyKernel p ∂(boxMeasure.prod boxMeasure)) =
      -(∫ x, quarterExterior x ∂boxMeasure) +
        ∫ y, ∫ x, pairing (x, y) ∂boxMeasure ∂boxMeasure := by
  have hae : ∀ᵐ x ∂boxMeasure, x ∈ Ioo (-2 : ℝ) 2 ∧ x ≠ -1 ∧ x ≠ 1 := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc,
      ae_restrict_of_ae ((countable_singleton (-2 : ℝ)).ae_notMem volume),
      ae_restrict_of_ae ((countable_singleton (2 : ℝ)).ae_notMem volume),
      ae_restrict_of_ae ((countable_singleton (-1 : ℝ)).ae_notMem volume),
      ae_restrict_of_ae ((countable_singleton (1 : ℝ)).ae_notMem volume)] with x hx h₁ h₂ h₃ h₄
    exact ⟨⟨lt_of_le_of_ne hx.1 (Ne.symm h₁), lt_of_le_of_ne hx.2 h₂⟩, h₃, h₄⟩
  have hi : Integrable quarterEnergyKernel ((volume : Measure ℝ).prod volume) :=
    integrable_quarterEnergyKernel hfin
  have hle : boxMeasure ≤ volume := Measure.restrict_le_self
  have hE := hi.mono_measure (Measure.prod_mono hle hle)
  rw [integral_prod _ hE,
    integral_congr_ae (hae.mono fun x hx => integral_energy_section hx.1 hx.2.1 hx.2.2)]
  have hneg : Integrable (fun x => -quarterExterior x) boxMeasure := boundary_integrable.neg
  rw [integral_add hneg pairing_integrable.integral_prod_left,
    integral_neg, integral_integral_swap (f := fun x y => pairing (x, y)) pairing_integrable]

private noncomputable abbrev boxLog (x : ℝ) : ℝ :=
  Real.log (2 + x) - Real.log (2 - x)

/-- Removing the diagonal singularity on the larger interval adds its endpoint logarithm to the
negative finite Hilbert transform. -/
private theorem slopeKernel_integral {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) :
    (∫ x, slopeKernel x y ∂boxMeasure) =
      -finiteHilbert (1 / 4) y + quarterProfile y * boxLog y := by
  have hybox : y ∈ Icc (-2 : ℝ) 2 :=
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hfull : IntervalIntegrable (fun x => slopeKernel x y) volume (-2) 2 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).2
      (slopeKernel_integral_bound hybox).1
  have hpart {a b : ℝ} (hab : a ≤ b) (ha : -2 ≤ a) (hb : b ≤ 2) :
      IntervalIntegrable (fun x => slopeKernel x y) volume a b := by
    apply hfull.mono_set
    rw [uIcc_of_le hab, uIcc_of_le (by norm_num)]
    exact Icc_subset_Icc ha hb
  have hl : (∫ x in (-2 : ℝ)..(-1), slopeKernel x y) =
      quarterProfile y * Real.log ((y + 2) / (y + 1)) := by
    calc (∫ x in (-2 : ℝ)..(-1), slopeKernel x y)
        = ∫ x in (-2 : ℝ)..(-1), quarterProfile y * (y - x)⁻¹ := by
          apply intervalIntegral.integral_congr
          intro x hx
          rw [uIcc_of_le (by norm_num)] at hx
          change (quarterProfile x - quarterProfile y) / (x - y) = _
          rw [quarter_zero (x := x) (fun h => not_lt_of_ge hx.2 h.1)]
          rw [show x - y = -(y - x) by ring, zero_sub, neg_div_neg_eq, div_eq_mul_inv]
      _ = _ := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_left (fun x : ℝ => x⁻¹),
          integral_inv_of_pos (by linarith [hy.1]) (by linarith [hy.1])]
        ring_nf
  have hr : (∫ x in (1 : ℝ)..2, slopeKernel x y) =
      -(quarterProfile y * Real.log ((2 - y) / (1 - y))) := by
    calc (∫ x in (1 : ℝ)..2, slopeKernel x y)
        = ∫ x in (1 : ℝ)..2, -quarterProfile y * (x - y)⁻¹ := by
          apply intervalIntegral.integral_congr
          intro x hx
          rw [uIcc_of_le (by norm_num)] at hx
          change (quarterProfile x - quarterProfile y) / (x - y) = _
          rw [quarter_zero (x := x) (fun h => not_lt_of_ge hx.1 h.2), zero_sub, div_eq_mul_inv]
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right,
          integral_inv_of_pos (by linarith [hy.2]) (by linarith [hy.2]), neg_mul]
  have hm : (∫ x in (-1 : ℝ)..1, slopeKernel x y) =
      -finiteHilbert (1 / 4) y + quarterProfile y * Real.log ((1 + y) / (1 - y)) := by
    have h : (∫ x in (-1 : ℝ)..1, slopeKernel x y) =
        -(∫ x in (-1 : ℝ)..1, ((1 - x ^ 2) ^ (1 / 4 : ℝ) -
          (1 - y ^ 2) ^ (1 / 4 : ℝ)) / (y - x)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(countable_singleton (1 : ℝ)).ae_notMem volume] with x hx₁ hx
      rw [uIoc_of_le (by norm_num)] at hx
      have hxo : x ∈ Ioo (-1 : ℝ) 1 := ⟨hx.1, lt_of_le_of_ne hx.2 hx₁⟩
      rw [slopeKernel, quarter_formula hxo, quarter_formula hy,
        show x - y = -(y - x) by ring, div_neg]
    rw [h, finiteHilbert, quarter_formula hy]
    ring
  change (∫ x in Icc (-2 : ℝ) 2, slopeKernel x y) = _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hpart (a := -2) (b := 1) (by norm_num) le_rfl (by norm_num))
      (hpart (a := 1) (b := 2) (by norm_num) (by norm_num) le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hpart (a := -2) (b := -1) (by norm_num) le_rfl (by norm_num))
      (hpart (a := -1) (b := 1) (by norm_num) (by norm_num) (by norm_num)),
    hl, hm, hr, boxLog,
    Real.log_div (by linarith [hy.1]) (by linarith [hy.1]),
    Real.log_div (by linarith [hy.1]) (by linarith [hy.2]),
    Real.log_div (by linarith [hy.2]) (by linarith [hy.2]),
    add_comm y (2 : ℝ), add_comm y (1 : ℝ)]
  ring

private noncomputable abbrev logCorrection (x : ℝ) : ℝ :=
  (2 * deriv quarterProfile x) * (quarterProfile x * boxLog x)

private theorem continuousOn_boxLog : ContinuousOn boxLog (Icc (-1 : ℝ) 1) := by
  refine ((continuousOn_const.add continuousOn_id).log ?_).sub
    ((continuousOn_const.sub continuousOn_id).log ?_)
  · intro x hx
    change 2 + x ≠ 0
    linarith [hx.1]
  · intro x hx
    change 2 - x ≠ 0
    linarith [hx.2]

private theorem integrableOn_logCorrection : IntegrableOn logCorrection (Icc (-1 : ℝ) 1) := by
  have hI : IntegrableOn (deriv quarterProfile) (Icc (-1 : ℝ) 1) :=
    quarter_deriv_integrable.mono_set (Icc_subset_Icc (by norm_num) (by norm_num))
  have hc : ContinuousOn (fun x => quarterProfile x * boxLog x) (Icc (-1 : ℝ) 1) :=
    continuous_quarterProfile.continuousOn.mul continuousOn_boxLog
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact (hI.const_mul 2).mul_bdd (hc.aestronglyMeasurable measurableSet_Icc)
    ((ae_restrict_mem measurableSet_Icc).mono fun x hx => hC x hx)

/-- The derivative of `g² * boxLog` has zero integral because `g` vanishes at both endpoints. -/
private theorem logCorrection_cancel :
    (∫ x in Icc (-1 : ℝ) 1, logCorrection x) = -(∫ x, quarterExterior x ∂boxMeasure) := by
  let G : ℝ → ℝ := fun x => quarterProfile x ^ 2 * boxLog x
  have hGc : ContinuousOn G (Icc (-1 : ℝ) 1) :=
    (continuous_quarterProfile.continuousOn.pow 2).mul continuousOn_boxLog
  have hGc' : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt G (logCorrection x + quarterExterior x) x := by
    intro x hx
    have hl : HasDerivAt boxLog ((2 + x)⁻¹ + (2 - x)⁻¹) x := by
      have h₁ := ((hasDerivAt_id x).const_add 2).log (by
        change 2 + x ≠ 0
        linarith [hx.1])
      have h₂ := ((hasDerivAt_id x).const_sub 2).log (by
        change 2 - x ≠ 0
        linarith [hx.2])
      refine (h₁.sub h₂).congr_deriv ?_
      simp [div_eq_mul_inv]
    refine
      ((((hasDerivAt_quarterProfile hx).differentiableAt.hasDerivAt).pow 2).mul hl).congr_deriv ?_
    dsimp [logCorrection, quarterExterior]
    ring
  have hB : IntegrableOn quarterExterior (Icc (-1 : ℝ) 1) :=
    (show IntegrableOn quarterExterior (Icc (-2 : ℝ) 2) volume from
      boundary_integrable).mono_set (Icc_subset_Icc (by norm_num) (by norm_num))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
    hGc hGc' ((intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).2
      (integrableOn_logCorrection.add hB))
  rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc,
    integral_add integrableOn_logCorrection hB] at hFTC
  have he : (∫ x, quarterExterior x ∂boxMeasure) = ∫ x in Icc (-1 : ℝ) 1, quarterExterior x := by
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc
      (Icc_subset_Icc (by norm_num) (by norm_num)) fun x hx => by
        simp [quarterExterior, quarter_zero (fun h => hx.2 (Ioo_subset_Icc_self h))]
  unfold G at hFTC
  rw [quarter_zero (by norm_num : (1 : ℝ) ∉ Ioo (-1) 1),
    quarter_zero (by norm_num : (-1 : ℝ) ∉ Ioo (-1) 1)] at hFTC
  norm_num at hFTC
  rw [he]
  linarith

/-- The quarter-profile energy is `-2 ∫ g' 𝓗_{1/4}`, after the endpoint terms cancel the
exterior integrals. -/
theorem hHalfSq_quarterProfile_eq_of_ne_top (hfin : hHalfSq quarterProfile ≠ ⊤) :
    (hHalfSq quarterProfile).toReal =
      -2 * ∫ t in (-1 : ℝ)..1, deriv quarterProfile t * finiteHilbert (1 / 4) t := by
  rw [hHalfSq_eq_box_add_exterior hfin]
  change (∫ p, quarterEnergyKernel p ∂(boxMeasure.prod boxMeasure)) +
    2 * (∫ x, quarterExterior x ∂boxMeasure) = _
  rw [energy_box hfin]
  let V : ℝ → ℝ := fun y => ∫ x, pairing (x, y) ∂boxMeasure
  have hV : Integrable V boxMeasure := pairing_integrable.integral_prod_right
  have hVi : IntegrableOn V (Icc (-1 : ℝ) 1) :=
    (show IntegrableOn V (Icc (-2 : ℝ) 2) volume from
      hV).mono_set (Icc_subset_Icc (by norm_num) (by norm_num))
  have hVres : (∫ y, V y ∂boxMeasure) = ∫ y in Icc (-1 : ℝ) 1, V y := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc
      (Icc_subset_Icc (by norm_num) (by norm_num))
    intro y hy
    have hz := (quarter_diff_outside hy.2).deriv
    simp [V, pairing, hz]
  have hVpt : V =ᵐ[volume.restrict (Icc (-1 : ℝ) 1)]
      (fun y => -2 * (deriv quarterProfile y * finiteHilbert (1 / 4) y) + logCorrection y) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc,
      ae_restrict_of_ae ((countable_singleton (-1 : ℝ)).ae_notMem volume),
      ae_restrict_of_ae ((countable_singleton (1 : ℝ)).ae_notMem volume)] with y hy h₁ h₂
    have hyo : y ∈ Ioo (-1 : ℝ) 1 := ⟨lt_of_le_of_ne hy.1 (Ne.symm h₁), lt_of_le_of_ne hy.2 h₂⟩
    change (∫ x, (2 * deriv quarterProfile y) * slopeKernel x y ∂boxMeasure) =
      -2 * (deriv quarterProfile y * finiteHilbert (1 / 4) y) + logCorrection y
    rw [integral_const_mul, slopeKernel_integral hyo]
    dsimp [logCorrection]
    ring
  have hh : IntegrableOn (fun y => -2 * (deriv quarterProfile y * finiteHilbert (1 / 4) y))
      (Icc (-1 : ℝ) 1) := by
    apply (hVi.sub integrableOn_logCorrection).congr
    filter_upwards [hVpt] with y hy
    change V y - logCorrection y = _
    rw [hy, add_sub_cancel_right]
  change -(∫ x, quarterExterior x ∂boxMeasure) + (∫ y, V y ∂boxMeasure) +
    2 * (∫ x, quarterExterior x ∂boxMeasure) = _
  rw [hVres, integral_congr_ae hVpt, integral_add hh integrableOn_logCorrection,
    logCorrection_cancel, integral_const_mul]
  have hInterval : (∫ t in Icc (-1 : ℝ) 1, deriv quarterProfile t * finiteHilbert (1 / 4) t) =
      ∫ t in (-1 : ℝ)..1, deriv quarterProfile t * finiteHilbert (1 / 4) t := by
    rw [intervalIntegral.integral_of_le (by norm_num), integral_Icc_eq_integral_Ioc]
  rw [hInterval]
  ring

end Erdos1131.Cutoff
