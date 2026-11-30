module

public import Erdos1131.Lower.CutoffProfile
public import Erdos1131.Lower.Smoothing
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The part of the quarter profile energy outside a box containing its support. -/

@[expose] public section

open Filter MeasureTheory Real Set

namespace Erdos1131.Cutoff

noncomputable def quarterEnergyKernel (p : ℝ × ℝ) : ℝ :=
  (quarterProfile p.1 - quarterProfile p.2) ^ 2 / (p.1 - p.2) ^ 2

noncomputable def quarterExterior (x : ℝ) : ℝ :=
  quarterProfile x ^ 2 * ((2 - x)⁻¹ + (2 + x)⁻¹)

theorem measurable_quarterEnergyKernel : Measurable quarterEnergyKernel := by
  unfold quarterEnergyKernel
  have hg := continuous_quarterProfile.measurable
  fun_prop

theorem integrable_quarterEnergyKernel (hfin : hHalfSq quarterProfile ≠ ⊤) :
    Integrable quarterEnergyKernel := by
  refine ⟨measurable_quarterEnergyKernel.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun p => ?_)).mpr hfin.lt_top⟩
  unfold quarterEnergyKernel
  positivity

private theorem integral_Ioi_sub_sq_inv {x b : ℝ} (hx : x < b) :
    ∫ y in Ioi b, ((y - x) ^ 2)⁻¹ = (b - x)⁻¹ := by
  have he : (fun y : ℝ => y + -x) ⁻¹' Ioi (b - x) = Ioi b := by
    ext y
    simp [mem_Ioi, sub_eq_add_neg]
  have ht := (measurePreserving_add_right (volume : Measure ℝ) (-x)).setIntegral_preimage_emb
    (MeasurableEquiv.addRight (-x)).measurableEmbedding
    (fun y : ℝ => (y ^ 2)⁻¹) (Ioi (b - x))
  rw [he] at ht
  simp only [← sub_eq_add_neg] at ht
  rw [ht]
  have hp := integral_Ioi_rpow_of_lt (a := -2) (by norm_num) (sub_pos.mpr hx)
  norm_num [Real.rpow_neg_one] at hp
  rw [← hp]

private theorem integral_quarterEnergyKernel_compl {x : ℝ}
    (hi : Integrable (fun y => quarterEnergyKernel (x, y))) :
    ∫ y in (Icc (-2 : ℝ) 2)ᶜ, quarterEnergyKernel (x, y) = quarterExterior x := by
  have hset : (Icc (-2 : ℝ) 2)ᶜ = Iio (-2) ∪ Ioi 2 := by
    ext y
    simp only [mem_compl_iff, mem_Icc, not_and_or, not_le, mem_union, mem_Iio, mem_Ioi]
  have hdisj : Disjoint (Iio (-2 : ℝ)) (Ioi 2) := by
    refine disjoint_left.mpr fun y hy hy' => ?_
    exact (show ¬ (2 : ℝ) < -2 by norm_num) (hy'.trans hy)
  rw [hset, setIntegral_union hdisj measurableSet_Ioi hi.integrableOn hi.integrableOn]
  have hr : ∫ y in Ioi (2 : ℝ), quarterEnergyKernel (x, y) =
      quarterProfile x ^ 2 * (2 - x)⁻¹ := by
    by_cases hx : |x| < 1
    · have hx' := abs_lt.mp hx
      rw [← integral_Ioi_sub_sq_inv (show x < 2 by linarith [hx'.2]),
        ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
      have hy' : ¬ |y| < 1 := by
        have hy0 : 2 < y := hy
        exact fun h => (not_lt_of_ge (by linarith : 1 ≤ y)) (abs_lt.mp h).2
      rw [quarterEnergyKernel, show quarterProfile y = 0 by simp [quarterProfile, hy'],
        sub_zero, div_eq_mul_inv, show (x - y) ^ 2 = (y - x) ^ 2 by ring]
    · have hx' : quarterProfile x = 0 := by simp [quarterProfile, hx]
      rw [hx', zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul]
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
      have hy' : ¬ |y| < 1 := by
        have hy0 : 2 < y := hy
        exact fun h => (not_lt_of_ge (by linarith : 1 ≤ y)) (abs_lt.mp h).2
      rw [quarterEnergyKernel, hx', show quarterProfile y = 0 by simp [quarterProfile, hy']]
      simp
  have hl : ∫ y in Iio (-2 : ℝ), quarterEnergyKernel (x, y) =
      quarterProfile x ^ 2 * (2 + x)⁻¹ := by
    by_cases hx : |x| < 1
    · have hx' := abs_lt.mp hx
      have hp : (fun y : ℝ => -y) ⁻¹' Ioi 2 = Iio (-2) := by ext y; simp
      have ht := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding
        (fun y : ℝ => ((y - -x) ^ 2)⁻¹) (Ioi 2)
      rw [hp] at ht
      have htail := integral_Ioi_sub_sq_inv (show -x < 2 by linarith [hx'.1])
      rw [sub_neg_eq_add] at htail
      rw [← htail, ← ht, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Iio fun y hy => ?_
      have hy' : ¬ |y| < 1 := by
        have hy0 : y < -2 := hy
        exact fun h => (not_lt_of_ge (by linarith : y ≤ -1)) (abs_lt.mp h).1
      rw [quarterEnergyKernel, show quarterProfile y = 0 by simp [quarterProfile, hy'],
        sub_zero, div_eq_mul_inv, show (-y - -x) = x - y by ring]
    · have hx' : quarterProfile x = 0 := by simp [quarterProfile, hx]
      rw [hx', zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul]
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
      have hy' : ¬ |y| < 1 := by
        have hy0 : y < -2 := hy
        exact fun h => (not_lt_of_ge (by linarith : y ≤ -1)) (abs_lt.mp h).1
      rw [quarterEnergyKernel, hx', show quarterProfile y = 0 by simp [quarterProfile, hy']]
      simp
  rw [hl, hr, quarterExterior, mul_add, add_comm]

/-- Split the energy into its integral on the box and the two symmetric exterior terms. -/
theorem hHalfSq_eq_box_add_exterior (hfin : hHalfSq quarterProfile ≠ ⊤) :
    (hHalfSq quarterProfile).toReal =
      (∫ p, quarterEnergyKernel p ∂((volume.restrict (Icc (-2 : ℝ) 2)).prod
        (volume.restrict (Icc (-2 : ℝ) 2)))) +
      2 * ∫ x in Icc (-2 : ℝ) 2, quarterExterior x := by
  let s := Icc (-2 : ℝ) 2
  let μ := (volume : Measure ℝ).restrict s
  let ν := (volume : Measure ℝ).restrict sᶜ
  have hs : MeasurableSet s := measurableSet_Icc
  have hv : μ + ν = volume := Measure.restrict_add_restrict_compl hs
  have hi := integrable_quarterEnergyKernel hfin
  have hin (α β : Measure ℝ) [SFinite β] (ha : α ≤ volume) (hb : β ≤ volume) :
      Integrable quarterEnergyKernel (α.prod β) := hi.mono_measure (Measure.prod_mono ha hb)
  have hm : μ ≤ volume := Measure.restrict_le_self
  have hn : ν ≤ volume := Measure.restrict_le_self
  have hμμ := hin μ μ hm hm
  have hμν := hin μ ν hm hn
  have hνμ := hin ν μ hn hm
  have hνν := hin ν ν hn hn
  have hex : ∫ p, quarterEnergyKernel p ∂μ.prod ν = ∫ x, quarterExterior x ∂μ := by
    rw [integral_prod _ hμν]
    apply integral_congr_ae
    have hi' : Integrable quarterEnergyKernel ((volume : Measure ℝ).prod volume) := hi
    filter_upwards [ae_restrict_of_ae hi'.prod_right_ae] with x hx
    exact integral_quarterEnergyKernel_compl hx
  have hswap : ∫ p, quarterEnergyKernel p ∂ν.prod μ =
      ∫ p, quarterEnergyKernel p ∂μ.prod ν := by
    rw [← integral_prod_swap]
    apply integral_congr_ae
    exact Eventually.of_forall fun p => by
      simp only [quarterEnergyKernel, Prod.fst_swap, Prod.snd_swap]
      rw [← neg_sub, neg_sq, ← neg_sub p.1 p.2, neg_sq]
  have hz : ∫ p, quarterEnergyKernel p ∂ν.prod ν = 0 := by
    rw [Measure.prod_restrict]
    refine setIntegral_eq_zero_of_forall_eq_zero fun p hp => ?_
    have hzero (y : ℝ) (hy : y ∈ sᶜ) : quarterProfile y = 0 := by
      rw [quarterProfile, ite_eq_right]
      exact fun h => hy ⟨by linarith [(abs_lt.mp h).1], by linarith [(abs_lt.mp h).2]⟩
    simp [quarterEnergyKernel, hzero _ hp.1, hzero _ hp.2]
  have hval : (hHalfSq quarterProfile).toReal = ∫ p, quarterEnergyKernel p := by
    rw [integral_eq_lintegral_of_nonneg_ae _ hi.aestronglyMeasurable]
    · rfl
    · exact Eventually.of_forall fun p => by unfold quarterEnergyKernel; positivity
  conv_lhs =>
    rw [hval, Measure.volume_eq_prod, ← hv, Measure.prod_add, Measure.add_prod,
      Measure.add_prod, integral_add_measure (hμμ.add_measure hνμ) (hμν.add_measure hνν),
      integral_add_measure hμμ hνμ, integral_add_measure hμν hνν, hswap, hex, hz]
  change (∫ p, quarterEnergyKernel p ∂μ.prod μ) + (∫ x, quarterExterior x ∂μ) +
      ((∫ x, quarterExterior x ∂μ) + 0) = _
  ring

end Erdos1131.Cutoff
