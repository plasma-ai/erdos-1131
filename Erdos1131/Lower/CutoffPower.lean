module

public import Erdos1131.Lower.Smoothing
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Group.Prod

/-! # Power profile estimate for the homogeneous half-order seminorm -/

@[expose] public section

open MeasureTheory Real Set
open scoped ENNReal

namespace Erdos1131.Cutoff

private theorem lintegral_rpow_neg_half {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C) :
    (∫⁻ x in Ioo (0 : ℝ) a, ENNReal.ofReal (C * x ^ (-(1 / 2) : ℝ))) =
      ENNReal.ofReal (C * (2 * a ^ (1 / 2 : ℝ))) := by
  have hi := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := -(1 / 2)) ha).2
    (by norm_num)
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul C)
    ((ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun x hx =>
      mul_nonneg hC (Real.rpow_nonneg hx.1.le _)))]
  rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha.le,
    integral_rpow (Or.inl (by norm_num))]
  congr 2
  norm_num [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  ring

private theorem lintegral_inv_sq_Ioi {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C) :
    (∫⁻ t in Ioi a, ENNReal.ofReal (C / t ^ 2)) = ENNReal.ofReal (C / a) := by
  have hp (t : ℝ) : t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by
    rw [Real.rpow_neg_ofNat]
    simp
  simp_rw [div_eq_mul_inv, ← hp]
  have hi := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ha
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul C)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht =>
      mul_nonneg hC (Real.rpow_nonneg (ha.trans ht).le _)))]
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) ha]
  norm_num [Real.rpow_neg_one]

private theorem abs_sub_le_of_deriv_bound {ρ : ℝ → ℝ} {K : ℝ}
    (hρ : Continuous ρ) (hρ2 : ∀ u, 2 ≤ u → ρ u = 0)
    (hρd : ContDiffOn ℝ 1 ρ (Ioo 0 2)) (hK : 0 ≤ K)
    (hbound : ∀ u ∈ Ioo (0 : ℝ) 2, |deriv ρ u| ≤ K * u ^ (-(3 / 4) : ℝ))
    {y x : ℝ} (hy : 0 < y) (hyx : y < x) :
    |ρ x - ρ y| ≤ K * y ^ (-(3 / 4) : ℝ) * (x - y) := by
  have hseg (b : ℝ) (hyb : y < b) (hb : b ≤ 2) :
      |ρ b - ρ y| ≤ K * y ^ (-(3 / 4) : ℝ) * (b - y) := by
    have hd : DifferentiableOn ℝ ρ (Ioo y b) :=
      (hρd.differentiableOn (by norm_num)).mono (Ioo_subset_Ioo hy.le hb)
    obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope ρ hyb hρ.continuousOn hd
    have hc' : c ∈ Ioo (0 : ℝ) 2 := Ioo_subset_Ioo hy.le hb hc
    have h := (hbound c hc').trans <|
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hy hc.1.le (by norm_num)) hK
    rwa [he, abs_div, abs_of_pos (sub_pos.mpr hyb), div_le_iff₀ (sub_pos.mpr hyb)] at h
  -- Stop the mean value argument at the right edge of the support.
  by_cases hx : x ≤ 2
  · exact hseg x hyx hx
  by_cases hy' : 2 ≤ y
  · rw [hρ2 x (by linarith), hρ2 y hy', sub_self, abs_zero]
    positivity
  rw [hρ2 x (by linarith), ← hρ2 2 le_rfl]
  exact (hseg 2 (by linarith) le_rfl).trans
    (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

/-- The majorant for pairs with `x / 2 ≤ y < x`. -/
private noncomputable def nearBound (K : ℝ) : ℝ × ℝ → ℝ≥0∞ :=
  {p : ℝ × ℝ | p.1 ∈ Ioo 0 4 ∧ p.2 ∈ Ico (p.1 / 2) p.1}.indicator
    (fun p => ENNReal.ofReal (K ^ 2 * (p.1 / 2) ^ (-(3 / 2) : ℝ)))

private theorem measurable_nearBound (K : ℝ) : Measurable (nearBound K) := by
  unfold nearBound
  apply Measurable.indicator
  · simp_rw [Real.rpow_neg_eq_inv_rpow]
    have hp : Measurable (fun p : ℝ × ℝ => ((p.1 / 2)⁻¹) ^ (3 / 2 : ℝ)) :=
      (Real.continuous_rpow_const (by norm_num)).measurable.comp (by fun_prop)
    exact ((measurable_const.mul hp).ennreal_ofReal)
  exact (measurableSet_Ioo.preimage measurable_fst).inter
    ((measurableSet_le (measurable_fst.div_const 2) measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst))

private theorem lintegral_nearBound (K : ℝ) :
    (∫⁻ p : ℝ × ℝ, nearBound K p) =
      ENNReal.ofReal (4 * (2 : ℝ) ^ (1 / 2 : ℝ) * K ^ 2) := by
  rw [Measure.volume_eq_prod, lintegral_prod _ (measurable_nearBound K).aemeasurable]
  have hs : (fun x : ℝ => ∫⁻ y : ℝ, nearBound K (x, y)) =
      (Ioo 0 4).indicator
        (fun x => ENNReal.ofReal ((K ^ 2 * 2 ^ (1 / 2 : ℝ)) * x ^ (-(1 / 2) : ℝ))) := by
    funext x
    by_cases hx : x ∈ Ioo (0 : ℝ) 4
    · have hx0 := hx.1
      have hslice (y : ℝ) : nearBound K (x, y) =
          (Ico (x / 2) x).indicator (fun _ =>
            ENNReal.ofReal (K ^ 2 * (x / 2) ^ (-(3 / 2) : ℝ))) y := by
        simp [nearBound, hx.1, hx.2, indicator]
      simp_rw [hslice]
      rw [indicator_of_mem hx, lintegral_indicator measurableSet_Ico, setLIntegral_const,
        Real.volume_Ico, ← ENNReal.ofReal_mul (by positivity)]
      have he : x - x / 2 = x / 2 := by ring
      rw [he, mul_assoc, ← Real.rpow_add_one (half_pos hx0).ne',
        show -(3 / 2 : ℝ) + 1 = -(1 / 2) by norm_num,
        Real.div_rpow hx0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) (1 / 2),
        div_inv_eq_mul]
      congr 1
      ring
    · have hx' : ¬ (0 < x ∧ x < 4) := hx
      simp [nearBound, hx', indicator]
  rw [hs, lintegral_indicator measurableSet_Ioo,
    lintegral_rpow_neg_half (by norm_num) (by positivity)]
  congr 1
  have hr : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hr]
  ring

/-- The majorant for one squared value in a separated pair, in coordinates `(x, gap)`. -/
private noncomputable def farBound (K c : ℝ) : ℝ × ℝ → ℝ≥0∞ :=
  {p : ℝ × ℝ | p.1 ∈ Ioo 0 2 ∧ c * p.1 < p.2}.indicator
    (fun p => ENNReal.ofReal (2 * K ^ 2 * p.1 ^ (1 / 2 : ℝ) / p.2 ^ 2))

private theorem measurable_farBound (K c : ℝ) : Measurable (farBound K c) := by
  unfold farBound
  apply Measurable.indicator
  · have hp : Measurable (fun p : ℝ × ℝ => p.1 ^ (1 / 2 : ℝ)) :=
      (Real.continuous_rpow_const (by norm_num)).measurable.comp measurable_fst
    fun_prop
  exact (measurableSet_Ioo.preimage measurable_fst).inter
    (measurableSet_lt (measurable_const.mul measurable_fst) measurable_snd)

private theorem lintegral_farBound (K : ℝ) {c : ℝ} (hc : 0 < c) :
    (∫⁻ p : ℝ × ℝ, farBound K c p) =
      ENNReal.ofReal (4 * (2 : ℝ) ^ (1 / 2 : ℝ) * K ^ 2 / c) := by
  rw [Measure.volume_eq_prod, lintegral_prod _ (measurable_farBound K c).aemeasurable]
  have hs : (fun x : ℝ => ∫⁻ t : ℝ, farBound K c (x, t)) =
      (Ioo 0 2).indicator
        (fun x => ENNReal.ofReal ((2 * K ^ 2 / c) * x ^ (-(1 / 2) : ℝ))) := by
    funext x
    by_cases hx : x ∈ Ioo (0 : ℝ) 2
    · have hx0 := hx.1
      have hslice (t : ℝ) : farBound K c (x, t) =
          (Ioi (c * x)).indicator
            (fun t => ENNReal.ofReal (2 * K ^ 2 * x ^ (1 / 2 : ℝ) / t ^ 2)) t := by
        simp [farBound, hx.1, hx.2, indicator]
      simp_rw [hslice]
      rw [lintegral_indicator measurableSet_Ioi, lintegral_inv_sq_Ioi (mul_pos hc hx.1)
        (by positivity), indicator_of_mem hx]
      congr 1
      have he := Real.rpow_add_one hx.1.ne' (-(1 / 2) : ℝ)
      rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at he
      rw [he]
      field_simp [hx0.ne']
    · have hx' : ¬ (0 < x ∧ x < 2) := hx
      simp [farBound, hx', indicator]
  rw [hs, lintegral_indicator measurableSet_Ioo,
    lintegral_rpow_neg_half (by norm_num) (by positivity)]
  congr 1
  ring

/-- A continuous power profile supported in `[0, 2]` has half-order seminorm squared
at most `50 K²` under the stated bounds on its value and derivative. -/
theorem hHalfSq_le_of_power_profile {ρ : ℝ → ℝ} {K : ℝ} (hρ : Continuous ρ)
    (hρ0 : ∀ u, u ≤ 0 → ρ u = 0) (hρ2 : ∀ u, 2 ≤ u → ρ u = 0)
    (hρd : ContDiffOn ℝ 1 ρ (Ioo 0 2))
    (hbound : ∀ u ∈ Ioo (0 : ℝ) 2,
      |ρ u| ≤ K * u ^ (1 / 4 : ℝ) ∧ |deriv ρ u| ≤ K * u ^ (-(3 / 4) : ℝ)) :
    hHalfSq ρ ≤ ENNReal.ofReal (50 * K ^ 2) := by
  have hK : 0 ≤ K := by simpa using (abs_nonneg _).trans (hbound 1 (by norm_num)).1
  -- The kernel is symmetric and vanishes on the diagonal.
  let half : ℝ × ℝ → ℝ≥0∞ := fun p =>
    if p.2 < p.1 then ENNReal.ofReal ((ρ p.1 - ρ p.2) ^ 2 / (p.1 - p.2) ^ 2) else 0
  have hhalf : Measurable half :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst) (by fun_prop) measurable_const
  have hsymm : hHalfSq ρ = (∫⁻ p, half p) + (∫⁻ p, half p) := by
    unfold hHalfSq
    calc
      _ = ∫⁻ p, half p + half p.swap := by
        refine lintegral_congr fun ⟨x, y⟩ => ?_
        rcases lt_trichotomy y x with hyx | rfl | hxy
        · simp [half, hyx, hyx.asymm]
        · simp [half]
        · simp only [half, Prod.swap_prod_mk, hxy, ite_true, hxy.asymm, ite_false, zero_add]
          congr 1
          ring
      _ = _ := by
        rw [lintegral_add_left hhalf, Measure.volume_eq_prod]
        rw [lintegral_prod_swap]
  -- In the separated region the gap exceeds both `x / 2` and `y`.
  let F : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, p.1 - p.2)
  let G : ℝ × ℝ → ℝ × ℝ := fun p => (p.2, p.1 - p.2)
  have hF : MeasurePreserving F volume volume := by
    rw [Measure.volume_eq_prod]
    simpa [F, Function.comp_def, Prod.map_apply, neg_sub] using
      ((MeasurePreserving.id (volume : Measure ℝ)).prod (Measure.measurePreserving_neg volume)).comp
        (measurePreserving_prod_sub (volume : Measure ℝ) volume)
  have hG : MeasurePreserving G volume volume :=
    measurePreserving_prod_sub_swap (volume : Measure ℝ) volume
  have hpoint (p : ℝ × ℝ) :
      half p ≤ nearBound K p + (farBound K (1 / 2) ∘ F) p + (farBound K 1 ∘ G) p := by
    rcases p with ⟨x, y⟩
    by_cases hxy : y < x
    · have hgap : 0 < x - y := sub_pos.mpr hxy
      simp only [half, hxy, ite_true]
      by_cases hx : 0 < x
      · by_cases hy : x / 2 ≤ y
        · by_cases hx4 : x < 4
          · have hy0 : 0 < y := (half_pos hx).trans_le hy
            have hnear : (x, y) ∈ {p : ℝ × ℝ | p.1 ∈ Ioo 0 4 ∧ p.2 ∈ Ico (p.1 / 2) p.1} :=
              ⟨⟨hx, hx4⟩, ⟨hy, hxy⟩⟩
            refine le_add_right (le_add_right ?_)
            rw [nearBound, indicator_of_mem hnear]
            apply ENNReal.ofReal_le_ofReal
            have hd := (abs_sub_le_of_deriv_bound hρ hρ2 hρd hK
              (fun u hu => (hbound u hu).2) hy0 hxy).trans
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_nonpos (half_pos hx) hy (by norm_num)) hK) hgap.le)
            have hd' := pow_le_pow_left₀ (abs_nonneg _) hd 2
            rw [sq_abs, mul_pow, mul_pow,
              ← Real.rpow_natCast ((x / 2) ^ (-(3 / 4) : ℝ)) 2,
              ← Real.rpow_mul (half_pos hx).le] at hd'
            norm_num at hd'
            exact (div_le_iff₀ (sq_pos_of_pos hgap)).2 hd'
          · have hx2 : 2 ≤ x := by linarith
            have hy2 : 2 ≤ y := by linarith
            simp [hρ2 x hx2, hρ2 y hy2]
        · have hd (z : ℝ) (hz : z ∈ Ioo (0 : ℝ) 2) : ρ z ^ 2 ≤ K ^ 2 * z ^ (1 / 2 : ℝ) := by
            have h := pow_le_pow_left₀ (abs_nonneg _) (hbound z hz).1 2
            rw [sq_abs, mul_pow, ← Real.rpow_natCast (z ^ (1 / 4 : ℝ)) 2,
              ← Real.rpow_mul hz.1.le] at h
            norm_num at h
            exact h
          have hterm (z c : ℝ) (hc : c * z < x - y) :
              ENNReal.ofReal (2 * ρ z ^ 2 / (x - y) ^ 2) ≤ farBound K c (z, x - y) := by
            by_cases hz : z ∈ Ioo (0 : ℝ) 2
            · have hm : (z, x - y) ∈ {p : ℝ × ℝ | p.1 ∈ Ioo 0 2 ∧ c * p.1 < p.2} := ⟨hz, hc⟩
              rw [farBound, indicator_of_mem hm]
              apply ENNReal.ofReal_le_ofReal
              rw [mul_assoc 2 (K ^ 2)]
              exact div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hd z hz) (by norm_num : (0 : ℝ) ≤ 2))
                  (sq_nonneg (x - y))
            · have hz0 : ρ z = 0 := by
                rcases not_and_or.mp hz with hz0 | hz2
                · exact hρ0 z (le_of_not_gt hz0)
                · exact hρ2 z (le_of_not_gt hz2)
              simp [hz0]
          have hsq : (ρ x - ρ y) ^ 2 ≤ 2 * ρ x ^ 2 + 2 * ρ y ^ 2 := by
            nlinarith [sq_nonneg (ρ x + ρ y)]
          calc
            _ ≤ ENNReal.ofReal (2 * ρ x ^ 2 / (x - y) ^ 2 + 2 * ρ y ^ 2 / (x - y) ^ 2) := by
                  rw [← add_div]
                  gcongr
            _ ≤ (farBound K (1 / 2) ∘ F) (x, y) + (farBound K 1 ∘ G) (x, y) := by
                  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
                  exact add_le_add (hterm x (1 / 2) (by linarith)) (hterm y 1 (by linarith))
            _ ≤ _ := by rw [add_assoc]; exact le_add_left le_rfl
      · simp [hρ0 x (le_of_not_gt hx), hρ0 y (hxy.le.trans (le_of_not_gt hx))]
    · simp [half, hxy]
  have hbound_int := lintegral_mono (μ := volume) hpoint
  rw [lintegral_add_right _ ((measurable_farBound K 1).comp hG.measurable),
    lintegral_add_left (measurable_nearBound K)] at hbound_int
  simp only [Function.comp_apply] at hbound_int
  rw [hF.lintegral_comp (measurable_farBound K (1 / 2)),
    hG.lintegral_comp (measurable_farBound K 1), lintegral_nearBound,
    lintegral_farBound K (by norm_num : (0 : ℝ) < 1 / 2),
    lintegral_farBound K (by norm_num : (0 : ℝ) < 1)] at hbound_int
  rw [hsymm]
  refine (add_le_add hbound_int hbound_int).trans ?_
  simp only [← ENNReal.ofReal_add (by positivity : (0 : ℝ) ≤ 4 * 2 ^ (1 / 2 : ℝ) * K ^ 2)
    (by positivity : (0 : ℝ) ≤ 4 * 2 ^ (1 / 2 : ℝ) * K ^ 2 / (1 / 2))]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hs : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 3 / 2 := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_iff.2 (by norm_num)
  nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg K), sq_nonneg K]

end Erdos1131.Cutoff
