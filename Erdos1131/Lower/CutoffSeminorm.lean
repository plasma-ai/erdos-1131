module

public import Erdos1131.Lower.Smoothing
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# The homogeneous half-order seminorm

The square root of `hHalfSq` is the `L²` norm of the divided difference. A simultaneous affine
change in both variables preserves the seminorm, since the Jacobian cancels the denominator.
-/

@[expose] public section

open MeasureTheory Real
open scoped ENNReal

namespace Erdos1131.Cutoff

/-- The divided difference, with value zero on the diagonal. -/
noncomputable def differenceQuotient (g : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (g p.1 - g p.2) / (p.1 - p.2)

theorem measurable_differenceQuotient {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (differenceQuotient g) := by
  unfold differenceQuotient
  fun_prop

theorem differenceQuotient_add (f g : ℝ → ℝ) :
    differenceQuotient (f + g) = differenceQuotient f + differenceQuotient g := by
  ext p
  simp only [differenceQuotient, Pi.add_apply]
  rw [← add_div]
  congr 1
  ring

theorem eLpNorm_differenceQuotient {g : ℝ → ℝ} (hg : Measurable g) :
    eLpNorm (differenceQuotient g) 2 volume = (hHalfSq g) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
    (measurable_differenceQuotient hg).aestronglyMeasurable, hHalfSq]
  norm_num only [ENNReal.toReal_ofNat]
  congr 1
  apply lintegral_congr
  intro p
  rw [show (2 : ℝ) = (2 : ℕ) by norm_num, ENNReal.rpow_natCast, ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _) _]
  simp only [Real.norm_eq_abs, sq_abs, differenceQuotient, div_pow]

theorem memLp_differenceQuotient_iff {g : ℝ → ℝ} (hg : Measurable g) :
    MemLp (differenceQuotient g) 2 volume ↔ hHalfSq g ≠ ⊤ := by
  rw [memLp_iff, eLpNorm_differenceQuotient hg, ENNReal.rpow_lt_top_iff_of_pos (by norm_num),
    lt_top_iff_ne_top]

theorem lpNorm_differenceQuotient {g : ℝ → ℝ} (hg : Measurable g) :
    lpNorm (differenceQuotient g) 2 volume = √((hHalfSq g).toReal) := by
  rw [← toReal_eLpNorm, eLpNorm_differenceQuotient hg, ← ENNReal.toReal_rpow, sqrt_eq_rpow]

theorem lpNorm_differenceQuotient_sq {g : ℝ → ℝ} (hg : Measurable g) :
    lpNorm (differenceQuotient g) 2 volume ^ 2 = (hHalfSq g).toReal := by
  rw [lpNorm_differenceQuotient hg, sq_sqrt ENNReal.toReal_nonneg]

theorem hHalfSq_add_ne_top {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfinf : hHalfSq f ≠ ⊤) (hfing : hHalfSq g ≠ ⊤) : hHalfSq (f + g) ≠ ⊤ := by
  apply (memLp_differenceQuotient_iff (hf.add hg)).mp
  rw [differenceQuotient_add]
  exact ((memLp_differenceQuotient_iff hf).mpr hfinf).add
    ((memLp_differenceQuotient_iff hg).mpr hfing)

theorem abs_lpNorm_sub_le_lpNorm_sub {f g : ℝ × ℝ → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    |lpNorm f 2 volume - lpNorm g 2 volume| ≤ lpNorm (f - g) 2 volume := by
  have htwo : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  rw [abs_le]
  constructor
  · have h := lpNorm_le_lpNorm_add_lpNorm_sub (f := g) hf htwo
    linarith
  · have h := lpNorm_le_lpNorm_add_lpNorm_sub' (f := f) hg htwo
    linarith

/-- An affine change of the input preserves the energy, while a scalar multiplier squares. -/
theorem hHalfSq_affine {g : ℝ → ℝ} (hg : Measurable g) {a : ℝ} (ha : a ≠ 0) (b c : ℝ) :
    hHalfSq (fun x => c * g (a * x + b)) = ENNReal.ofReal (c ^ 2) * hHalfSq g := by
  let T : ℝ → ℝ := fun x => a * x + b
  let F : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal ((g p.1 - g p.2) ^ 2 / (p.1 - p.2) ^ 2)
  have hT : Measurable T := by dsimp [T]; fun_prop
  have hF : Measurable F := by dsimp [F]; fun_prop
  have hm : Measure.map T volume = ENNReal.ofReal |a⁻¹| • volume := by
    change Measure.map ((fun x : ℝ => x + b) ∘ (a * ·)) volume = _
    rw [← Measure.map_map (measurable_add_const b) (measurable_const_mul a),
      Real.map_volume_mul_left ha, Measure.map_smul,
      (measurePreserving_add_right (volume : Measure ℝ) b).map_eq]
    exact (measurable_add_const b).aemeasurable
  have hmp : Measure.map (Prod.map T T) volume =
      (ENNReal.ofReal |a⁻¹| * ENNReal.ofReal |a⁻¹|) • volume := by
    rw [Measure.volume_eq_prod, ← Measure.map_prod_map _ _ hT hT, hm,
      Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
  have hchange : ∫⁻ p, F (Prod.map T T p) =
      (ENNReal.ofReal |a⁻¹| * ENNReal.ofReal |a⁻¹|) * ∫⁻ p, F p := by
    rw [← lintegral_map hF (hT.prodMap hT), hmp, lintegral_smul_measure, smul_eq_mul]
  have hk (p : ℝ × ℝ) :
      ENNReal.ofReal ((c * g (T p.1) - c * g (T p.2)) ^ 2 / (p.1 - p.2) ^ 2) =
        ENNReal.ofReal ((c * a) ^ 2) * F (Prod.map T T p) := by
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    change _ = ENNReal.ofReal ((c * a) ^ 2 *
      ((g (T p.1) - g (T p.2)) ^ 2 / (T p.1 - T p.2) ^ 2))
    have hsub : T p.1 - T p.2 = a * (p.1 - p.2) := by dsimp [T]; ring
    congr 1
    by_cases h : p.1 = p.2
    · simp [h]
    · rw [hsub]
      field_simp [sub_ne_zero.mpr h]
  rw [hHalfSq]
  change (∫⁻ p : ℝ × ℝ, ENNReal.ofReal
    ((c * g (T p.1) - c * g (T p.2)) ^ 2 / (p.1 - p.2) ^ 2)) =
      ENNReal.ofReal (c ^ 2) * ∫⁻ p, F p
  simp_rw [hk]
  have hFm : Measurable (fun p => F (Prod.map T T p)) := hF.comp (hT.prodMap hT)
  rw [lintegral_const_mul _ hFm, hchange, ← mul_assoc,
    ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
    ← sq, sq_abs]
  congr 2
  field_simp

end Erdos1131.Cutoff
