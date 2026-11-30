module

public import Erdos1131.Lower.CutoffProfile
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! Pointwise estimates for the profiles in the removal of the endpoint cutoff. -/

@[expose] public section

open Filter Real Set Topology
open scoped ContDiff

namespace Erdos1131.Cutoff

/-- The scaled error at the right endpoint. The left endpoint is obtained by reflection. -/
noncomputable def endpointErrorProfile (δ u : ℝ) : ℝ :=
  (Real.smoothTransition (Real.arccos (1 - δ ^ 2 * u) / δ - 1) - 1) *
    (max 0 (u * (2 - δ ^ 2 * u))) ^ (1 / 4 : ℝ)

private theorem endpointErrorProfile_zero_left (δ : ℝ) {u : ℝ} (hu : u ≤ 0) :
    endpointErrorProfile δ u = 0 := by
  have hm := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg δ) hu
  have h : u * (2 - δ ^ 2 * u) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hu (by linarith)
  simp [endpointErrorProfile, max_eq_left h]

private theorem endpointErrorProfile_zero_right {δ u : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 / 8))
    (hu : 2 ≤ u) : endpointErrorProfile δ u = 0 := by
  have hs : Real.sin δ ^ 2 ≤ δ ^ 2 :=
    sq_le_sq.mpr (by simpa [abs_of_pos hδ.1] using (Real.abs_sin_le_abs (x := δ)))
  have hc : 1 - δ ^ 2 * u ≤ Real.cos (2 * δ) := by
    rw [Real.cos_two_mul']
    nlinarith [Real.sin_sq_add_cos_sq δ, mul_nonneg (sq_nonneg δ) (sub_nonneg.mpr hu)]
  have hangle : 2 * δ ≤ Real.arccos (1 - δ ^ 2 * u) := by
    rw [← Real.arccos_cos (show 0 ≤ 2 * δ by linarith [hδ.1])
      (show 2 * δ ≤ π by linarith [hδ.2, Real.pi_gt_three])]
    exact Real.arccos_le_arccos hc
  have htransition : 1 ≤ Real.arccos (1 - δ ^ 2 * u) / δ - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hδ.1]
    linarith
  simp [endpointErrorProfile, Real.smoothTransition.one_of_one_le htransition]

private theorem endpointErrorProfile_cont (δ : ℝ) : Continuous (endpointErrorProfile δ) := by
  unfold endpointErrorProfile
  refine ((Real.smoothTransition.contDiff (n := 1)).continuous.comp
    ((Real.continuous_arccos.comp ?_).div_const δ |>.sub continuous_const)).sub
    continuous_const |>.mul ((Real.continuous_rpow_const (by norm_num)).comp
      (continuous_const.max ?_))
  all_goals fun_prop

/-- The hypotheses of the power-profile estimate hold uniformly after scaling. -/
theorem endpointErrorProfile_bound {D : ℝ} (hD : 0 ≤ D)
    (hst : ∀ u, |deriv Real.smoothTransition u| ≤ D) :
    ∀ δ ∈ Ioo (0 : ℝ) (1 / 8), Continuous (endpointErrorProfile δ) ∧
      (∀ u ≤ 0, endpointErrorProfile δ u = 0) ∧
      (∀ u ≥ 2, endpointErrorProfile δ u = 0) ∧
      ContDiffOn ℝ 1 (endpointErrorProfile δ) (Ioo 0 2) ∧
      (∀ u ∈ Ioo (0 : ℝ) 2, |endpointErrorProfile δ u| ≤ (2 + 2 * D) * u ^ (1 / 4 : ℝ) ∧
        |deriv (endpointErrorProfile δ) u| ≤ (2 + 2 * D) * u ^ (-(3 / 4) : ℝ)) := by
  intro δ hδ
  have hd2 : δ ^ 2 < 1 / 64 := by
    calc δ ^ 2 < (1 / 8 : ℝ) ^ 2 := sq_lt_sq' (by linarith [hδ.1]) hδ.2
      _ = 1 / 64 := by norm_num
  let z := fun u : ℝ => 1 - δ ^ 2 * u
  let w := fun u : ℝ => u * (2 - δ ^ 2 * u)
  let a := fun u : ℝ => Real.arccos (z u) / δ - 1
  have hwEq (u : ℝ) : 1 - z u ^ 2 = δ ^ 2 * w u := by dsimp [z, w]; ring
  have hdomain (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 2) :
      0 < δ ^ 2 * u ∧ δ ^ 2 * u < 1 := by
    refine ⟨mul_pos (sq_pos_of_pos hδ.1) hu.1, ?_⟩
    calc δ ^ 2 * u ≤ (1 / 64 : ℝ) * 2 :=
          mul_le_mul hd2.le hu.2.le hu.1.le (by positivity)
      _ < 1 := by norm_num
  have hw (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 2) : u ≤ w u ∧ w u ≤ 2 * u := by
    obtain ⟨h₀, h₁⟩ := hdomain u hu
    have hlow := mul_le_mul_of_nonneg_left
      (show (1 : ℝ) ≤ 2 - δ ^ 2 * u by linarith) hu.1.le
    have hhigh := mul_le_mul_of_nonneg_left
      (show 2 - δ ^ 2 * u ≤ (2 : ℝ) by linarith) hu.1.le
    exact ⟨by simpa [w] using hlow, by simpa [w, mul_comm] using hhigh⟩
  have hwEv (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 2) :
      (fun v => max 0 (w v) ^ (1 / 4 : ℝ)) =ᶠ[𝓝 u] fun v => w v ^ (1 / 4 : ℝ) := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
    rw [max_eq_right (hv.1.le.trans (hw v hv).1)]
  have hzne (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 2) : z u ≠ -1 ∧ z u ≠ 1 := by
    obtain ⟨h₀, h₁⟩ := hdomain u hu
    exact ⟨by dsimp [z]; linarith, by dsimp [z]; linarith⟩
  refine ⟨endpointErrorProfile_cont δ, fun _ => endpointErrorProfile_zero_left δ,
    fun _ => endpointErrorProfile_zero_right hδ, ?_, ?_⟩
  · intro u hu
    have hza : ContDiffAt ℝ 1 (fun v => Real.arccos (z v)) u :=
      (Real.contDiffAt_arccos (hzne u hu).1 (hzne u hu).2).comp u (by dsimp [z]; fun_prop)
    have ha : ContDiffAt ℝ 1 a u := (hza.div_const δ).sub contDiffAt_const
    have hwa : ContDiffAt ℝ 1 (fun v => max 0 (w v) ^ (1 / 4 : ℝ)) u :=
      (((Real.contDiffAt_rpow_const_of_ne ((hu.1.trans_le (hw u hu).1).ne') :
        ContDiffAt ℝ 1 (fun t : ℝ => t ^ (1 / 4 : ℝ)) (w u)).comp u
        (by dsimp [w]; fun_prop))).congr_of_eventuallyEq (hwEv u hu)
    exact (((Real.smoothTransition.contDiff (n := 1)).contDiffAt.comp u ha).sub
      contDiffAt_const |>.mul hwa).contDiffWithinAt
  · intro u hu
    have hw₀ : 0 < w u := hu.1.trans_le (hw u hu).1
    have hz' : HasDerivAt z (-(δ ^ 2)) u := by
      simpa [z] using ((hasDerivAt_id u).const_mul (δ ^ 2)).const_sub 1
    have ha' : HasDerivAt a (w u ^ (-(1 / 2) : ℝ)) u := by
      have h :=
        (((Real.hasDerivAt_arccos (hzne u hu).1 (hzne u hu).2).comp u hz').div_const δ).sub_const 1
      have he : w u ^ (-(1 / 2) : ℝ) = -(1 / √(1 - z u ^ 2)) * -(δ ^ 2) / δ := by
        rw [hwEq, Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ.1.le, Real.rpow_neg hw₀.le,
          ← Real.sqrt_eq_rpow]
        field_simp [hδ.1.ne', (Real.sqrt_pos.2 hw₀).ne']
      rw [he]
      exact h
    have hw' : HasDerivAt w (2 - 2 * (δ ^ 2 * u)) u := by
      rw [show 2 - 2 * (δ ^ 2 * u) = 1 * (2 - δ ^ 2 * u) + u * -(δ ^ 2 * 1) by ring]
      exact (hasDerivAt_id u).mul (((hasDerivAt_id u).const_mul (δ ^ 2)).const_sub 2)
    let B := (2 - 2 * (δ ^ 2 * u)) * (1 / 4) * w u ^ (-(3 / 4) : ℝ)
    have hpow' : HasDerivAt (fun v => max 0 (w v) ^ (1 / 4 : ℝ)) B u := by
      apply HasDerivAt.congr_of_eventuallyEq _ (hwEv u hu)
      convert hw'.rpow_const (p := 1 / 4) (Or.inl hw₀.ne') using 1
      norm_num [B]
    have hst' := (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    have herror' : HasDerivAt (endpointErrorProfile δ)
        ((deriv Real.smoothTransition (a u) * w u ^ (-(1 / 2) : ℝ)) *
          (max 0 (w u)) ^ (1 / 4 : ℝ) + (Real.smoothTransition (a u) - 1) * B) u :=
      (((hst' (a u)).hasDerivAt.comp u ha').sub_const 1).mul hpow'
    have hfactor : |Real.smoothTransition (a u) - 1| ≤ 1 := abs_le.mpr
      ⟨by linarith [Real.smoothTransition.nonneg (a u)],
        by linarith [Real.smoothTransition.le_one (a u)]⟩
    rw [herror'.deriv, max_eq_right hw₀.le]
    constructor
    · change |(Real.smoothTransition (a u) - 1) * (max 0 (w u)) ^ (1 / 4 : ℝ)| ≤ _
      rw [max_eq_right hw₀.le, abs_mul, abs_of_nonneg (Real.rpow_nonneg hw₀.le _)]
      have hpow : w u ^ (1 / 4 : ℝ) ≤ 2 * u ^ (1 / 4 : ℝ) := by
        refine (Real.rpow_le_rpow hw₀.le (hw u hu).2 (by norm_num)).trans ?_
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hu.1.le]
        exact mul_le_mul_of_nonneg_right
          (by simpa using (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            (show (1 / 4 : ℝ) ≤ 1 by norm_num))) (Real.rpow_nonneg hu.1.le _)
      calc |Real.smoothTransition (a u) - 1| * w u ^ (1 / 4 : ℝ)
          ≤ 1 * (2 * u ^ (1 / 4 : ℝ)) :=
            mul_le_mul hfactor hpow (Real.rpow_nonneg hw₀.le _) zero_le_one
        _ ≤ (2 + 2 * D) * u ^ (1 / 4 : ℝ) := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hu.1.le _)
    · have hsmall : u ^ (-(1 / 4) : ℝ) ≤ 2 * u ^ (-(3 / 4) : ℝ) := by
        have he : u ^ (-(1 / 4) : ℝ) = u ^ (1 / 2 : ℝ) * u ^ (-(3 / 4) : ℝ) := by
          rw [← Real.rpow_add hu.1]
          norm_num
        rw [he]
        exact mul_le_mul_of_nonneg_right
          (Real.sqrt_eq_rpow _ ▸ Real.sqrt_le_iff.mpr (by norm_num; linarith [hu.2]))
          (Real.rpow_nonneg hu.1.le _)
      have hfirst : |(deriv Real.smoothTransition (a u) * w u ^ (-(1 / 2) : ℝ)) *
          w u ^ (1 / 4 : ℝ)| ≤ (2 * D) * u ^ (-(3 / 4) : ℝ) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hw₀.le _),
          abs_of_nonneg (Real.rpow_nonneg hw₀.le _), mul_assoc, ← Real.rpow_add hw₀]
        norm_num
        calc |deriv Real.smoothTransition (a u)| * w u ^ (-(1 / 4) : ℝ)
          ≤ D * u ^ (-(1 / 4) : ℝ) :=
            mul_le_mul (hst _) (Real.rpow_le_rpow_of_nonpos hu.1 (hw u hu).1 (by norm_num))
              (Real.rpow_nonneg hw₀.le _) hD
          _ ≤ (2 * D) * u ^ (-(3 / 4) : ℝ) := by
            rw [mul_comm (2 : ℝ) D, mul_assoc]
            exact mul_le_mul_of_nonneg_left hsmall hD
      have hB : |B| ≤ (1 / 2) * u ^ (-(3 / 4) : ℝ) := by
        obtain ⟨h₀, h₁⟩ := hdomain u hu
        have hcoeff : 0 ≤ 2 - 2 * (δ ^ 2 * u) := by linarith
        dsimp only [B]
        rw [abs_mul, abs_mul, abs_of_nonneg hcoeff,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), abs_of_nonneg (Real.rpow_nonneg hw₀.le _)]
        exact mul_le_mul (by linarith)
          (Real.rpow_le_rpow_of_nonpos hu.1 (hw u hu).1 (by norm_num))
          (Real.rpow_nonneg hw₀.le _) (by norm_num)
      calc |(deriv Real.smoothTransition (a u) * w u ^ (-(1 / 2) : ℝ)) *
          w u ^ (1 / 4 : ℝ) + (Real.smoothTransition (a u) - 1) * B|
        ≤ |(deriv Real.smoothTransition (a u) * w u ^ (-(1 / 2) : ℝ)) *
          w u ^ (1 / 4 : ℝ)| + |(Real.smoothTransition (a u) - 1) * B| := abs_add_le _ _
        _ ≤ (2 * D) * u ^ (-(3 / 4) : ℝ) + 1 * ((1 / 2) * u ^ (-(3 / 4) : ℝ)) := by
          rw [abs_mul (Real.smoothTransition (a u) - 1) B]
          exact add_le_add hfirst (mul_le_mul hfactor hB (abs_nonneg _) zero_le_one)
        _ ≤ (2 + 2 * D) * u ^ (-(3 / 4) : ℝ) := by
          rw [one_mul, ← add_mul]
          exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hu.1.le _)

private theorem endpointErrorProfile_rescale {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    δ ^ (1 / 2 : ℝ) * endpointErrorProfile δ ((1 - x) / δ ^ 2) =
      (Real.smoothTransition (Real.arccos x / δ - 1) - 1) * quarterProfile x := by
  have hδ₂ : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have hz : 1 - δ ^ 2 * ((1 - x) / δ ^ 2) = x := by field_simp; ring
  have hw : ((1 - x) / δ ^ 2) * (2 - δ ^ 2 * ((1 - x) / δ ^ 2)) =
      (1 - x ^ 2) / δ ^ 2 := by field_simp; ring
  have hmax : (max 0 ((1 - x ^ 2) / δ ^ 2)) = (max 0 (1 - x ^ 2)) / δ ^ 2 := by
    simpa only [zero_div] using (max_div_div_right (a := 0) (b := 1 - x ^ 2) hδ₂.le)
  have hpow : δ ^ (1 / 2 : ℝ) = (δ ^ (2 : ℕ)) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le]
    norm_num
  rw [endpointErrorProfile, hz, hw, hmax, quarterProfile_eq_rpow_max, hpow]
  rw [mul_left_comm, ← Real.mul_rpow hδ₂.le (div_nonneg (le_max_left _ _) hδ₂.le)]
  rw [← mul_div_assoc, mul_comm (δ ^ 2) (max 0 _), mul_div_cancel_right₀ _ hδ₂.ne']

/-- The cutoff removes the two scaled, reflected endpoint profiles from the full profile. -/
theorem cutoff_mul_quarterProfile_eq {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 / 8)) (x : ℝ) :
    (Real.smoothTransition (Real.arccos x / δ - 1) *
      Real.smoothTransition ((π - Real.arccos x) / δ - 1)) * quarterProfile x = quarterProfile x +
      δ ^ (1 / 2 : ℝ) * endpointErrorProfile δ ((1 - x) / δ ^ 2) +
      δ ^ (1 / 2 : ℝ) * endpointErrorProfile δ ((1 + x) / δ ^ 2) := by
  rw [endpointErrorProfile_rescale hδ.1, ← sub_neg_eq_add 1 x, endpointErrorProfile_rescale hδ.1,
    Real.arccos_neg]
  have hg : quarterProfile (-x) = quarterProfile x := by simp [quarterProfile]
  rw [hg]
  have hone {φ : ℝ} (hφ : π / 2 ≤ φ) : Real.smoothTransition (φ / δ - 1) = 1 := by
    apply Real.smoothTransition.one_of_one_le
    rw [le_sub_iff_add_le, le_div_iff₀ hδ.1]
    linarith [hδ.2, Real.pi_gt_three]
  rcases le_total (Real.arccos x) (π / 2) with h | h
  · rw [hone (φ := π - Real.arccos x) (by linarith)]
    ring
  · rw [hone h]
    ring

/-- One term of a partition of the full profile, with its quarter-power endpoint at `u = 0`. -/
noncomputable def baseProfile (u : ℝ) : ℝ :=
  (max 0 u) ^ (1 / 4 : ℝ) * (max 0 (2 - u)) ^ (5 / 4 : ℝ) / 2

private theorem baseProfile_zero_left {u : ℝ} (hu : u ≤ 0) : baseProfile u = 0 := by
  simp [baseProfile, max_eq_left hu]

private theorem baseProfile_zero_right {u : ℝ} (hu : 2 ≤ u) : baseProfile u = 0 := by
  simp [baseProfile, max_eq_left (sub_nonpos.mpr hu)]

/-- The two base profiles give a partition of the full profile. -/
theorem quarterProfile_eq_add_baseProfile (x : ℝ) :
    quarterProfile x = baseProfile (1 - x) + baseProfile (1 + x) := by
  by_cases hx : |x| < 1
  · obtain ⟨hl, hr⟩ := abs_lt.mp hx
    have hb (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 2) :
        baseProfile u = (u * (2 - u)) ^ (1 / 4 : ℝ) * (2 - u) / 2 := by
      have hu₂ := sub_pos.mpr hu.2
      rw [baseProfile, max_eq_right hu.1.le, max_eq_right hu₂.le,
        show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, Real.rpow_add hu₂,
        Real.rpow_one, Real.mul_rpow hu.1.le hu₂.le]
      ring
    rw [quarterProfile, ite_eq_left hx, hb (1 - x) ⟨by linarith, by linarith⟩,
      hb (1 + x) ⟨by linarith, by linarith⟩,
      show (1 - x) * (2 - (1 - x)) = 1 - x ^ 2 by ring,
      show (1 + x) * (2 - (1 + x)) = 1 - x ^ 2 by ring]
    ring
  · rw [quarterProfile, ite_eq_right hx]
    have hout : x ≤ -1 ∨ 1 ≤ x := by
      by_contra! h
      exact hx (abs_lt.mpr h)
    rcases hout with h | h
    · rw [baseProfile_zero_right (by linarith), baseProfile_zero_left (by linarith), add_zero]
    · rw [baseProfile_zero_left (by linarith), baseProfile_zero_right (by linarith), add_zero]

/-- The fixed profile satisfies the hypotheses of the power-profile estimate. -/
theorem exists_baseProfile_bound :
    ∃ K, Continuous baseProfile ∧ (∀ u ≤ 0, baseProfile u = 0) ∧
      (∀ u ≥ 2, baseProfile u = 0) ∧ ContDiffOn ℝ 1 baseProfile (Ioo 0 2) ∧
      (∀ u ∈ Ioo (0 : ℝ) 2, |baseProfile u| ≤ K * u ^ (1 / 4 : ℝ) ∧
        |deriv baseProfile u| ≤ K * u ^ (-(3 / 4) : ℝ)) := by
  have hcont : Continuous baseProfile := by
    unfold baseProfile
    exact (((Real.continuous_rpow_const (by norm_num)).comp
      (continuous_const.max continuous_id)).mul
      ((Real.continuous_rpow_const (by norm_num)).comp
        (continuous_const.max (continuous_const.sub continuous_id)))).div_const 2
  have hev (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 2) :
      baseProfile =ᶠ[𝓝 u] fun v => v ^ (1 / 4 : ℝ) * (2 - v) ^ (5 / 4 : ℝ) / 2 := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
    simp [baseProfile, max_eq_right hv.1.le, max_eq_right (sub_nonneg.mpr hv.2.le)]
  refine ⟨4, hcont, fun _ => baseProfile_zero_left, fun _ => baseProfile_zero_right, ?_, ?_⟩
  · intro u hu
    refine (ContDiffAt.congr_of_eventuallyEq ?_ (hev u hu)).contDiffWithinAt
    have ha : ContDiffAt ℝ 1 (fun v : ℝ => v ^ (1 / 4 : ℝ)) u :=
      Real.contDiffAt_rpow_const_of_ne hu.1.ne'
    have hb : ContDiffAt ℝ 1 (fun v : ℝ => (2 - v) ^ (5 / 4 : ℝ)) u :=
      (Real.contDiffAt_rpow_const_of_ne (sub_pos.mpr hu.2).ne').comp u (by fun_prop)
    exact (ha.mul hb).div_const 2
  · intro u hu
    have hv : 0 < 2 - u := sub_pos.mpr hu.2
    have hquarter : (2 - u) ^ (1 / 4 : ℝ) ≤ 2 :=
      (Real.rpow_le_rpow hv.le (by linarith [hu.1]) (by norm_num)).trans
        (Real.rpow_one (2 : ℝ) ▸ Real.rpow_le_rpow_of_exponent_le
          (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 4 : ℝ) ≤ 1))
    have hfive : (2 - u) ^ (5 / 4 : ℝ) ≤ 4 := by
      calc (2 - u) ^ (5 / 4 : ℝ) ≤ (2 : ℝ) ^ (5 / 4 : ℝ) :=
            Real.rpow_le_rpow hv.le (by linarith [hu.1]) (by norm_num)
        _ ≤ (2 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 4 := by norm_num [Real.rpow_two]
    have hbase : baseProfile u = u ^ (1 / 4 : ℝ) * (2 - u) ^ (5 / 4 : ℝ) / 2 :=
      (hev u hu).eq_of_nhds
    constructor
    · have hp := Real.rpow_nonneg hu.1.le (1 / 4)
      have hp' := Real.rpow_nonneg hv.le (5 / 4)
      rw [hbase, abs_of_nonneg (div_nonneg (mul_nonneg hp hp') (by norm_num))]
      have hm := mul_le_mul_of_nonneg_left hfive hp
      linarith
    · have ha : HasDerivAt (fun v : ℝ => v ^ (1 / 4 : ℝ)) ((1 / 4) * u ^ (-(3 / 4) : ℝ)) u := by
        convert Real.hasDerivAt_rpow_const (p := 1 / 4) (Or.inl hu.1.ne') using 1
        norm_num
      have hb : HasDerivAt (fun v : ℝ => (2 - v) ^ (5 / 4 : ℝ))
          (-(5 / 4) * (2 - u) ^ (1 / 4 : ℝ)) u := by
        convert ((hasDerivAt_id u).const_sub 2).rpow_const (p := 5 / 4) (Or.inl hv.ne') using 1 <;>
          norm_num [id]
      have he := ((ha.mul hb).div_const 2).congr_of_eventuallyEq (hev u hu)
      rw [he.deriv, abs_div, abs_two]
      have hscale : u ^ (1 / 4 : ℝ) ≤ 2 * u ^ (-(3 / 4) : ℝ) := by
        have eq : u ^ (1 / 4 : ℝ) = u * u ^ (-(3 / 4) : ℝ) := by
          calc u ^ (1 / 4 : ℝ) = u ^ (1 + -(3 / 4) : ℝ) := by norm_num
            _ = u * u ^ (-(3 / 4) : ℝ) := by rw [Real.rpow_add hu.1, Real.rpow_one]
        rw [eq]
        exact mul_le_mul_of_nonneg_right hu.2.le (Real.rpow_nonneg hu.1.le _)
      have hfirst : |(1 / 4) * u ^ (-(3 / 4) : ℝ) * (2 - u) ^ (5 / 4 : ℝ)| ≤
          u ^ (-(3 / 4) : ℝ) := by
        have hp := Real.rpow_nonneg hu.1.le (-(3 / 4))
        have hp' := Real.rpow_nonneg hv.le (5 / 4)
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp) hp')]
        have hm := mul_le_mul_of_nonneg_left hfive hp
        nlinarith
      have hsecond : |u ^ (1 / 4 : ℝ) * (-(5 / 4) * (2 - u) ^ (1 / 4 : ℝ))| ≤
          5 * u ^ (-(3 / 4) : ℝ) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hu.1.le _),
          abs_of_nonneg (Real.rpow_nonneg hv.le _)]
        norm_num
        have hm := mul_le_mul hscale hquarter (Real.rpow_nonneg hv.le _)
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.rpow_nonneg hu.1.le (-(3 / 4))))
        nlinarith
      apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
      calc |(1 / 4) * u ^ (-(3 / 4) : ℝ) * (2 - u) ^ (5 / 4 : ℝ) +
          u ^ (1 / 4 : ℝ) * (-(5 / 4) * (2 - u) ^ (1 / 4 : ℝ))|
        ≤ _ := abs_add_le _ _
        _ ≤ u ^ (-(3 / 4) : ℝ) + 5 * u ^ (-(3 / 4) : ℝ) :=
          add_le_add hfirst hsecond
        _ ≤ 4 * u ^ (-(3 / 4) : ℝ) * 2 := by
          nlinarith [Real.rpow_nonneg hu.1.le (-(3 / 4))]

end Erdos1131.Cutoff
