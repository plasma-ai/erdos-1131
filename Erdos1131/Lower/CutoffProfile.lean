module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! The quarter-power profile used in the endpoint cutoff. -/

@[expose] public section

open Filter Real Set Topology

namespace Erdos1131

/-- The profile `g(x) = (1 - x²)_+^{1/4}`. -/
noncomputable def quarterProfile (x : ℝ) : ℝ :=
  if |x| < 1 then (1 - x ^ 2) ^ (1 / 4 : ℝ) else 0

theorem Cutoff.quarterProfile_eq_rpow_max (x : ℝ) :
    quarterProfile x = (max 0 (1 - x ^ 2)) ^ (1 / 4 : ℝ) := by
  by_cases hx : |x| < 1
  · have hx' := abs_lt.mp hx
    rw [quarterProfile, ite_eq_left hx, max_eq_right (by nlinarith [hx'.1, hx'.2])]
  · have hs : 1 ≤ x ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (le_of_not_gt hx) 2
    rw [quarterProfile, ite_eq_right hx, max_eq_left (by linarith), Real.zero_rpow (by norm_num)]

theorem Cutoff.continuous_quarterProfile : Continuous quarterProfile := by
  rw [show quarterProfile = _ from funext quarterProfile_eq_rpow_max]
  exact (continuous_const.max (continuous_const.sub (continuous_id.pow 2))).rpow_const
    (fun _ => Or.inr (by norm_num))

/-- `g'(t) = -t u(t)^{-3/4} / 2` on `(-1, 1)`. -/
theorem hasDerivAt_quarterProfile {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt quarterProfile (-(1 / 2) * (t * (1 - t ^ 2) ^ (-(3 / 4) : ℝ))) t := by
  have hu : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have h : HasDerivAt (fun x : ℝ => (1 - x ^ 2) ^ (1 / 4 : ℝ))
      ((-(2 * t)) * (1 / 4) * (1 - t ^ 2) ^ ((1 / 4 : ℝ) - 1)) t := by
    have := ((hasDerivAt_pow 2 t).const_sub 1).rpow_const (p := 1 / 4) (Or.inl hu.ne')
    simpa using this
  have hev : quarterProfile =ᶠ[𝓝 t] fun x : ℝ => (1 - x ^ 2) ^ (1 / 4 : ℝ) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
    rw [quarterProfile, ite_eq_left (abs_lt.mpr hx)]
  convert h.congr_of_eventuallyEq hev using 1
  norm_num
  ring

end Erdos1131
