module

public import Erdos1131.Upper.Liouville
public import Mathlib.Analysis.InnerProductSpace.NormPow
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# The divided-difference kernel at the nodes (upper bound, §4)

For `0 < k < 1` let `s(φ) = sin^{2k} φ = u(cos φ)^k` and

    F_θ(φ) = L_k(cos θ, cos φ) = (s(φ) - s(θ)) / (cos θ - cos φ),
    g(θ) = ∫_0^π F_θ(φ) dφ = G(cos θ),   G(t) = ∫_{-1}^{1} L_k(t, x) u(x)^{-1/2} dx.

`L_k` is bounded by `2 max(u(t), u(x))^{k-1}` (`upper_bound.md`, Lemma 4.1), `F_θ` and `g` are
regular in the bulk (Lemma 4.2), and with `x = cos φ` the node integrals become
`m H_2(t_j) = ∫_0^π y² F_{θ_j}` (4.3), which is bounded at every node and close to
`(κ_m/2) G(t_j)` in the bulk (Proposition 4.3). Only the regime `1/2 < k < 1`, which contains
`k = 3/4` (`a = 5/4`), is stated where the paper distinguishes cases.

The proofs write `U(y) = (1 - y²)^k`, so `L_k(t, x) = -dslope U t x`. Lemma 4.1 gives the
integrable majorant `kernelMajorant` of `F_θ`. In the bulk `|cos θ| ≤ 1 - 2ρ` with
`ρ = (1 - cos δ)/2 ≥ δ²/π²`: there `|F_θ| ≤ 1/ρ`, and a Taylor bound on `U''` bounds both partial
derivatives of `F_θ` by `7/ρ²`. `F_θ` is `C¹` on `[0, π]` because `dslope U t` is analytic on
`(-1, 1)` and `U(cos φ) = |sin φ|^{2k}` is `C¹` for `2k > 1`. The bounds on `g` come from
differentiation under the integral sign.
-/

@[expose] public section

open Filter Finset Interval MeasureTheory Polynomial Real Set Topology

namespace Erdos1131

/-- `G(t) = ∫_{-1}^{1} L_k(t, x) u(x)^{-1/2} dx`, `upper_bound.md` (4.1). -/
noncomputable def kernelG (k t : ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, divDiff k t x * (1 - x ^ 2) ^ (-1 / 2 : ℝ)

/-- `g(θ) = ∫_0^π F_θ(φ) dφ` with `F_θ(φ) = L_k(cos θ, cos φ)`. -/
noncomputable def kernelAngle (k θ : ℝ) : ℝ :=
  ∫ φ in (0 : ℝ)..π, divDiff k (cos θ) (cos φ)

/-! ### Lemma 4.1: the uniform kernel bound -/

/-- `|B^k - A^k| ≤ max(A, B)^{k-1} |B - A|` for `A, B ≥ 0` and `0 < k ≤ 1`. -/
theorem kernel_abs_rpow_sub_rpow_le {k A B : ℝ} (hk₀ : 0 < k) (hk₁ : k ≤ 1) (hA : 0 ≤ A)
    (hB : 0 ≤ B) : |B ^ k - A ^ k| ≤ max A B ^ (k - 1) * |B - A| := by
  wlog hAB : A ≤ B generalizing A B
  · have := this hB hA (le_of_not_ge hAB)
    rwa [abs_sub_comm, max_comm, abs_sub_comm A] at this
  rw [max_eq_right hAB, abs_of_nonneg (sub_nonneg.2 (rpow_le_rpow hA hAB hk₀.le)),
    abs_of_nonneg (sub_nonneg.2 hAB)]
  rcases hB.eq_or_lt with hB0 | hBpos
  · subst hB0
    obtain rfl : A = 0 := le_antisymm hAB hA
    simp
  have hBk : B ^ k = B ^ (k - 1) * B := by
    rw [← rpow_add_one hBpos.ne', sub_add_cancel]
  have hAk : A * B ^ (k - 1) ≤ A ^ k := by
    rcases hA.eq_or_lt with hA0 | hApos
    · subst hA0
      simp [zero_rpow hk₀.ne']
    · calc A * B ^ (k - 1) ≤ A * A ^ (k - 1) := by
            exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hApos hAB (by linarith)) hA
        _ = A ^ k := by rw [mul_comm, ← rpow_add_one hApos.ne', sub_add_cancel]
  rw [hBk]
  nlinarith

/-- `upper_bound.md`, Lemma 4.1 (pointwise): for `0 < k < 1` and `t ≠ x` in `[-1, 1]`,
`|L_k(t, x)| ≤ 2 max(u(t), u(x))^{k-1}`. -/
theorem abs_divDiff_le {k : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1) {t x : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) (hx : x ∈ Icc (-1 : ℝ) 1) (htx : t ≠ x) :
    |divDiff k t x| ≤ 2 * max (1 - t ^ 2) (1 - x ^ 2) ^ (k - 1) := by
  have hu : ∀ y ∈ Icc (-1 : ℝ) 1, 0 ≤ 1 - y ^ 2 := fun y hy => by nlinarith [hy.1, hy.2]
  have hxt : 0 < |x - t| := abs_pos.2 (sub_ne_zero.2 htx.symm)
  rw [divDiff, dslope_of_ne _ htx.symm, slope_def_field, abs_neg, abs_div, div_le_iff₀ hxt]
  have hM : 0 ≤ max (1 - t ^ 2) (1 - x ^ 2) ^ (k - 1) :=
    rpow_nonneg (le_max_of_le_left (hu t ht)) _
  have hxt2 : |x + t| ≤ 2 := abs_le.2 ⟨by linarith [hx.1, ht.1], by linarith [hx.2, ht.2]⟩
  calc |(1 - x ^ 2) ^ k - (1 - t ^ 2) ^ k|
      ≤ max (1 - t ^ 2) (1 - x ^ 2) ^ (k - 1) * |(1 - x ^ 2) - (1 - t ^ 2)| :=
        kernel_abs_rpow_sub_rpow_le hk₀ hk₁.le (hu t ht) (hu x hx)
    _ = max (1 - t ^ 2) (1 - x ^ 2) ^ (k - 1) * (|x - t| * |x + t|) := by
        rw [abs_sub_comm, ← abs_mul]
        congr 2
        ring
    _ ≤ 2 * max (1 - t ^ 2) (1 - x ^ 2) ^ (k - 1) * |x - t| := by
        nlinarith [abs_nonneg (x - t), mul_le_mul_of_nonneg_left hxt2 (abs_nonneg (x - t))]

/-- The majorant `2 (2/π)^{2k-2} (φ^{2k-2} + (π - φ)^{2k-2})` of `|F_θ(φ)|` on `(0, π)`. -/
noncomputable def kernelMajorant (k φ : ℝ) : ℝ :=
  2 * (2 / π) ^ (2 * k - 2) * (φ ^ (2 * k - 2) + (π - φ) ^ (2 * k - 2))

/-- The majorant is integrable on `[0, π]` for `k > 1/2`. -/
theorem kernelMajorant_intervalIntegrable {k : ℝ} (hk : 1 / 2 < k) :
    IntervalIntegrable (kernelMajorant k) volume 0 π := by
  have hr : -1 < 2 * k - 2 := by linarith
  have h2 : IntervalIntegrable (fun φ : ℝ => (π - φ) ^ (2 * k - 2)) volume 0 π := by
    have := (intervalIntegral.intervalIntegrable_rpow' hr (a := 0) (b := π)).comp_sub_left π
    simpa using this.symm
  exact ((intervalIntegral.intervalIntegrable_rpow' hr).add h2).const_mul _

/-- `2 (sin² φ)^{k-1} ≤ kernelMajorant k φ` on `(0, π)`, from `sin φ ≥ (2/π) min(φ, π - φ)`. -/
theorem two_mul_sin_sq_rpow_le_kernelMajorant {k φ : ℝ} (hk₁ : k < 1) (hφ : φ ∈ Ioo 0 π) :
    2 * (sin φ ^ 2) ^ (k - 1) ≤ kernelMajorant k φ := by
  have hs : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
  set d := min φ (π - φ) with hd_def
  have hd : 0 < d := lt_min hφ.1 (by linarith [hφ.2])
  have hsd : 2 / π * d ≤ sin φ := by
    rcases le_total φ (π / 2) with h | h
    · calc 2 / π * d ≤ 2 / π * φ := by gcongr; exact min_le_left _ _
        _ ≤ sin φ := mul_le_sin hφ.1.le h
    · calc 2 / π * d ≤ 2 / π * (π - φ) := by gcongr; exact min_le_right _ _
        _ ≤ sin (π - φ) := mul_le_sin (by linarith [hφ.2]) (by linarith)
        _ = sin φ := sin_pi_sub φ
  have hr : 2 * k - 2 ≤ 0 := by linarith
  have h1 : (sin φ ^ 2) ^ (k - 1) = sin φ ^ (2 * k - 2) := by
    rw [← rpow_natCast, ← rpow_mul hs.le]
    congr 1
    push_cast
    ring
  have h2 : sin φ ^ (2 * k - 2) ≤ (2 / π) ^ (2 * k - 2) * d ^ (2 * k - 2) := by
    rw [← mul_rpow (by positivity) hd.le]
    exact rpow_le_rpow_of_nonpos (by positivity) hsd hr
  have h3 : d ^ (2 * k - 2) ≤ φ ^ (2 * k - 2) + (π - φ) ^ (2 * k - 2) := by
    have := rpow_nonneg hφ.1.le (2 * k - 2)
    have := rpow_nonneg (sub_pos.2 hφ.2).le (2 * k - 2)
    rcases min_choice φ (π - φ) with h | h <;> rw [hd_def, h] <;> linarith
  have h4 : (2 / π) ^ (2 * k - 2) * d ^ (2 * k - 2) ≤
      (2 / π) ^ (2 * k - 2) * (φ ^ (2 * k - 2) + (π - φ) ^ (2 * k - 2)) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  rw [kernelMajorant, h1, mul_assoc]
  linarith

/-- Lemma 4.1 with `max(u(t), u(x))^{k-1} ≤ (sin² φ)^{k-1}`: `|F_θ| ≤ kernelMajorant k` almost
everywhere on `(0, π]`, for every `θ`. -/
theorem ae_abs_divDiff_le_kernelMajorant {k : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1) (θ : ℝ) :
    ∀ᵐ φ ∂volume, φ ∈ Ioc 0 π → |divDiff k (cos θ) (cos φ)| ≤ kernelMajorant k φ := by
  have hc : ({π, arccos (cos θ)} : Set ℝ).Countable := (Set.toFinite _).countable
  filter_upwards [hc.ae_notMem volume] with φ hφ hφI
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hφ
  have hφ' : φ ∈ Ioo 0 π := ⟨hφI.1, lt_of_le_of_ne hφI.2 hφ.1⟩
  have hne : cos θ ≠ cos φ := by
    intro h
    apply hφ.2
    rw [h, arccos_cos hφ'.1.le hφ'.2.le]
  have hs : 0 < sin φ ^ 2 := pow_pos (sin_pos_of_pos_of_lt_pi hφ'.1 hφ'.2) 2
  calc |divDiff k (cos θ) (cos φ)| ≤ 2 * max (1 - cos θ ^ 2) (1 - cos φ ^ 2) ^ (k - 1) :=
        abs_divDiff_le hk₀ hk₁ ⟨neg_one_le_cos θ, cos_le_one θ⟩
          ⟨neg_one_le_cos φ, cos_le_one φ⟩ hne
    _ ≤ 2 * (sin φ ^ 2) ^ (k - 1) := by
        rw [← sin_sq φ]
        have := rpow_le_rpow_of_nonpos hs (le_max_right (1 - cos θ ^ 2) (sin φ ^ 2))
          (by linarith : k - 1 ≤ 0)
        linarith
    _ ≤ kernelMajorant k φ := two_mul_sin_sq_rpow_le_kernelMajorant hk₁ hφ'

/-- `upper_bound.md`, Lemma 4.1, (4.2) in the case `1/2 < k < 1`: `∫_0^π |F_θ| ≤ C` uniformly
in `θ ∈ (0, π)`. -/
theorem integral_abs_divDiff_le {k : ℝ} (hk₀ : 1 / 2 < k) (hk₁ : k < 1) :
    ∃ C : ℝ, ∀ θ ∈ Ioo 0 π, ∫ φ in (0 : ℝ)..π, |divDiff k (cos θ) (cos φ)| ≤ C := by
  refine ⟨∫ φ in (0 : ℝ)..π, kernelMajorant k φ, fun θ _ => ?_⟩
  rw [intervalIntegral.integral_of_le pi_pos.le, intervalIntegral.integral_of_le pi_pos.le]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    (kernelMajorant_intervalIntegrable hk₀).1 ?_
  exact (ae_restrict_iff' measurableSet_Ioc).2
    (ae_abs_divDiff_le_kernelMajorant (by linarith) hk₁ θ)

/-! ### Lemma 4.2: bulk regularity -/

/-- `U(y) = (1 - y²)^k` is analytic on `(-1, 1)`. -/
theorem kernel_analyticAt_rpow {k y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) :
    AnalyticAt ℝ (fun y : ℝ => (1 - y ^ 2) ^ k) y := by
  have hpos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have h : AnalyticAt ℝ (fun z : ℝ => Real.exp (Real.log (1 - z ^ 2) * k)) y := by
    fun_prop (disch := exact hpos)
  refine h.congr ?_
  filter_upwards [(continuousAt_const (y := (0 : ℝ))).eventually_lt
    (by fun_prop : ContinuousAt (fun z : ℝ => 1 - z ^ 2) y) hpos] with z hz
  rw [rpow_def_of_pos hz]

/-- The divided difference `dslope U p` is analytic on `(-1, 1)`. -/
theorem kernel_analyticAt_dslope {k p y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) :
    AnalyticAt ℝ (dslope (fun y : ℝ => (1 - y ^ 2) ^ k) p) y := by
  rcases eq_or_ne y p with rfl | hyp
  · obtain ⟨P, hP⟩ := kernel_analyticAt_rpow (k := k) hy
    exact hP.has_fpower_series_dslope_fslope.analyticAt
  · have h : AnalyticAt ℝ (fun z : ℝ => (z - p)⁻¹ * ((1 - z ^ 2) ^ k - (1 - p ^ 2) ^ k)) y :=
      ((analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.2 hyp)).mul
        ((kernel_analyticAt_rpow hy).sub analyticAt_const)
    refine h.congr ?_
    filter_upwards [eventually_ne_nhds hyp] with z hz
    rw [dslope_of_ne _ hz, slope_def_field, div_eq_inv_mul]

/-- `U'(y) = -2ky(1 - y²)^{k-1}`. -/
noncomputable def kernelDU (k y : ℝ) : ℝ :=
  -2 * k * y * (1 - y ^ 2) ^ (k - 1)

/-- `U''(y) = -2k(1 - y²)^{k-1} + 4k(k-1)y²(1 - y²)^{k-2}`. -/
noncomputable def kernelD2U (k y : ℝ) : ℝ :=
  -2 * k * (1 - y ^ 2) ^ (k - 1) + 4 * k * (k - 1) * y ^ 2 * (1 - y ^ 2) ^ (k - 2)

/-- `U' = kernelDU k` on `(-1, 1)`. -/
theorem kernel_hasDerivAt_rpow {k y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun y : ℝ => (1 - y ^ 2) ^ k) (kernelDU k y) y := by
  have hpos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have := ((hasDerivAt_pow 2 y).const_sub 1).rpow_const (p := k) (Or.inl hpos.ne')
  convert this using 1
  simp only [kernelDU, Nat.cast_ofNat]
  ring

/-- `U'' = kernelD2U k` on `(-1, 1)`. -/
theorem kernel_hasDerivAt_DU {k y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (kernelDU k) (kernelD2U k y) y := by
  have hpos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have := ((hasDerivAt_id' y).const_mul (-2 * k)).mul
    (((hasDerivAt_pow 2 y).const_sub 1).rpow_const (p := k - 1) (Or.inl hpos.ne'))
  convert this using 1
  · ext z
    rfl
  · simp only [kernelD2U, Nat.cast_ofNat, show k - 1 - 1 = k - 2 by ring]
    ring

/-- `|U''| ≤ 6/ρ²` where `|y| ≤ 1 - ρ`. -/
theorem kernel_abs_D2U_le {k ρ y : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hy : |y| ≤ 1 - ρ) : |kernelD2U k y| ≤ 6 / ρ ^ 2 := by
  have hy2 : y ^ 2 ≤ 1 := by nlinarith [abs_nonneg y, sq_abs y]
  have hu : ρ ≤ 1 - y ^ 2 := by nlinarith [abs_nonneg y, sq_abs y]
  have hu1 : 1 - y ^ 2 ≤ 1 := by nlinarith
  have hupos : 0 < 1 - y ^ 2 := hρ.trans_le hu
  set u := 1 - y ^ 2
  have h1 : u ^ (k - 1) ≤ u ^ (k - 2) := rpow_le_rpow_of_exponent_ge hupos hu1 (by linarith)
  have h2 : u ^ (k - 2) ≤ ρ ^ (k - 2) := rpow_le_rpow_of_nonpos hρ hu (by linarith)
  have h3 : ρ ^ (k - 2) ≤ ρ ^ (-2 : ℝ) := rpow_le_rpow_of_exponent_ge hρ hρ₁ (by linarith)
  have h4 : ρ ^ (-2 : ℝ) = 6⁻¹ * (6 / ρ ^ 2) := by
    rw [rpow_neg hρ.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]
    field_simp
  have hA : 0 ≤ u ^ (k - 1) := rpow_nonneg hupos.le _
  have hB : 0 ≤ u ^ (k - 2) := rpow_nonneg hupos.le _
  have hy0 : 0 ≤ y ^ 2 := sq_nonneg y
  rw [kernelD2U]
  have t1 : |-2 * k * u ^ (k - 1)| ≤ 2 * u ^ (k - 1) := by
    rw [abs_mul, abs_of_nonneg hA]
    have : |-2 * k| ≤ 2 := by rw [abs_le]; constructor <;> linarith
    nlinarith
  have t2 : |4 * k * (k - 1) * y ^ 2 * u ^ (k - 2)| ≤ u ^ (k - 2) := by
    rw [abs_mul, abs_of_nonneg hB]
    have : |4 * k * (k - 1) * y ^ 2| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (2 * k - 1)]
    nlinarith
  have h6 : 0 ≤ 6 / ρ ^ 2 := by positivity
  linarith [abs_add_le (-2 * k * u ^ (k - 1)) (4 * k * (k - 1) * y ^ 2 * u ^ (k - 2))]

/-- Taylor's bound `|U'(q)(q - p) - (U(q) - U(p))| ≤ (6/ρ²)(q - p)²` when `|p|, |q| ≤ 1 - ρ`. -/
theorem kernel_abs_taylor_le {k ρ p q : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1) (hρ : 0 < ρ)
    (hρ₁ : ρ ≤ 1) (hp : |p| ≤ 1 - ρ) (hq : |q| ≤ 1 - ρ) :
    |kernelDU k q * (q - p) - ((1 - q ^ 2) ^ k - (1 - p ^ 2) ^ k)| ≤ 6 / ρ ^ 2 * (q - p) ^ 2 := by
  have hS : ∀ z ∈ uIcc p q, |z| ≤ 1 - ρ := by
    intro z hz
    rw [abs_le] at hp hq ⊢
    rcases mem_uIcc.1 hz with h | h <;> constructor <;> linarith [h.1, h.2]
  have hI : ∀ z ∈ uIcc p q, z ∈ Ioo (-1 : ℝ) 1 := fun z hz => by
    have := abs_lt.1 ((hS z hz).trans_lt (by linarith : 1 - ρ < 1))
    exact ⟨this.1, this.2⟩
  have h1 : ∀ z ∈ uIcc p q, ‖kernelDU k z - kernelDU k q‖ ≤ 6 / ρ ^ 2 * ‖z - q‖ :=
    fun z hz => (convex_uIcc p q).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w hw => (kernel_hasDerivAt_DU (hI w hw)).hasDerivWithinAt)
      (fun w hw => by rw [Real.norm_eq_abs]; exact kernel_abs_D2U_le hk₀ hk₁ hρ hρ₁ (hS w hw))
      right_mem_uIcc hz
  have h2 := (convex_uIcc p q).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z => (1 - z ^ 2) ^ k - kernelDU k q * z)
    (f' := fun z => kernelDU k z - kernelDU k q) (C := 6 / ρ ^ 2 * |p - q|)
    (fun w hw => (((kernel_hasDerivAt_rpow (hI w hw)).sub
      ((hasDerivAt_id' w).const_mul (kernelDU k q))).congr_deriv (by ring)).hasDerivWithinAt)
    (fun w hw => (h1 w hw).trans (by
      rw [Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [abs_sub_comm w q, abs_sub_comm p q]
      exact abs_sub_right_of_mem_uIcc hw))
    right_mem_uIcc left_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h2
  calc |kernelDU k q * (q - p) - ((1 - q ^ 2) ^ k - (1 - p ^ 2) ^ k)|
      = |(1 - p ^ 2) ^ k - kernelDU k q * p - ((1 - q ^ 2) ^ k - kernelDU k q * q)| := by
        congr 1; ring
    _ ≤ 6 / ρ ^ 2 * |p - q| * |p - q| := h2
    _ = 6 / ρ ^ 2 * (q - p) ^ 2 := by
        rw [mul_assoc, abs_mul_abs_self]; ring

/-- The derivative of `y ↦ dslope U p y` away from `p`. -/
theorem kernel_hasDerivAt_dslope {k p q : ℝ} (hq : q ∈ Ioo (-1 : ℝ) 1) (hpq : q ≠ p) :
    HasDerivAt (dslope (fun y : ℝ => (1 - y ^ 2) ^ k) p)
      ((kernelDU k q * (q - p) - ((1 - q ^ 2) ^ k - (1 - p ^ 2) ^ k)) / (q - p) ^ 2) q := by
  have h := ((kernel_hasDerivAt_rpow (k := k) hq).sub_const ((1 - p ^ 2) ^ k)).div
    ((hasDerivAt_id' q).sub_const p) (sub_ne_zero.2 hpq)
  refine (h.congr_of_eventuallyEq ?_).congr_deriv (by ring)
  filter_upwards [eventually_ne_nhds hpq] with y hy
  rw [dslope_of_ne _ hy, slope_def_field]
  rfl

/-- The derivative of `y ↦ dslope U p y` at `y = p`. -/
theorem kernel_abs_deriv_dslope_self_le {k ρ p : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1) (hρ : 0 < ρ)
    (hρ₁ : ρ ≤ 1) (hp : |p| < 1 - ρ) :
    |deriv (dslope (fun y : ℝ => (1 - y ^ 2) ^ k) p) p| ≤ 6 / ρ ^ 2 := by
  have hp' : p ∈ Ioo (-1 : ℝ) 1 := by
    have := abs_lt.1 (hp.trans_le (by linarith : 1 - ρ ≤ 1))
    exact ⟨this.1, this.2⟩
  have hcont : ContinuousAt (deriv (dslope (fun y : ℝ => (1 - y ^ 2) ^ k) p)) p :=
    (kernel_analyticAt_dslope (p := p) hp').deriv.continuousAt
  have hnear : ∀ᶠ y in 𝓝 p, |y| < 1 - ρ :=
    continuous_abs.continuousAt.eventually_lt continuousAt_const hp
  have hev : ∀ᶠ y in 𝓝[≠] p,
      |deriv (dslope (fun y : ℝ => (1 - y ^ 2) ^ k) p) y| ≤ 6 / ρ ^ 2 := by
    filter_upwards [nhdsWithin_le_nhds hnear, self_mem_nhdsWithin] with y hy hyp
    have hy' : y ∈ Ioo (-1 : ℝ) 1 := by
      have := abs_lt.1 (hy.trans_le (by linarith : 1 - ρ ≤ 1))
      exact ⟨this.1, this.2⟩
    have hyp' : y - p ≠ 0 := sub_ne_zero.2 hyp
    rw [(kernel_hasDerivAt_dslope hy' hyp).deriv, abs_div, abs_of_nonneg (sq_nonneg (y - p)),
      div_le_iff₀ (by positivity)]
    exact kernel_abs_taylor_le hk₀ hk₁ hρ hρ₁ hp.le hy.le
  exact le_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds).abs hev

/-- `dslope` is symmetric in its two points. -/
theorem kernel_dslope_comm (f : ℝ → ℝ) (a b : ℝ) : dslope f a b = dslope f b a := by
  rcases eq_or_ne a b with rfl | hab
  · rfl
  · rw [dslope_of_ne _ hab.symm, dslope_of_ne _ hab, slope_comm]

/-- `2 u^{k-1} ≤ 1/ρ` when `u ≥ 2ρ` and `0 < ρ ≤ 1/2`. -/
theorem kernel_two_mul_rpow_le {k ρ u : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1) (hρ : 0 < ρ)
    (hρ₂ : ρ ≤ 1 / 2)    (hu : 2 * ρ ≤ u) : 2 * u ^ (k - 1) ≤ 1 / ρ := by
  have h1 : u ^ (k - 1) ≤ (2 * ρ) ^ (k - 1) :=
    rpow_le_rpow_of_nonpos (by positivity) hu (by linarith)
  have h2 : (2 * ρ) ^ (k - 1) ≤ (2 * ρ) ^ (-1 : ℝ) :=
    rpow_le_rpow_of_exponent_ge (by positivity) (by linarith) (by linarith)
  rw [rpow_neg_one] at h2
  have h3 : 2 * (2 * ρ)⁻¹ = 1 / ρ := by field_simp
  linarith

/-- `|U'(q)| ≤ 2 (1 - q²)^{k-1}`. -/
theorem kernel_abs_DU_le {k q : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1) (hq : q ∈ Icc (-1 : ℝ) 1) :
    |kernelDU k q| ≤ 2 * (1 - q ^ 2) ^ (k - 1) := by
  have hA : 0 ≤ (1 - q ^ 2) ^ (k - 1) := rpow_nonneg (by nlinarith [hq.1, hq.2]) _
  have hq' : |q| ≤ 1 := abs_le.2 hq
  rw [kernelDU, abs_mul, abs_of_nonneg hA, abs_mul, abs_mul, abs_neg, abs_two,
    abs_of_pos hk₀]
  have : k * |q| ≤ 1 := by nlinarith [abs_nonneg q]
  nlinarith

/-- The derivative of the divided difference in its second point, when one of the two points
lies in `[-(1 - 2ρ), 1 - 2ρ]`. -/
theorem kernel_deriv_dslope_le {k ρ p q : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1) (hρ : 0 < ρ)
    (hρ₂ : ρ ≤ 1 / 2) (hp : p ∈ Icc (-1 : ℝ) 1) (hq : q ∈ Ioo (-1 : ℝ) 1)
    (hc : |p| ≤ 1 - 2 * ρ ∨ |q| ≤ 1 - 2 * ρ) :
    DifferentiableAt ℝ (dslope (fun y : ℝ => (1 - y ^ 2) ^ k) p) q ∧
      |deriv (dslope (fun y : ℝ => (1 - y ^ 2) ^ k) p) q| ≤
        6 / ρ ^ 2 + |kernelDU k q| / ρ := by
  have hρ₁ : ρ ≤ 1 := by linarith
  have hE : 0 ≤ |kernelDU k q| / ρ := by positivity
  rcases eq_or_ne q p with rfl | hqp
  · have hq2 : |q| < 1 - ρ := by rcases hc with h | h <;> linarith
    exact ⟨(kernel_analyticAt_dslope (p := q) hq).differentiableAt,
      (kernel_abs_deriv_dslope_self_le hk₀ hk₁ hρ hρ₁ hq2).trans (by linarith)⟩
  have hd := kernel_hasDerivAt_dslope (k := k) hq hqp
  refine ⟨hd.differentiableAt, ?_⟩
  have hqp' : 0 < |q - p| := abs_pos.2 (sub_ne_zero.2 hqp)
  have hsq : (q - p) ^ 2 = |q - p| ^ 2 := (sq_abs _).symm
  rw [hd.deriv, abs_div, abs_of_nonneg (sq_nonneg (q - p))]
  rcases lt_or_ge |q - p| ρ with hnear | hfar
  · have hpq : |p| ≤ 1 - ρ ∧ |q| ≤ 1 - ρ := by
      have := abs_sub_abs_le_abs_sub q p
      have := abs_sub_abs_le_abs_sub p q
      rw [abs_sub_comm p q] at this
      rcases hc with h | h <;> constructor <;> linarith
    rw [div_le_iff₀ (by positivity)]
    have := kernel_abs_taylor_le hk₀ hk₁ hρ hρ₁ hpq.1 hpq.2
    have h6 : 0 ≤ |kernelDU k q| / ρ * (q - p) ^ 2 := by positivity
    nlinarith
  · have hU : ∀ y ∈ Icc (-1 : ℝ) 1, (1 - y ^ 2) ^ k ∈ Icc (0 : ℝ) 1 := fun y hy =>
      ⟨rpow_nonneg (by nlinarith [hy.1, hy.2]) _,
        rpow_le_one (by nlinarith [hy.1, hy.2]) (by nlinarith) hk₀.le⟩
    have hUq := hU q ⟨hq.1.le, hq.2.le⟩
    have hUp := hU p hp
    have hnum : |kernelDU k q * (q - p) - ((1 - q ^ 2) ^ k - (1 - p ^ 2) ^ k)| ≤
        |kernelDU k q| * |q - p| + 1 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      have : |(1 - q ^ 2) ^ k - (1 - p ^ 2) ^ k| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [hUq.1, hUq.2, hUp.1, hUp.2]
      linarith
    rw [hsq, div_le_iff₀ (by positivity)]
    have h1 : ρ ^ 2 ≤ |q - p| ^ 2 := pow_le_pow_left₀ hρ.le hfar 2
    have h2 : 1 ≤ 6 / ρ ^ 2 * |q - p| ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith
    have h3 : |kernelDU k q| * |q - p| ≤ |kernelDU k q| / ρ * |q - p| ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hρ, sq]
      have := abs_nonneg (kernelDU k q)
      have : ρ * |q - p| ≤ |q - p| * |q - p| := by nlinarith
      nlinarith
    nlinarith

/-- With `ρ = (1 - cos δ)/2` and `0 < δ ≤ π/2`: `δ²/π² ≤ ρ ≤ 1/2`, and `|cos θ| ≤ 1 - 2ρ` on
`[δ, π - δ]`. -/
theorem kernel_rho_facts {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) :
    δ ^ 2 / π ^ 2 ≤ (1 - cos δ) / 2 ∧ (1 - cos δ) / 2 ≤ 1 / 2 ∧
      ∀ θ ∈ Icc δ (π - δ), |cos θ| ≤ 1 - 2 * ((1 - cos δ) / 2) := by
  refine ⟨?_, ?_, fun θ hθ => ?_⟩
  · have h1 : cos δ = 1 - 2 * sin (δ / 2) ^ 2 := by
      have := cos_two_mul (δ / 2)
      rw [show 2 * (δ / 2) = δ by ring] at this
      rw [this]
      nlinarith [sin_sq_add_cos_sq (δ / 2)]
    have h2 : δ / π ≤ sin (δ / 2) := by
      have := mul_le_sin (by positivity : 0 ≤ δ / 2) (by linarith)
      calc δ / π = 2 / π * (δ / 2) := by ring
        _ ≤ sin (δ / 2) := this
    have h3 : (δ / π) ^ 2 ≤ sin (δ / 2) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
    rw [h1, div_pow] at *
    linarith
  · have := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hδ'⟩
    linarith
  · have hπ := pi_pos
    rw [abs_le]
    constructor
    · have := cos_le_cos_of_nonneg_of_le_pi hδ.le (by linarith [hθ.1]) (by linarith [hθ.2] :
        δ ≤ π - θ)
      rw [cos_pi_sub] at this
      linarith
    · have := cos_le_cos_of_nonneg_of_le_pi hδ.le (by linarith [hθ.2]) hθ.1
      linarith

/-- The kernel is bounded by `1/ρ` when `|t| ≤ 1 - 2ρ`. -/
theorem kernel_abs_divDiff_le_of_central {k ρ t x : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1) (hρ : 0 < ρ)
    (hρ₂ : ρ ≤ 1 / 2) (ht : |t| ≤ 1 - 2 * ρ) (hx : x ∈ Icc (-1 : ℝ) 1) :
    |divDiff k t x| ≤ 1 / ρ := by
  have hut : 2 * ρ ≤ 1 - t ^ 2 := by
    nlinarith [abs_nonneg t, sq_abs t, mul_nonneg (abs_nonneg t) (by linarith : 0 ≤ 1 - |t|)]
  have ht' : t ∈ Icc (-1 : ℝ) 1 := abs_le.1 (by linarith)
  rcases eq_or_ne t x with rfl | htx
  · have htI : t ∈ Ioo (-1 : ℝ) 1 := by
      have := abs_lt.1 (ht.trans_lt (by linarith : 1 - 2 * ρ < 1))
      exact ⟨this.1, this.2⟩
    rw [divDiff, dslope_same, (kernel_hasDerivAt_rpow htI).deriv, abs_neg]
    exact (kernel_abs_DU_le hk₀ hk₁ ht').trans (kernel_two_mul_rpow_le hk₀ hk₁ hρ hρ₂ hut)
  · refine (abs_divDiff_le hk₀ hk₁ ht' hx htx).trans
      (le_trans ?_ (kernel_two_mul_rpow_le hk₀ hk₁ hρ hρ₂ hut))
    have := rpow_le_rpow_of_nonpos (by linarith : 0 < 1 - t ^ 2)
      (le_max_left (1 - t ^ 2) (1 - x ^ 2)) (by linarith : k - 1 ≤ 0)
    linarith

/-- `|U'(cos φ)| sin φ ≤ 2` on `(0, π)` for `k > 1/2`. -/
theorem kernel_abs_DU_cos_mul_sin_le {k φ : ℝ} (hk₀ : 1 / 2 < k) (hk₁ : k < 1)
    (hφ : φ ∈ Ioo 0 π) : |kernelDU k (cos φ)| * sin φ ≤ 2 := by
  have hs : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
  have h1 := kernel_abs_DU_le (by linarith) hk₁ ⟨neg_one_le_cos φ, cos_le_one φ⟩
  rw [← sin_sq] at h1
  have h2 : (sin φ ^ 2) ^ (k - 1) * sin φ ≤ 1 := by
    have e : (sin φ ^ 2) ^ (k - 1) * sin φ = (sin φ ^ 2) ^ (k - 1 + 1 / 2) := by
      rw [rpow_add (by positivity : 0 < sin φ ^ 2), ← sqrt_eq_rpow, sqrt_sq hs.le]
    rw [e]
    exact rpow_le_one (by positivity) (by nlinarith [sin_sq_add_cos_sq φ]) (by linarith)
  nlinarith

/-- The `φ`-derivative of `F_θ(φ) = L_k(t, cos φ)` for `|t| ≤ 1 - 2ρ`. -/
theorem kernel_hasDerivAt_divDiff_cos_right {k ρ t φ : ℝ} (hk₀ : 1 / 2 < k) (hk₁ : k < 1)
    (hρ : 0 < ρ) (hρ₂ : ρ ≤ 1 / 2) (ht : |t| ≤ 1 - 2 * ρ) (hφ : φ ∈ Ioo 0 π) :
    HasDerivAt (fun φ' => divDiff k t (cos φ'))
        (deriv (dslope (fun y : ℝ => (1 - y ^ 2) ^ k) t) (cos φ) * sin φ) φ ∧
      |deriv (dslope (fun y : ℝ => (1 - y ^ 2) ^ k) t) (cos φ) * sin φ| ≤ 7 / ρ ^ 2 := by
  have hq : cos φ ∈ Ioo (-1 : ℝ) 1 := by
    constructor
    · have := cos_lt_cos_of_nonneg_of_le_pi hφ.1.le le_rfl hφ.2
      rwa [cos_pi] at this
    · have := cos_lt_cos_of_nonneg_of_le_pi le_rfl hφ.2.le hφ.1
      rwa [cos_zero] at this
  have hp : t ∈ Icc (-1 : ℝ) 1 := abs_le.1 (by linarith)
  obtain ⟨hdiff, hbound⟩ := kernel_deriv_dslope_le (by linarith) hk₁ hρ hρ₂ hp hq (Or.inl ht)
  refine ⟨(hdiff.hasDerivAt.comp φ (hasDerivAt_cos φ)).neg.congr_deriv (by ring), ?_⟩
  have hs : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
  have hs1 : sin φ ≤ 1 := sin_le_one φ
  have hU := kernel_abs_DU_cos_mul_sin_le hk₀ hk₁ hφ
  rw [abs_mul, abs_of_pos hs]
  have h1 : |deriv (dslope (fun y : ℝ => (1 - y ^ 2) ^ k) t) (cos φ)| * sin φ ≤
      6 / ρ ^ 2 * sin φ + |kernelDU k (cos φ)| * sin φ / ρ := by
    calc _ ≤ (6 / ρ ^ 2 + |kernelDU k (cos φ)| / ρ) * sin φ :=
          mul_le_mul_of_nonneg_right hbound hs.le
      _ = _ := by ring
  have h2 : 6 / ρ ^ 2 * sin φ ≤ 6 / ρ ^ 2 := by
    have : 0 ≤ 6 / ρ ^ 2 := by positivity
    nlinarith
  have h3 : |kernelDU k (cos φ)| * sin φ / ρ ≤ 1 / ρ ^ 2 := by
    rw [div_le_div_iff₀ hρ (by positivity)]
    nlinarith
  have h4 : 7 / ρ ^ 2 = 6 / ρ ^ 2 + 1 / ρ ^ 2 := by ring
  linarith

/-- The `θ`-derivative of `L_k(cos θ, x)` for `|cos θ| ≤ 1 - 2ρ`. -/
theorem kernel_hasDerivAt_divDiff_cos_left {k ρ θ x : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1)
    (hρ : 0 < ρ) (hρ₂ : ρ ≤ 1 / 2) (ht : |cos θ| ≤ 1 - 2 * ρ) (hx : x ∈ Icc (-1 : ℝ) 1) :
    HasDerivAt (fun θ' => divDiff k (cos θ') x)
        (deriv (dslope (fun y : ℝ => (1 - y ^ 2) ^ k) x) (cos θ) * sin θ) θ ∧
      |deriv (dslope (fun y : ℝ => (1 - y ^ 2) ^ k) x) (cos θ) * sin θ| ≤ 7 / ρ ^ 2 := by
  have hq : cos θ ∈ Ioo (-1 : ℝ) 1 := by
    have := abs_lt.1 (ht.trans_lt (by linarith : 1 - 2 * ρ < 1))
    exact ⟨this.1, this.2⟩
  obtain ⟨hdiff, hbound⟩ := kernel_deriv_dslope_le hk₀ hk₁ hρ hρ₂ hx hq (Or.inr ht)
  have hfun : (fun θ' => divDiff k (cos θ') x) =
      fun θ' => -dslope (fun y : ℝ => (1 - y ^ 2) ^ k) x (cos θ') :=
    funext fun θ' => by rw [divDiff, kernel_dslope_comm]
  rw [hfun]
  refine ⟨(hdiff.hasDerivAt.comp θ (hasDerivAt_cos θ)).neg.congr_deriv (by ring), ?_⟩
  have hut : 2 * ρ ≤ 1 - cos θ ^ 2 := by
    nlinarith [abs_nonneg (cos θ), sq_abs (cos θ),
      mul_nonneg (abs_nonneg (cos θ)) (by linarith : 0 ≤ 1 - |cos θ|)]
  have hU : |kernelDU k (cos θ)| ≤ 1 / ρ :=
    (kernel_abs_DU_le hk₀ hk₁ ⟨neg_one_le_cos θ, cos_le_one θ⟩).trans
      (kernel_two_mul_rpow_le hk₀ hk₁ hρ hρ₂ hut)
  have hs : |sin θ| ≤ 1 := abs_sin_le_one θ
  have h3 : |kernelDU k (cos θ)| / ρ ≤ 1 / ρ ^ 2 :=
    calc |kernelDU k (cos θ)| / ρ ≤ 1 / ρ / ρ := div_le_div_of_nonneg_right hU hρ.le
      _ = 1 / ρ ^ 2 := by ring
  rw [abs_mul]
  have h5 : 0 ≤ |deriv (dslope (fun y : ℝ => (1 - y ^ 2) ^ k) x) (cos θ)| := abs_nonneg _
  have h4 : 7 / ρ ^ 2 = 6 / ρ ^ 2 + 1 / ρ ^ 2 := by ring
  nlinarith

/-- `F_θ` is `C¹` on `[0, π]` when `t = cos θ ∈ (-1, 1)` and `k > 1/2`. -/
theorem kernel_contDiffOn_divDiff_cos {k t : ℝ} (hk₀ : 1 / 2 < k)
    (ht : t ∈ Ioo (-1 : ℝ) 1) : ContDiffOn ℝ 1 (fun φ => divDiff k t (cos φ)) (Icc 0 π) := by
  intro φ _
  refine ContDiffAt.contDiffWithinAt ?_
  rcases eq_or_ne (cos φ) t with h | h
  · have hq : cos φ ∈ Ioo (-1 : ℝ) 1 := h ▸ ht
    exact ((kernel_analyticAt_dslope (k := k) (p := t) hq).comp
      (analyticAt_cos (x := φ))).neg.contDiffAt
  · have hU : ∀ φ', (1 - cos φ' ^ 2) ^ k = ‖sin φ'‖ ^ (2 * k) := fun φ' => by
      rw [← sin_sq, Real.norm_eq_abs, ← sq_abs, ← rpow_natCast, ← rpow_mul (abs_nonneg _)]
      norm_num
    have hs : ContDiffAt ℝ 1 (fun φ' => ‖sin φ'‖ ^ (2 * k)) φ :=
      ((contDiff_norm_rpow (by linarith : 1 < 2 * k)).comp contDiff_sin).contDiffAt
    have hg : ContDiffAt ℝ 1
        (fun φ' => -((‖sin φ'‖ ^ (2 * k) - (1 - t ^ 2) ^ k) / (cos φ' - t))) φ :=
      ((hs.sub contDiffAt_const).div (contDiff_cos.contDiffAt.sub contDiffAt_const)
        (sub_ne_zero.2 h)).neg
    refine hg.congr_of_eventuallyEq ?_
    filter_upwards [continuous_cos.continuousAt.eventually_ne h] with φ' hφ'
    rw [divDiff, dslope_of_ne _ hφ', slope_def_field, hU]

/-- `upper_bound.md`, Lemma 4.2 (the kernel): for `δ ≤ θ ≤ π - δ`, `F_θ` is `C¹` on `[0, π]`,
`sup |F_θ| ≤ C δ⁻²`, `∫_0^π |∂_φ F_θ| ≤ C δ⁻⁴` and `sup |∂_θ F_θ| ≤ C δ⁻⁴`. -/
theorem divDiff_bulk_bounds {k : ℝ} (hk₀ : 1 / 2 < k) (hk₁ : k < 1) :
    ∃ C : ℝ, ∀ δ ∈ Ioc 0 (π / 4), ∀ θ ∈ Icc δ (π - δ),
      ContDiffOn ℝ 1 (fun φ => divDiff k (cos θ) (cos φ)) (Icc 0 π) ∧
      (∀ φ ∈ Icc 0 π, |divDiff k (cos θ) (cos φ)| ≤ C / δ ^ 2) ∧
      (∫ φ in (0 : ℝ)..π, |deriv (fun φ' => divDiff k (cos θ) (cos φ')) φ|) ≤ C / δ ^ 4 ∧
      ∀ φ ∈ Icc 0 π, |deriv (fun θ' => divDiff k (cos θ') (cos φ)) θ| ≤ C / δ ^ 4 := by
  refine ⟨7 * π ^ 5, fun δ hδ θ hθ => ?_⟩
  have hπ2 := two_le_pi
  have hδπ : δ ≤ π / 2 := by linarith [hδ.2]
  obtain ⟨hρlow, hρ₂, hcos⟩ := kernel_rho_facts hδ.1 hδπ
  set ρ := (1 - cos δ) / 2 with hρ_def
  have hδ0 := hδ.1
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) hρlow
  have ht := hcos θ hθ
  have htI : cos θ ∈ Ioo (-1 : ℝ) 1 := by
    have := abs_lt.1 (ht.trans_lt (by linarith : 1 - 2 * ρ < 1))
    exact ⟨this.1, this.2⟩
  have hk₀' : 0 < k := by linarith
  have hinv : 1 / ρ ≤ π ^ 2 / δ ^ 2 :=
    (one_div_le hρ (by positivity)).2 (by rw [one_div_div]; exact hρlow)
  have hinv2 : 7 / ρ ^ 2 ≤ 7 * π ^ 4 / δ ^ 4 := by
    have : (1 / ρ) ^ 2 ≤ (π ^ 2 / δ ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hinv 2
    calc 7 / ρ ^ 2 = 7 * (1 / ρ) ^ 2 := by rw [one_div_pow, ← div_eq_mul_one_div]
      _ ≤ 7 * (π ^ 2 / δ ^ 2) ^ 2 := by linarith
      _ = 7 * π ^ 4 / δ ^ 4 := by ring
  have hπ45 : π ^ 4 ≤ π ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hπ25 : π ^ 2 ≤ π ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hπ4 : 7 * π ^ 4 / δ ^ 4 ≤ 7 * π ^ 5 / δ ^ 4 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  refine ⟨kernel_contDiffOn_divDiff_cos hk₀ htI, fun φ _ => ?_, ?_, fun φ _ => ?_⟩
  · calc |divDiff k (cos θ) (cos φ)| ≤ 1 / ρ :=
          kernel_abs_divDiff_le_of_central hk₀' hk₁ hρ hρ₂ ht ⟨neg_one_le_cos φ, cos_le_one φ⟩
      _ ≤ π ^ 2 / δ ^ 2 := hinv
      _ ≤ 7 * π ^ 5 / δ ^ 2 :=
          div_le_div_of_nonneg_right (by nlinarith [pow_pos pi_pos 5]) (by positivity)
  · rw [intervalIntegral.integral_of_le pi_pos.le, integral_Ioc_eq_integral_Ioo]
    have hb : ∀ φ ∈ Ioo 0 π,
        ‖|deriv (fun φ' => divDiff k (cos θ) (cos φ')) φ|‖ ≤ 7 / ρ ^ 2 := by
      intro φ hφ
      obtain ⟨hd, hb⟩ := kernel_hasDerivAt_divDiff_cos_right hk₀ hk₁ hρ hρ₂ ht hφ
      rw [Real.norm_eq_abs, abs_abs, hd.deriv]
      exact hb
    have h := norm_setIntegral_le_of_norm_le_const (measure_Ioo_lt_top (μ := volume)) hb
    rw [Real.volume_real_Ioo_of_le pi_pos.le, Real.norm_eq_abs] at h
    calc _ ≤ _ := le_abs_self _
      _ ≤ 7 / ρ ^ 2 * (π - 0) := h
      _ ≤ 7 * π ^ 4 / δ ^ 4 * π := by rw [sub_zero]; gcongr
      _ = 7 * π ^ 5 / δ ^ 4 := by ring
  · obtain ⟨hd, hb⟩ := kernel_hasDerivAt_divDiff_cos_left hk₀' hk₁ hρ hρ₂ ht
      ⟨neg_one_le_cos φ, cos_le_one φ⟩
    rw [hd.deriv]
    exact hb.trans (hinv2.trans hπ4)

/-- `x ↦ ∂_t dslope U x t` is measurable for a fixed `t ∈ (-1, 1)`. -/
theorem kernel_measurable_deriv_dslope {k t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    Measurable fun x => deriv (dslope (fun y : ℝ => (1 - y ^ 2) ^ k) x) t := by
  have hfun : (fun x => deriv (dslope (fun y : ℝ => (1 - y ^ 2) ^ k) x) t) = fun x =>
      if x = t then deriv (dslope (fun y : ℝ => (1 - y ^ 2) ^ k) t) t else
        (kernelDU k t * (t - x) - ((1 - t ^ 2) ^ k - (1 - x ^ 2) ^ k)) / (t - x) ^ 2 := by
    funext x
    split_ifs with h
    · rw [h]
    · exact (kernel_hasDerivAt_dslope ht (Ne.symm h)).deriv
  rw [hfun]
  exact Measurable.ite (measurableSet_singleton t) measurable_const (by fun_prop)

/-- `upper_bound.md`, Lemma 4.2 (the integral): `g ∈ C¹[δ, π - δ]` with `|g| ≤ C δ⁻¹` and
`|g'| ≤ C δ⁻⁴`. -/
theorem kernelAngle_bulk_bounds {k : ℝ} (hk₀ : 1 / 2 < k) (hk₁ : k < 1) :
    ∃ C : ℝ, ∀ δ ∈ Ioc 0 (π / 4),
      ContDiffOn ℝ 1 (kernelAngle k) (Icc δ (π - δ)) ∧
      ∀ θ ∈ Icc δ (π - δ), |kernelAngle k θ| ≤ C / δ ∧ |deriv (kernelAngle k) θ| ≤ C / δ ^ 4 := by
  obtain ⟨C₀, hC₀⟩ := integral_abs_divDiff_le hk₀ hk₁
  refine ⟨max C₀ 0 * π + 7 * π ^ 5, fun δ hδ => ?_⟩
  have hπ2 := two_le_pi
  have hk₀' : 0 < k := by linarith
  have hδ0 := hδ.1
  -- the derivative `F'(θ, φ) = ∂_θ L(cos θ, cos φ)`
  set F' : ℝ → ℝ → ℝ := fun θ φ =>
    deriv (dslope (fun y : ℝ => (1 - y ^ 2) ^ k) (cos φ)) (cos θ) * sin θ with hF'
  -- bounds on `[δ', π - δ']` with `ρ' = (1 - cos δ')/2`
  have hbulk : ∀ δ' ∈ Ioc 0 (π / 2), ∀ θ ∈ Icc δ' (π - δ'), ∀ φ : ℝ,
      HasDerivAt (fun θ' => divDiff k (cos θ') (cos φ)) (F' θ φ) θ ∧
        |F' θ φ| ≤ 7 / ((1 - cos δ') / 2) ^ 2 := by
    intro δ' hδ' θ hθ φ
    obtain ⟨hρlow, hρ₂, hcos⟩ := kernel_rho_facts hδ'.1 hδ'.2
    have hρ : 0 < (1 - cos δ') / 2 := lt_of_lt_of_le (by have := hδ'.1; positivity) hρlow
    exact kernel_hasDerivAt_divDiff_cos_left hk₀' hk₁ hρ hρ₂ (hcos θ hθ)
      ⟨neg_one_le_cos φ, cos_le_one φ⟩
  have hcosI : ∀ θ ∈ Ioo 0 π, cos θ ∈ Ioo (-1 : ℝ) 1 := fun θ hθ => by
    constructor
    · have := cos_lt_cos_of_nonneg_of_le_pi hθ.1.le le_rfl hθ.2
      rwa [cos_pi] at this
    · have := cos_lt_cos_of_nonneg_of_le_pi le_rfl hθ.2.le hθ.1
      rwa [cos_zero] at this
  set O := Ioo (δ / 2) (π - δ / 2) with hO
  have hOI : ∀ θ ∈ O, θ ∈ Icc (δ / 2) (π - δ / 2) := fun θ hθ => ⟨hθ.1.le, hθ.2.le⟩
  have hO0 : ∀ θ ∈ O, θ ∈ Ioo 0 π := fun θ hθ =>
    ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hδ2 : δ / 2 ∈ Ioc 0 (π / 2) := ⟨by positivity, by linarith [hδ.2]⟩
  set M := 7 / ((1 - cos (δ / 2)) / 2) ^ 2 with hM
  have hΙ : Ι (0 : ℝ) π = Ioc 0 π := uIoc_of_le pi_pos.le
  -- measurability
  have hF_meas : ∀ θ ∈ Ioo 0 π, AEStronglyMeasurable (fun φ => divDiff k (cos θ) (cos φ))
      (volume.restrict (Ι 0 π)) := fun θ hθ => by
    rw [hΙ]
    exact ((kernel_contDiffOn_divDiff_cos hk₀ (hcosI θ hθ)).continuousOn.mono
      Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hF'_meas : ∀ θ ∈ Ioo 0 π, AEStronglyMeasurable (F' θ) (volume.restrict (Ι 0 π)) :=
    fun θ hθ => (((kernel_measurable_deriv_dslope (k := k) (hcosI θ hθ)).comp
      measurable_cos).mul measurable_const).aestronglyMeasurable
  -- differentiation under the integral sign on `O`
  have hderiv : ∀ θ₀ ∈ O, HasDerivAt (kernelAngle k) (∫ φ in (0 : ℝ)..π, F' θ₀ φ) θ₀ := by
    intro θ₀ hθ₀
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun θ φ => divDiff k (cos θ) (cos φ)) (F' := F') (bound := fun _ => M)
      (isOpen_Ioo.mem_nhds hθ₀)
      (eventually_of_mem (isOpen_Ioo.mem_nhds hθ₀) fun θ hθ => hF_meas θ (hO0 θ hθ))
      (ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le pi_pos.le]
        exact (kernel_contDiffOn_divDiff_cos hk₀ (hcosI θ₀ (hO0 θ₀ hθ₀))).continuousOn))
      (hF'_meas θ₀ (hO0 θ₀ hθ₀))
      (Eventually.of_forall fun φ _ θ hθ => (hbulk (δ / 2) hδ2 θ (hOI θ hθ) φ).2)
      intervalIntegrable_const
      (Eventually.of_forall fun φ _ θ hθ => (hbulk (δ / 2) hδ2 θ (hOI θ hθ) φ).1)).2
  -- continuity of the derivative on `O`
  have hcont : ∀ θ₀ ∈ O, ContinuousAt (fun θ => ∫ φ in (0 : ℝ)..π, F' θ φ) θ₀ := by
    intro θ₀ hθ₀
    refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => M)
      (eventually_of_mem (isOpen_Ioo.mem_nhds hθ₀) fun θ hθ => hF'_meas θ (hO0 θ hθ))
      (eventually_of_mem (isOpen_Ioo.mem_nhds hθ₀) fun θ hθ =>
        Eventually.of_forall fun φ _ => (hbulk (δ / 2) hδ2 θ (hOI θ hθ) φ).2)
      intervalIntegrable_const (Eventually.of_forall fun φ _ => ?_)
    have ht := hcosI θ₀ (hO0 θ₀ hθ₀)
    exact ((kernel_analyticAt_dslope (k := k) (p := cos φ) ht).deriv.continuousAt.comp
      continuous_cos.continuousAt).mul continuous_sin.continuousAt
  have hdg : EqOn (deriv (kernelAngle k)) (fun θ => ∫ φ in (0 : ℝ)..π, F' θ φ) O :=
    fun θ hθ => (hderiv θ hθ).deriv
  have hsub : Icc δ (π - δ) ⊆ O := fun θ hθ =>
    ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  refine ⟨?_, fun θ hθ => ⟨?_, ?_⟩⟩
  · have hC1 : ContDiffOn ℝ (0 + 1) (kernelAngle k) O :=
      (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).2
        ⟨fun θ hθ => (hderiv θ hθ).differentiableAt.differentiableWithinAt, by simp,
          contDiffOn_zero.2 (ContinuousOn.congr (fun θ hθ => (hcont θ hθ).continuousWithinAt)
            hdg)⟩
    rw [zero_add] at hC1
    exact hC1.mono hsub
  · have hθ0 : θ ∈ Ioo 0 π := hO0 θ (hsub hθ)
    have h1 := (intervalIntegral.abs_integral_le_integral_abs pi_pos.le).trans (hC₀ θ hθ0)
    rw [kernelAngle]
    have hπδ : 1 ≤ π / δ := by rw [le_div_iff₀ hδ0]; linarith [hδ.2]
    calc _ ≤ max C₀ 0 := h1.trans (le_max_left _ _)
      _ ≤ max C₀ 0 * (π / δ) := le_mul_of_one_le_right (le_max_right _ _) hπδ
      _ = max C₀ 0 * π / δ := by ring
      _ ≤ (max C₀ 0 * π + 7 * π ^ 5) / δ := by
          gcongr
          have : 0 ≤ π ^ 5 := by positivity
          linarith
  · obtain ⟨hρlow, hρ₂, hcos⟩ := kernel_rho_facts hδ0 (by linarith [hδ.2])
    set ρ := (1 - cos δ) / 2 with hρ_def
    have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) hρlow
    have hb : ∀ φ ∈ Ι (0 : ℝ) π, ‖F' θ φ‖ ≤ 7 / ρ ^ 2 := fun φ _ =>
      (hbulk δ ⟨hδ0, by linarith [hδ.2]⟩ θ hθ φ).2
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos pi_pos] at h
    have hinv : 1 / ρ ≤ π ^ 2 / δ ^ 2 :=
      (one_div_le hρ (by positivity)).2 (by rw [one_div_div]; exact hρlow)
    have hinv2 : 7 / ρ ^ 2 ≤ 7 * π ^ 4 / δ ^ 4 := by
      have : (1 / ρ) ^ 2 ≤ (π ^ 2 / δ ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hinv 2
      calc 7 / ρ ^ 2 = 7 * (1 / ρ) ^ 2 := by rw [one_div_pow, ← div_eq_mul_one_div]
        _ ≤ 7 * (π ^ 2 / δ ^ 2) ^ 2 := by linarith
        _ = 7 * π ^ 4 / δ ^ 4 := by ring
    rw [hdg (hsub hθ)]
    calc _ ≤ 7 / ρ ^ 2 * π := h
      _ ≤ 7 * π ^ 4 / δ ^ 4 * π := by gcongr
      _ = 7 * π ^ 5 / δ ^ 4 := by ring
      _ ≤ (max C₀ 0 * π + 7 * π ^ 5) / δ ^ 4 := by
          gcongr
          have : 0 ≤ max C₀ 0 * π := mul_nonneg (le_max_right _ _) pi_pos.le
          linarith

/-! ### Proposition 4.3: the node integrals -/

/-- `g(θ) = G(cos θ)`, by the substitution `x = cos φ`. -/
theorem kernelG_cos {k : ℝ} (_hk₀ : 0 < k) (_hk₁ : k < 1) {θ : ℝ} (_hθ : θ ∈ Ioo 0 π) :
    kernelG k (cos θ) = kernelAngle k θ := by
  have hcv := integral_image_eq_integral_abs_deriv_smul measurableSet_Icc
    (fun φ _ => (hasDerivAt_cos φ).hasDerivWithinAt) injOn_cos
    (fun x => divDiff k (cos θ) x * (1 - x ^ 2) ^ (-1 / 2 : ℝ))
  rw [bijOn_cos.image_eq] at hcv
  rw [kernelG, kernelAngle, intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_of_le pi_pos.le, ← integral_Icc_eq_integral_Ioc, hcv,
    integral_Icc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun φ hφ => ?_
  have hs : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
  simp only [smul_eq_mul]
  rw [abs_neg, abs_of_pos hs, ← sin_sq, show (-1 / 2 : ℝ) = -(1 / 2) by norm_num,
    rpow_neg (by positivity), ← sqrt_eq_rpow, sqrt_sq hs.le]
  field_simp

/-- `upper_bound.md`, (4.3): at a zero `t = cos θ` of `P`, `m H_2(t) = ∫_0^π y(φ)² F_θ(φ) dφ`
with `k = 2 - a`, from Lemma 2.5 and the substitution `x = cos φ`. -/
theorem mul_jacobiCauchy_two_eq {a : ℝ} (ha₁ : 1 / 2 < a) (ha₂ : a < 2) {m : ℕ} {t : ℝ}
    (ht : t ∈ jacobiZeros a m) :
    m * jacobiCauchy a m 2 t =
      ∫ φ in (0 : ℝ)..π, liouvilleY a m φ ^ 2 * divDiff (2 - a) t (cos φ) := by
  rw [jacobiCauchy_two_eq (by linarith) ha₂ ht, ← intervalIntegral.integral_const_mul]
  have hcv := integral_image_eq_integral_abs_deriv_smul measurableSet_Icc
    (fun φ _ => (hasDerivAt_cos φ).hasDerivWithinAt) injOn_cos
    (fun x => (m : ℝ) * ((1 - x ^ 2) ^ a * (jacobi a m).eval x ^ 2 * divDiff (2 - a) t x))
  rw [bijOn_cos.image_eq] at hcv
  rw [intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le pi_pos.le,
    ← integral_Icc_eq_integral_Ioc, hcv, ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Icc fun φ hφ => ?_
  have hs : 0 ≤ sin φ := sin_nonneg_of_nonneg_of_le_pi hφ.1 hφ.2
  have h1 : (sin φ ^ (a + 1 / 2)) ^ 2 = sin φ * (sin φ ^ 2) ^ a := by
    rw [← rpow_natCast, ← rpow_mul hs, ← rpow_natCast (sin φ) 2, ← rpow_mul hs,
      show (a + 1 / 2) * ((2 : ℕ) : ℝ) = 1 + (2 : ℕ) * a by push_cast; ring,
      rpow_add' hs (by push_cast; linarith), rpow_one]
  simp only [smul_eq_mul, liouvilleY]
  rw [abs_neg, abs_of_nonneg hs, ← sin_sq, mul_pow, mul_pow, sq_sqrt (Nat.cast_nonneg m), h1]
  ring

/-- The angle `θ = arccos t` of a zero `t` of `P` lies in `(0, π)`, and `cos θ = t`. -/
theorem kernel_cos_arccos_of_mem_jacobiZeros {a : ℝ} (ha : 1 / 2 < a) {m : ℕ} {t : ℝ}
    (ht : t ∈ jacobiZeros a m) : arccos t ∈ Ioo 0 π ∧ cos (arccos t) = t := by
  have h := arccos_mem_of_mem_jacobiZeros ha ht
  have hN : 0 < π / liouvilleN a m := by
    unfold liouvilleN
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    exact div_pos pi_pos (by linarith)
  have hθ : arccos t ∈ Ioo 0 π := ⟨by linarith [h.1], by linarith [h.2]⟩
  refine ⟨hθ, cos_arccos ?_ ?_⟩
  · by_contra h'
    rw [arccos_of_le_neg_one (not_le.1 h').le] at hθ
    exact lt_irrefl _ hθ.2
  · by_contra h'
    rw [arccos_of_one_le (not_le.1 h').le] at hθ
    exact lt_irrefl _ hθ.1

/-- `upper_bound.md`, Proposition 4.3(a) for `1 < a < 3/2`: `|m H_2(t_j)| ≤ C` at every node. -/
theorem abs_mul_jacobiCauchy_two_le {a : ℝ} (ha₁ : 1 < a) (ha₂ : a < 3 / 2) :
    ∃ C : ℝ, ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ t ∈ jacobiZeros a m,
      |m * jacobiCauchy a m 2 t| ≤ C := by
  obtain ⟨c, Cy, hc, m₀, hm₀⟩ := prueferKappa_bounds (a := a) (by linarith) (by linarith)
  refine ⟨Cy * ∫ φ in (0 : ℝ)..π, kernelMajorant (2 - a) φ, m₀, fun m hm t ht => ?_⟩
  obtain ⟨hcκ, hκC, hy⟩ := hm₀ m hm
  have hCy : 0 ≤ Cy := hc.le.trans (hcκ.trans hκC)
  obtain ⟨-, hcos⟩ := kernel_cos_arccos_of_mem_jacobiZeros (by linarith) ht
  rw [mul_jacobiCauchy_two_eq (by linarith) (by linarith) ht, ← hcos,
    intervalIntegral.integral_of_le pi_pos.le, intervalIntegral.integral_of_le pi_pos.le,
    ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _)
    ((kernelMajorant_intervalIntegrable (by linarith)).1.const_mul Cy) ?_)
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).2
    (ae_abs_divDiff_le_kernelMajorant (by linarith : 0 < 2 - a) (by linarith) (arccos t)),
    ae_restrict_mem measurableSet_Ioc] with φ hφ hφI
  rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul (hy φ (Ioc_subset_Icc_self hφI)) hφ (abs_nonneg _) hCy

/-- `upper_bound.md`, Proposition 4.3(b): for `δ ∈ [K/N, π/4]` and nodes with `θ̂_j ≥ δ`,
`|m H_2(t_j) - (κ_m/2) G(t_j)| ≤ C δ⁻⁴ / m`, with `k = 2 - a`. -/
theorem abs_mul_jacobiCauchy_two_sub_le {a : ℝ} (ha₁ : 1 < a) (ha₂ : a < 3 / 2) :
    ∃ K C : ℝ, π ≤ K ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ δ : ℝ,
      K / liouvilleN a m ≤ δ → δ ≤ π / 4 → ∀ t ∈ jacobiZeros a m, δ ≤ angleDist (arccos t) →
      |m * jacobiCauchy a m 2 t - prueferKappa a m / 2 * kernelG (2 - a) t| ≤
        C / δ ^ 4 / m := by
  have hk₀ : 1 / 2 < 2 - a := by linarith
  have hk₁ : 2 - a < 1 := by linarith
  obtain ⟨C₇, m₀, h37⟩ := abs_integral_mul_liouvilleY_sq_sub_le (a := a) (by linarith)
    (by linarith)
  obtain ⟨Cb, hCb⟩ := divDiff_bulk_bounds hk₀ hk₁
  refine ⟨π, 2 * |C₇| * |Cb|, le_rfl, m₀, fun m hm δ hKδ hδ t ht htδ => ?_⟩
  have hN : 0 < liouvilleN a m := by
    unfold liouvilleN
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hδ0 : 0 < δ := lt_of_lt_of_le (div_pos pi_pos hN) hKδ
  obtain ⟨hθ0, hcos⟩ := kernel_cos_arccos_of_mem_jacobiZeros (by linarith) ht
  set θ := arccos t with hθ_def
  have hθ : θ ∈ Icc δ (π - δ) := ⟨htδ.trans (min_le_left _ _), by
    have := htδ.trans (min_le_right θ (π - θ)); linarith⟩
  obtain ⟨hC1, hsup, hint, -⟩ := hCb δ ⟨hδ0, hδ⟩ θ hθ
  -- `m H₂(t) - (κ/2) G(t) = ∫ F (y² - κ/2)`
  have hFint : IntervalIntegrable (fun φ => divDiff (2 - a) (cos θ) (cos φ)) volume 0 π :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le pi_pos.le]; exact hC1.continuousOn)
  have hy : Continuous (liouvilleY a m) := by
    unfold liouvilleY
    exact (continuous_const.mul (continuous_sin.rpow_const fun _ => Or.inr (by linarith))).mul
      ((Polynomial.continuous _).comp continuous_cos)
  have hyFint : IntervalIntegrable
      (fun φ => liouvilleY a m φ ^ 2 * divDiff (2 - a) (cos θ) (cos φ)) volume 0 π :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le pi_pos.le]
      exact ((hy.pow 2).continuousOn).mul hC1.continuousOn)
  have heq : m * jacobiCauchy a m 2 t - prueferKappa a m / 2 * kernelG (2 - a) t =
      ∫ φ in (0 : ℝ)..π, divDiff (2 - a) (cos θ) (cos φ) *
        (liouvilleY a m φ ^ 2 - prueferKappa a m / 2) := by
    rw [mul_jacobiCauchy_two_eq (by linarith) (by linarith) ht, ← hcos,
      kernelG_cos (by linarith) hk₁ hθ0, kernelAngle, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hyFint (hFint.const_mul _)]
    congr 1
    funext φ
    ring
  rw [heq]
  refine (h37 m hm _ (Cb / δ ^ 2) hC1 hsup).trans ?_
  -- arithmetic
  set I := ∫ φ in (0 : ℝ)..π, |deriv (fun φ' => divDiff (2 - a) (cos θ) (cos φ')) φ|
    with hI_def
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hI : 0 ≤ I := intervalIntegral.integral_nonneg pi_pos.le fun _ _ => abs_nonneg _
  have hδ1 : δ ≤ 1 := by linarith [pi_le_four]
  have hδ42 : δ ^ 4 ≤ δ ^ 2 := pow_le_pow_of_le_one hδ0.le hδ1 (by norm_num)
  have h2 : |Cb| / δ ^ 2 ≤ |Cb| / δ ^ 4 :=
    div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hδ42
  have hX : |Cb / δ ^ 2 + I| ≤ 2 * |Cb| / δ ^ 4 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < δ ^ 2), abs_of_nonneg hI]
    have : Cb / δ ^ 4 ≤ |Cb| / δ ^ 4 :=
      div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
    have h3 : 2 * |Cb| / δ ^ 4 = |Cb| / δ ^ 4 + |Cb| / δ ^ 4 := by ring
    linarith
  calc C₇ / m * (Cb / δ ^ 2 + I) ≤ |C₇ / m * (Cb / δ ^ 2 + I)| := le_abs_self _
    _ = |C₇| / m * |Cb / δ ^ 2 + I| := by rw [abs_mul, abs_div, abs_of_nonneg hm0]
    _ ≤ |C₇| / m * (2 * |Cb| / δ ^ 4) :=
        mul_le_mul_of_nonneg_left hX (div_nonneg (abs_nonneg _) hm0)
    _ = 2 * |C₇| * |Cb| / δ ^ 4 / m := by ring

end Erdos1131
