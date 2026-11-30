module

public import Erdos1131.LowerBound.Trigonometric

/-!
# The kernel bound of blueprint §6.1

In the angle variable `x = cos θ`, with the measure `sin θ dθ` on `[0, π]`, define the
Chebyshev kernel `K_c(θ, φ) = 1 + 2 ∑_{k=1}^{m} cos kθ cos kφ` and the sine kernel
`K_s(θ, φ) = 2 ∑_{k=1}^{m} sin kθ sin kφ`. For `n = m + 1` nodes the reproduction bound uses
`K_c` of degree `n - 1` and the sine kernel `K_{s,+}` of degree `n`, through the kernel excess

    B_n(φ) = ‖K_c(·, φ)‖² + ‖K_{s,+}(·, φ)‖² - 2πn sin φ.

The main result is `kernelExcess_le`:
`B_n(φ) ≤ 22 + π² log(π / max(d, 1/n))` with `d = min(φ, π - φ)`. The blueprint states the
sharper constant `34/3`; the final bound `I ≥ 2 - 807/n` has room for `22`.
-/

@[expose] public section

open Real Finset

namespace Erdos1131

/-- The Chebyshev kernel `K_c(θ, φ) = 1 + 2 ∑_{k=1}^{m} cos kθ cos kφ` of degree `m`. -/
noncomputable def cosKernel (m : ℕ) (θ φ : ℝ) : ℝ :=
  1 + 2 * ∑ k ∈ Ico 1 (m + 1), cos (k * θ) * cos (k * φ)

/-- The sine kernel `K_s(θ, φ) = 2 ∑_{k=1}^{m} sin kθ sin kφ` of degree `m`. -/
noncomputable def sinKernel (m : ℕ) (θ φ : ℝ) : ℝ :=
  2 * ∑ k ∈ Ico 1 (m + 1), sin (k * θ) * sin (k * φ)

/-- The squared norm `‖f‖² = ∫_0^π f(θ)² sin θ dθ`, which is the squared `L²(dx)` norm of
`f ∘ arccos` on `[-1, 1]`. -/
noncomputable def angleSqNorm (f : ℝ → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..π, f θ ^ 2 * sin θ

/-- The kernel excess `B_n(φ) = ‖K_c(·, φ)‖² + ‖K_{s,+}(·, φ)‖² - 2πn sin φ` for `n = m + 1`,
where `K_c` has degree `m = n - 1` and `K_{s,+}` has degree `n`. -/
noncomputable def kernelExcess (m : ℕ) (φ : ℝ) : ℝ :=
  angleSqNorm (cosKernel m · φ) + angleSqNorm (sinKernel (m + 1) · φ) -
    2 * π * (m + 1) * sin φ

theorem continuous_cosKernel (m : ℕ) (φ : ℝ) : Continuous (cosKernel m · φ) := by
  unfold cosKernel
  fun_prop

theorem continuous_sinKernel (m : ℕ) (φ : ℝ) : Continuous (sinKernel m · φ) := by
  unfold sinKernel
  fun_prop

theorem cosKernel_add_sinKernel (m : ℕ) (θ φ : ℝ) :
    cosKernel m θ φ + sinKernel m θ φ = dirichlet m (θ - φ) := by
  unfold cosKernel sinKernel dirichlet
  have h : ∀ k ∈ Ico 1 (m + 1), cos (k * θ) * cos (k * φ) + sin (k * θ) * sin (k * φ) =
      cos (k * (θ - φ)) := fun k _ => by rw [mul_sub, cos_sub]
  rw [← Finset.sum_congr rfl h, Finset.sum_add_distrib]
  ring

theorem cosKernel_sub_sinKernel (m : ℕ) (θ φ : ℝ) :
    cosKernel m θ φ - sinKernel m θ φ = dirichlet m (θ + φ) := by
  unfold cosKernel sinKernel dirichlet
  have h : ∀ k ∈ Ico 1 (m + 1), cos (k * θ) * cos (k * φ) - sin (k * θ) * sin (k * φ) =
      cos (k * (θ + φ)) := fun k _ => by rw [mul_add, cos_add]
  rw [← Finset.sum_congr rfl h, Finset.sum_sub_distrib]
  ring

/-- The norm of the sine kernel: `‖K_s(·, φ)‖² ≤ 2πm`. -/
theorem angleSqNorm_sinKernel_le (m : ℕ) (φ : ℝ) :
    angleSqNorm (sinKernel m · φ) ≤ 2 * π * m := by
  have hs : ∀ k ∈ Ico 1 (m + 1), 1 ≤ k := fun k hk => (Finset.mem_Ico.mp hk).1
  have hK : ∀ θ, sinKernel m θ φ ^ 2 =
      (∑ j ∈ Ico 1 (m + 1), 2 * sin (j * φ) * sin (j * θ)) *
        (∑ k ∈ Ico 1 (m + 1), 2 * sin (k * φ) * sin (k * θ)) := by
    intro θ
    have e : sinKernel m θ φ = ∑ k ∈ Ico 1 (m + 1), 2 * sin (k * φ) * sin (k * θ) := by
      simp only [sinKernel, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [sq, e]
  calc angleSqNorm (sinKernel m · φ)
      ≤ ∫ θ in (0 : ℝ)..π, sinKernel m θ φ ^ 2 := by
        apply intervalIntegral.integral_mono_on pi_pos.le
          (by have := continuous_sinKernel m φ; interval_integrable)
          (by have := continuous_sinKernel m φ; interval_integrable)
        intro θ hθ
        have h1 : sin θ ≤ 1 := sin_le_one θ
        have h2 : 0 ≤ sinKernel m θ φ ^ 2 := sq_nonneg _
        nlinarith
    _ = π / 2 * ∑ k ∈ Ico 1 (m + 1), 2 * sin (k * φ) * (2 * sin (k * φ)) := by
        simp_rw [hK]
        exact integral_sum_sin_mul_sum_sin _ hs _ _
    _ ≤ π / 2 * ∑ k ∈ Ico 1 (m + 1), (4 : ℝ) := by
        gcongr with k hk
        have := sin_sq_le_one (k * φ)
        nlinarith
    _ = 2 * π * m := by
        simp
        ring

/-! ### The Dirichlet part -/

/-- `‖K_c(·, φ)‖² + ‖K_s(·, φ)‖² = ½ ∫_{-π}^{π} D_m(t)² |sin(t + φ)| dt`. -/
theorem angleSqNorm_cosKernel_add_sinKernel (m : ℕ) {φ : ℝ} (hφ0 : 0 ≤ φ) (hφπ : φ ≤ π) :
    angleSqNorm (cosKernel m · φ) + angleSqNorm (sinKernel m · φ) =
      (∫ t in (-π)..π, dirichlet m t ^ 2 * |sin (t + φ)|) / 2 := by
  set g : ℝ → ℝ := fun t => dirichlet m t ^ 2 * |sin (t + φ)| with hg_def
  have hD := continuous_dirichlet m
  have hg : Continuous g := by fun_prop
  have hper : Function.Periodic g (2 * π) := fun t => by
    simp only [g]
    rw [dirichlet_add_two_pi, show t + 2 * π + φ = (t + φ) + 2 * π by ring, sin_add_two_pi]
  have hpt : ∀ θ, cosKernel m θ φ ^ 2 * sin θ + sinKernel m θ φ ^ 2 * sin θ =
      (dirichlet m (θ - φ) ^ 2 * sin θ + dirichlet m (θ + φ) ^ 2 * sin θ) / 2 := by
    intro θ
    rw [← cosKernel_add_sinKernel, ← cosKernel_sub_sinKernel]
    ring
  have h1 : ∫ θ in (0 : ℝ)..π, dirichlet m (θ - φ) ^ 2 * sin θ =
      ∫ t in (-φ)..(π - φ), g t := by
    have := intervalIntegral.integral_comp_sub_right
      (fun t => dirichlet m t ^ 2 * sin (t + φ)) φ (a := 0) (b := π)
    simp only [sub_add_cancel, zero_sub] at this
    rw [this]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    simp only [g]
    rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2]))]
  have h2 : ∫ θ in (0 : ℝ)..π, dirichlet m (θ + φ) ^ 2 * sin θ =
      ∫ t in (π - φ)..(2 * π - φ), g t := by
    have := intervalIntegral.integral_comp_sub_left g (2 * π - φ) (a := 0) (b := π)
    rw [show 2 * π - φ - π = π - φ by ring, sub_zero] at this
    rw [← this]
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [Set.uIcc_of_le pi_pos.le] at hθ
    simp only [g]
    rw [show 2 * π - φ - θ = -(θ + φ) + 2 * π by ring, dirichlet_add_two_pi, dirichlet_neg,
      show -(θ + φ) + 2 * π + φ = -θ + 2 * π by ring, sin_add_two_pi, sin_neg, abs_neg,
      abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)]
  have h3 := hper.intervalIntegral_add_eq (-φ) (-π)
  rw [show -φ + 2 * π = 2 * π - φ by ring, show -π + 2 * π = π by ring] at h3
  unfold angleSqNorm
  rw [← intervalIntegral.integral_add
    (by have := continuous_cosKernel m φ; interval_integrable)
    (by have := continuous_sinKernel m φ; interval_integrable)]
  simp_rw [hpt]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_add (by interval_integrable) (by interval_integrable), h1, h2,
    intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _), h3]

/-- The bracket of blueprint (6) is nonpositive below the distance to the nearer endpoint. -/
theorem abs_sin_add_abs_sin_le_of_le {φ t : ℝ} (hφ0 : 0 ≤ φ) (hφπ : φ ≤ π) (ht0 : 0 ≤ t)
    (ht : t ≤ min φ (π - φ)) :
    |sin (t + φ)| + |sin (φ - t)| ≤ 2 * sin φ := by
  have h1 : t ≤ φ := le_trans ht (min_le_left _ _)
  have h2 : t ≤ π - φ := le_trans ht (min_le_right _ _)
  rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)),
    abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)),
    sin_add, sin_sub]
  have hs : 0 ≤ sin φ := sin_nonneg_of_nonneg_of_le_pi hφ0 hφπ
  have hc : cos t ≤ 1 := cos_le_one t
  nlinarith

/-- The Lipschitz bound on the bracket of blueprint (6). -/
theorem abs_sin_add_abs_sin_le {φ t : ℝ} (hφ0 : 0 ≤ φ) (hφπ : φ ≤ π) (ht0 : 0 ≤ t) :
    |sin (t + φ)| + |sin (φ - t)| ≤ 2 * sin φ + 2 * t := by
  have hs : |sin φ| = sin φ := abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hφ0 hφπ)
  have h1 : |sin (t + φ)| ≤ sin φ + t := by
    have := abs_sin_sub_sin_le (t + φ) φ
    rw [show t + φ - φ = t by ring, abs_of_nonneg ht0] at this
    have := abs_sub_abs_le_abs_sub (sin (t + φ)) (sin φ)
    linarith
  have h2 : |sin (φ - t)| ≤ sin φ + t := by
    have := abs_sin_sub_sin_le (φ - t) φ
    rw [show φ - t - φ = -t by ring, abs_neg, abs_of_nonneg ht0] at this
    have := abs_sub_abs_le_abs_sub (sin (φ - t)) (sin φ)
    linarith
  linarith

/-- Blueprint (6)–(7): `‖K_c(·, φ)‖² + ‖K_s(·, φ)‖² ≤ π(2m + 1) sin φ + 2 + π² log(π/δ)`,
with `δ = max(min(φ, π - φ), 1/(m + 1))`. -/
theorem angleSqNorm_cosKernel_add_sinKernel_le (m : ℕ) {φ : ℝ} (hφ0 : 0 ≤ φ) (hφπ : φ ≤ π) :
    angleSqNorm (cosKernel m · φ) + angleSqNorm (sinKernel m · φ) ≤
      π * (2 * m + 1) * sin φ + 2 +
        π ^ 2 * log (π / max (min φ (π - φ)) (1 / (m + 1))) := by
  rw [angleSqNorm_cosKernel_add_sinKernel m hφ0 hφπ]
  set d := min φ (π - φ) with hd_def
  set δ := max d (1 / ((m : ℝ) + 1)) with hδ_def
  have hD := continuous_dirichlet m
  have hm1 : (0 : ℝ) < m + 1 := by positivity
  have hd0 : 0 ≤ d := le_min hφ0 (by linarith)
  have hdπ : d ≤ π / 2 := by
    rcases le_total φ (π - φ) with h | h
    · rw [hd_def, min_eq_left h]
      linarith
    · rw [hd_def, min_eq_right h]
      linarith
  have hδpos : 0 < δ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hδπ : δ ≤ π := by
    apply max_le (by linarith [pi_pos])
    calc 1 / ((m : ℝ) + 1) ≤ 1 := by
          rw [div_le_one hm1]
          linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      _ ≤ π := by linarith [Real.pi_gt_three]
  -- the integrand after folding `[-π, 0]` onto `[0, π]` and subtracting the main term
  set F : ℝ → ℝ := fun t =>
    dirichlet m t ^ 2 * ((|sin (t + φ)| + |sin (φ - t)|) / 2 - sin φ) with hF_def
  have hF : Continuous F := by fun_prop
  have hfold : (∫ t in (-π)..π, dirichlet m t ^ 2 * |sin (t + φ)|) / 2 =
      π * (2 * m + 1) * sin φ + ∫ t in (0 : ℝ)..π, F t := by
    have hneg : ∫ t in (-π)..0, dirichlet m t ^ 2 * |sin (t + φ)| =
        ∫ t in (0 : ℝ)..π, dirichlet m t ^ 2 * |sin (φ - t)| := by
      have := intervalIntegral.integral_comp_neg
        (fun t => dirichlet m t ^ 2 * |sin (t + φ)|) (a := 0) (b := π)
      simp only [neg_zero] at this
      rw [← this]
      apply intervalIntegral.integral_congr
      intro t _
      simp only [dirichlet_neg, neg_add_eq_sub]
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) (by interval_integrable)
      (by interval_integrable), hneg, ← intervalIntegral.integral_add (by interval_integrable)
      (by interval_integrable)]
    have hmain : π * (2 * m + 1) * sin φ = ∫ t in (0 : ℝ)..π, dirichlet m t ^ 2 * sin φ := by
      rw [intervalIntegral.integral_mul_const, integral_dirichlet_sq]
    rw [hmain, ← intervalIntegral.integral_add (by interval_integrable) (hF.intervalIntegrable _ _),
      ← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [hF_def]
    ring
  rw [hfold]
  -- split `[0, π]` at `δ`
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := δ) (hF.intervalIntegrable _ _)
    (hF.intervalIntegrable _ _)]
  have hupper : ∫ t in δ..π, F t ≤ π ^ 2 * log (π / δ) := by
    have hle : ∀ t ∈ Set.Icc δ π, F t ≤ π ^ 2 * (1 / t) := by
      intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le hδpos ht.1
      have hb := abs_sin_add_abs_sin_le hφ0 hφπ ht0.le
      have hDt := abs_dirichlet_le_pi_div ht0 ht.2 m
      have hD2 : dirichlet m t ^ 2 ≤ (π / t) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hDt 2
      calc F t ≤ dirichlet m t ^ 2 * t := by
            simp only [hF_def]
            exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
        _ ≤ (π / t) ^ 2 * t := mul_le_mul_of_nonneg_right hD2 ht0.le
        _ = π ^ 2 * (1 / t) := by
            field_simp
    calc ∫ t in δ..π, F t ≤ ∫ t in δ..π, π ^ 2 * (1 / t) := by
          apply intervalIntegral.integral_mono_on hδπ (hF.intervalIntegrable _ _) _ hle
          apply ContinuousOn.intervalIntegrable
          apply ContinuousOn.mul continuousOn_const
          apply ContinuousOn.div continuousOn_const continuousOn_id
          intro t ht
          rw [Set.uIcc_of_le hδπ] at ht
          exact (lt_of_lt_of_le hδpos ht.1).ne'
      _ = π ^ 2 * log (π / δ) := by
          rw [intervalIntegral.integral_const_mul, integral_one_div]
          rw [Set.uIcc_of_le hδπ]
          intro h
          exact absurd h.1 (not_le.mpr hδpos)
  have hlower : ∫ t in (0 : ℝ)..δ, F t ≤ 2 := by
    rcases le_total (1 / ((m : ℝ) + 1)) d with h | h
    · -- `δ = d`: the integrand is nonpositive
      have hδd : δ = d := max_eq_left h
      have hle : ∀ t ∈ Set.Icc (0 : ℝ) δ, F t ≤ 0 := by
        intro t ht
        have hb := abs_sin_add_abs_sin_le_of_le hφ0 hφπ ht.1 (ht.2.trans hδd.le)
        simp only [hF_def]
        exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
      have := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
        (g := fun _ => (0 : ℝ)) hδpos.le (hF.intervalIntegrable _ _) intervalIntegrable_const hle
      simp only [intervalIntegral.integral_zero] at this
      linarith
    · -- `δ = 1/(m + 1)`: use the trivial bound `|D_m| ≤ 2m + 1`
      have hδm : δ = 1 / ((m : ℝ) + 1) := max_eq_right h
      have hle : ∀ t ∈ Set.Icc (0 : ℝ) δ, F t ≤ (2 * m + 1) ^ 2 * t := by
        intro t ht
        have hb := abs_sin_add_abs_sin_le hφ0 hφπ ht.1
        have hDt := abs_dirichlet_le m t
        have hD2 : dirichlet m t ^ 2 ≤ (2 * m + 1) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hDt 2
        calc F t ≤ dirichlet m t ^ 2 * t := by
              simp only [hF_def]
              exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
          _ ≤ (2 * m + 1) ^ 2 * t := mul_le_mul_of_nonneg_right hD2 ht.1
      calc ∫ t in (0 : ℝ)..δ, F t ≤ ∫ t in (0 : ℝ)..δ, (2 * m + 1) ^ 2 * t :=
            intervalIntegral.integral_mono_on hδpos.le (hF.intervalIntegrable _ _)
              (by interval_integrable) hle
        _ = (2 * m + 1) ^ 2 / (2 * ((m : ℝ) + 1) ^ 2) := by
            rw [intervalIntegral.integral_const_mul, integral_id, hδm,
              show (1 / ((m : ℝ) + 1)) ^ 2 - 0 ^ 2 = 1 / ((m : ℝ) + 1) ^ 2 by
                rw [div_pow, one_pow, zero_pow two_ne_zero, sub_zero]]
            field_simp
        _ ≤ 2 := by
            rw [div_le_iff₀ (by positivity)]
            nlinarith
  linarith

/-! ### The last sine mode -/

/-- The moment `m_j = ∫_0^π sin θ cos jθ dθ`. -/
noncomputable def sinMoment (j : ℕ) : ℝ :=
  ∫ θ in (0 : ℝ)..π, sin θ * cos (j * θ)

theorem abs_sinMoment_le {j : ℕ} (hj : 2 ≤ j) :
    |sinMoment j| ≤ 1 / ((j : ℝ) - 1) - 1 / ((j : ℝ) + 1) :=
  abs_integral_sin_mul_cos_nat_le hj

theorem sinMoment_one : sinMoment 1 = 0 := integral_sin_mul_cos_one

/-- The telescoping bound `∑_{i<c} (1/(a+i) - 1/(a+i+2)) ≤ 1/a + 1/(a+1)`. -/
theorem sum_range_one_div_sub_le {a : ℝ} (ha : 0 < a) (c : ℕ) :
    ∑ i ∈ range c, (1 / (a + i) - 1 / (a + i + 2)) ≤ 1 / a + 1 / (a + 1) := by
  have h : ∀ c : ℕ, ∑ i ∈ range c, (1 / (a + i) - 1 / (a + i + 2)) =
      1 / a + 1 / (a + 1) - 1 / (a + c) - 1 / (a + c + 1) := by
    intro c
    induction c with
    | zero => simp
    | succ c ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      rw [show a + ((c : ℝ) + 1) = a + c + 1 by ring,
        show a + (c : ℝ) + 1 + 1 = a + c + 2 by ring]
      ring
  rw [h]
  have h1 : 0 < 1 / (a + c) := by positivity
  have h2 : 0 < 1 / (a + c + 1) := by positivity
  linarith

/-- The moments that meet the last sine mode: `∑_{k=1}^{m} (|m_{m+1-k}| + |m_{m+1+k}|) ≤ 3`. -/
theorem sum_abs_sinMoment_le (m : ℕ) :
    ∑ k ∈ Ico 1 (m + 1), (|sinMoment (m + 1 - k)| + |sinMoment (m + 1 + k)|) ≤ 3 := by
  rw [Finset.sum_add_distrib]
  have hA : ∑ k ∈ Ico 1 (m + 1), |sinMoment (m + 1 - k)| ≤ 3 / 2 := by
    rw [Finset.sum_Ico_reflect (fun j => |sinMoment j|) 1 (m := m + 1) (n := m + 1) (by omega),
      show m + 1 + 1 - (m + 1) = 1 by omega, show m + 1 + 1 - 1 = m + 1 by omega,
      Finset.sum_Ico_eq_sum_range, show m + 1 - 1 = m by omega]
    rcases m with _ | m
    · norm_num
    rw [Finset.sum_range_succ', add_zero, sinMoment_one, abs_zero, add_zero]
    calc ∑ i ∈ range m, |sinMoment (1 + (i + 1))|
        ≤ ∑ i ∈ range m, (1 / ((1 : ℝ) + i) - 1 / ((1 : ℝ) + i + 2)) := by
          apply Finset.sum_le_sum
          intro i _
          have := abs_sinMoment_le (j := 1 + (i + 1)) (by omega)
          push_cast at this
          rw [show (1 : ℝ) + (i + 1) - 1 = 1 + i by ring,
            show (1 : ℝ) + (i + 1) + 1 = 1 + i + 2 by ring] at this
          exact this
      _ ≤ 1 / 1 + 1 / (1 + 1) := sum_range_one_div_sub_le one_pos m
      _ = 3 / 2 := by norm_num
  have hB : ∑ k ∈ Ico 1 (m + 1), |sinMoment (m + 1 + k)| ≤ 3 / 2 := by
    rw [Finset.sum_Ico_eq_sum_range, show m + 1 - 1 = m by omega]
    have hm : (0 : ℝ) < m + 1 := by positivity
    calc ∑ i ∈ range m, |sinMoment (m + 1 + (1 + i))|
        ≤ ∑ i ∈ range m, (1 / (((m : ℝ) + 1) + i) - 1 / (((m : ℝ) + 1) + i + 2)) := by
          apply Finset.sum_le_sum
          intro i _
          have := abs_sinMoment_le (j := m + 1 + (1 + i)) (by omega)
          push_cast at this
          rw [show (m : ℝ) + 1 + (1 + i) - 1 = (m + 1) + i by ring,
            show (m : ℝ) + 1 + (1 + i) + 1 = (m + 1) + i + 2 by ring] at this
          exact this
      _ ≤ 1 / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 1 + 1) := sum_range_one_div_sub_le hm m
      _ ≤ 1 + 1 / 2 := by
          gcongr
          · rw [div_le_one hm]
            linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
          · linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      _ = 3 / 2 := by norm_num
  linarith

/-- `∫_0^π sin kθ sin Nθ sin θ dθ = (m_{N-k} - m_{N+k})/2` for `k ≤ N`. -/
theorem integral_sin_mul_sin_mul_sin {k N : ℕ} (hk : k ≤ N) :
    ∫ θ in (0 : ℝ)..π, sin (k * θ) * sin (N * θ) * sin θ =
      (sinMoment (N - k) - sinMoment (N + k)) / 2 := by
  have h : ∀ θ : ℝ, sin (k * θ) * sin (N * θ) * sin θ =
      (sin θ * cos (((N - k : ℕ) : ℝ) * θ) - sin θ * cos (((N + k : ℕ) : ℝ) * θ)) / 2 := by
    intro θ
    rw [Nat.cast_sub hk, Nat.cast_add, sub_mul, add_mul, cos_sub, cos_add]
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_sub (by interval_integrable) (by interval_integrable)]
  rfl

/-- Adding the last sine mode costs at most `20`:
`‖K_{s}^{(m+1)}(·, φ)‖² ≤ ‖K_{s}^{(m)}(·, φ)‖² + 20`. The blueprint's sharper count gives
`4 + 16/3`. -/
theorem angleSqNorm_sinKernel_succ_le (m : ℕ) (φ : ℝ) :
    angleSqNorm (sinKernel (m + 1) · φ) ≤ angleSqNorm (sinKernel m · φ) + 20 := by
  set N : ℕ := m + 1 with hN
  have hsplit : ∀ θ, sinKernel N θ φ = sinKernel m θ φ + 2 * sin (N * θ) * sin (N * φ) := by
    intro θ
    unfold sinKernel
    rw [Finset.sum_Ico_succ_top (by omega)]
    ring
  have hK := continuous_sinKernel m φ
  -- the square of the last mode
  have hsq : ∫ θ in (0 : ℝ)..π, (2 * sin (N * θ) * sin (N * φ)) ^ 2 * sin θ ≤ 8 := by
    calc ∫ θ in (0 : ℝ)..π, (2 * sin (N * θ) * sin (N * φ)) ^ 2 * sin θ
        ≤ ∫ θ in (0 : ℝ)..π, 4 * sin θ := by
          apply intervalIntegral.integral_mono_on pi_pos.le (by interval_integrable)
            (by interval_integrable)
          intro θ hθ
          have hs := sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
          have h1 := sin_sq_le_one (N * θ)
          have h2 := sin_sq_le_one (N * φ)
          have h3 : (2 * sin (N * θ) * sin (N * φ)) ^ 2 ≤ 4 := by
            rw [mul_pow, mul_pow]
            nlinarith [sq_nonneg (sin (N * θ)), sq_nonneg (sin (N * φ))]
          nlinarith
      _ = 8 := by
          rw [intervalIntegral.integral_const_mul, integral_sin]
          simp
          norm_num
  -- the cross term
  have hcross : ∫ θ in (0 : ℝ)..π,
      2 * sinKernel m θ φ * (2 * sin (N * θ) * sin (N * φ)) * sin θ ≤ 12 := by
    have hexp : ∀ θ, 2 * sinKernel m θ φ * (2 * sin (N * θ) * sin (N * φ)) * sin θ =
        ∑ k ∈ Ico 1 (m + 1),
          8 * sin (k * φ) * sin (N * φ) * (sin (k * θ) * sin (N * θ) * sin θ) := by
      intro θ
      simp only [sinKernel, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hexp]
    rw [intervalIntegral.integral_finsetSum fun k _ => by interval_integrable]
    have hterm : ∀ k ∈ Ico 1 (m + 1),
        ∫ θ in (0 : ℝ)..π, 8 * sin (k * φ) * sin (N * φ) * (sin (k * θ) * sin (N * θ) * sin θ)
          ≤ 4 * (|sinMoment (m + 1 - k)| + |sinMoment (m + 1 + k)|) := by
      intro k hk
      have hkN : k ≤ N := by
        have := (Finset.mem_Ico.mp hk).2
        omega
      rw [intervalIntegral.integral_const_mul, integral_sin_mul_sin_mul_sin hkN]
      have h1 : |sin (k * φ)| ≤ 1 := abs_sin_le_one _
      have h2 : |sin (N * φ)| ≤ 1 := abs_sin_le_one _
      have h3 : |sinMoment (N - k) - sinMoment (N + k)| ≤
          |sinMoment (N - k)| + |sinMoment (N + k)| := abs_sub _ _
      calc 8 * sin (k * φ) * sin (N * φ) * ((sinMoment (N - k) - sinMoment (N + k)) / 2)
          ≤ |8 * sin (k * φ) * sin (N * φ) * ((sinMoment (N - k) - sinMoment (N + k)) / 2)| :=
            le_abs_self _
        _ = 4 * (|sin (k * φ)| * |sin (N * φ)|) *
              |sinMoment (N - k) - sinMoment (N + k)| := by
            rw [abs_mul, abs_mul, abs_mul, abs_div]
            norm_num
            ring
        _ ≤ 4 * (1 * 1) * (|sinMoment (N - k)| + |sinMoment (N + k)|) := by
            gcongr
        _ = 4 * (|sinMoment (m + 1 - k)| + |sinMoment (m + 1 + k)|) := by
            rw [hN]
            ring
    calc ∑ k ∈ Ico 1 (m + 1), ∫ θ in (0 : ℝ)..π,
          8 * sin (k * φ) * sin (N * φ) * (sin (k * θ) * sin (N * θ) * sin θ)
        ≤ ∑ k ∈ Ico 1 (m + 1), 4 * (|sinMoment (m + 1 - k)| + |sinMoment (m + 1 + k)|) :=
          Finset.sum_le_sum hterm
      _ = 4 * ∑ k ∈ Ico 1 (m + 1), (|sinMoment (m + 1 - k)| + |sinMoment (m + 1 + k)|) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * 3 := by
          gcongr
          exact sum_abs_sinMoment_le m
      _ = 12 := by norm_num
  have hpt : ∀ θ, sinKernel N θ φ ^ 2 * sin θ = sinKernel m θ φ ^ 2 * sin θ +
      (2 * sinKernel m θ φ * (2 * sin (N * θ) * sin (N * φ)) * sin θ +
        (2 * sin (N * θ) * sin (N * φ)) ^ 2 * sin θ) := by
    intro θ
    rw [hsplit]
    ring
  unfold angleSqNorm
  simp_rw [hpt]
  rw [intervalIntegral.integral_add (by interval_integrable) (by interval_integrable),
    intervalIntegral.integral_add (by interval_integrable) (by interval_integrable)]
  linarith

/-- Blueprint (8), with the constant `22`: for `n = m + 1` and `0 ≤ φ ≤ π`,
`B_n(φ) ≤ 22 + π² log(π / max(min(φ, π - φ), 1/n))`. -/
theorem kernelExcess_le (m : ℕ) {φ : ℝ} (hφ0 : 0 ≤ φ) (hφπ : φ ≤ π) :
    kernelExcess m φ ≤ 22 + π ^ 2 * log (π / max (min φ (π - φ)) (1 / (m + 1))) := by
  have h1 := angleSqNorm_cosKernel_add_sinKernel_le m hφ0 hφπ
  have h2 := angleSqNorm_sinKernel_succ_le m φ
  have hs : 0 ≤ π * sin φ := mul_nonneg pi_pos.le (sin_nonneg_of_nonneg_of_le_pi hφ0 hφπ)
  unfold kernelExcess
  nlinarith

end Erdos1131
