module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Trigonometric integrals for the reproduction bound

Orthogonality of sines and cosines on `[0, π]`, the moments
`m_j = ∫_0^π sin θ cos jθ dθ`, and the Dirichlet kernel
`D_m(t) = 1 + 2 ∑_{k=1}^{m} cos kt` with its pointwise bounds and its `L²` norm. These are
the inputs to the kernel estimates of blueprint §6.1.
-/

@[expose] public section

open Real Finset

namespace Erdos1131

/-- Close an `IntervalIntegrable` goal for a continuous integrand. -/
macro "interval_integrable" : tactic =>
  `(tactic| (apply Continuous.intervalIntegrable; fun_prop))

/-! ### Single integrals -/

/-- `∫_0^π cos(aθ) dθ` for an integer `a`. -/
theorem integral_cos_int_mul (a : ℤ) :
    ∫ θ in (0 : ℝ)..π, cos (a * θ) = if a = 0 then π else 0 := by
  split_ifs with ha
  · simp [ha]
  · have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
    rw [intervalIntegral.integral_comp_mul_left (fun θ => cos θ) ha', integral_cos]
    simp [sin_int_mul_pi]

/-- `∫_0^π sin(aθ) dθ = (1 - cos aπ)/a` for a nonzero integer `a`. -/
theorem integral_sin_int_mul {a : ℤ} (ha : a ≠ 0) :
    ∫ θ in (0 : ℝ)..π, sin (a * θ) = (1 - cos (a * π)) / a := by
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  rw [intervalIntegral.integral_comp_mul_left (fun θ => sin θ) ha', integral_sin]
  simp only [mul_zero, cos_zero, smul_eq_mul]
  ring

/-- `∫_0^π cos(kθ) dθ = 0` for `k ≥ 1`. -/
theorem integral_cos_nat_mul {k : ℕ} (hk : 1 ≤ k) : ∫ θ in (0 : ℝ)..π, cos (k * θ) = 0 := by
  have hk' : k ≠ 0 := by omega
  simp [hk']

/-! ### Orthogonality on `[0, π]` -/

/-- Orthogonality of the sines `sin jθ` on `[0, π]`. -/
theorem integral_sin_mul_sin {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) :
    ∫ θ in (0 : ℝ)..π, sin (j * θ) * sin (k * θ) = if j = k then π / 2 else 0 := by
  have h : ∀ θ : ℝ, sin (j * θ) * sin (k * θ) =
      (cos ((((j : ℤ) - k : ℤ) : ℝ) * θ) - cos ((((j : ℤ) + k : ℤ) : ℝ) * θ)) / 2 := by
    intro θ
    push_cast
    rw [sub_mul, add_mul, cos_sub, cos_add]
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_sub (by interval_integrable) (by interval_integrable),
    integral_cos_int_mul, integral_cos_int_mul]
  have hjk : ((j : ℤ) + k) ≠ 0 := by omega
  by_cases h' : j = k
  · subst h'
    simp [show j ≠ 0 by omega]
  · have h'' : ((j : ℤ) - k) ≠ 0 := by omega
    simp [h', h'', hjk]

/-- Orthogonality of the cosines `cos jθ`, `j ≥ 1`, on `[0, π]`. -/
theorem integral_cos_mul_cos {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) :
    ∫ θ in (0 : ℝ)..π, cos (j * θ) * cos (k * θ) = if j = k then π / 2 else 0 := by
  have h : ∀ θ : ℝ, cos (j * θ) * cos (k * θ) =
      (cos ((((j : ℤ) - k : ℤ) : ℝ) * θ) + cos ((((j : ℤ) + k : ℤ) : ℝ) * θ)) / 2 := by
    intro θ
    push_cast
    rw [sub_mul, add_mul, cos_sub, cos_add]
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_add (by interval_integrable) (by interval_integrable),
    integral_cos_int_mul, integral_cos_int_mul]
  have hjk : ((j : ℤ) + k) ≠ 0 := by omega
  by_cases h' : j = k
  · subst h'
    simp [show j ≠ 0 by omega]
  · have h'' : ((j : ℤ) - k) ≠ 0 := by omega
    simp [h', h'', hjk]

/-- Parseval's identity for finite sine sums on `[0, π]`. -/
theorem integral_sum_sin_mul_sum_sin (s : Finset ℕ) (hs : ∀ k ∈ s, 1 ≤ k) (a b : ℕ → ℝ) :
    ∫ θ in (0 : ℝ)..π, (∑ j ∈ s, a j * sin (j * θ)) * (∑ k ∈ s, b k * sin (k * θ)) =
      π / 2 * ∑ k ∈ s, a k * b k := by
  simp_rw [Finset.sum_mul_sum]
  rw [intervalIntegral.integral_finsetSum fun j _ => by interval_integrable]
  have h : ∀ j ∈ s, ∫ θ in (0 : ℝ)..π, ∑ k ∈ s, a j * sin (j * θ) * (b k * sin (k * θ)) =
      if j ∈ s then π / 2 * (a j * b j) else 0 := by
    intro j hj
    rw [intervalIntegral.integral_finsetSum fun k _ => by interval_integrable]
    have h' : ∀ k ∈ s, ∫ θ in (0 : ℝ)..π, a j * sin (j * θ) * (b k * sin (k * θ)) =
        if j = k then π / 2 * (a j * b k) else 0 := by
      intro k hk
      have : ∀ θ : ℝ, a j * sin (j * θ) * (b k * sin (k * θ)) =
          a j * b k * (sin (j * θ) * sin (k * θ)) := fun θ => by ring
      simp_rw [this]
      rw [intervalIntegral.integral_const_mul, integral_sin_mul_sin (hs j hj) (hs k hk)]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl h']
    simp only [Finset.sum_ite_eq]
  rw [Finset.sum_congr rfl h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j hj => by simp [hj]

/-- Parseval's identity for finite cosine sums without constant term on `[0, π]`. -/
theorem integral_sum_cos_mul_sum_cos (s : Finset ℕ) (hs : ∀ k ∈ s, 1 ≤ k) (a b : ℕ → ℝ) :
    ∫ θ in (0 : ℝ)..π, (∑ j ∈ s, a j * cos (j * θ)) * (∑ k ∈ s, b k * cos (k * θ)) =
      π / 2 * ∑ k ∈ s, a k * b k := by
  simp_rw [Finset.sum_mul_sum]
  rw [intervalIntegral.integral_finsetSum fun j _ => by interval_integrable]
  have h : ∀ j ∈ s, ∫ θ in (0 : ℝ)..π, ∑ k ∈ s, a j * cos (j * θ) * (b k * cos (k * θ)) =
      if j ∈ s then π / 2 * (a j * b j) else 0 := by
    intro j hj
    rw [intervalIntegral.integral_finsetSum fun k _ => by interval_integrable]
    have h' : ∀ k ∈ s, ∫ θ in (0 : ℝ)..π, a j * cos (j * θ) * (b k * cos (k * θ)) =
        if j = k then π / 2 * (a j * b k) else 0 := by
      intro k hk
      have : ∀ θ : ℝ, a j * cos (j * θ) * (b k * cos (k * θ)) =
          a j * b k * (cos (j * θ) * cos (k * θ)) := fun θ => by ring
      simp_rw [this]
      rw [intervalIntegral.integral_const_mul, integral_cos_mul_cos (hs j hj) (hs k hk)]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl h']
    simp only [Finset.sum_ite_eq]
  rw [Finset.sum_congr rfl h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j hj => by simp [hj]

/-! ### The moments `m_j` -/

/-- The moment `m_j = ∫_0^π sin θ cos jθ dθ = (1 + cos jπ)/(1 - j²)` for `j ≠ 1`. -/
theorem integral_sin_mul_cos_nat {j : ℕ} (hj : j ≠ 1) :
    ∫ θ in (0 : ℝ)..π, sin θ * cos (j * θ) = (1 + cos (j * π)) / (1 - (j : ℝ) ^ 2) := by
  have h : ∀ θ : ℝ, sin θ * cos (j * θ) =
      (sin ((((1 : ℤ) + j : ℤ) : ℝ) * θ) + sin ((((1 : ℤ) - j : ℤ) : ℝ) * θ)) / 2 := by
    intro θ
    push_cast
    rw [add_mul, sub_mul, one_mul, sin_add, sin_sub]
    ring
  simp_rw [h]
  have h1 : ((1 : ℤ) + j) ≠ 0 := by omega
  have h2 : ((1 : ℤ) - j) ≠ 0 := by omega
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_add (by interval_integrable) (by interval_integrable),
    integral_sin_int_mul h1, integral_sin_int_mul h2]
  push_cast
  have c1 : cos ((1 + j) * π) = -cos (j * π) := by
    rw [add_mul, one_mul, add_comm, cos_add_pi]
  have c2 : cos ((1 - j) * π) = -cos (j * π) := by
    rw [sub_mul, one_mul, cos_pi_sub]
  rw [c1, c2]
  have h1' : (1 + j : ℝ) ≠ 0 := by positivity
  have h2' : (1 - j : ℝ) ≠ 0 := by
    intro h0
    apply hj
    exact_mod_cast (by linarith : (j : ℝ) = 1)
  have h3' : (1 - (j : ℝ) ^ 2) ≠ 0 := by
    rw [show (1 - (j : ℝ) ^ 2) = (1 + j) * (1 - j) by ring]
    exact mul_ne_zero h1' h2'
  field_simp
  ring

/-- `m_1 = ∫_0^π sin θ cos θ dθ = 0`. -/
theorem integral_sin_mul_cos_one : ∫ θ in (0 : ℝ)..π, sin θ * cos ((1 : ℕ) * θ) = 0 := by
  have h : ∀ θ : ℝ, sin θ * cos ((1 : ℕ) * θ) = sin (((2 : ℤ) : ℝ) * θ) / 2 := by
    intro θ
    push_cast
    rw [one_mul, sin_two_mul]
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_div, integral_sin_int_mul (by norm_num)]
  have : cos (((2 : ℤ) : ℝ) * π) = 1 := by
    push_cast
    exact cos_two_pi
  rw [this]
  ring

/-- The moments are summable: `|m_j| ≤ 1/(j - 1) - 1/(j + 1)` for `j ≥ 2`. -/
theorem abs_integral_sin_mul_cos_nat_le {j : ℕ} (hj : 2 ≤ j) :
    |∫ θ in (0 : ℝ)..π, sin θ * cos (j * θ)| ≤ 1 / ((j : ℝ) - 1) - 1 / ((j : ℝ) + 1) := by
  rw [integral_sin_mul_cos_nat (by omega)]
  have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hpos : 0 < (j : ℝ) ^ 2 - 1 := by nlinarith
  have hrhs : 1 / ((j : ℝ) - 1) - 1 / ((j : ℝ) + 1) = 2 / ((j : ℝ) ^ 2 - 1) := by
    have h1 : (j : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (j : ℝ) + 1 ≠ 0 := by linarith
    rw [div_sub_div _ _ h1 h2, show ((j : ℝ) ^ 2 - 1) = ((j : ℝ) - 1) * ((j : ℝ) + 1) by ring]
    ring
  rw [hrhs, abs_div, show (1 - (j : ℝ) ^ 2) = -((j : ℝ) ^ 2 - 1) by ring, abs_neg,
    abs_of_pos hpos]
  apply div_le_div_of_nonneg_right _ hpos.le
  have := neg_one_le_cos (j * π)
  have := cos_le_one (j * π)
  rw [abs_le]
  constructor <;> linarith

/-- The even moments `m_{2k} = 2/(1 - 4k²)`. -/
theorem integral_sin_mul_cos_two_mul (k : ℕ) :
    ∫ θ in (0 : ℝ)..π, sin θ * cos ((2 * k : ℕ) * θ) = 2 / (1 - 4 * (k : ℝ) ^ 2) := by
  have hk : 2 * k ≠ 1 := by omega
  rw [integral_sin_mul_cos_nat hk]
  have : cos (((2 * k : ℕ) : ℝ) * π) = 1 := by
    rw [cos_nat_mul_pi, pow_mul]
    simp
  rw [this]
  push_cast
  ring

/-! ### The Dirichlet kernel -/

/-- The Dirichlet kernel `D_m(t) = 1 + 2 ∑_{k=1}^{m} cos kt`. -/
noncomputable def dirichlet (m : ℕ) (t : ℝ) : ℝ :=
  1 + 2 * ∑ k ∈ Ico 1 (m + 1), cos (k * t)

theorem dirichlet_neg (m : ℕ) (t : ℝ) : dirichlet m (-t) = dirichlet m t := by
  simp [dirichlet, mul_neg, cos_neg]

theorem dirichlet_add_two_pi (m : ℕ) (t : ℝ) : dirichlet m (t + 2 * π) = dirichlet m t := by
  unfold dirichlet
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show (k : ℝ) * (t + 2 * π) = k * t + k * (2 * π) by ring]
  exact cos_add_nat_mul_two_pi _ k

theorem continuous_dirichlet (m : ℕ) : Continuous (dirichlet m) := by
  unfold dirichlet
  fun_prop

/-- The closed form `D_m(t) sin(t/2) = sin((m + 1/2) t)`. -/
theorem dirichlet_mul_sin_half (m : ℕ) (t : ℝ) :
    dirichlet m t * sin (t / 2) = sin ((m + 1 / 2) * t) := by
  induction m with
  | zero => simp [dirichlet]; ring_nf
  | succ m ih =>
    have hsum : ∑ k ∈ Ico 1 (m + 1 + 1), cos (k * t) =
        ∑ k ∈ Ico 1 (m + 1), cos (k * t) + cos ((m + 1 : ℕ) * t) :=
      Finset.sum_Ico_succ_top (by omega) _
    have hD : dirichlet (m + 1) t = dirichlet m t + 2 * cos ((m + 1 : ℕ) * t) := by
      unfold dirichlet
      rw [hsum]
      ring
    rw [hD, add_mul, ih]
    push_cast
    have e1 : ((m : ℝ) + 1 + 1 / 2) * t = (m + 1) * t + t / 2 := by ring
    have e2 : ((m : ℝ) + 1 / 2) * t = (m + 1) * t - t / 2 := by ring
    rw [e1, e2, sin_add, sin_sub]
    ring

/-- The trivial bound `|D_m(t)| ≤ 2m + 1`. -/
theorem abs_dirichlet_le (m : ℕ) (t : ℝ) : |dirichlet m t| ≤ 2 * m + 1 := by
  unfold dirichlet
  have h : |∑ k ∈ Ico 1 (m + 1), cos (k * t)| ≤ m := by
    calc |∑ k ∈ Ico 1 (m + 1), cos (k * t)|
        ≤ ∑ k ∈ Ico 1 (m + 1), |cos (k * t)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Ico 1 (m + 1), (1 : ℝ) := Finset.sum_le_sum fun k _ => abs_cos_le_one _
      _ = m := by simp
  calc |1 + 2 * ∑ k ∈ Ico 1 (m + 1), cos (k * t)|
      ≤ |(1 : ℝ)| + |2 * ∑ k ∈ Ico 1 (m + 1), cos (k * t)| := abs_add_le _ _
    _ ≤ 2 * m + 1 := by
      rw [abs_mul, abs_one, abs_two]
      linarith

/-- The decay bound `|D_m(t)| ≤ π/t` for `0 < t ≤ π`. -/
theorem abs_dirichlet_le_pi_div {t : ℝ} (ht : 0 < t) (ht' : t ≤ π) (m : ℕ) :
    |dirichlet m t| ≤ π / t := by
  have hs : t / π ≤ sin (t / 2) := by
    have := mul_le_sin (x := t / 2) (by positivity) (by linarith)
    calc t / π = 2 / π * (t / 2) := by ring
      _ ≤ sin (t / 2) := this
  have hpos : 0 < t / π := by positivity
  have h := dirichlet_mul_sin_half m t
  have h1 : |dirichlet m t| * sin (t / 2) ≤ 1 := by
    rw [← abs_of_pos (lt_of_lt_of_le hpos hs), ← abs_mul, h]
    exact abs_sin_le_one _
  rw [le_div_iff₀ ht]
  calc |dirichlet m t| * t = |dirichlet m t| * (t / π) * π := by
        field_simp
    _ ≤ |dirichlet m t| * sin (t / 2) * π := by
        gcongr
    _ ≤ 1 * π := by gcongr
    _ = π := one_mul π

/-- `∫_0^π D_m(t)² dt = π(2m + 1)`. -/
theorem integral_dirichlet_sq (m : ℕ) :
    ∫ t in (0 : ℝ)..π, dirichlet m t ^ 2 = π * (2 * m + 1) := by
  set s := Ico 1 (m + 1)
  have hs : ∀ k ∈ s, 1 ≤ k := fun k hk => (Finset.mem_Ico.mp hk).1
  have hexp : ∀ t : ℝ, dirichlet m t ^ 2 =
      1 + 4 * ∑ k ∈ s, cos (k * t) +
        4 * ((∑ j ∈ s, 1 * cos (j * t)) * (∑ k ∈ s, 1 * cos (k * t))) := by
    intro t
    simp only [dirichlet, one_mul]
    ring
  simp_rw [hexp]
  rw [intervalIntegral.integral_add (by interval_integrable) (by interval_integrable),
    intervalIntegral.integral_add (by interval_integrable) (by interval_integrable),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_sum_cos_mul_sum_cos s hs,
    intervalIntegral.integral_finsetSum fun k _ => by interval_integrable]
  rw [Finset.sum_eq_zero fun k hk => integral_cos_nat_mul (hs k hk)]
  simp [s]
  ring

end Erdos1131
