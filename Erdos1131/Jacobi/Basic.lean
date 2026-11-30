module

public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Sequence
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Polynomial.Order
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.RingTheory.Binomial
public import Mathlib.Topology.Algebra.Polynomial

/-!
# Symmetric Jacobi polynomials

The finite binomial sum defines the Jacobi polynomials with equal parameters.
The parameter condition `-1 < a` ensures a nonzero leading coefficient and
an integrable orthogonality weight on `[-1, 1]`.
-/

@[expose] public section

set_option autoImplicit false

open Finset Polynomial

namespace Erdos1131

/-- The symmetric Jacobi polynomial `P_m^{(a,a)}` in the standard normalization. -/
noncomputable def jacobi (a : ℝ) (m : ℕ) : ℝ[X] :=
  C ((2 : ℝ)⁻¹ ^ m) *
    ∑ j ∈ range (m + 1),
      C (Ring.choose ((m : ℝ) + a) j * Ring.choose ((m : ℝ) + a) (m - j)) *
        ((X - C 1) ^ (m - j) * (X + C 1) ^ j)

/-- The degree-zero Jacobi polynomial is constant one. -/
@[simp] theorem jacobi_zero (a : ℝ) : jacobi a 0 = 1 := by
  simp [jacobi]

private theorem factorial_mul_real_choose (r : ℝ) (n : ℕ) :
    (n.factorial : ℝ) * Ring.choose r n = (descPochhammer ℝ n).eval r := by
  rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose,
    descPochhammer_smeval_eq_ascPochhammer, ascPochhammer_smeval_eq_eval,
    descPochhammer_eval_eq_ascPochhammer]

/-- Consecutive generalized binomial coefficients satisfy the falling factorial recurrence. -/
theorem choose_real_succ (r : ℝ) (n : ℕ) :
    (n + 1 : ℝ) * Ring.choose r (n + 1) = (r - n) * Ring.choose r n := by
  apply mul_left_cancel₀ (show (n.factorial : ℝ) ≠ 0 by positivity)
  rw [← mul_assoc, ← Nat.cast_succ, ← Nat.cast_mul, mul_comm n.factorial,
    ← Nat.factorial_succ, factorial_mul_real_choose, descPochhammer_succ_eval,
    mul_left_comm, factorial_mul_real_choose, mul_comm]

/-- A symmetric Jacobi polynomial has the parity of its degree. -/
theorem jacobi_eval_neg (a : ℝ) (m : ℕ) (x : ℝ) :
    (jacobi a m).eval (-x) = (-1 : ℝ) ^ m * (jacobi a m).eval x := by
  simp only [jacobi, eval_mul, eval_C, eval_finsetSum, eval_pow, eval_sub, eval_add, eval_X]
  rw [mul_left_comm ((-1 : ℝ) ^ m), Finset.mul_sum (a := (-1 : ℝ) ^ m)]
  congr 1
  rw [← sum_range_reflect
    (fun j => Ring.choose ((m : ℝ) + a) j * Ring.choose ((m : ℝ) + a) (m - j) *
      ((-x - 1) ^ (m - j) * (-x + 1) ^ j)) (m + 1)]
  apply sum_congr rfl
  intro j hj
  have hjm : j ≤ m := Nat.le_of_lt_succ (mem_range.mp hj)
  simp only [Nat.add_sub_cancel, Nat.sub_sub_self hjm]
  rw [show -x - 1 = -(x + 1) by ring, show -x + 1 = -(x - 1) by ring,
    neg_eq_neg_one_mul (x + 1), neg_eq_neg_one_mul (x - 1), mul_pow, mul_pow]
  have hsign : (-1 : ℝ) ^ j * (-1 : ℝ) ^ (m - j) = (-1 : ℝ) ^ m := by
    rw [← pow_add, Nat.add_sub_of_le hjm]
  linear_combination
    (Ring.choose ((m : ℝ) + a) j * Ring.choose ((m : ℝ) + a) (m - j) *
      (x - 1) ^ (m - j) * (x + 1) ^ j) * hsign

/-- The value at the right endpoint is the generalized binomial coefficient. -/
theorem jacobi_eval_one (a : ℝ) (m : ℕ) :
    (jacobi a m).eval 1 = Ring.choose ((m : ℝ) + a) m := by
  simp only [jacobi, eval_mul, eval_C, eval_finsetSum, eval_pow, eval_sub, eval_add, eval_X,
    sub_self]
  rw [sum_eq_single m]
  · simp only [Nat.sub_self, Ring.choose_zero_right, mul_one, pow_zero, one_mul]
    rw [← two_mul (1 : ℝ), mul_one, mul_left_comm, ← mul_pow, inv_mul_cancel₀ (by norm_num),
      one_pow, mul_one]
  · intro j hj hjm
    have := mem_range.mp hj
    rw [zero_pow (by omega : m - j ≠ 0), zero_mul, mul_zero]
  · simp

private theorem factorial_mul_choose_mul_gamma (r : ℝ) (n : ℕ) (hr : (n : ℝ) - 1 < r) :
    (n.factorial : ℝ) * Ring.choose r n * Real.Gamma (r - n + 1) = Real.Gamma (r + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp only [Nat.cast_succ] at hr ⊢
      calc
        _ = (n.factorial : ℝ) * ((n + 1 : ℝ) * Ring.choose r (n + 1)) *
            Real.Gamma (r - n) := by
              rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
                show r - (n + 1) + 1 = r - n by ring]
              ring
        _ = (n.factorial : ℝ) * Ring.choose r n * Real.Gamma (r - n + 1) := by
              rw [choose_real_succ, Real.Gamma_add_one (by linarith : r - n ≠ 0)]
              ring
        _ = _ := ih (by linarith)

/-- The endpoint value in the standard Gamma-function normalization. -/
theorem jacobi_eval_one_gamma (a : ℝ) (m : ℕ) (ha : -1 < a) :
    (jacobi a m).eval 1 =
      Real.Gamma (m + a + 1) / (Real.Gamma (a + 1) * Real.Gamma (m + 1)) := by
  rw [jacobi_eval_one, Real.Gamma_nat_eq_factorial]
  apply (eq_div_iff (mul_ne_zero (Real.Gamma_pos_of_pos (by linarith)).ne' (by positivity))).mpr
  have h := factorial_mul_choose_mul_gamma ((m : ℝ) + a) m (by linarith)
  rw [show (m : ℝ) + a - m + 1 = a + 1 by ring] at h
  linear_combination h

private theorem jacobi_basis_isMonicOfDegree (m j : ℕ) (hj : j ≤ m) :
    IsMonicOfDegree (((X : ℝ[X]) - C 1) ^ (m - j) * (X + C 1) ^ j) m := by
  have hl : IsMonicOfDegree ((X : ℝ[X]) - C 1) 1 := ⟨natDegree_X_sub_C _, monic_X_sub_C _⟩
  have hr : IsMonicOfDegree ((X : ℝ[X]) + C 1) 1 := ⟨natDegree_X_add_C _, monic_X_add_C _⟩
  simpa only [one_mul, Nat.sub_add_cancel hj] using (hl.pow (m - j)).mul (hr.pow j)

/-- The explicit sum has no terms of degree greater than `m`. -/
theorem natDegree_jacobi_le (a : ℝ) (m : ℕ) : (jacobi a m).natDegree ≤ m := by
  unfold jacobi
  refine (natDegree_C_mul_le _ _).trans (natDegree_sum_le_of_forall_le _ _ fun j hj => ?_)
  exact (natDegree_C_mul_le _ _).trans
    (jacobi_basis_isMonicOfDegree m j (Nat.le_of_lt_succ (mem_range.mp hj))).natDegree_eq.le

/-- The coefficient of `X^m`, obtained by Chu–Vandermonde. -/
theorem coeff_jacobi_self (a : ℝ) (m : ℕ) :
    (jacobi a m).coeff m = (2 : ℝ)⁻¹ ^ m * Ring.choose (2 * (m + a)) m := by
  rw [jacobi, coeff_C_mul, finsetSum_coeff, two_mul, Ring.add_choose_eq m (Commute.refl _),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  congr 1
  apply sum_congr rfl
  intro j hj
  have hb := jacobi_basis_isMonicOfDegree m j (Nat.le_of_lt_succ (mem_range.mp hj))
  have hc : (((X : ℝ[X]) - C 1) ^ (m - j) * (X + C 1) ^ j).coeff m = 1 :=
    (isMonicOfDegree_iff _ _).mp hb |>.2
  rw [coeff_C_mul, hc, mul_one]

private theorem real_choose_pos (r : ℝ) (n : ℕ) (hr : (n : ℝ) - 1 < r) :
    0 < Ring.choose r n := by
  have h := descPochhammer_pos hr
  rw [← factorial_mul_real_choose] at h
  exact pos_of_mul_pos_right h (by positivity)

/-- For `a > -1`, the symmetric Jacobi polynomial has degree `m`. -/
theorem natDegree_jacobi (a : ℝ) (m : ℕ) (ha : -1 < a) :
    (jacobi a m).natDegree = m := by
  apply natDegree_eq_of_le_of_coeff_ne_zero (natDegree_jacobi_le a m)
  rw [coeff_jacobi_self]
  cases m with
  | zero => simp
  | succ m =>
      have h : (↑(m + 1) : ℝ) - 1 < 2 * (↑(m + 1) + a) := by
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) m]
      exact mul_ne_zero (by positivity) (real_choose_pos _ _ h).ne'

/-- The symmetric Jacobi polynomial is nonzero for `a > -1`. -/
theorem jacobi_ne_zero (a : ℝ) (m : ℕ) (ha : -1 < a) : jacobi a m ≠ 0 := by
  cases m with
  | zero => simp
  | succ m =>
      have hd := natDegree_jacobi a (m + 1) ha
      intro h
      simp [h] at hd

/-- The leading coefficient of the degree-`m` symmetric Jacobi polynomial. -/
theorem leadingCoeff_jacobi (a : ℝ) (m : ℕ) (ha : -1 < a) :
    (jacobi a m).leadingCoeff = (2 : ℝ)⁻¹ ^ m * Ring.choose (2 * (m + a)) m := by
  rw [leadingCoeff, natDegree_jacobi a m ha, coeff_jacobi_self]

/-- Differentiation lowers the degree and increases the symmetric Jacobi parameter by one. -/
theorem jacobi_derivative (a : ℝ) (m : ℕ) :
    (jacobi a (m + 1)).derivative =
      C (((m : ℝ) + 2 * a + 2) / 2) * jacobi (a + 1) m := by
  unfold jacobi
  rw [derivative_C_mul, derivative_sum]
  let t : ℝ := ((m + 1 : ℕ) : ℝ) + a
  change C ((2 : ℝ)⁻¹ ^ (m + 1)) * (∑ j ∈ Finset.range (m + 1 + 1),
    (C (Ring.choose t j * Ring.choose t (m + 1 - j)) *
      ((X - C 1) ^ (m + 1 - j) * (X + C 1) ^ j)).derivative) = _
  have ht : ((m : ℝ) + (a + 1)) = t := by dsimp [t]; push_cast; ring
  rw [ht]
  have hscale :
      (C (((m : ℝ) + 2 * a + 2) / 2) : ℝ[X]) * C ((2 : ℝ)⁻¹ ^ m) =
        C ((2 : ℝ)⁻¹ ^ (m + 1)) * C ((m : ℝ) + 2 * a + 2) := by
    rw [← map_mul, ← map_mul, pow_succ]
    congr 1
    ring
  rw [← mul_assoc, hscale, mul_assoc]
  congr 1
  let left (j : ℕ) : ℝ[X] :=
    C (Ring.choose t j * ((m + 1 - j : ℕ) : ℝ) * Ring.choose t (m + 1 - j)) *
      ((X - C 1) ^ (m + 1 - j - 1) * (X + C 1) ^ j)
  let right (j : ℕ) : ℝ[X] :=
    C (Ring.choose t (m + 1 - j) * (j : ℝ) * Ring.choose t j) *
      ((X - C 1) ^ (m + 1 - j) * (X + C 1) ^ (j - 1))
  have hterm (j : ℕ) :
      (C (Ring.choose t j * Ring.choose t (m + 1 - j)) *
        ((X - C 1) ^ (m + 1 - j) * (X + C 1) ^ j)).derivative = left j + right j := by
    rw [derivative_C_mul, derivative_mul, derivative_pow, derivative_pow,
      derivative_X_sub_C, derivative_X_add_C]
    simp only [mul_one, left, right, map_mul]
    ring
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [Finset.sum_range_succ left (m + 1), Finset.sum_range_succ' right (m + 1)]
  have hleft : left (m + 1) = 0 := by simp [left]
  have hright : right 0 = 0 := by simp [right]
  rw [hleft, hright, add_zero, add_zero, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjle : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hsub : m + 1 - j = m - j + 1 := by omega
  have hsub' : m + 1 - (j + 1) = m - j := by omega
  dsimp only [left, right]
  rw [hsub, hsub', Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_add,
    Nat.cast_one, mul_assoc (Ring.choose t j),
    mul_assoc (Ring.choose t (m - j)), choose_real_succ, choose_real_succ]
  have hcoeff : t - ((m - j : ℕ) : ℝ) + (t - (j : ℝ)) =
      (m : ℝ) + 2 * a + 2 := by
    dsimp [t]
    rw [Nat.cast_sub hjle, Nat.cast_add, Nat.cast_one]
    ring
  have hcoeff' := congrArg (C : ℝ →+* ℝ[X]) hcoeff
  simp only [map_add, map_sub, map_mul] at hcoeff' ⊢
  linear_combination
    (C (Ring.choose t j) * C (Ring.choose t (m - j)) *
      (X - C 1) ^ (m - j) * (X + C 1) ^ j) * hcoeff'

/-- The Jacobi differential operator with its eigenvalue term. -/
private noncomputable def jacobiOperator (a eigenvalue : ℝ) (p : ℝ[X]) : ℝ[X] :=
  (1 - X ^ 2) * p.derivative.derivative - C (2 * (a + 1)) * X * p.derivative + C eigenvalue * p

private theorem derivative_jacobiOperator (a eigenvalue : ℝ) (p : ℝ[X]) :
    (jacobiOperator a eigenvalue p).derivative =
      jacobiOperator (a + 1) (eigenvalue - 2 * (a + 1)) p.derivative := by
  simp only [jacobiOperator, derivative_mul, derivative_sq, derivative_one, derivative_X,
    derivative_C, map_add, map_sub, map_mul, map_one, map_ofNat, derivative_ofNat]
  ring

private theorem jacobiOperator_C_mul (a eigenvalue c : ℝ) (p : ℝ[X]) :
    jacobiOperator a eigenvalue (C c * p) = C c * jacobiOperator a eigenvalue p := by
  simp only [jacobiOperator, derivative_C_mul]
  ring

private theorem jacobiOperator_sub (a eigenvalue : ℝ) (p q : ℝ[X]) :
    jacobiOperator a eigenvalue (p - q) = jacobiOperator a eigenvalue p -
      jacobiOperator a eigenvalue q := by
  simp only [jacobiOperator, derivative_sub]
  ring

private theorem eq_zero_of_derivative_eq_zero_of_eval_one (p : ℝ[X])
    (hd : p.derivative = 0) (hv : p.eval 1 = 0) : p = 0 := by
  have hc := eq_C_of_derivative_eq_zero hd
  rw [hc, eval_C] at hv
  rw [hc, hv, map_zero]

private theorem eval_one_jacobiOperator (a eigenvalue : ℝ) (p : ℝ[X]) :
    (jacobiOperator a eigenvalue p).eval 1 = -(2 * (a + 1)) * p.derivative.eval 1 +
      eigenvalue * p.eval 1 := by
  simp [jacobiOperator, eval_sub]

/-- The symmetric Jacobi polynomial satisfies its second-order differential equation. -/
theorem jacobi_differential_eq (a : ℝ) (m : ℕ) :
    (1 - X ^ 2) * (jacobi a m).derivative.derivative -
        C (2 * (a + 1)) * X * (jacobi a m).derivative +
      C ((m : ℝ) * (m + 2 * a + 1)) * jacobi a m = 0 := by
  change jacobiOperator a ((m : ℝ) * (m + 2 * a + 1)) (jacobi a m) = 0
  induction m generalizing a with
  | zero =>
    simp [jacobiOperator]
  | succ m ih =>
    apply eq_zero_of_derivative_eq_zero_of_eval_one
    · have heigen :
          ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 2 * a + 1) - 2 * (a + 1) =
            (m : ℝ) * (m + 2 * (a + 1) + 1) := by push_cast; ring
      rw [derivative_jacobiOperator, heigen, jacobi_derivative, jacobiOperator_C_mul,
        ih, mul_zero]
    · rw [eval_one_jacobiOperator, jacobi_derivative, eval_mul, eval_C,
        jacobi_eval_one, jacobi_eval_one]
      push_cast
      have hc := choose_real_succ ((m : ℝ) + 1 + a) m
      have ht : (m : ℝ) + (a + 1) = (m : ℝ) + 1 + a := by ring
      rw [ht]
      linear_combination ((m : ℝ) + 2 * a + 2) * hc

/-- For `a > -1`, a polynomial solution of the Jacobi equation is determined by its value at one. -/
private theorem eq_zero_of_jacobiOperator_eq_zero (a eigenvalue : ℝ) (p : ℝ[X]) (ha : -1 < a)
    (hode : jacobiOperator a eigenvalue p = 0) (hv : p.eval 1 = 0) : p = 0 := by
  let n := p.natDegree
  have hdeg : p.natDegree ≤ n := le_rfl
  clear_value n
  induction n generalizing a eigenvalue p with
  | zero =>
    exact eq_zero_of_derivative_eq_zero_of_eval_one p
      (derivative_eq_zero.mpr (Nat.eq_zero_of_le_zero hdeg)) hv
  | succ n ih =>
    have hdo := congrArg derivative hode
    rw [derivative_jacobiOperator, derivative_zero] at hdo
    have hev := congrArg (eval 1) hode
    rw [eval_one_jacobiOperator, eval_zero, hv, mul_zero, add_zero] at hev
    have hne : -(2 * (a + 1)) ≠ 0 := by linarith
    have hd := ih (a + 1) (eigenvalue - 2 * (a + 1)) p.derivative (by linarith) hdo
      ((mul_eq_zero.mp hev).resolve_left hne)
      (by have hd := natDegree_derivative_le p; omega)
    exact eq_zero_of_derivative_eq_zero_of_eval_one p hd hv

/-- The Jacobi lowering identity at a fixed symmetric parameter. -/
theorem jacobi_derivative_lowering (a : ℝ) (ha : -1 < a) (m : ℕ) :
    (1 - X ^ 2) * (jacobi a (m + 1)).derivative +
      C ((m : ℝ) + 1) * X * jacobi a (m + 1) =
      C ((m : ℝ) + 1 + a) * jacobi a m := by
  let p := jacobi a (m + 1)
  let r : ℝ := (m : ℝ) + 1
  let f := (1 - X ^ 2) * p.derivative + C r * X * p
  let g := C (r + a) * jacobi a m
  change f = g
  have hp : jacobiOperator a (r * (r + 2 * a + 1)) p = 0 := by
    simpa only [r, p, jacobiOperator, Nat.cast_add, Nat.cast_one] using
      jacobi_differential_eq a (m + 1)
  have hf' : f.derivative = C (r + 2 * a) * (X * p.derivative - C r * p) := by
    dsimp only [jacobiOperator] at hp
    dsimp only [f]
    simp only [derivative_sub, derivative_mul, derivative_sq, derivative_C,
      derivative_one, derivative_X, map_add, map_mul, map_one, map_ofNat] at hp ⊢
    linear_combination hp
  have hf : jacobiOperator a ((r - 1) * (r + 2 * a)) f = 0 := by
    have hf'' : f.derivative.derivative =
        C (r + 2 * a) * (X * p.derivative.derivative + (1 - C r) * p.derivative) := by
      rw [hf']
      simp only [derivative_sub, derivative_mul, derivative_X, derivative_C]
      ring
    dsimp only [jacobiOperator] at hp ⊢
    rw [hf'', hf']
    simp only [f, map_add, map_sub, map_mul, map_one, map_ofNat] at hp ⊢
    linear_combination (C r + 2 * C a) * X * hp
  have heigen : (r - 1) * (r + 2 * a) = (m : ℝ) * (m + 2 * a + 1) := by
    dsimp only [r]
    ring
  have hg : jacobiOperator a ((r - 1) * (r + 2 * a)) g = 0 := by
    dsimp only [g]
    rw [heigen, jacobiOperator_C_mul]
    exact mul_eq_zero_of_right _ (jacobi_differential_eq a m)
  apply sub_eq_zero.mp
  apply eq_zero_of_jacobiOperator_eq_zero a ((r - 1) * (r + 2 * a)) _ ha
  · rw [jacobiOperator_sub, hf, hg, sub_zero]
  · have hp1 : p.eval 1 = Ring.choose (r + a) (m + 1) := by
      simpa only [p, r, Nat.cast_add, Nat.cast_one] using jacobi_eval_one a (m + 1)
    have hr' : (m : ℝ) + a = r + a - 1 := by dsimp [r]; ring
    simp only [eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_one, eval_X, one_pow, sub_self,
      zero_mul, zero_add, mul_one, f, g, hp1, jacobi_eval_one]
    rw [hr']
    exact sub_eq_zero.mpr (by
      simpa only [Nat.choose_one_right, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
        Ring.choose_one_right, Nat.add_sub_cancel, r] using
        (Ring.choose_smul_choose (r + a) (n := m + 1) (k := 1) (by omega)))

open Filter MeasureTheory Set Topology

private theorem iteratedDeriv_affine_rpow (b r : ℝ) (n : ℕ) {x : ℝ} (hx : 0 < 1 + b * x) :
    iteratedDeriv n (fun y : ℝ => (1 + b * y) ^ r) x =
      b ^ n * (n.factorial : ℝ) * Ring.choose r n * (1 + b * x) ^ (r - n) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hopen : IsOpen {y : ℝ | 0 < 1 + b * y} :=
      isOpen_lt continuous_const (continuous_const.add (continuous_const.mul continuous_id))
    have heq : iteratedDeriv n (fun y : ℝ => (1 + b * y) ^ r) =ᶠ[𝓝 x]
        (fun y : ℝ => b ^ n * (n.factorial : ℝ) * Ring.choose r n * (1 + b * y) ^ (r - n)) := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      exact ih hy
    have hd : HasDerivAt (fun y : ℝ => 1 + b * y) b x := by
      simpa using ((hasDerivAt_id x).const_mul b).const_add 1
    have h := (hd.rpow_const (p := r - n) (Or.inl hx.ne')).const_mul
      (b ^ n * (n.factorial : ℝ) * Ring.choose r n)
    rw [iteratedDeriv_succ, heq.deriv_eq, h.deriv, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_succ, pow_succ, show r - ((n : ℝ) + 1) = r - n - 1 by ring]
    linear_combination
      -(b ^ n * b * (n.factorial : ℝ) * (1 + b * x) ^ (r - n - 1)) * choose_real_succ r n

/-- Rodrigues' formula for the symmetric Jacobi polynomial on the interior of the interval. -/
theorem jacobi_rodrigues (a : ℝ) (m : ℕ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    (1 - x ^ 2) ^ a * (jacobi a m).eval x =
      ((-1 : ℝ) ^ m / (2 ^ m * (m.factorial : ℝ))) *
        iteratedDeriv m (fun y : ℝ => (1 - y ^ 2) ^ ((m : ℝ) + a)) x := by
  let r : ℝ := (m : ℝ) + a
  let f := fun y : ℝ => (1 + (-1) * y) ^ r
  let g := fun y : ℝ => (1 + 1 * y) ^ r
  have hxlt := hx.2
  have hxgt := hx.1
  have hm : 0 < 1 + (-1) * x := by linarith
  have hp : 0 < 1 + 1 * x := by linarith
  have hmul (y : ℝ) : (1 + (-1) * y) * (1 + 1 * y) = 1 - y ^ 2 := by ring
  have heq : (fun y : ℝ => (1 - y ^ 2) ^ r) =ᶠ[𝓝 x] f * g := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    have hylt := hy.2
    have hygt := hy.1
    change (1 - y ^ 2) ^ r = (1 + (-1) * y) ^ r * (1 + 1 * y) ^ r
    rw [← Real.mul_rpow (by linarith : 0 ≤ 1 + (-1) * y) (by linarith : 0 ≤ 1 + 1 * y), hmul]
  have hf : ContDiffAt ℝ m f x :=
    (Real.contDiffAt_rpow_const_of_ne hm.ne').comp x
      (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id))
  have hg : ContDiffAt ℝ m g x :=
    (Real.contDiffAt_rpow_const_of_ne hp.ne').comp x
      (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id))
  let s : ℝ := ∑ j ∈ range (m + 1),
    Ring.choose r j * Ring.choose r (m - j) * ((x - 1) ^ (m - j) * (x + 1) ^ j)
  have hmain : (-1 : ℝ) ^ m * iteratedDeriv m (fun y : ℝ => (1 - y ^ 2) ^ r) x =
      (m.factorial : ℝ) * (1 - x ^ 2) ^ a * s := by
    rw [heq.iteratedDeriv_eq m, iteratedDeriv_mul hf hg, Finset.mul_sum]
    dsimp only [s]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjm : j ≤ m := Nat.le_of_lt_succ (mem_range.mp hj)
    dsimp only [f, g]
    rw [iteratedDeriv_affine_rpow (-1) r j hm, iteratedDeriv_affine_rpow 1 r (m - j) hp,
      one_pow, one_mul]
    have hc : (m.choose j : ℝ) * (j.factorial : ℝ) * ((m - j).factorial : ℝ) =
        (m.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjm
    have hfirst : r - (j : ℝ) = a + ((m - j : ℕ) : ℝ) := by
      rw [Nat.cast_sub hjm]
      dsimp [r]
      ring
    have hsecond : r - ((m - j : ℕ) : ℝ) = a + (j : ℝ) := by
      rw [Nat.cast_sub hjm]
      dsimp [r]
      ring
    rw [hfirst, hsecond, Real.rpow_add_natCast hm.ne', Real.rpow_add_natCast hp.ne',
      ← hmul, Real.mul_rpow hm.le hp.le]
    have hsign (n : ℕ) : (-1 : ℝ) ^ n * (-1) ^ n = 1 := by
      rw [← mul_pow]
      norm_num
    have hsign' : (-1 : ℝ) ^ m * (-1) ^ j = (-1) ^ (m - j) := by
      conv_lhs => rw [← Nat.sub_add_cancel hjm, pow_add, mul_assoc, hsign, mul_one]
    have hminus : x - 1 = (-1) * (1 + (-1) * x) := by ring
    have hplus : x + 1 = 1 + 1 * x := by ring
    rw [hminus, hplus, mul_pow]
    linear_combination
      ((-1 : ℝ) ^ m * (-1) ^ j * Ring.choose r j * Ring.choose r (m - j) *
        (1 + (-1) * x) ^ a * (1 + (-1) * x) ^ (m - j) *
        (1 + 1 * x) ^ a * (1 + 1 * x) ^ j) * hc +
      ((m.factorial : ℝ) * Ring.choose r j * Ring.choose r (m - j) *
        (1 + (-1) * x) ^ a * (1 + (-1) * x) ^ (m - j) *
        (1 + 1 * x) ^ a * (1 + 1 * x) ^ j) * hsign'
  simp only [jacobi, eval_mul, eval_C, eval_finsetSum, eval_sub, eval_add, eval_pow, eval_X]
  change (1 - x ^ 2) ^ a * ((2 : ℝ)⁻¹ ^ m * s) =
    ((-1 : ℝ) ^ m / (2 ^ m * (m.factorial : ℝ))) *
      iteratedDeriv m (fun y : ℝ => (1 - y ^ 2) ^ r) x
  rw [div_mul_eq_mul_div, hmain, inv_pow]
  have htwo : (2 : ℝ) ^ m ≠ 0 := by positivity
  have hfact : (m.factorial : ℝ) ≠ 0 := by positivity
  field_simp

private theorem jacobiWeight_intervalIntegrable (a : ℝ) (ha : -1 < a) :
    IntervalIntegrable (fun x : ℝ => (1 - x ^ 2) ^ a) volume (-1) 1 := by
  have hpow : IntervalIntegrable (fun x : ℝ => x ^ a) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' ha
  have hleft :
      IntervalIntegrable (fun x : ℝ => (x + 1) ^ a * (1 - x) ^ a) volume (-1) 0 := by
    apply IntervalIntegrable.mul_continuousOn
    · simpa using hpow.comp_add_right 1
    · apply ContinuousOn.rpow_const (by fun_prop)
      intro x hx
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hx
      exact Or.inl (by linarith [hx.2])
  have hright :
      IntervalIntegrable (fun x : ℝ => (x + 1) ^ a * (1 - x) ^ a) volume 0 1 := by
    apply IntervalIntegrable.continuousOn_mul
    · simpa using hpow.comp_sub_left 1 |>.symm
    · apply ContinuousOn.rpow_const (by fun_prop)
      intro x hx
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
      exact Or.inl (by linarith [hx.1])
  refine (hleft.trans hright).congr ?_
  intro x hx
  rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
  change (x + 1) ^ a * (1 - x) ^ a = (1 - x ^ 2) ^ a
  rw [← Real.mul_rpow (show 0 ≤ x + 1 by linarith [hx.1]) (sub_nonneg.mpr hx.2)]
  congr 1
  ring

/-- The Jacobi weight times a product of polynomials is interval integrable for `a > -1`. -/
theorem jacobiWeight_mul_eval_intervalIntegrable (a : ℝ) (ha : -1 < a)
    (p q : ℝ[X]) :
    IntervalIntegrable (fun x : ℝ => (1 - x ^ 2) ^ a * p.eval x * q.eval x)
      volume (-1) 1 :=
  ((jacobiWeight_intervalIntegrable a ha).mul_continuousOn
    p.continuous.continuousOn).mul_continuousOn q.continuous.continuousOn

/-- The Jacobi differential operator satisfies the weighted integration-by-parts identity on
`[-1,1]`. The boundary factor vanishes at both endpoints for `a > -1`. -/
theorem jacobi_integration_by_parts (a : ℝ) (ha : -1 < a) (p q : ℝ[X]) :
    (∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ a *
      ((1 - X ^ 2) * p.derivative.derivative - C (2 * (a + 1)) * X * p.derivative).eval x *
      q.eval x) =
    -(∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ (a + 1) * p.derivative.eval x *
      q.derivative.eval x) := by
  let f : ℝ → ℝ := fun x => (1 - x ^ 2) ^ (a + 1) * p.derivative.eval x * q.eval x
  let g : ℝ → ℝ := fun x => (1 - x ^ 2) ^ a *
    ((1 - X ^ 2) * p.derivative.derivative - C (2 * (a + 1)) * X * p.derivative).eval x *
    q.eval x
  let h : ℝ → ℝ := fun x => (1 - x ^ 2) ^ (a + 1) * p.derivative.eval x *
    q.derivative.eval x
  have hapos : 0 < a + 1 := by linarith
  have hcont : Continuous f := by
    exact (((continuous_const.sub (continuous_id.pow 2)).rpow_const
      (fun _ => Or.inr hapos.le)).mul p.derivative.continuous).mul q.continuous
  have hderiv : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt f (g x + h x) x := by
    intro x hx
    have hbase : 0 < 1 - x ^ 2 := by
      nlinarith [mul_pos (sub_pos.mpr hx.2) (show 0 < 1 + x by linarith [hx.1])]
    have hinner : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (- (2 * x)) x := by
      simpa using (hasDerivAt_id x).pow 2 |>.const_sub (1 : ℝ)
    have hw := hinner.rpow_const (p := a + 1) (Or.inl hbase.ne')
    convert (hw.mul (p.derivative.hasDerivAt x)).mul (q.hasDerivAt x) using 1
    simp only [g, h, Pi.mul_apply, eval_sub, eval_mul, eval_one, eval_pow, eval_X, eval_C]
    rw [show a + 1 - 1 = a by ring, Real.rpow_add hbase, Real.rpow_one]
    ring
  have hg : IntervalIntegrable g volume (-1) 1 :=
    jacobiWeight_mul_eval_intervalIntegrable a ha _ _
  have hh : IntervalIntegrable h volume (-1) 1 :=
    jacobiWeight_mul_eval_intervalIntegrable (a + 1) (by linarith) _ _
  have hend₁ : f (-1) = 0 := by
    norm_num [f, Real.zero_rpow hapos.ne']
  have hend₂ : f 1 = 0 := by
    norm_num [f, Real.zero_rpow hapos.ne']
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by norm_num : (-1 : ℝ) ≤ 1) hcont.continuousOn hderiv (hg.add hh)
  rw [intervalIntegral.integral_add hg hh, hend₁, hend₂, sub_self] at heq
  exact eq_neg_of_add_eq_zero_left heq

/-- Integration by parts for an eigenfunction of the Jacobi differential operator. -/
theorem jacobi_eigen_integration_by_parts (a : ℝ) (ha : -1 < a) (p q : ℝ[X]) (e : ℝ)
    (hp : (1 - X ^ 2) * p.derivative.derivative -
      C (2 * (a + 1)) * X * p.derivative + C e * p = 0) :
    e * (∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ a * p.eval x * q.eval x) =
    ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ (a + 1) * p.derivative.eval x *
      q.derivative.eval x := by
  have hpEval (x : ℝ) : ((1 - X ^ 2) * p.derivative.derivative -
      C (2 * (a + 1)) * X * p.derivative).eval x = -(e * p.eval x) := by
    have h := congrArg (eval x) hp
    simp only [eval_add, eval_mul, eval_C, eval_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  calc
    _ = -(∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ a *
        ((1 - X ^ 2) * p.derivative.derivative - C (2 * (a + 1)) * X * p.derivative).eval x *
        q.eval x) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x _ => ?_
      rw [hpEval]
      ring
    _ = _ := by rw [jacobi_integration_by_parts a ha, neg_neg]

/-- Jacobi polynomials of distinct degrees are orthogonal for the symmetric Jacobi weight. -/
theorem jacobi_pairwise_orthogonal (a : ℝ) (ha : -1 < a) (m n : ℕ) (hn : n < m) :
    (∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ a * (jacobi a m).eval x *
      (jacobi a n).eval x) = 0 := by
  let p := jacobi a m
  let q := jacobi a n
  let r : ℝ := (m : ℝ) * (m + 2 * a + 1)
  let s : ℝ := (n : ℝ) * (n + 2 * a + 1)
  let I := ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ a * p.eval x * q.eval x
  have hp := jacobi_eigen_integration_by_parts a ha p q r (jacobi_differential_eq a m)
  have hq := jacobi_eigen_integration_by_parts a ha q p s (jacobi_differential_eq a n)
  have hswap (b : ℝ) (f g : ℝ[X]) :
      (∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ b * f.eval x * g.eval x) =
      ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ b * g.eval x * f.eval x := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    ring
  rw [hswap a q p, hswap (a + 1) q.derivative p.derivative] at hq
  have heq : r * I = s * I := hp.trans hq.symm
  have hdiff : 0 < r - s := by
    have hmn : (n : ℝ) < m := by exact_mod_cast hn
    have hm : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have hsum : 0 < (m : ℝ) + n + 2 * a + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    dsimp [r, s]
    nlinarith [mul_pos (sub_pos.mpr hmn) hsum]
  have hz : (r - s) * I = 0 := by rw [sub_mul, heq, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left hdiff.ne'

/-- The symmetric Jacobi polynomial is orthogonal to every polynomial of smaller degree. -/
theorem jacobi_orthogonal (a : ℝ) (ha : -1 < a) (m : ℕ) (q : ℝ[X])
    (hq : q.degree < m) :
    (∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ a * (jacobi a m).eval x * q.eval x) = 0 := by
  let L : ℝ[X] →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ a * (jacobi a m).eval x * f.eval x
      map_add' := fun f g => by
        simp only [eval_add, mul_add]
        exact intervalIntegral.integral_add
          (jacobiWeight_mul_eval_intervalIntegrable a ha _ f)
          (jacobiWeight_mul_eval_intervalIntegrable a ha _ g)
      map_smul' := fun c f => by
        simp only [eval_smul, smul_eq_mul, RingHom.id_apply]
        convert intervalIntegral.integral_const_mul c
          (fun x => (1 - x ^ 2) ^ a * (jacobi a m).eval x * f.eval x) using 2
        ext x
        ring }
  let S : Polynomial.Sequence ℝ :=
    { elems' := jacobi a
      degree_eq' := fun i => by
        rw [degree_eq_natDegree (jacobi_ne_zero a i ha), natDegree_jacobi a i ha] }
  have hspan : Submodule.span ℝ (S '' Set.Iio m) = Polynomial.degreeLT ℝ m :=
    S.span_degreeLT fun i _ => isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (S.ne_zero i))
  have hle : Submodule.span ℝ (S '' Set.Iio m) ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact jacobi_pairwise_orthogonal a ha m i hi
  rw [hspan] at hle
  exact hle (Polynomial.mem_degreeLT.mpr hq)

private theorem integral_jacobi_weight (a : ℝ) (ha : -1 < a) :
    (∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ a) =
      (2 : ℝ) ^ (2 * a + 1) * Real.Gamma (a + 1) ^ 2 / Real.Gamma (2 * (a + 1)) := by
  have hbeta : (∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ a) =
      Real.Gamma (a + 1) ^ 2 / Real.Gamma (2 * (a + 1)) := by
    apply Complex.ofReal_injective
    rw [← intervalIntegral.integral_ofReal, Complex.ofReal_div, Complex.ofReal_pow,
      ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal]
    have h := Complex.betaIntegral_eq_Gamma_mul_div
      ((a + 1 : ℝ) : ℂ) ((a + 1 : ℝ) : ℂ)
      (by simp; linarith) (by simp; linarith)
    rw [Complex.betaIntegral, ← Complex.ofReal_add, ← two_mul, ← pow_two] at h
    rw [← h]
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro t ht
    dsimp only
    rw [Complex.ofReal_mul, Complex.ofReal_cpow ht.1.le,
      Complex.ofReal_cpow (sub_nonneg.mpr ht.2.le)]
    simp
  have hsubst := intervalIntegral.smul_integral_comp_mul_sub
    (a := (0 : ℝ)) (b := 1) (fun x : ℝ => (1 - x ^ 2) ^ a) 2 1
  norm_num at hsubst
  rw [← hsubst]
  change 2 * (∫ t in (0 : ℝ)..1, (1 - (2 * t - 1) ^ 2) ^ a) = _
  have hfactor :
      (∫ t in (0 : ℝ)..1, (1 - (2 * t - 1) ^ 2) ^ a) =
        ∫ t in (0 : ℝ)..1, (4 : ℝ) ^ a * (t ^ a * (1 - t) ^ a) := by
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro t ht
    dsimp only
    rw [show 1 - (2 * t - 1) ^ 2 = 4 * (t * (1 - t)) by ring,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (mul_nonneg ht.1.le (sub_nonneg.mpr ht.2.le)),
      Real.mul_rpow ht.1.le (sub_nonneg.mpr ht.2.le)]
  rw [hfactor, intervalIntegral.integral_const_mul, hbeta,
    Real.rpow_add two_pos, Real.rpow_one,
    Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2), Real.rpow_two]
  norm_num
  ring

/-- The squared norm of the normalized Jacobi polynomial for its orthogonality weight. -/
noncomputable def jacobiNorm (a : ℝ) (m : ℕ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ a * (jacobi a m).eval x ^ 2

private theorem jacobiNorm_succ (a : ℝ) (m : ℕ) (ha : -1 < a) :
    jacobiNorm a (m + 1) = (((m : ℝ) + 2 * a + 2) / (4 * (m + 1))) * jacobiNorm (a + 1) m := by
  let d : ℝ := (m : ℝ) + 2 * a + 2
  have hm : (m + 1 : ℝ) ≠ 0 := by positivity
  have hd : d ≠ 0 := by
    dsimp [d]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hode := jacobi_differential_eq a (m + 1)
  push_cast at hode
  rw [show (m : ℝ) + 1 + 2 * a + 1 = d by dsimp [d]; ring] at hode
  have h := jacobi_eigen_integration_by_parts a ha (jacobi a (m + 1)) (jacobi a (m + 1))
    (((m : ℝ) + 1) * d) hode
  rw [jacobi_derivative a m] at h
  change _ = (∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ (a + 1) *
        (C (d / 2) * jacobi (a + 1) m).eval x *
        (C (d / 2) * jacobi (a + 1) m).eval x) at h
  have hsquare : (∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ (a + 1) *
        (C (d / 2) * jacobi (a + 1) m).eval x *
        (C (d / 2) * jacobi (a + 1) m).eval x) =
      (d / 2) ^ 2 * jacobiNorm (a + 1) m := by
    rw [jacobiNorm, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [eval_mul, eval_C]
    ring
  have heq : ((m + 1 : ℝ) * d) * jacobiNorm a (m + 1) =
      (d / 2) ^ 2 * jacobiNorm (a + 1) m := by
    simpa only [jacobiNorm, pow_two, mul_assoc] using h.trans hsquare
  apply mul_left_cancel₀ (mul_ne_zero hm hd)
  change ((m + 1 : ℝ) * d) * jacobiNorm a (m + 1) =
    ((m + 1 : ℝ) * d) * (d / (4 * (m + 1)) * jacobiNorm (a + 1) m)
  rw [heq]
  field_simp
  ring

/-- A squared norm formula valid throughout the range `a > -1`, including degree zero. -/
theorem jacobiNorm_eq_choose (a : ℝ) (m : ℕ) (ha : -1 < a) :
    jacobiNorm a m = (2 : ℝ) ^ (2 * a + 1) * Real.Gamma (m + a + 1) ^ 2 *
      Ring.choose (2 * (m + a)) m / Real.Gamma (2 * (m + a) + 2) := by
  induction m generalizing a with
  | zero => simpa [jacobiNorm, show 2 * a + 2 = 2 * (a + 1) by ring]
      using integral_jacobi_weight a ha
  | succ m ih =>
      rw [jacobiNorm_succ a m ha, ih (a + 1) (by linarith)]
      simp only [Nat.cast_succ]
      have hr : (2 : ℝ) ^ (2 * (a + 1) + 1) = (2 : ℝ) ^ (2 * a + 1) * 4 := by
        rw [show 2 * (a + 1) + 1 = 2 * a + 1 + 2 by ring, Real.rpow_add two_pos, Real.rpow_two]
        norm_num
      rw [hr, show (m : ℝ) + (a + 1) = (m : ℝ) + 1 + a by ring]
      have hc := choose_real_succ (2 * ((m : ℝ) + 1 + a)) m
      have hm : (m + 1 : ℝ) ≠ 0 := by positivity
      rw [show Ring.choose (2 * ((m : ℝ) + 1 + a)) (m + 1) =
          (((m : ℝ) + 2 * a + 2) * Ring.choose (2 * ((m : ℝ) + 1 + a)) m) / (m + 1) by
        apply (eq_div_iff hm).mpr
        linear_combination hc]
      field_simp

/-- The classical Gamma-function formula for the squared Jacobi norm, wherever its
displayed denominator is defined. The degree-zero case at `a = -1/2` is covered by
`jacobiNorm_neg_half_zero` below. -/
theorem jacobiNorm_eq_gamma (a : ℝ) (m : ℕ) (ha : -1 < a)
    (hden : (m : ℝ) + 2 * a + 1 ≠ 0) :
    jacobiNorm a m = (2 : ℝ) ^ (2 * a + 1) * Real.Gamma (m + a + 1) ^ 2 /
      ((2 * m + 2 * a + 1) * Real.Gamma (m + 1) * Real.Gamma (m + 2 * a + 1)) := by
  rw [jacobiNorm_eq_choose a m ha]
  cases m with
  | zero =>
      simp only [Nat.cast_zero, zero_add, mul_zero, Ring.choose_zero_right, mul_one,
        Real.Gamma_one] at hden ⊢
      rw [show 2 * a + 2 = (2 * a + 1) + 1 by ring, Real.Gamma_add_one hden]
  | succ m =>
      let r : ℝ := ((m + 1 : ℕ) : ℝ)
      have hr : 1 ≤ r := by dsimp [r]; exact_mod_cast Nat.succ_pos m
      have hs : 0 < r + 2 * a + 1 := by linarith
      have ht : 0 < 2 * (r + a) + 1 := by linarith
      have hfactorial : ((m + 1).factorial : ℝ) ≠ 0 := by positivity
      have hchoose : Ring.choose (2 * (r + a)) (m + 1) =
          Real.Gamma (2 * (r + a) + 1) /
            (((m + 1).factorial : ℝ) * Real.Gamma (r + 2 * a + 1)) := by
        have h := factorial_mul_choose_mul_gamma (2 * (r + a)) (m + 1)
          (by change r - 1 < 2 * (r + a); linarith)
        rw [show 2 * (r + a) - ((m + 1 : ℕ) : ℝ) + 1 = r + 2 * a + 1 by
          change 2 * (r + a) - r + 1 = _
          ring] at h
        apply (eq_div_iff (mul_ne_zero hfactorial (Real.Gamma_pos_of_pos hs).ne')).mpr
        linear_combination h
      change _ * Ring.choose (2 * (r + a)) (m + 1) / Real.Gamma (2 * (r + a) + 2) =
        _ / ((2 * r + 2 * a + 1) * Real.Gamma (r + 1) * Real.Gamma (r + 2 * a + 1))
      rw [hchoose, show 2 * (r + a) + 2 = (2 * (r + a) + 1) + 1 by ring,
        Real.Gamma_add_one ht.ne', show 2 * r + 2 * a + 1 = 2 * (r + a) + 1 by ring,
        show Real.Gamma (r + 1) = ((m + 1).factorial : ℝ) from Real.Gamma_nat_eq_factorial _]
      field_simp [(Real.Gamma_pos_of_pos ht).ne']

/-- The squared norm in the removable singular case of the classical formula. -/
theorem jacobiNorm_neg_half_zero : jacobiNorm (-1 / 2) 0 = Real.pi := by
  rw [jacobiNorm_eq_choose _ _ (by norm_num)]
  norm_num [Real.Gamma_one_half_eq, Real.sq_sqrt Real.pi_pos.le]

/-- A real polynomial with no real roots has the same strict sign at every point. -/
private theorem eval_mul_eval_pos_of_roots_eq_zero {p : ℝ[X]} (hp : p ≠ 0)
    (hr : p.roots = 0) (x y : ℝ) : 0 < p.eval x * p.eval y := by
  have hroot (r : ℝ) (h : p.IsRoot r) : False := by
    simpa [hr] using (mem_roots hp).2 h
  rcases lt_or_gt_of_ne (leadingCoeff_ne_zero.2 hp) with h | h
  · exact mul_pos_of_neg_of_neg
      (eval_lt_zero_of_roots_lt_of_leadingCoeff_nonpos (fun r h => (hroot r h).elim) h.le)
      (eval_lt_zero_of_roots_lt_of_leadingCoeff_nonpos (fun r h => (hroot r h).elim) h.le)
  · exact mul_pos
      (zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg (fun r h => (hroot r h).elim) h.le)
      (zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg (fun r h => (hroot r h).elim) h.le)

/-- If a nonzero polynomial is orthogonal to every lower degree for a positive weight on
`(l, u)`, all its roots are simple and interior, and the number of roots is its degree. -/
theorem roots_of_weighted_orthogonal {p : ℝ[X]} (hp : p ≠ 0) {l u : ℝ} (hlu : l < u)
    {w : ℝ → ℝ} (hw : ∀ x ∈ Ioo l u, 0 < w x)
    (hi : ∀ q : ℝ[X], IntervalIntegrable (fun x => w x * p.eval x * q.eval x) volume l u)
    (ho : ∀ q : ℝ[X], q.natDegree < p.natDegree →
      (∫ x in l..u, w x * p.eval x * q.eval x) = 0) :
    p.roots.Nodup ∧ p.roots.card = p.natDegree ∧ ∀ x ∈ p.roots, x ∈ Ioo l u := by
  classical
  let s := p.roots.toFinset.filter (fun r => r ∈ Ioo l u ∧ Odd (p.rootMultiplicity r))
  let q : ℝ[X] := ∏ r ∈ s, (X - C r)
  have hs : s ⊆ p.roots.toFinset := Finset.filter_subset _ _
  have hq0 : q ≠ 0 := (monic_prod_X_sub_C id s).ne_zero
  have hqdeg : q.natDegree = s.card := by
    simp [q]
  let n := fun r => p.rootMultiplicity r + if r ∈ s then 1 else 0
  obtain ⟨f, hf, _, hfr⟩ := p.exists_prod_multiset_X_sub_C_mul
  have hf0 : f ≠ 0 := by
    intro h
    apply hp
    rw [← hf, h, mul_zero]
  have hprod : p * q = f * ∏ r ∈ p.roots.toFinset, (X - C r) ^ n r := by
    have hq' : q = ∏ r ∈ p.roots.toFinset, (X - C r) ^ (if r ∈ s then 1 else 0 : ℕ) := by
      calc
        q = ∏ r ∈ s, (X - C r) ^ (if r ∈ s then 1 else 0 : ℕ) := by
          apply Finset.prod_congr rfl
          intro r hr
          rw [ite_eq_left hr, pow_one]
        _ = _ := Finset.prod_subset hs fun r _ hr => by rw [ite_eq_right hr, pow_zero]
    calc
      p * q = ((∏ r ∈ p.roots.toFinset, (X - C r) ^ p.rootMultiplicity r) * f) *
          (∏ r ∈ p.roots.toFinset, (X - C r) ^ (if r ∈ s then 1 else 0 : ℕ)) := by
        rw [hq']
        congr 1
        rw [← prod_multiset_root_eq_finset_root]
        exact hf.symm
      _ = _ := by
        rw [mul_comm _ f, mul_assoc, ← Finset.prod_mul_distrib]
        simp only [n, pow_add]
  have hpair {x y : ℝ} (hx : x ∈ Ioo l u) (hy : y ∈ Ioo l u) :
      0 ≤ (p * q).eval x * (p * q).eval y := by
    simp only [hprod, eval_mul, eval_prod, eval_pow, eval_sub, eval_X, eval_C]
    rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]
    refine mul_nonneg (eval_mul_eval_pos_of_roots_eq_zero hf0 hfr x y).le
      (Finset.prod_nonneg fun r hr => ?_)
    rw [← mul_pow]
    by_cases hir : r ∈ Ioo l u
    · have hEven : Even (n r) := by
        by_cases ho' : Odd (p.rootMultiplicity r)
        · have hm : r ∈ s := Finset.mem_filter.2 ⟨hr, hir, ho'⟩
          simpa [n, hm] using ho'.add_odd odd_one
        · have hm : r ∉ s := fun hm => ho' (Finset.mem_filter.1 hm).2.2
          simpa [n, hm] using Nat.not_odd_iff_even.1 ho'
      exact hEven.pow_nonneg _
    · apply pow_nonneg
      simp only [Set.mem_Ioo, not_and_or, not_lt] at hir
      rcases hir with h | h
      · exact mul_nonneg (sub_nonneg.2 (h.trans hx.1.le)) (sub_nonneg.2 (h.trans hy.1.le))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hx.2.le.trans h))
          (sub_nonpos.2 (hy.2.le.trans h))
  have hfin := finite_setOfPred_isRoot (mul_ne_zero hp hq0)
  obtain ⟨y, hy, hy0⟩ := ((Ioo_infinite hlu).sdiff hfin).nonempty
  have hy0' : (p * q).eval y ≠ 0 := hy0
  let r := C ((p * q).eval y) * q
  have hrdeg : r.natDegree = s.card := by
    rw [Polynomial.natDegree_mul (C_ne_zero.2 hy0') hq0, natDegree_C, zero_add, hqdeg]
  have hsdeg : p.natDegree ≤ s.card := by
    by_contra! hlt
    have hi' := hi r
    have he : (∫ x in l..u, w x * p.eval x * r.eval x) = 0 :=
      ho r (hrdeg.trans_lt hlt)
    have hsae : ∀ᵐ x ∂volume.restrict (Ioc l u), 0 < w x * p.eval x * r.eval x := by
      refine (ae_restrict_congr_set (Ioo_ae_eq_Ioc (a := l) (b := u) (μ := volume))).1 ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_restrict_of_ae (hfin.countable.ae_notMem volume)] with x hx hx0
      change (p * q).eval x ≠ 0 at hx0
      calc
        0 < w x * ((p * q).eval x * (p * q).eval y) :=
          mul_pos (hw x hx) (lt_of_le_of_ne (hpair hx hy) (Ne.symm (mul_ne_zero hx0 hy0')))
        _ = w x * p.eval x * r.eval x := by simp only [r, eval_mul, eval_C]; ring
    have haez := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hlu.le
      (hsae.mono fun _ hx => hx.le) hi').1 he
    have hμ : volume.restrict (Ioc l u) ≠ 0 := by
      intro h
      have h' := congrArg (fun (μ : Measure ℝ) => μ univ) h
      have hm : volume (Ioc l u) = 0 := by simpa [Measure.restrict_apply_univ] using h'
      rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at hm
      exact (sub_pos.2 hlu).not_ge hm
    have := ae_neBot.2 hμ
    obtain ⟨x, hx, hx0⟩ := (hsae.and haez).exists
    exact hx.ne' hx0
  have hst : s.card ≤ p.roots.toFinset.card := Finset.card_le_card hs
  have htc : p.roots.toFinset.card ≤ p.roots.card := p.roots.toFinset_card_le
  have hcd : p.roots.card ≤ p.natDegree := p.card_roots'
  have hcard : p.roots.card = p.natDegree := le_antisymm hcd (hsdeg.trans (hst.trans htc))
  refine ⟨Multiset.toFinset_card_eq_card_iff_nodup.1 (le_antisymm htc ?_), hcard, ?_⟩
  · exact hcd.trans (hsdeg.trans hst)
  · have heq := Finset.eq_of_subset_of_card_le hs (htc.trans (hcd.trans hsdeg))
    intro x hx
    have hm : x ∈ s := heq.symm ▸ Multiset.mem_toFinset.2 hx
    exact (Finset.mem_filter.1 hm).2.1

/-- For `a > -1`, the symmetric Jacobi polynomial has exactly `m` simple real roots,
and every root lies in `(-1, 1)`. -/
theorem jacobi_roots (a : ℝ) (m : ℕ) (ha : -1 < a) :
    (jacobi a m).roots.Nodup ∧ (jacobi a m).roots.card = m ∧
      ∀ x ∈ (jacobi a m).roots, x ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hp := jacobi_ne_zero a m ha
  have h := roots_of_weighted_orthogonal hp (show (-1 : ℝ) < 1 by norm_num)
    (w := fun x => (1 - x ^ 2) ^ a)
    (fun x hx => Real.rpow_pos_of_pos (by
      have h := mul_pos (by linarith [hx.1] : 0 < 1 + x) (sub_pos.2 hx.2)
      nlinarith) _)
    (jacobiWeight_mul_eval_intervalIntegrable a ha (jacobi a m))
    (fun q hq => jacobi_orthogonal a ha m q (by
      rw [natDegree_jacobi a m ha] at hq
      exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.2 hq)))
  simpa only [natDegree_jacobi a m ha] using h

end Erdos1131
