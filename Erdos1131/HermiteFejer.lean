module

public import Erdos1131.Statement
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Topology.Algebra.Polynomial

/-!
# Fejér's identity

For distinct nodes `x_k` with node polynomial `w(X) = ∏_k (X - x_k)` and Lagrange basis
polynomials `l_k`, put `E_k = w''(x_k) / w'(x_k)`. Writing `w = (X - x_k) w'(x_k) l_k` gives
`2 l_k'(x_k) = E_k`. The polynomial `∑_k (1 - E_k (X - x_k)) l_k² - 1` has degree at most
`2n - 1` and vanishes with its derivative at every node, so

    ∑_k (1 - E_k (t - x_k)) l_k(t)² = 1.

Integrating over `[-1, 1]` gives Fejér's identity `2 - I = ∑_k E_k m_k`, with
`m_k = ∫_{-1}^{1} (x_k - t) l_k(t)² dt`. See §2 of the blueprint.
-/

@[expose] public section

open Finset Polynomial

namespace Erdos1131

/-- The ratio `E_k = w''(x_k) / w'(x_k)` at the node `x_k`, for the node polynomial
`w(X) = ∏_j (X - x_j)`. -/
noncomputable def fejerE {n : ℕ} (x : Fin n → ℝ) (k : Fin n) : ℝ :=
  (derivative (derivative (Lagrange.nodal univ x))).eval (x k) /
    (derivative (Lagrange.nodal univ x)).eval (x k)

/-- The moment `m_k = ∫_{-1}^{1} (x_k - t) l_k(t)² dt` of the squared Lagrange basis
polynomial `l_k`. -/
noncomputable def fejerMoment {n : ℕ} (x : Fin n → ℝ) (k : Fin n) : ℝ :=
  ∫ t in (-1 : ℝ)..1, (x k - t) * (Lagrange.basis univ x k).eval t ^ 2

/-- `2 l_k'(x_k) = E_k`: twice the slope of the Lagrange basis polynomial `l_k` at its node is
`w''(x_k) / w'(x_k)`. -/
theorem two_mul_eval_derivative_basis_self {n : ℕ} {x : Fin n → ℝ}
    (hx : Function.Injective x) (k : Fin n) :
    2 * (derivative (Lagrange.basis univ x k)).eval (x k) = fejerE x k := by
  -- `w = (X - x_k) g` and `l_k = g / g(x_k)`, with `g` the node polynomial of the other nodes
  set g := Lagrange.nodal (univ.erase k) x
  have hw : Lagrange.nodal univ x = (X - C (x k)) * g :=
    Lagrange.nodal_eq_mul_nodal_erase (mem_univ k)
  have hl : Lagrange.basis univ x k = C (g.eval (x k))⁻¹ * g := by
    rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div (mem_univ k),
      ← Lagrange.nodal_erase_eq_nodal_div (mem_univ k),
      Lagrange.nodalWeight_eq_eval_nodal_erase_inv]
  have hg : g.eval (x k) ≠ 0 :=
    Lagrange.eval_nodal_not_at_node fun j hj => hx.ne (mem_erase.1 hj).1.symm
  rw [fejerE, hw, hl]
  simp only [derivative_mul, derivative_add, derivative_sub, derivative_X, derivative_C,
    eval_mul, eval_add, eval_sub, eval_X, eval_C, sub_self, sub_zero, zero_mul, one_mul,
    zero_add, add_zero]
  field_simp
  ring

/-- The Hermite interpolation identity `∑_k (1 - E_k (t - x_k)) l_k(t)² = 1` for `n ≥ 1`
distinct nodes `x_k`. -/
theorem sum_one_sub_fejerE_mul_sq_basis {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : Function.Injective x) (t : ℝ) :
    ∑ k, (1 - fejerE x k * (t - x k)) * (Lagrange.basis univ x k).eval t ^ 2 = 1 := by
  set Q : ℝ[X] :=
    ∑ k, (1 - C (fejerE x k) * (X - C (x k))) * Lagrange.basis univ x k ^ 2 - 1 with hQ
  suffices Q = 0 by
    have h := congrArg (eval t) this
    simp only [Q, eval_sub, eval_finsetSum, eval_mul, eval_pow, eval_one, eval_C, eval_X,
      eval_zero, sub_eq_zero] at h
    exact h
  -- `Q` vanishes with its derivative at every node
  have hroot : ∀ j, Q.IsRoot (x j) ∧ (derivative Q).IsRoot (x j) := by
    intro j
    have hl : ∀ k, k ≠ j → (Lagrange.basis univ x k).eval (x j) = 0 := fun k hk =>
      Lagrange.eval_basis_of_ne hk (mem_univ j)
    have hlj : (Lagrange.basis univ x j).eval (x j) = 1 :=
      Lagrange.eval_basis_self hx.injOn (mem_univ j)
    have hE := two_mul_eval_derivative_basis_self hx j
    constructor
    · simp only [IsRoot, Q, eval_sub, eval_finsetSum, eval_mul, eval_pow, eval_one, eval_C,
        eval_X]
      rw [sum_eq_single j (fun k _ hk => by rw [hl k hk]; ring) (by simp), hlj]
      ring
    · simp only [IsRoot, Q, derivative_sub, derivative_sum, derivative_one, derivative_mul,
        derivative_sq, derivative_C, derivative_X, eval_sub, eval_finsetSum, eval_add, eval_mul,
        eval_pow, eval_one, eval_C, eval_X, eval_zero]
      rw [sum_eq_single j (fun k _ hk => by rw [hl k hk]; ring) (by simp), hlj, ← hE]
      ring
  -- `Q` has degree at most `2n - 1`
  have hdeg : Q.natDegree ≤ 2 * n - 1 := by
    rw [hQ]
    refine (natDegree_sub_le _ _).trans (max_le ?_ (by rw [natDegree_one]; omega))
    refine natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
    have hlk : (Lagrange.basis univ x k).natDegree = n - 1 := by
      rw [Lagrange.natDegree_basis hx.injOn (mem_univ k), card_univ, Fintype.card_fin]
    have h1 : (1 - C (fejerE x k) * (X - C (x k))).natDegree ≤ 1 := by
      compute_degree
    calc _ ≤ (1 - C (fejerE x k) * (X - C (x k))).natDegree +
          (Lagrange.basis univ x k ^ 2).natDegree := natDegree_mul_le
      _ ≤ 1 + 2 * (n - 1) := by
          gcongr
          exact natDegree_pow_le.trans (by rw [hlk])
      _ = 2 * n - 1 := by omega
  -- a nonzero `Q` would be divisible by `w²`, of degree `2n`
  by_contra hQ0
  have hdvd : ∏ j, (X - C (x j)) ^ 2 ∣ Q := by
    refine prod_dvd_of_coprime (fun i _ j _ hij => ?_) fun j _ => ?_
    · exact (pairwise_coprime_X_sub_C hx hij).pow
    · rw [← le_rootMultiplicity_iff hQ0]
      exact (one_lt_rootMultiplicity_iff_isRoot hQ0).2 (hroot j)
  have h := natDegree_le_of_dvd hdvd hQ0
  rw [prod_pow, ← Lagrange.nodal_eq, natDegree_pow, Lagrange.natDegree_nodal, card_univ,
    Fintype.card_fin] at h
  omega

/-- Fejér's identity `2 - I = ∑_k E_k m_k` for `n ≥ 1` distinct nodes. -/
theorem two_sub_lagrangeIntegral {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : Function.Injective x) :
    2 - lagrangeIntegral x = ∑ k, fejerE x k * fejerMoment x k := by
  calc 2 - lagrangeIntegral x
      = (∫ t in (-1 : ℝ)..1,
          ∑ k, (1 - fejerE x k * (t - x k)) * (Lagrange.basis univ x k).eval t ^ 2) -
        lagrangeIntegral x := by
        simp only [sum_one_sub_fejerE_mul_sq_basis hn hx]
        norm_num
    _ = ∫ t in (-1 : ℝ)..1,
          ∑ k, fejerE x k * ((x k - t) * (Lagrange.basis univ x k).eval t ^ 2) := by
        rw [lagrangeIntegral, ← intervalIntegral.integral_sub]
        · congr 1
          ext t
          rw [← sum_sub_distrib]
          exact sum_congr rfl fun k _ => by ring
        all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
    _ = ∑ k, fejerE x k * fejerMoment x k := by
        rw [intervalIntegral.integral_finsetSum fun k _ =>
          Continuous.intervalIntegrable (by fun_prop) _ _]
        simp only [intervalIntegral.integral_const_mul, fejerMoment]

end Erdos1131
