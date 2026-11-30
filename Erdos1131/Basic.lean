module

public import Erdos1131.Statement
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Elementary facts about `lagrangeIntegral` and `minI`

`lagrangeIntegral` is nonnegative, and there are node sets of every size, so `minI n` is a
genuine infimum: a lower bound for `lagrangeIntegral` on `nodeSets n`, and the greatest one.
For no nodes the sum is empty and for one node `l₁ = 1`, so `minI 0 = 0` and `minI 1 = 2`. At
the nodes `±1`, `lagrangeIntegral` is `4/3`. See §1 of the blueprint.
-/

@[expose] public section

open Finset Polynomial

namespace Erdos1131

/-- `lagrangeIntegral` is nonnegative: it integrates a sum of squares. -/
theorem lagrangeIntegral_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ lagrangeIntegral x :=
  intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

/-- There are node sets of every size, for example the nodes `k / n`. -/
theorem nodeSets_nonempty (n : ℕ) : (nodeSets n).Nonempty := by
  refine ⟨fun k => (k : ℕ) / (n : ℝ), fun i j h => ?_, fun k => ⟨?_, ?_⟩⟩
  · have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fin.pos i).ne'
    exact Fin.ext (by exact_mod_cast (div_left_inj' hn).1 h)
  · have : (0 : ℝ) ≤ (k : ℕ) / (n : ℝ) := by positivity
    linarith
  · exact div_le_one_of_le₀ (by exact_mod_cast k.isLt.le) (Nat.cast_nonneg _)

/-- The values of `lagrangeIntegral` on node sets of size `n` are bounded below by `0`. -/
theorem bddBelow_lagrangeIntegral_image (n : ℕ) : BddBelow (lagrangeIntegral '' nodeSets n) :=
  ⟨0, by rintro _ ⟨x, -, rfl⟩; exact lagrangeIntegral_nonneg x⟩

/-- `minI n` is a lower bound for `lagrangeIntegral` on node sets of size `n`. -/
theorem minI_le {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ nodeSets n) : minI n ≤ lagrangeIntegral x :=
  csInf_le (bddBelow_lagrangeIntegral_image n) ⟨x, hx, rfl⟩

/-- `minI n` is the greatest lower bound for `lagrangeIntegral` on node sets of size `n`. -/
theorem le_minI {n : ℕ} {c : ℝ} (h : ∀ x ∈ nodeSets n, c ≤ lagrangeIntegral x) :
    c ≤ minI n :=
  le_csInf ((nodeSets_nonempty n).image _) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)

/-- `minI n` is nonnegative. -/
theorem minI_nonneg (n : ℕ) : 0 ≤ minI n :=
  le_minI fun x _ => lagrangeIntegral_nonneg x

/-- For no nodes the sum is empty, so `lagrangeIntegral` vanishes. -/
theorem lagrangeIntegral_of_fin_zero (x : Fin 0 → ℝ) : lagrangeIntegral x = 0 := by
  simp [lagrangeIntegral]

/-- For one node the Lagrange basis is `l₁ = 1`, so `lagrangeIntegral` is `2`. -/
theorem lagrangeIntegral_of_fin_one (x : Fin 1 → ℝ) : lagrangeIntegral x = 2 := by
  simp [lagrangeIntegral, Lagrange.basis]
  norm_num

/-- `minI 0 = 0`. -/
theorem minI_zero : minI 0 = 0 :=
  le_antisymm ((minI_le (nodeSets_nonempty 0).some_mem).trans_eq (lagrangeIntegral_of_fin_zero _))
    (minI_nonneg 0)

/-- `minI 1 = 2`. -/
theorem minI_one : minI 1 = 2 :=
  le_antisymm ((minI_le (nodeSets_nonempty 1).some_mem).trans_eq (lagrangeIntegral_of_fin_one _))
    (le_minI fun x _ => (lagrangeIntegral_of_fin_one x).ge)

/-- The nodes `±1` form a node set of size `2`. -/
theorem neg_one_one_mem_nodeSets : ![-1, 1] ∈ nodeSets 2 := by
  refine ⟨fun i j h => ?_, fun k => ?_⟩
  · revert h
    fin_cases i <;> fin_cases j <;> norm_num
  · fin_cases k <;> norm_num

/-- At the nodes `±1` the Lagrange basis is `(1 ∓ X)/2`, so `∑_k l_k² = (X² + 1)/2` and
`lagrangeIntegral` is `4/3`. -/
theorem lagrangeIntegral_neg_one_one : lagrangeIntegral ![-1, 1] = 4 / 3 := by
  have h : ∀ t : ℝ, ∑ k : Fin 2, (Lagrange.basis univ ![-1, 1] k).eval t ^ 2 =
      (t ^ 2 + 1) / 2 := by
    intro t
    have h₀ : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have h₁ : (univ : Finset (Fin 2)).erase 1 = {0} := by decide
    simp [Fin.sum_univ_two, Lagrange.basis, Lagrange.basisDivisor, h₀, h₁]
    ring
  simp only [lagrangeIntegral, h]
  norm_num [intervalIntegral.integral_div, integral_pow]

/-- `minI 2 ≤ 4/3`, from the nodes `±1`. -/
theorem minI_two_le : minI 2 ≤ 4 / 3 :=
  (minI_le neg_one_one_mem_nodeSets).trans_eq lagrangeIntegral_neg_one_one

end Erdos1131
