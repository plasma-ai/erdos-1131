module

public import Solution

/-!
# Statement check

Restates the five theorems of `Challenge.lean` verbatim, against fresh copies of its three
definitions, and proves them from the theorems of `Solution.lean`. The copied `minI` agrees with
`Erdos1131.minI` by `rfl`. Run it on a built library with `lake env lean` on this file; it prints
the axioms of the restated theorems.
-/

@[expose] public section

open Filter Topology

namespace StatementCheck

/-- A copy of `Erdos1131.nodeSets`: injective maps `Fin n → ℝ` with values in `[-1, 1]`. -/
def nodeSets (n : ℕ) : Set (Fin n → ℝ) :=
  {x | Function.Injective x ∧ ∀ k, x k ∈ Set.Icc (-1 : ℝ) 1}

/-- A copy of `Erdos1131.lagrangeIntegral`: `∫_{-1}^{1} ∑_k l_k(t)² dt`. -/
noncomputable def lagrangeIntegral {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∫ t in (-1 : ℝ)..1, ∑ k : Fin n, (Lagrange.basis Finset.univ x k).eval t ^ 2

/-- A copy of `Erdos1131.minI`: the infimum of `lagrangeIntegral` over `nodeSets n`. -/
noncomputable def minI (n : ℕ) : ℝ :=
  sInf (lagrangeIntegral '' nodeSets n)

/-- The copied `minI` is `Erdos1131.minI`. -/
theorem minI_eq : minI = Erdos1131.minI := rfl

/-- Erdős Problem 1131: `n (2 - min I) → Γ(1/4)⁴ / (16π²)`. -/
theorem erdos_1131 :
    Tendsto (fun n : ℕ => (n : ℝ) * (2 - minI n)) atTop
      (𝓝 (Real.Gamma (1 / 4) ^ 4 / (16 * Real.pi ^ 2))) :=
  Erdos1131.erdos_1131

/-- The upper bound on the minimum: for every `ε > 0`, eventually
`min I ≤ 2 - (Γ(1/4)⁴ / (16π²) - ε) / n`. -/
theorem minI_upper_bound :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      minI n ≤ 2 - (Real.Gamma (1 / 4) ^ 4 / (16 * Real.pi ^ 2) - ε) / n :=
  Erdos1131.minI_upper_bound

/-- The lower bound on the minimum: for every `ε > 0`, eventually
`2 - (Γ(1/4)⁴ / (16π²) + ε) / n ≤ min I`. -/
theorem minI_lower_bound :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      2 - (Real.Gamma (1 / 4) ^ 4 / (16 * Real.pi ^ 2) + ε) / n ≤ minI n :=
  Erdos1131.minI_lower_bound

/-- Erdős Problem 1131, second question: `min I = 2 - (1 + o(1))/n` is false. -/
theorem not_tendsto_one :
    ¬ Tendsto (fun n : ℕ => (n : ℝ) * (2 - minI n)) atTop (𝓝 1) :=
  Erdos1131.not_tendsto_one

/-- The explicit lower bound `I ≥ 2 - 807/n` for every node set of size `n ≥ 1`. -/
theorem lagrangeIntegral_explicit_lower_bound {n : ℕ} (hn : 1 ≤ n)
    {x : Fin n → ℝ} (hx : x ∈ nodeSets n) :
    2 - 807 / (n : ℝ) ≤ lagrangeIntegral x :=
  Erdos1131.lagrangeIntegral_explicit_lower_bound hn hx

end StatementCheck

#print axioms StatementCheck.erdos_1131
#print axioms StatementCheck.minI_upper_bound
#print axioms StatementCheck.minI_lower_bound
#print axioms StatementCheck.not_tendsto_one
#print axioms StatementCheck.lagrangeIntegral_explicit_lower_bound
