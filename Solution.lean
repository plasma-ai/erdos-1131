module

public import Erdos1131.FinalAssembly

/-!
# Proof of Erdős Problem 1131: the sum of squared L² norms of the Lagrange basis on [-1, 1]

Comparator checks the five theorems in this module against the Mathlib-only
statements in `Challenge.lean`.
-/

@[expose] public section

open Filter Topology

namespace Erdos1131

/-- Erdős Problem 1131: `n (2 - min I) → Γ(1/4)⁴ / (16π²)`. -/
theorem erdos_1131 :
    Tendsto (fun n : ℕ => (n : ℝ) * (2 - minI n)) atTop
      (𝓝 (Real.Gamma (1 / 4) ^ 4 / (16 * Real.pi ^ 2))) :=
  erdos_1131_proved

/-- The upper bound on the minimum: for every `ε > 0`, eventually
`min I ≤ 2 - (Γ(1/4)⁴ / (16π²) - ε) / n`. -/
theorem minI_upper_bound :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      minI n ≤ 2 - (Real.Gamma (1 / 4) ^ 4 / (16 * Real.pi ^ 2) - ε) / n :=
  minI_upper_bound_proved

/-- The lower bound on the minimum: for every `ε > 0`, eventually
`2 - (Γ(1/4)⁴ / (16π²) + ε) / n ≤ min I`. -/
theorem minI_lower_bound :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      2 - (Real.Gamma (1 / 4) ^ 4 / (16 * Real.pi ^ 2) + ε) / n ≤ minI n :=
  minI_lower_bound_proved

/-- Erdős Problem 1131, second question: `min I = 2 - (1 + o(1))/n` is false. -/
theorem not_tendsto_one :
    ¬ Tendsto (fun n : ℕ => (n : ℝ) * (2 - minI n)) atTop (𝓝 1) :=
  not_tendsto_one_proved

/-- The explicit lower bound `I ≥ 2 - 807/n` for every node set of size `n ≥ 1`. -/
theorem lagrangeIntegral_explicit_lower_bound {n : ℕ} (hn : 1 ≤ n)
    {x : Fin n → ℝ} (hx : x ∈ nodeSets n) :
    2 - 807 / (n : ℝ) ≤ lagrangeIntegral x :=
  lagrangeIntegral_explicit_lower_bound_proved hn hx

end Erdos1131
