module

public import Erdos1131.Assembly
public import Erdos1131.Lower.Assembly
public import Erdos1131.LowerBound.ExplicitBound
public import Erdos1131.Upper.Limit

/-!
# Assembly of Erdős Problem 1131: the sum of squared L² norms of the Lagrange basis on [-1, 1]

The theorems of `Challenge.lean` are assembled as follows:

* `minI_upper_bound_proved` is `minI_upper_bound'` (`Erdos1131/Upper/Limit.lean`): the nodes `±1`
  and the zeros of `P_{n-2}^{(5/4,5/4)}` give `I = 2 - c*/n + o(1/n)`;
* `minI_lower_bound_proved` is `minI_lower_bound'` (`Erdos1131/Lower/Assembly.lean`): every node
  set has `I ≥ 2 - (c* + o(1))/n`;
* `erdos_1131_proved` combines them (`Erdos1131/Assembly.lean`);
* `not_tendsto_one_proved` follows from `erdos_1131_proved` because `Γ(1/4)⁴ / (16π²) ≠ 1`
  (`Erdos1131/Constant.lean`);
* `lagrangeIntegral_explicit_lower_bound_proved` is `two_sub_div_le_lagrangeIntegral`
  (`Erdos1131/LowerBound/ExplicitBound.lean`).
-/

@[expose] public section

open Filter Topology

namespace Erdos1131

/-- The upper bound on the minimum: for every `ε > 0`, eventually
`min I ≤ 2 - (Γ(1/4)⁴ / (16π²) - ε) / n`. -/
theorem minI_upper_bound_proved :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      minI n ≤ 2 - (Real.Gamma (1 / 4) ^ 4 / (16 * Real.pi ^ 2) - ε) / n :=
  minI_upper_bound'

/-- The lower bound on the minimum: for every `ε > 0`, eventually
`2 - (Γ(1/4)⁴ / (16π²) + ε) / n ≤ min I`. -/
theorem minI_lower_bound_proved :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      2 - (Real.Gamma (1 / 4) ^ 4 / (16 * Real.pi ^ 2) + ε) / n ≤ minI n :=
  minI_lower_bound'

/-- Erdős Problem 1131: `n (2 - min I) → Γ(1/4)⁴ / (16π²)`. -/
theorem erdos_1131_proved :
    Tendsto (fun n : ℕ => (n : ℝ) * (2 - minI n)) atTop
      (𝓝 (Real.Gamma (1 / 4) ^ 4 / (16 * Real.pi ^ 2))) :=
  tendsto_mul_two_sub_minI_of_bounds minI_upper_bound_proved minI_lower_bound_proved

/-- Erdős Problem 1131, second question: `min I = 2 - (1 + o(1))/n` is false. -/
theorem not_tendsto_one_proved :
    ¬ Tendsto (fun n : ℕ => (n : ℝ) * (2 - minI n)) atTop (𝓝 1) :=
  not_tendsto_one_of_tendsto erdos_1131_proved

/-- The explicit lower bound `I ≥ 2 - 807/n` for every node set of size `n ≥ 1`. -/
theorem lagrangeIntegral_explicit_lower_bound_proved {n : ℕ} (hn : 1 ≤ n)
    {x : Fin n → ℝ} (hx : x ∈ nodeSets n) :
    2 - 807 / (n : ℝ) ≤ lagrangeIntegral x :=
  two_sub_div_le_lagrangeIntegral hn hx

end Erdos1131
