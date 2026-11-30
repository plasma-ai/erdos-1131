module

public import Erdos1131.Statement
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Assembly of the main theorem from the two bounds

If `minI n ≤ 2 - (c - ε)/n` and `2 - (c + ε)/n ≤ minI n` eventually for every `ε > 0`, then
`n (2 - minI n) → c`. With `c = c*`, the two hypotheses are `minI_upper_bound` and
`minI_lower_bound`, and the conclusion is `erdos_1131` (`proof.md`, §7).
-/

@[expose] public section

open Filter Topology

namespace Erdos1131

/-- The two-sided bounds `2 - (c + ε)/n ≤ minI n ≤ 2 - (c - ε)/n`, eventually for every `ε > 0`,
give `n (2 - minI n) → c`. -/
theorem tendsto_mul_two_sub_minI_of_bounds {c : ℝ}
    (hU : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → minI n ≤ 2 - (c - ε) / n)
    (hL : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 2 - (c + ε) / n ≤ minI n) :
    Tendsto (fun n : ℕ => (n : ℝ) * (2 - minI n)) atTop (𝓝 c) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, h₁⟩ := hU (ε / 2) (by linarith)
  obtain ⟨N₂, h₂⟩ := hL (ε / 2) (by linarith)
  refine ⟨max (max N₁ N₂) 1, fun n hn => ?_⟩
  have hn₁ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have a₁ := h₁ n (by omega)
  have a₂ := h₂ n (by omega)
  -- `n (2 - minI n)` lies within `ε/2` of `c`
  have b₁ : c - ε / 2 ≤ n * (2 - minI n) := by
    have h : (c - ε / 2) / n ≤ 2 - minI n := by linarith
    rwa [div_le_iff₀ hn₁, mul_comm] at h
  have b₂ : n * (2 - minI n) ≤ c + ε / 2 := by
    have h : 2 - minI n ≤ (c + ε / 2) / n := by linarith
    rwa [le_div_iff₀ hn₁, mul_comm] at h
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end Erdos1131
