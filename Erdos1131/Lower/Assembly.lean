module

public import Erdos1131.Lower.Cutoff
public import Erdos1131.Lower.TopModes

/-!
# The sharp lower bound for every node set (lower bound, §13)

Every `NodeSeq` has a `LowerLimit`, whose envelope is admissible, so along its subsequence
`limsup n (2 - I) ≤ lowerFunctional A ≤ c*` by (T4) and Proposition 12.5. Uniformity over node
sets follows by contradiction: if node sets of infinitely many sizes `n` had
`n (2 - I) > c* + ε`, one of each such size would form a `NodeSeq` (their `I` is below `2`), and a
subsequence would violate the bound. With
`minI n` the infimum of `I` over node sets of size `n`, this is `minI_lower_bound`.

Attainment of the minimum (`lower_bound.md`, Lemma 1.1) is not needed for this form of the
argument.
-/

@[expose] public section

open Filter Real Topology

namespace Erdos1131

/-- `lower_bound.md`, §13, the sequential core: every `NodeSeq` has a subsequence along which
`n (2 - I) ≤ c* + ε` eventually, for every `ε > 0`. -/
theorem NodeSeq.exists_subseq_eventually_le (S : NodeSeq) :
    ∃ sub : ℕ → ℕ, StrictMono sub ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      (S.n (sub k) : ℝ) * (2 - lagrangeIntegral (S.x (sub k))) ≤
        Gamma (1 / 4) ^ 4 / (16 * π ^ 2) + ε := by
  obtain ⟨L⟩ := S.nonempty_lowerLimit
  refine ⟨L.sub, L.sub_mono, fun ε hε => ?_⟩
  have h₁ := L.admissible.lowerFunctional_le
  filter_upwards [L.eventually_le_lowerFunctional hε] with k hk
  exact hk.trans (by linarith)

/-- `lower_bound.md`, Theorem A(c) with the uniformity remark of §0: for every `ε > 0`, eventually
every node set of size `n` has `n (2 - I) ≤ c* + ε`. -/
theorem eventually_mul_two_sub_lagrangeIntegral_le :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ x ∈ nodeSets n,
      (n : ℝ) * (2 - lagrangeIntegral x) ≤ Gamma (1 / 4) ^ 4 / (16 * π ^ 2) + ε := by
  intro ε hε
  set c := Gamma (1 / 4) ^ 4 / (16 * π ^ 2) with hc
  have hc₁ : 1 < c := one_lt_cStar
  by_contra hcon
  push Not at hcon
  choose f hf x hx hlt using hcon
  -- the sizes `f (s k)` of the bad node sets increase strictly
  let s : ℕ → ℕ := fun k => Nat.rec 2 (fun _ m => f m + 1) k
  have hsS : ∀ k, s (k + 1) = f (s k) + 1 := fun k => rfl
  have hs₂ : ∀ k, 2 ≤ s k := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
        have := hf (s k)
        rw [hsS]
        omega
  -- the bad node sets have `I < 2`
  have hI : ∀ N, lagrangeIntegral (x N) ≤ 2 := by
    intro N
    by_contra h
    push Not at h
    have h₁ := hlt N
    have h₂ : (f N : ℝ) * (2 - lagrangeIntegral (x N)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)
    linarith
  let S : NodeSeq :=
    { n := fun k => f (s k)
      x := fun k => x (s k)
      mono := strictMono_nat_of_lt_succ fun k => by
        have h₁ := hf (s (k + 1))
        have h₂ := hsS k
        show f (s k) < f (s (k + 1))
        omega
      two_le := fun k => (hs₂ k).trans (hf (s k))
      mem := fun k => hx (s k)
      le_two := fun k => hI (s k) }
  obtain ⟨sub, -, hsub⟩ := S.exists_subseq_eventually_le
  obtain ⟨k, hk⟩ := (hsub (ε / 2) (by linarith)).exists
  have h := hlt (s (sub k))
  change (f (s (sub k)) : ℝ) * (2 - lagrangeIntegral (x (s (sub k)))) ≤ c + ε / 2 at hk
  linarith

/-- `minI_lower_bound` of `Challenge.lean`: for every `ε > 0`, eventually
`2 - (c* + ε)/n ≤ minI n`. -/
theorem minI_lower_bound' :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      2 - (Gamma (1 / 4) ^ 4 / (16 * π ^ 2) + ε) / n ≤ minI n := by
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_mul_two_sub_lagrangeIntegral_le ε hε
  refine ⟨max N 1, fun n hn => le_minI fun x hx => ?_⟩
  have hn₁ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h := hN n (le_of_max_le_left hn) x hx
  rw [sub_le_comm, le_div_iff₀ hn₁]
  calc (2 - lagrangeIntegral x) * n = n * (2 - lagrangeIntegral x) := by ring
    _ ≤ _ := h

end Erdos1131
