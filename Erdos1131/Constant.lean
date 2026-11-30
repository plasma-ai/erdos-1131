module

public import Erdos1131.Statement
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The constant `c(a)` and its maximum `c* = Γ(1/4)⁴ / (16π²)`

The Jacobi–Lobatto nodes with parameter `1/2 < a < 2`, the nodes `±1` together
with the zeros of `P_{n-2}^{(a,a)}`, give `I = 2 - c(a)/n + o(1/n)` with

    c(a) = 2 Γ(5/2 - a) Γ(a) / (Γ(a - 1/2) Γ(2 - a)).

Write `R(z) = Γ(z + 1/2) / Γ(z)`, so that `c(a) = 2 R(a - 1/2) R(2 - a)`. Euler's
limit formula writes `R(z)` as the limit of `√n ∏_{j=0}^{n} (z + j) / (z + j + 1/2)`.
Each factor is strictly log-concave in `z`, and keeping the factor `j = 0` exact in
the limit shows that `R` is strictly log-concave. Since the two arguments of `R` in
`c(a)` sum to `3/2`, `c` has its unique
maximum on `(1/2, 2)` at `a = 5/4`. The recurrence and reflection formulas give
`c(5/4) = Γ(1/4)⁴ / (16π²)`, and `c(1) = 1`, so `c* = c(5/4) > 1`. Hence the
limit claimed by `erdos_1131` is not `1`, which is `not_tendsto_one`.

## Main results

* `jacobiConstant_five_fourths`: `c(5/4) = Γ(1/4)⁴ / (16π²)`.
* `jacobiConstant_one`: `c(1) = 1`.
* `jacobiConstant_lt`: `c(a) < c(5/4)` for `1/2 < a < 2` with `a ≠ 5/4`.
* `one_lt_cStar`: `1 < Γ(1/4)⁴ / (16π²)`.
* `not_tendsto_one_of_tendsto`: the limit statement of `erdos_1131` implies
  that of `not_tendsto_one`.
-/

@[expose] public section

open Filter Topology Real

namespace Erdos1131

/-- The constant `c(a) = 2 Γ(5/2 - a) Γ(a) / (Γ(a - 1/2) Γ(2 - a))` of the
Jacobi–Lobatto nodes with parameter `a`, for `1/2 < a < 2`. -/
noncomputable def jacobiConstant (a : ℝ) : ℝ :=
  2 * Gamma (5 / 2 - a) * Gamma a / (Gamma (a - 1 / 2) * Gamma (2 - a))

/-- The gap in one factor of the Euler products: with `m = (u + v)/2`,
`(u + 1/2 + t)(v + 1/2 + t)(m + t)² - (m + 1/2 + t)²(u + t)(v + t)` equals
`((u - v)/2)² (1/2) (u + v + 2t + 1/2)`. -/
theorem euler_factor_gap (u v t : ℝ) :
    (u + 1 / 2 + t) * (v + 1 / 2 + t) * ((u + v) / 2 + t) ^ 2 -
        ((u + v) / 2 + 1 / 2 + t) ^ 2 * (u + t) * (v + t) =
      ((u - v) / 2) ^ 2 * (1 / 2) * (u + v + 2 * t + 1 / 2) := by
  ring

/-- Strict midpoint log-concavity of `R(z) = Γ(z + 1/2) / Γ(z)` on `(0, ∞)`, in
multiplicative form: for distinct `u, v > 0` with midpoint `m`,
`Γ(u + 1/2) Γ(v + 1/2) Γ(m)² < Γ(m + 1/2)² Γ(u) Γ(v)`. -/
theorem Gamma_add_half_mul_lt {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (huv : u ≠ v) :
    Gamma (u + 1 / 2) * Gamma (v + 1 / 2) * Gamma ((u + v) / 2) ^ 2 <
      Gamma ((u + v) / 2 + 1 / 2) ^ 2 * Gamma u * Gamma v := by
  set m := (u + v) / 2 with hm
  have hm0 : 0 < m := by positivity
  -- The factors of the Euler products of the two sides.
  set A : ℕ → ℝ := fun j => (m + 1 / 2 + j) ^ 2 * (u + j) * (v + j) with hA
  set B : ℕ → ℝ := fun j => (u + 1 / 2 + j) * (v + 1 / 2 + j) * (m + j) ^ 2 with hB
  have hApos : ∀ j : ℕ, 0 < A j := fun j => by positivity
  have hBpos : ∀ j : ℕ, 0 < B j := fun j => by positivity
  have hAB : ∀ j : ℕ, A j ≤ B j := fun j => by
    have := euler_factor_gap u v j
    simp only [hA, hB, hm]
    nlinarith [sq_nonneg ((u - v) / 2)]
  have hAB0 : A 0 < B 0 := by
    have := euler_factor_gap u v 0
    have hsq : 0 < ((u - v) / 2) ^ 2 := by
      have : u - v ≠ 0 := sub_ne_zero.2 huv
      positivity
    simp only [hA, hB, hm, Nat.cast_zero] at this ⊢
    nlinarith
  -- Comparing the factors `j ≥ 1` and keeping the `j = 0` factors exactly leaves a fixed
  -- ratio `A 0 / B 0 < 1` between the products, which survives the limit.
  have hprod : ∀ n : ℕ,
      (∏ j ∈ Finset.range (n + 1), A j) * B 0 ≤ (∏ j ∈ Finset.range (n + 1), B j) * A 0 := by
    intro n
    rw [Finset.prod_range_succ', Finset.prod_range_succ']
    have hle : ∏ j ∈ Finset.range n, A (j + 1) ≤ ∏ j ∈ Finset.range n, B (j + 1) :=
      Finset.prod_le_prod₀ (fun j _ => (hApos _).le) (fun j _ => hAB _)
    calc (∏ j ∈ Finset.range n, A (j + 1)) * A 0 * B 0
        = (∏ j ∈ Finset.range n, A (j + 1)) * (A 0 * B 0) := by ring
      _ ≤ (∏ j ∈ Finset.range n, B (j + 1)) * (A 0 * B 0) :=
        mul_le_mul_of_nonneg_right hle (mul_pos (hApos 0) (hBpos 0)).le
      _ = (∏ j ∈ Finset.range n, B (j + 1)) * B 0 * A 0 := by ring
  have key : ∀ n : ℕ, 1 ≤ n →
      GammaSeq (u + 1 / 2) n * GammaSeq (v + 1 / 2) n * GammaSeq m n ^ 2 * B 0 ≤
        GammaSeq (m + 1 / 2) n ^ 2 * GammaSeq u n * GammaSeq v n * A 0 := by
    intro n hn
    have hx : (0 : ℝ) < n := by exact_mod_cast hn
    set K : ℝ := (n : ℝ) ^ u * (n : ℝ) ^ v * ((n : ℝ) ^ m) ^ 2 * ((n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 *
      (n.factorial : ℝ) ^ 4 with hK
    have hK0 : 0 ≤ K := by positivity
    have hPA : 0 < ∏ j ∈ Finset.range (n + 1), A j :=
      Finset.prod_pos fun j _ => hApos j
    have hPB : 0 < ∏ j ∈ Finset.range (n + 1), B j :=
      Finset.prod_pos fun j _ => hBpos j
    have eL : GammaSeq (u + 1 / 2) n * GammaSeq (v + 1 / 2) n * GammaSeq m n ^ 2 =
        K / ∏ j ∈ Finset.range (n + 1), B j := by
      simp only [hB, Finset.prod_mul_distrib, Finset.prod_pow, GammaSeq, hK, rpow_add hx]
      simp only [div_pow, div_mul_div_comm]
      congr 1
      ring
    have eR : GammaSeq (m + 1 / 2) n ^ 2 * GammaSeq u n * GammaSeq v n =
        K / ∏ j ∈ Finset.range (n + 1), A j := by
      simp only [hA, Finset.prod_mul_distrib, Finset.prod_pow, GammaSeq, hK, rpow_add hx]
      simp only [div_pow, div_mul_div_comm]
      congr 1
      ring
    rw [eL, eR, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ hPB hPA]
    have := mul_le_mul_of_nonneg_left (hprod n) hK0
    nlinarith
  have hL := (((GammaSeq_tendsto_Gamma (u + 1 / 2)).mul (GammaSeq_tendsto_Gamma (v + 1 / 2))).mul
    ((GammaSeq_tendsto_Gamma m).pow 2)).mul_const (B 0)
  have hR := ((((GammaSeq_tendsto_Gamma (m + 1 / 2)).pow 2).mul (GammaSeq_tendsto_Gamma u)).mul
    (GammaSeq_tendsto_Gamma v)).mul_const (A 0)
  have hle := le_of_tendsto_of_tendsto hL hR (eventually_atTop.2 ⟨1, key⟩)
  have hRpos : 0 < Gamma (m + 1 / 2) ^ 2 * Gamma u * Gamma v := by
    have := Gamma_pos_of_pos (show 0 < m + 1 / 2 by positivity)
    have := Gamma_pos_of_pos hu
    have := Gamma_pos_of_pos hv
    positivity
  exact lt_of_mul_lt_mul_right (hle.trans_lt (mul_lt_mul_of_pos_left hAB0 hRpos)) (hBpos 0).le

/-- `c(5/4) = 2 Γ(5/4)² / Γ(3/4)²`. -/
theorem jacobiConstant_five_fourths_eq :
    jacobiConstant (5 / 4) = 2 * Gamma (5 / 4) ^ 2 / Gamma (3 / 4) ^ 2 := by
  rw [jacobiConstant]
  norm_num
  ring

/-- `c(5/4) = Γ(1/4)⁴ / (16π²)`, by the recurrence `Γ(5/4) = Γ(1/4)/4` and the
reflection formula `Γ(1/4) Γ(3/4) = π / sin(π/4) = √2 π`. -/
theorem jacobiConstant_five_fourths :
    jacobiConstant (5 / 4) = Gamma (1 / 4) ^ 4 / (16 * π ^ 2) := by
  have hrec : Gamma (5 / 4) = 1 / 4 * Gamma (1 / 4) := by
    rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, Gamma_add_one (by norm_num)]
  have hrefl : Gamma (1 / 4) * Gamma (3 / 4) = π / (√2 / 2) := by
    rw [show (3 / 4 : ℝ) = 1 - 1 / 4 by norm_num, Gamma_mul_Gamma_one_sub,
      show π * (1 / 4) = π / 4 by ring, sin_pi_div_four]
  have hsq : (Gamma (1 / 4) * Gamma (3 / 4)) ^ 2 = 2 * π ^ 2 := by
    have h2 : (√2 : ℝ) ^ 2 = 2 := sq_sqrt (by norm_num)
    have h2' : (√2 : ℝ) ≠ 0 := by positivity
    rw [hrefl, div_pow, div_pow, h2]
    field_simp
  have h34 : 0 < Gamma (3 / 4) := Gamma_pos_of_pos (by norm_num)
  rw [jacobiConstant_five_fourths_eq, hrec, div_eq_div_iff (by positivity) (by positivity)]
  nlinarith [hsq]

/-- `c(1) = 1`. -/
theorem jacobiConstant_one : jacobiConstant 1 = 1 := by
  have h12 : 0 < Gamma (1 / 2) := Gamma_pos_of_pos (by norm_num)
  have hrec : Gamma (3 / 2) = 1 / 2 * Gamma (1 / 2) := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Gamma_add_one (by norm_num)]
  rw [jacobiConstant]
  norm_num
  rw [hrec]
  field_simp

/-- `a = 5/4` is the unique maximizer of `c` on `(1/2, 2)`: `c(a) < c(5/4)` for
every other `a` there. -/
theorem jacobiConstant_lt {a : ℝ} (ha₁ : 1 / 2 < a) (ha₂ : a < 2) (ha : a ≠ 5 / 4) :
    jacobiConstant a < jacobiConstant (5 / 4) := by
  have h := Gamma_add_half_mul_lt (u := a - 1 / 2) (v := 2 - a) (by linarith) (by linarith)
    (fun h => ha (by linarith))
  rw [show a - 1 / 2 + 1 / 2 = a by ring, show 2 - a + 1 / 2 = 5 / 2 - a by ring,
    show (a - 1 / 2 + (2 - a)) / 2 = 3 / 4 by ring, show (3 / 4 : ℝ) + 1 / 2 = 5 / 4 by norm_num]
    at h
  have h1 := Gamma_pos_of_pos (show 0 < a - 1 / 2 by linarith)
  have h2 := Gamma_pos_of_pos (show 0 < 2 - a by linarith)
  have h3 : 0 < Gamma (3 / 4) := Gamma_pos_of_pos (by norm_num)
  rw [jacobiConstant_five_fourths_eq, jacobiConstant,
    div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- `a = 5/4` maximizes `c` on `(1/2, 2)`. -/
theorem isMaxOn_jacobiConstant :
    IsMaxOn jacobiConstant (Set.Ioo (1 / 2) 2) (5 / 4) := by
  intro a ⟨ha₁, ha₂⟩
  rcases eq_or_ne a (5 / 4) with rfl | ha
  · exact le_rfl
  · exact (jacobiConstant_lt ha₁ ha₂ ha).le

/-- `c* = Γ(1/4)⁴ / (16π²) > 1`, since `c* = c(5/4) > c(1) = 1`. -/
theorem one_lt_cStar : 1 < Gamma (1 / 4) ^ 4 / (16 * π ^ 2) := by
  rw [← jacobiConstant_five_fourths, ← jacobiConstant_one]
  exact jacobiConstant_lt (by norm_num) (by norm_num) (by norm_num)

/-- `c* = Γ(1/4)⁴ / (16π²) ≠ 1`. -/
theorem cStar_ne_one : Gamma (1 / 4) ^ 4 / (16 * π ^ 2) ≠ 1 :=
  one_lt_cStar.ne'

/-- If `n (2 - min I) → Γ(1/4)⁴ / (16π²)`, as `erdos_1131` states, then
`n (2 - min I)` does not tend to `1`, as `not_tendsto_one` states: limits in `ℝ`
are unique and `c* ≠ 1`. -/
theorem not_tendsto_one_of_tendsto
    (h : Tendsto (fun n : ℕ => (n : ℝ) * (2 - minI n)) atTop
      (𝓝 (Gamma (1 / 4) ^ 4 / (16 * π ^ 2)))) :
    ¬ Tendsto (fun n : ℕ => (n : ℝ) * (2 - minI n)) atTop (𝓝 1) := fun h₁ =>
  cStar_ne_one (tendsto_nhds_unique h h₁)

end Erdos1131
