module

public import Erdos1131.Basic
public import Erdos1131.LowerBound.NodeCount
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The explicit lower bound `I ≥ 2 - 807/n` (blueprint §6.1)

The reproduction inequality `2n²(2 - I) ≤ 2n + ∑_i B_n(φ_i)` and the kernel bound
`B_n(φ) ≤ 22 + π² log(π / max(d, 1/n))` reduce the lower bound to the node average of the
endpoint logarithm `log(1 / max(d_i, 1/n))`, where `d_i = min(φ_i, π - φ_i)`. When `I ≤ 2`, the
endpoint counts of `NodeCount` bound that average: splitting it into dyadic layers
`d_i < 2^{-k}` (`log_one_div_le_mul_card`), using the count `4nt + 8 log(32n²)/t` on the
layers above `2^{-J}` with `4^J ≤ n < 4^{J+1}` and monotonicity below, gives
`∑_i log(1 / max(d_i, 1/n)) ≤ 84n` for `n ≥ 256` (`sum_log_one_div_max_le`).

The result is `mul_two_sub_lagrangeIntegral_le`: `n(2 - I) ≤ 807` for every `n` and every node
set, with `n < 256` covered by `I ≥ 0`. The argument gives about `432`; the blueprint's constant
`807` is kept. `two_sub_div_le_minI` restates it for `minI`.
-/

@[expose] public section

open Real Finset

namespace Erdos1131

/-! ### Dyadic layers -/

/-- `log(1/y) ≤ log 2 · #{i < N : y < 2^{-i}}` when `2^{-N} ≤ y`. -/
theorem log_one_div_le_mul_card {y : ℝ} {N : ℕ} (hy : (1 / 2 : ℝ) ^ N ≤ y) :
    log (1 / y) ≤ log 2 * (((range N).filter fun i => y < (1 / 2 : ℝ) ^ i).card : ℝ) := by
  set m := ((range N).filter fun i => y < (1 / 2 : ℝ) ^ i).card with hm_def
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy
  have hm : (1 / 2 : ℝ) ^ m ≤ y := by
    by_contra h
    rw [not_le] at h
    rcases Nat.lt_or_ge m N with hlt | hge
    · have hsub : range (m + 1) ⊆ (range N).filter fun i => y < (1 / 2 : ℝ) ^ i := by
        intro i hi
        rw [Finset.mem_range] at hi
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega,
          lt_of_lt_of_le h (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_range] at this
      omega
    · have : (1 / 2 : ℝ) ^ m ≤ (1 / 2) ^ N :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hge
      linarith
  have h2 : 1 / y ≤ 2 ^ m := by
    rw [div_le_iff₀ hy0]
    calc (1 : ℝ) = 2 ^ m * (1 / 2) ^ m := by
          rw [← mul_pow]
          norm_num
      _ ≤ 2 ^ m * y := by gcongr
  calc log (1 / y) ≤ log (2 ^ m) := Real.log_le_log (by positivity) h2
    _ = log 2 * m := by
        rw [Real.log_pow]
        ring

/-- `(J + 3)² ≤ 4 · 2^J` for `J ≥ 4`. -/
theorem sq_add_three_le_four_mul_two_pow {J : ℕ} (hJ : 4 ≤ J) : (J + 3) ^ 2 ≤ 4 * 2 ^ J := by
  induction J, hJ using Nat.le_induction with
  | base => norm_num
  | succ J hJ ih =>
    rw [pow_succ 2 J]
    nlinarith [ih]

/-- `log(32n²) ≤ 3(J + 3)` for `J = ⌊log₄ n⌋`. -/
theorem log_thirtyTwo_mul_sq_le (n : ℕ) :
    log (32 * (n : ℝ) ^ 2) ≤ 3 * ((Nat.log 4 n : ℝ) + 3) := by
  set J := Nat.log 4 n
  have hlt : n < 4 ^ (J + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, Real.log_zero]
    positivity
  have h1 : 32 * (n : ℝ) ^ 2 ≤ 2 ^ (4 * J + 9) := by
    have h4 : (n : ℝ) ≤ 4 ^ (J + 1) := by exact_mod_cast hlt.le
    calc 32 * (n : ℝ) ^ 2 ≤ 32 * ((4 : ℝ) ^ (J + 1)) ^ 2 := by gcongr
      _ = 2 ^ (4 * J + 9) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul,
            show (32 : ℝ) = 2 ^ 5 by norm_num, ← pow_add]
          congr 1
          ring
  have hl2 := Real.log_two_lt_d9
  have hl2' : 0 ≤ log 2 := Real.log_nonneg (by norm_num)
  calc log (32 * (n : ℝ) ^ 2) ≤ log (2 ^ (4 * J + 9)) :=
        Real.log_le_log (by positivity) h1
    _ = (4 * J + 9) * log 2 := by
        rw [Real.log_pow]
        push_cast
        ring
    _ ≤ 3 * ((J : ℝ) + 3) := by
        have : (0 : ℝ) ≤ J := Nat.cast_nonneg J
        nlinarith

/-- The node average of the endpoint logarithm: if the counts satisfy
`#{j : d_j ≤ t} ≤ 4nt + 8A/t` for `0 < t ≤ 1`, with `0 ≤ A ≤ 3(⌊log₄ n⌋ + 3)` and `n ≥ 256`,
then `∑_j log(1 / max(d_j, 1/n)) ≤ 84n`. -/
theorem sum_log_one_div_max_le {n : ℕ} (hn : 256 ≤ n) (d : Fin n → ℝ) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : A ≤ 3 * ((Nat.log 4 n : ℝ) + 3))
    (hc : ∀ t : ℝ, 0 < t → t ≤ 1 →
      ((Finset.univ.filter fun j => d j ≤ t).card : ℝ) ≤ 4 * n * t + 8 * A / t) :
    ∑ j, log (1 / max (d j) (1 / n)) ≤ 84 * n := by
  set J := Nat.log 4 n with hJ
  have hJ4 : 4 ≤ J := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
  have hJle : 4 ^ J ≤ n := Nat.pow_log_le_self 4 (by omega)
  have hJlt : n < 4 ^ (J + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hyN : ∀ j, (1 / 2 : ℝ) ^ (2 * J + 2) ≤ max (d j) (1 / n) := by
    intro j
    refine le_trans ?_ (le_max_right _ _)
    have h4 : (n : ℝ) ≤ 4 ^ (J + 1) := by exact_mod_cast hJlt.le
    rw [show 2 * J + 2 = 2 * (J + 1) by ring, pow_mul,
      show ((1 : ℝ) / 2) ^ 2 = 1 / 4 by norm_num, div_pow, one_pow]
    exact one_div_le_one_div_of_le hn0 h4
  -- the dyadic layers
  set c : ℕ → ℝ := fun i => ((Finset.univ.filter fun j => d j ≤ (1 / 2 : ℝ) ^ i).card : ℝ)
    with hc_def
  have hlayer : ∑ j, log (1 / max (d j) (1 / n)) ≤ log 2 * ∑ i ∈ range (2 * J + 2), c i := by
    calc ∑ j, log (1 / max (d j) (1 / n))
        ≤ ∑ j, log 2 * (((range (2 * J + 2)).filter
            fun i => max (d j) (1 / n) < (1 / 2 : ℝ) ^ i).card : ℝ) :=
          Finset.sum_le_sum fun j _ => log_one_div_le_mul_card (hyN j)
      _ = log 2 * ∑ i ∈ range (2 * J + 2),
            ((Finset.univ.filter fun j => max (d j) (1 / n) < (1 / 2 : ℝ) ^ i).card : ℝ) := by
          rw [← Finset.mul_sum]
          congr 1
          simp only [Finset.card_filter]
          push_cast
          exact Finset.sum_comm
      _ ≤ log 2 * ∑ i ∈ range (2 * J + 2), c i := by
          apply mul_le_mul_of_nonneg_left _ (Real.log_nonneg (by norm_num))
          apply Finset.sum_le_sum
          intro i _
          simp only [hc_def]
          exact_mod_cast Finset.card_le_card fun j hj => by
            rw [Finset.mem_filter] at hj ⊢
            exact ⟨hj.1, (le_max_left _ _).trans hj.2.le⟩
  have hmono : ∀ i, J ≤ i → c i ≤ c J := by
    intro i hi
    simp only [hc_def]
    exact_mod_cast Finset.card_le_card fun j hj => by
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨hj.1, hj.2.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hi)⟩
  have hci : ∀ i, c i ≤ 4 * n * (1 / 2 : ℝ) ^ i + 8 * A * 2 ^ i := by
    intro i
    have := hc ((1 / 2 : ℝ) ^ i) (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    rwa [one_div, inv_pow, div_inv_eq_mul, ← inv_pow, ← one_div] at this
  -- sum the layers
  set P : ℝ := 2 ^ J with hP_def
  have hP : 0 < P := by positivity
  have hP2 : P ^ 2 ≤ n := by
    rw [hP_def, ← pow_mul, mul_comm, pow_mul]
    norm_num
    exact_mod_cast hJle
  have hhalf : (1 / 2 : ℝ) ^ J = 1 / P := by
    rw [hP_def, div_pow, one_pow]
  have hgeom : ∑ i ∈ range J, (2 : ℝ) ^ i ≤ P := by
    rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1), hP_def]
    norm_num
  have hsum : ∑ i ∈ range (2 * J + 2), c i ≤
      8 * n + 8 * A * P + (J + 2) * (4 * n * (1 / P) + 8 * A * P) := by
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : J ≤ 2 * J + 2)]
    have h1 : ∑ i ∈ range J, c i ≤ 8 * n + 8 * A * P := by
      calc ∑ i ∈ range J, c i ≤ ∑ i ∈ range J, (4 * n * (1 / 2 : ℝ) ^ i + 8 * A * 2 ^ i) :=
            Finset.sum_le_sum fun i _ => hci i
        _ = 4 * n * ∑ i ∈ range J, (1 / 2 : ℝ) ^ i + 8 * A * ∑ i ∈ range J, (2 : ℝ) ^ i := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        _ ≤ 4 * n * 2 + 8 * A * P := by
            gcongr
            exact sum_geometric_two_le J
        _ = 8 * n + 8 * A * P := by ring
    have h2 : ∑ i ∈ Ico J (2 * J + 2), c i ≤ (J + 2) * (4 * n * (1 / P) + 8 * A * P) := by
      calc ∑ i ∈ Ico J (2 * J + 2), c i ≤ ∑ i ∈ Ico J (2 * J + 2), c J :=
            Finset.sum_le_sum fun i hi => hmono i (Finset.mem_Ico.mp hi).1
        _ = (J + 2) * c J := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
            congr 1
            rw [show 2 * J + 2 - J = J + 2 by omega]
            push_cast
            ring
        _ ≤ (J + 2) * (4 * n * (1 / P) + 8 * A * P) := by
            gcongr
            rw [← hhalf]
            exact hci J
    linarith
  have hJP : ((J : ℝ) + 3) ^ 2 ≤ 4 * P := by
    rw [hP_def]
    exact_mod_cast sq_add_three_le_four_mul_two_pow hJ4
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have hbound : 8 * A * P + (J + 2) * (4 * n * (1 / P) + 8 * A * P) ≤ 112 * n := by
    have hAP : A * P ^ 2 ≤ A * n := mul_le_mul_of_nonneg_left hP2 hA0
    have hpoly : 8 * A + (J + 2) * (4 + 8 * A) ≤ 112 * P := by
      have := mul_le_mul_of_nonneg_right hA (by positivity : (0 : ℝ) ≤ J + 3)
      nlinarith
    have key : (8 * A * P + (J + 2) * (4 * n * (1 / P) + 8 * A * P)) * P ≤ 112 * n * P := by
      calc (8 * A * P + (J + 2) * (4 * n * (1 / P) + 8 * A * P)) * P
          = 8 * (A * P ^ 2) + (J + 2) * (4 * n + 8 * (A * P ^ 2)) := by
            field_simp
        _ ≤ 8 * (A * n) + (J + 2) * (4 * n + 8 * (A * n)) := by gcongr
        _ = n * (8 * A + (J + 2) * (4 + 8 * A)) := by ring
        _ ≤ n * (112 * P) := by gcongr
        _ = 112 * n * P := by ring
    exact le_of_mul_le_mul_right key hP
  have hl2 := Real.log_two_lt_d9
  have hl2' : 0 ≤ log 2 := Real.log_nonneg (by norm_num)
  calc ∑ j, log (1 / max (d j) (1 / n)) ≤ log 2 * ∑ i ∈ range (2 * J + 2), c i := hlayer
    _ ≤ log 2 * (120 * n) := by
        apply mul_le_mul_of_nonneg_left _ hl2'
        linarith
    _ ≤ 84 * n := by nlinarith

/-! ### The explicit bound -/

/-- The numerical constant: `π² (log π + 84) ≤ 1590`. -/
theorem pi_sq_mul_log_pi_add_le : π ^ 2 * (log π + 84) ≤ 1590 := by
  have hπ := Real.pi_lt_d2
  have hlogπ : log π ≤ π - 1 := Real.log_le_sub_one_of_pos pi_pos
  have h1 : π ^ 2 ≤ 3.15 ^ 2 := by nlinarith [pi_pos]
  have h2 : log π + 84 ≤ 3.15 - 1 + 84 := by linarith
  calc π ^ 2 * (log π + 84) ≤ 3.15 ^ 2 * (3.15 - 1 + 84) :=
        mul_le_mul h1 h2 (by linarith [Real.log_nonneg (by linarith [Real.pi_gt_three] : 1 ≤ π)])
          (by norm_num)
    _ ≤ 1590 := by norm_num

/-- Blueprint (6.1): `n(2 - I) ≤ 807` for every `n` and every node set. -/
theorem mul_two_sub_lagrangeIntegral_le {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ nodeSets n) :
    (n : ℝ) * (2 - lagrangeIntegral x) ≤ 807 := by
  have hI0 := lagrangeIntegral_nonneg x
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rcases Nat.lt_or_ge n 256 with hsmall | hn
  · have : (n : ℝ) ≤ 255 := by exact_mod_cast (by omega : n ≤ 255)
    nlinarith
  by_cases hI : 2 < lagrangeIntegral x
  · nlinarith
  rw [not_lt] at hI
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hrep := two_mul_sq_mul_two_sub_le hx
  -- the kernel bound, with `log(π/y) = log π + log(1/y)`
  have hB : ∀ j, kernelExcess m (arccos (x j)) ≤ 22 + π ^ 2 * (log π +
      log (1 / max (min (arccos (x j)) (π - arccos (x j))) (1 / ((m : ℝ) + 1)))) := by
    intro j
    have h := kernelExcess_le m (arccos_nonneg (x j)) (arccos_le_pi (x j))
    have hy : 0 < max (min (arccos (x j)) (π - arccos (x j))) (1 / ((m : ℝ) + 1)) :=
      lt_of_lt_of_le (by positivity) (le_max_right _ _)
    rwa [div_eq_mul_one_div π, Real.log_mul pi_ne_zero (one_div_ne_zero hy.ne')] at h
  -- the endpoint counts
  have hM := two_mul_abs_sin_mul_prod_le (by omega) hx hI
  have hM1 : (1 : ℝ) ≤ 32 * ((m + 1 : ℕ) : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ this)
  have hcount := fun t (ht0 : 0 < t) (ht1 : t ≤ 1) => card_endpoint_le hx.2 hM1 hM ht0 ht1
  have havg := sum_log_one_div_max_le hn (fun j => min (arccos (x j)) (π - arccos (x j)))
    (Real.log_nonneg hM1) (log_thirtyTwo_mul_sq_le (m + 1)) hcount
  push_cast at havg
  -- combine
  have hsumB : ∑ j, kernelExcess m (arccos (x j)) ≤
      22 * ((m : ℝ) + 1) + π ^ 2 * (((m : ℝ) + 1) * log π + 84 * ((m : ℝ) + 1)) := by
    calc ∑ j, kernelExcess m (arccos (x j))
        ≤ ∑ j, (22 + π ^ 2 * (log π +
            log (1 / max (min (arccos (x j)) (π - arccos (x j))) (1 / ((m : ℝ) + 1))))) :=
          Finset.sum_le_sum fun j _ => hB j
      _ = 22 * ((m : ℝ) + 1) + π ^ 2 * (((m : ℝ) + 1) * log π +
            ∑ j, log (1 / max (min (arccos (x j)) (π - arccos (x j))) (1 / ((m : ℝ) + 1)))) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
          simp
          ring
      _ ≤ 22 * ((m : ℝ) + 1) + π ^ 2 * (((m : ℝ) + 1) * log π + 84 * ((m : ℝ) + 1)) := by
          gcongr
  have hconst := pi_sq_mul_log_pi_add_le
  set n : ℝ := (m : ℝ) + 1 with hn_def
  have hnpos : 0 < n := by positivity
  have key : 2 * n * (n * (2 - lagrangeIntegral x)) ≤ 2 * n * 807 := by
    have e : 2 * n * (n * (2 - lagrangeIntegral x)) = 2 * n ^ 2 * (2 - lagrangeIntegral x) := by
      ring
    rw [e]
    calc 2 * n ^ 2 * (2 - lagrangeIntegral x) ≤ 2 * n + ∑ j, kernelExcess m (arccos (x j)) :=
          hrep
      _ ≤ 2 * n + (22 * n + π ^ 2 * (n * log π + 84 * n)) := by linarith
      _ = n * (24 + π ^ 2 * (log π + 84)) := by ring
      _ ≤ n * (24 + 1590) := by gcongr
      _ = 2 * n * 807 := by ring
  push_cast
  exact le_of_mul_le_mul_left key (by positivity)

/-- The explicit lower bound `I ≥ 2 - 807/n` for every node set of size `n ≥ 1`. -/
theorem two_sub_div_le_lagrangeIntegral {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ}
    (hx : x ∈ nodeSets n) :
    2 - 807 / (n : ℝ) ≤ lagrangeIntegral x := by
  have h := mul_two_sub_lagrangeIntegral_le hx
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [sub_le_comm, le_div_iff₀ hn', mul_comm]
  exact h

/-- The explicit lower bound for the minimum: `minI n ≥ 2 - 807/n` for `n ≥ 1`. -/
theorem two_sub_div_le_minI {n : ℕ} (hn : 1 ≤ n) : 2 - 807 / (n : ℝ) ≤ minI n := by
  apply le_csInf ((nodeSets_nonempty n).image _)
  rintro _ ⟨x, hx, rfl⟩
  exact two_sub_div_le_lagrangeIntegral hn hx

end Erdos1131
