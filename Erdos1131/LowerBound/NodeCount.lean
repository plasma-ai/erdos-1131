module

public import Erdos1131.LowerBound.PowerSums
public import Erdos1131.LowerBound.Reproduction
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# Endpoint counts for node sets with `I ≤ 2` (blueprint §6.1)

If `I ≤ 2`, interpolating `T_{n-1}` gives a node `x_i` with `|w'(x_i)| ≤ n 2^{2-n}`
(`exists_abs_prod_sub_le`), and the sine reproduction bounds `|sin φ · l_i(cos φ)|`
(`pi_mul_abs_sin_mul_eval_cos_le`). Together they bound the node polynomial on the circle,
`2|sin u| ∏_j 2|cos u - x_j| ≤ 32n²` (`two_mul_abs_sin_mul_prod_le`). This is the bound of
`lower_bound.md`, Lemma 4.1, with the factor `|sin u|` that the circle polynomial of `PowerSums`
carries.

The power sum bound then controls the Poisson sums of the nodes, and so the number of nodes
near each endpoint: for `0 < t ≤ 1`,

    #{j : min(φ_j, π - φ_j) ≤ t} ≤ 4nt + 8 log(32n²)/t     (`card_endpoint_le`),

the blueprint's (11) with slightly different constants.
-/

@[expose] public section

open Real Finset Polynomial

namespace Erdos1131

/-! ### A node with a small derivative of the node polynomial -/

/-- Interpolating `T_{n-1}`: some node has `|∏_{j ≠ i} (x_i - x_j)| ≤ n / 2^{n-2}`. -/
theorem exists_abs_prod_sub_le {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ} (hx : x ∈ nodeSets n) :
    ∃ i, |∏ j ∈ Finset.univ.erase i, (x i - x j)| ≤ n / 2 ^ (n - 2) := by
  set P : ℝ[X] := Chebyshev.T ℝ ((n - 1 : ℕ) : ℤ)
  have hdeg : (Finset.univ : Finset (Fin n)).card = P.degree + 1 := by
    rw [Finset.card_univ, Fintype.card_fin, Chebyshev.degree_T, Int.natAbs_natCast]
    exact_mod_cast (by omega : n = n - 1 + 1)
  have hlead := Lagrange.leadingCoeff_eq_sum (s := Finset.univ) (v := x) hx.1.injOn hdeg
  rw [Chebyshev.leadingCoeff_T, Int.natAbs_natCast, show n - 1 - 1 = n - 2 by omega] at hlead
  have hprod : ∀ i, ∏ j ∈ Finset.univ.erase i, (x i - x j) ≠ 0 := fun i =>
    Finset.prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hj) (hx.1 h).symm
  have hsum : (2 : ℝ) ^ (n - 2) ≤ ∑ i, 1 / |∏ j ∈ Finset.univ.erase i, (x i - x j)| := by
    calc (2 : ℝ) ^ (n - 2) = |∑ i, P.eval (x i) / ∏ j ∈ Finset.univ.erase i, (x i - x j)| := by
          rw [← hlead, abs_of_pos (by positivity)]
      _ ≤ ∑ i, |P.eval (x i) / ∏ j ∈ Finset.univ.erase i, (x i - x j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, 1 / |∏ j ∈ Finset.univ.erase i, (x i - x j)| := by
          apply Finset.sum_le_sum
          intro i _
          rw [abs_div]
          apply div_le_div_of_nonneg_right _ (abs_nonneg _)
          exact Chebyshev.abs_eval_T_real_le_one _ (abs_le.mpr (hx.2 i))
  have hn0 : (0 : ℝ) < n := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  obtain ⟨i, _, hi⟩ := Finset.exists_le_of_sum_le
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
    (f := fun _ => (2 : ℝ) ^ (n - 2) / n)
    (g := fun i => 1 / |∏ j ∈ Finset.univ.erase i, (x i - x j)|) (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_div_cancel₀ _ hn0.ne']
      exact hsum)
  refine ⟨i, ?_⟩
  have hpos : 0 < |∏ j ∈ Finset.univ.erase i, (x i - x j)| := abs_pos.mpr (hprod i)
  rw [div_le_div_iff₀ hn0 hpos, one_mul] at hi
  rw [le_div_iff₀ (by positivity)]
  linarith

/-! ### The sine reproduction bound on a polynomial -/

/-- The sine reproduction gives `π |sin φ p(cos φ)| ≤ (‖p‖² + 2π(m + 1))/2` for `deg p ≤ m`. -/
theorem pi_mul_abs_sin_mul_eval_cos_le {m : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ m) (φ : ℝ) :
    π * |sin φ * p.eval (cos φ)| ≤
      (angleSqNorm (fun θ => p.eval (cos θ)) + 2 * π * (m + 1)) / 2 := by
  have hf : Continuous fun θ => p.eval (cos θ) := by fun_prop
  have hK := continuous_sinKernel (m + 1) φ
  have hKn := angleSqNorm_sinKernel_le (m + 1) φ
  have hinner := integral_eval_cos_mul_sinKernel hp φ
  have h1 := integral_sq_sub_mul_sin hf hK 1
  have h2 := integral_sq_sub_mul_sin hf
    (show Continuous fun θ => -sinKernel (m + 1) θ φ from hK.neg) 1
  have hneg : angleSqNorm (fun θ => -sinKernel (m + 1) θ φ) =
      angleSqNorm (sinKernel (m + 1) · φ) := by
    simp only [angleSqNorm, neg_sq]
  have hinner' : ∫ θ in (0 : ℝ)..π, p.eval (cos θ) * -sinKernel (m + 1) θ φ * sin θ =
      -(π * sin φ * p.eval (cos φ)) := by
    rw [← hinner, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro θ _
    simp only
    ring
  rw [hinner] at h1
  rw [hinner', hneg] at h2
  have hn1 : 0 ≤ ∫ θ in (0 : ℝ)..π, (1 * p.eval (cos θ) - sinKernel (m + 1) θ φ) ^ 2 * sin θ :=
    intervalIntegral.integral_nonneg pi_pos.le fun θ hθ =>
      mul_nonneg (sq_nonneg _) (sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
  have hn2 : 0 ≤ ∫ θ in (0 : ℝ)..π, (1 * p.eval (cos θ) - -sinKernel (m + 1) θ φ) ^ 2 * sin θ :=
    intervalIntegral.integral_nonneg pi_pos.le fun θ hθ =>
      mul_nonneg (sq_nonneg _) (sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
  rw [h1] at hn1
  rw [h2] at hn2
  have hnorm : angleSqNorm (sinKernel (m + 1) · φ) ≤ 2 * π * (m + 1) := by
    have := hKn
    push_cast at this
    linarith
  have key : |π * (sin φ * p.eval (cos φ))| ≤
      (angleSqNorm (fun θ => p.eval (cos θ)) + 2 * π * (m + 1)) / 2 := by
    rw [abs_le]
    constructor <;> linarith
  rwa [abs_mul, abs_of_pos pi_pos] at key

theorem angleSqNorm_nonneg (f : ℝ → ℝ) : 0 ≤ angleSqNorm f :=
  intervalIntegral.integral_nonneg pi_pos.le fun _ hθ =>
    mul_nonneg (sq_nonneg _) (sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)

/-! ### The node polynomial on the circle -/

/-- `l_i(y) ∏_{j ≠ i} (x_i - x_j) = ∏_{j ≠ i} (y - x_j)`. -/
theorem eval_basis_mul_prod {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x) (i : Fin n)
    (y : ℝ) :
    (Lagrange.basis Finset.univ x i).eval y * ∏ j ∈ Finset.univ.erase i, (x i - x j) =
      ∏ j ∈ Finset.univ.erase i, (y - x j) := by
  rw [Lagrange.basis, eval_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hne : x i - x j ≠ 0 :=
    sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hj) (hx h).symm
  simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X]
  field_simp

/-- `lower_bound.md`, Lemma 4.1, with the factor `|sin u|`: if `I ≤ 2`, then
`2|sin u| ∏_j 2|cos u - x_j| ≤ 32n²` for every `u`. -/
theorem two_mul_abs_sin_mul_prod_le {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ} (hx : x ∈ nodeSets n)
    (hI : lagrangeIntegral x ≤ 2) (u : ℝ) :
    2 * |sin u| * ∏ j, (2 * |cos u - x j|) ≤ 32 * (n : ℝ) ^ 2 := by
  obtain ⟨i, hi⟩ := exists_abs_prod_sub_le hn hx
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set l := Lagrange.basis Finset.univ x i with hl
  have hdeg : l.natDegree ≤ m := by
    rw [hl, Lagrange.natDegree_basis hx.1.injOn (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin]
    omega
  have hnorm : angleSqNorm (fun θ => l.eval (cos θ)) ≤ 2 := by
    refine le_trans ?_ hI
    rw [lagrangeIntegral_eq_sum_angleSqNorm x]
    exact Finset.single_le_sum
      (f := fun j => angleSqNorm fun θ => (Lagrange.basis Finset.univ x j).eval (cos θ))
      (fun j _ => angleSqNorm_nonneg _) (Finset.mem_univ i)
  have hsl : |sin u * l.eval (cos u)| ≤ m + 2 := by
    have h := pi_mul_abs_sin_mul_eval_cos_le hdeg u
    have h' : π * |sin u * l.eval (cos u)| ≤ π * (m + 2) := by
      have : 1 ≤ π := by linarith [Real.pi_gt_three]
      nlinarith
    exact le_of_mul_le_mul_left h' pi_pos
  have hxi : |cos u - x i| ≤ 2 := by
    rw [abs_le]
    have := (hx.2 i).1
    have := (hx.2 i).2
    constructor <;> linarith [neg_one_le_cos u, cos_le_one u]
  have hm : 1 ≤ m := by omega
  have hb : (2 : ℝ) ^ (m + 1) * |∏ j ∈ Finset.univ.erase i, (x i - x j)| ≤ 4 * (m + 1) := by
    have h2 : (2 : ℝ) ^ (m + 1) = 4 * 2 ^ (m + 1 - 2) := by
      rw [show m + 1 = (m + 1 - 2) + 2 by omega, pow_add]
      norm_num
      ring
    rw [h2]
    have hpos : (0 : ℝ) < 2 ^ (m + 1 - 2) := by positivity
    calc 4 * 2 ^ (m + 1 - 2) * |∏ j ∈ Finset.univ.erase i, (x i - x j)|
        ≤ 4 * 2 ^ (m + 1 - 2) * (((m + 1 : ℕ) : ℝ) / 2 ^ (m + 1 - 2)) := by gcongr
      _ = 4 * (m + 1) := by
          field_simp
          push_cast
          ring
  have hprod : ∏ j, (2 * |cos u - x j|) = 2 ^ (m + 1) *
      (|cos u - x i| * |∏ j ∈ Finset.univ.erase i, (x i - x j)| * |l.eval (cos u)|) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Finset.mul_prod_erase Finset.univ (fun j => |cos u - x j|) (Finset.mem_univ i),
      ← Finset.abs_prod, ← eval_basis_mul_prod hx.1 i (cos u), abs_mul]
    ring
  calc 2 * |sin u| * ∏ j, (2 * |cos u - x j|)
      = 2 * |cos u - x i| * ((2 : ℝ) ^ (m + 1) * |∏ j ∈ Finset.univ.erase i, (x i - x j)|) *
          |sin u * l.eval (cos u)| := by
        rw [hprod, abs_mul (sin u)]
        ring
    _ ≤ 2 * 2 * (4 * (m + 1)) * (m + 2) := by gcongr
    _ ≤ 32 * ((m + 1 : ℕ) : ℝ) ^ 2 := by
        push_cast
        nlinarith

/-! ### Poisson sums and endpoint counts -/

/-- The Poisson series `∑_k ρ^k cos kφ = (1 - ρ cos φ)/(1 - 2ρ cos φ + ρ²)` for `0 ≤ ρ < 1`. -/
theorem hasSum_pow_mul_cos {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (φ : ℝ) :
    HasSum (fun k : ℕ => ρ ^ k * cos (k * φ))
      ((1 - ρ * cos φ) / (1 - 2 * ρ * cos φ + ρ ^ 2)) := by
  set w : ℂ := (ρ : ℂ) * Complex.exp (φ * Complex.I) with hw
  have hnorm : ‖w‖ = ρ := by
    rw [hw, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hρ0]
  have h := hasSum_geometric_of_norm_lt_one (ξ := w) (by rw [hnorm]; exact hρ1)
  have hre := Complex.reCLM.hasSum h
  simp only [Complex.reCLM_apply] at hre
  have hterm : ∀ k : ℕ, (w ^ k).re = ρ ^ k * cos (k * φ) := by
    intro k
    rw [hw, mul_pow, ← Complex.exp_nat_mul, ← Complex.ofReal_pow, Complex.re_ofReal_mul,
      show (k : ℂ) * (φ * Complex.I) = ((k * φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  simp_rw [hterm] at hre
  convert hre using 1
  rw [Complex.inv_re, Complex.normSq_apply]
  simp only [hw, Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I_re, Complex.sub_im, Complex.one_im, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_im]
  congr 1
  linear_combination (-ρ ^ 2) * sin_sq_add_cos_sq φ

/-- The Poisson sum over the nodes:
`∑_j (1 - ρ²)/(1 - 2ρ x_j + ρ²) ≤ n + 2 log M · ρ/(1 - ρ)²`. -/
theorem sum_poisson_le {n : ℕ} {x : Fin n → ℝ} (hx : ∀ j, x j ∈ Set.Icc (-1 : ℝ) 1) {M : ℝ}
    (H : ∀ u : ℝ, 2 * |sin u| * ∏ j, (2 * |cos u - x j|) ≤ M) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) :
    ∑ j, (1 - ρ ^ 2) / (1 - 2 * ρ * x j + ρ ^ 2) ≤ n + 2 * log M * (ρ / (1 - ρ) ^ 2) := by
  have hcos : ∀ j, cos (arccos (x j)) = x j := fun j => cos_arccos (hx j).1 (hx j).2
  have hD : ∀ j, 0 < 1 - 2 * ρ * x j + ρ ^ 2 := fun j => by
    have := one_sub_two_mul_cos_add_sq_pos hρ0 hρ1 (arccos (x j))
    rwa [hcos] at this
  have hsum : HasSum (fun k : ℕ => ∑ j, ρ ^ k * cos (k * arccos (x j)))
      (∑ j, (1 - ρ * x j) / (1 - 2 * ρ * x j + ρ ^ 2)) := by
    apply hasSum_sum
    intro j _
    have := hasSum_pow_mul_cos hρ0 hρ1 (arccos (x j))
    rwa [hcos] at this
  have hcmp : HasSum (fun k : ℕ => (if k = 0 then (n : ℝ) else 0) + log M * (k * ρ ^ k))
      (n + log M * (ρ / (1 - ρ) ^ 2)) :=
    (hasSum_ite_eq 0 (n : ℝ)).add ((hasSum_coe_mul_geometric_of_norm_lt_one
      (by rw [Real.norm_eq_abs, abs_of_nonneg hρ0]; exact hρ1)).mul_left (log M))
  have hle : ∑ j, (1 - ρ * x j) / (1 - 2 * ρ * x j + ρ ^ 2) ≤
      n + log M * (ρ / (1 - ρ) ^ 2) := by
    refine hasSum_le (fun k => ?_) hsum hcmp
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have h := sum_cos_le_mul_log hx H hk
      have hk0 : k ≠ 0 := by omega
      simp only [hk0, ↓reduceIte, zero_add]
      rw [← Finset.mul_sum]
      calc ρ ^ k * ∑ j, cos (k * arccos (x j)) ≤ ρ ^ k * (k * log M) :=
            mul_le_mul_of_nonneg_left h (pow_nonneg hρ0 k)
        _ = log M * (k * ρ ^ k) := by ring
  have hrw : ∑ j, (1 - ρ ^ 2) / (1 - 2 * ρ * x j + ρ ^ 2) =
      2 * (∑ j, (1 - ρ * x j) / (1 - 2 * ρ * x j + ρ ^ 2)) - (n : ℝ) := by
    have hj : ∀ j, (1 - ρ ^ 2) / (1 - 2 * ρ * x j + ρ ^ 2) =
        2 * ((1 - ρ * x j) / (1 - 2 * ρ * x j + ρ ^ 2)) - 1 := by
      intro j
      rw [eq_sub_iff_add_eq, div_add_one (hD j).ne', mul_div_assoc']
      congr 1
      ring
    rw [Finset.sum_congr rfl fun j _ => hj j, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp
  rw [hrw]
  linarith

/-- The count near `x = 1`: `#{j : cos t ≤ x_j} ≤ 2nt + 4 log M / t` for `0 < t ≤ 1`. -/
theorem card_cos_le_le {n : ℕ} {x : Fin n → ℝ} (hx : ∀ j, x j ∈ Set.Icc (-1 : ℝ) 1) {M : ℝ}
    (hM : 1 ≤ M) (H : ∀ u : ℝ, 2 * |sin u| * ∏ j, (2 * |cos u - x j|) ≤ M) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ((Finset.univ.filter fun j => cos t ≤ x j).card : ℝ) ≤ 2 * n * t + 4 * log M / t := by
  set ρ := 1 - t with hρ
  have hρ0 : 0 ≤ ρ := by linarith
  have hρ1 : ρ < 1 := by linarith
  have hP := sum_poisson_le hx H hρ0 hρ1
  have hD : ∀ j, 0 < 1 - 2 * ρ * x j + ρ ^ 2 := fun j => by
    have := (hx j).2
    nlinarith
  have hnonneg : ∀ j, 0 ≤ (1 - ρ ^ 2) / (1 - 2 * ρ * x j + ρ ^ 2) :=
    fun j => div_nonneg (by nlinarith) (hD j).le
  have hbig : ∀ j, cos t ≤ x j → 1 / (2 * t) ≤ (1 - ρ ^ 2) / (1 - 2 * ρ * x j + ρ ^ 2) := by
    intro j hj
    have hc := one_sub_sq_div_two_le_cos (x := t)
    have hx1 := (hx j).2
    rw [div_le_div_iff₀ (by positivity) (hD j)]
    have h1 : ρ * (1 - x j) ≤ 1 - x j := by nlinarith
    have h2 : 2 * t ^ 2 ≤ t * (2 - t) * (2 * t) := by nlinarith
    nlinarith
  have hlog : 0 ≤ log M := Real.log_nonneg hM
  have hρt : ρ / (1 - ρ) ^ 2 ≤ 1 / t ^ 2 := by
    rw [show 1 - ρ = t by ring]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  set F := Finset.univ.filter fun j => cos t ≤ x j
  calc (F.card : ℝ) = 2 * t * ∑ j ∈ F, 1 / (2 * t) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        field_simp
    _ ≤ 2 * t * ∑ j ∈ F, (1 - ρ ^ 2) / (1 - 2 * ρ * x j + ρ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j hj => hbig j (Finset.mem_filter.mp hj).2) (by positivity)
    _ ≤ 2 * t * ∑ j, (1 - ρ ^ 2) / (1 - 2 * ρ * x j + ρ ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) fun j _ _ => hnonneg j) (by positivity)
    _ ≤ 2 * t * (n + 2 * log M * (1 / t ^ 2)) :=
        mul_le_mul_of_nonneg_left (hP.trans (by gcongr)) (by positivity)
    _ = 2 * n * t + 4 * log M / t := by
        field_simp
        ring

/-- Blueprint (11): the number of nodes `x_j = cos φ_j` within angle `t` of an endpoint is at
most `4nt + 8 log M / t`. -/
theorem card_endpoint_le {n : ℕ} {x : Fin n → ℝ} (hx : ∀ j, x j ∈ Set.Icc (-1 : ℝ) 1) {M : ℝ}
    (hM : 1 ≤ M) (H : ∀ u : ℝ, 2 * |sin u| * ∏ j, (2 * |cos u - x j|) ≤ M) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ((Finset.univ.filter fun j => min (arccos (x j)) (π - arccos (x j)) ≤ t).card : ℝ) ≤
      4 * n * t + 8 * log M / t := by
  have hx' : ∀ j, -x j ∈ Set.Icc (-1 : ℝ) 1 := fun j =>
    ⟨by linarith [(hx j).2], by linarith [(hx j).1]⟩
  have H' : ∀ u : ℝ, 2 * |sin u| * ∏ j, (2 * |cos u - -x j|) ≤ M := by
    intro u
    have h := H (π - u)
    rw [sin_pi_sub, cos_pi_sub] at h
    have e : ∏ j, (2 * |cos u - -x j|) = ∏ j, (2 * |-cos u - x j|) :=
      Finset.prod_congr rfl fun j _ => by rw [show -cos u - x j = -(cos u - -x j) by ring, abs_neg]
    rw [e]
    exact h
  have h1 := card_cos_le_le hx hM H ht0 ht1
  have h2 := card_cos_le_le hx' hM H' ht0 ht1
  have htπ : t ≤ π := by linarith [Real.pi_gt_three]
  have hsub : (Finset.univ.filter fun j => min (arccos (x j)) (π - arccos (x j)) ≤ t) ⊆
      (Finset.univ.filter fun j => cos t ≤ x j) ∪ (Finset.univ.filter fun j => cos t ≤ -x j) := by
    intro j hj
    rw [Finset.mem_filter] at hj
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    have hc := cos_arccos (hx j).1 (hx j).2
    have h0 := arccos_nonneg (x j)
    have hπ := arccos_le_pi (x j)
    rcases min_le_iff.mp hj.2 with h | h
    · left
      refine ⟨Finset.mem_univ j, ?_⟩
      rw [← hc]
      exact cos_le_cos_of_nonneg_of_le_pi h0 htπ h
    · right
      refine ⟨Finset.mem_univ j, ?_⟩
      have := cos_le_cos_of_nonneg_of_le_pi (by linarith) hπ (by linarith : π - t ≤ arccos (x j))
      rw [hc, cos_pi_sub] at this
      linarith
  calc ((Finset.univ.filter fun j => min (arccos (x j)) (π - arccos (x j)) ≤ t).card : ℝ)
      ≤ ((Finset.univ.filter fun j => cos t ≤ x j) ∪
          (Finset.univ.filter fun j => cos t ≤ -x j)).card := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ (Finset.univ.filter fun j => cos t ≤ x j).card +
          (Finset.univ.filter fun j => cos t ≤ -x j).card := by
        exact_mod_cast Finset.card_union_le _ _
    _ ≤ 4 * n * t + 8 * log M / t := (add_le_add h1 h2).trans (le_of_eq (by ring))

end Erdos1131
