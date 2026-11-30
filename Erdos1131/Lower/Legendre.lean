module

public import Erdos1131.Upper.Liouville
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Legendre and Christoffel asymptotics (lower bound, §8)

The Legendre polynomials are the symmetric Jacobi polynomials with `a = 0`, `P_j = P_j^{(0,0)}`,
normalized by `P_j(1) = 1`; `φ_j = √(j + 1/2) P_j` is orthonormal on `[-1, 1]`. With
`N_j = j + 1/2`, `Φ_j(θ) = N_j θ - π/4` and `u_j(θ) = √(N_j sin θ) P_j(cos θ)`, the Legendre
equation becomes `u_j'' + (N_j² + 1/(4 sin² θ)) u_j = 0` (8.1). The midpoint data (Lemma 8.1),
Sonin energy, and rotation by the free phase give the first-order asymptotic for every degree
(Proposition 8.2). A corrected energy gives Lemma 8.3. The Christoffel function
`λ_n(x) = 1/K_{n-1}(x, x)` then satisfies

    λ_n(cos θ) = π sin θ / n + O(n⁻²)                              uniformly,   (L1)
    λ_n(cos θ) = π sin θ / n + π cos 2nθ / (2n²) + O(n⁻³)          on compacts, (L2)

and the top normalized Legendre polynomials have the modulated asymptotic (T2).
-/

@[expose] public section

open Filter Finset Polynomial Real Set
open scoped Topology

namespace Erdos1131

/-- The Legendre polynomial `P_j = P_j^{(0,0)}`. -/
noncomputable def legendre (j : ℕ) : ℝ[X] :=
  jacobi 0 j

/-- The orthonormal Legendre polynomial `φ_j = √(j + 1/2) P_j`. -/
noncomputable def legendreNormed (j : ℕ) : ℝ[X] :=
  C √((j : ℝ) + 1 / 2) * legendre j

/-- The reproducing kernel `K_{n-1}(x, y) = ∑_{j < n} φ_j(x) φ_j(y)` of the polynomials of degree
less than `n`. -/
noncomputable def christoffelKernel (n : ℕ) (x y : ℝ) : ℝ :=
  ∑ j ∈ range n, (legendreNormed j).eval x * (legendreNormed j).eval y

/-- The Christoffel function `λ_n(x) = 1 / K_{n-1}(x, x)`. -/
noncomputable def christoffel (n : ℕ) (x : ℝ) : ℝ :=
  (christoffelKernel n x x)⁻¹

/-- `N_j = j + 1/2`. -/
noncomputable def legendreN (j : ℕ) : ℝ :=
  j + 1 / 2

/-- The Liouville form `u_j(θ) = √(N_j sin θ) P_j(cos θ)`. -/
noncomputable def legendreU (j : ℕ) (θ : ℝ) : ℝ :=
  √(legendreN j * sin θ) * (legendre j).eval (cos θ)

/-- The phase `Φ_j(θ) = N_j θ - π/4`. -/
noncomputable def legendrePhase (j : ℕ) (θ : ℝ) : ℝ :=
  legendreN j * θ - π / 4

/-- `g_b = C(2b, b) 4^{-b} = Γ(b + 1/2) / (√π Γ(b + 1))`. -/
noncomputable def centralBinomRatio (b : ℕ) : ℝ :=
  (Nat.centralBinom b : ℝ) / 4 ^ b

/-! ### Elementary Legendre facts ([E10]) -/

/-- `P_j(1) = 1`. -/
theorem legendre_eval_one (j : ℕ) : (legendre j).eval 1 = 1 := by
  simp [legendre, jacobi_eval_one, Ring.choose_natCast]

private theorem legendre_abs_jacobi_eval_le {a : ℝ} (ha : 0 ≤ a) (j : ℕ) {x : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) : |(jacobi a j).eval x| ≤ |(jacobi a j).eval 1| := by
  cases j with
  | zero => simp
  | succ j =>
    let p := jacobi a (j + 1)
    let c : ℝ := ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) + 2 * a + 1)
    let E : ℝ[X] := C c * p ^ 2 + (1 - X ^ 2) * p.derivative ^ 2
    have hc : 0 < c := by dsimp [c]; positivity
    have hE (t : ℝ) : E.derivative.eval t = (4 * a + 2) * t * p.derivative.eval t ^ 2 := by
      have hp := congrArg (eval t) (jacobi_differential_eq a (j + 1))
      change ((1 - X ^ 2) * p.derivative.derivative - C (2 * (a + 1)) * X * p.derivative +
        C c * p).eval t = (0 : ℝ[X]).eval t at hp
      simp only [eval_add, eval_sub, eval_mul, eval_one, eval_pow, eval_X, eval_C, eval_zero] at hp
      simp only [E, derivative_add, derivative_C, derivative_sq, derivative_mul,
        derivative_sub, derivative_one, derivative_X, eval_add, eval_sub, eval_mul, eval_pow,
        eval_X, eval_one, eval_C, eval_zero]
      linear_combination (2 * p.derivative.eval t) * hp
    have hmono : MonotoneOn (fun t : ℝ => E.eval t) (Icc 0 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1) E.continuous.continuousOn
        (fun t _ => (E.hasDerivAt t).differentiableAt.differentiableWithinAt)
      intro t ht
      rw [(E.hasDerivAt t).deriv, hE]
      have ht0 : 0 ≤ t := (interior_subset ht : t ∈ Icc (0 : ℝ) 1).1
      positivity
    have hbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : |p.eval t| ≤ |p.eval 1| := by
      have h := hmono ht (right_mem_Icc.mpr zero_le_one) ht.2
      simp only [E, eval_add, eval_mul, eval_C, eval_pow, eval_sub, eval_one, eval_X,
        one_pow, sub_self, zero_mul, add_zero] at h
      have ht2 : 0 ≤ 1 - t ^ 2 := by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
      apply sq_le_sq.mp
      apply le_of_mul_le_mul_left _ hc
      linarith [mul_nonneg ht2 (sq_nonneg (p.derivative.eval t))]
    change |p.eval x| ≤ |p.eval 1|
    by_cases hx0 : 0 ≤ x
    · exact hbound x ⟨hx0, hx.2⟩
    · have hx' : -x ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hx.1]⟩
      simpa only [p, jacobi_eval_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        using hbound (-x) hx'

/-- `|P_j| ≤ 1` on `[-1, 1]` (Szegő (7.21.1)), the case `a = 0` of `abs_jacobi_eval_le`. -/
theorem abs_legendre_eval_le_one (j : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |(legendre j).eval x| ≤ 1 := by
  have h : |(legendre j).eval x| ≤ |(legendre j).eval 1| :=
    legendre_abs_jacobi_eval_le (a := 0) le_rfl j hx
  simpa [legendre_eval_one] using h

/-- Orthonormality: `∫_{-1}^{1} φ_j φ_k = δ_{jk}`. -/
theorem integral_legendreNormed_mul (j k : ℕ) :
    ∫ x in (-1 : ℝ)..1, (legendreNormed j).eval x * (legendreNormed k).eval x =
      if j = k then 1 else 0 := by
  have hfactor :
      (∫ x in (-1 : ℝ)..1, (legendreNormed j).eval x * (legendreNormed k).eval x) =
        (√((j : ℝ) + 1 / 2) * √((k : ℝ) + 1 / 2)) *
          ∫ x in (-1 : ℝ)..1, (legendre j).eval x * (legendre k).eval x := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [legendreNormed, eval_mul, eval_C]
    ring
  rw [hfactor]
  rcases lt_trichotomy j k with h | rfl | h
  · have horth : (∫ x in (-1 : ℝ)..1, (legendre j).eval x * (legendre k).eval x) = 0 := by
      simpa [legendre, mul_comm] using jacobi_pairwise_orthogonal 0 (by norm_num) k j h
    simp [horth, h.ne]
  · rw [ite_eq_left rfl, ← pow_two, Real.sq_sqrt (by positivity)]
    simp only [← pow_two, legendre]
    have hnorm : jacobiNorm 0 j = 2 / (2 * (j : ℝ) + 1) := by
      rw [jacobiNorm_eq_gamma 0 j (by norm_num) (by positivity)]
      simp only [mul_zero, zero_add, add_zero, Real.rpow_one, Real.Gamma_nat_eq_factorial]
      field_simp
    have hintegral : (∫ x in (-1 : ℝ)..1, (jacobi 0 j).eval x ^ 2) = jacobiNorm 0 j := by
      simp [jacobiNorm]
    rw [hintegral, hnorm]
    field_simp
  · have horth : (∫ x in (-1 : ℝ)..1, (legendre j).eval x * (legendre k).eval x) = 0 := by
      simpa [legendre] using jacobi_pairwise_orthogonal 0 (by norm_num) j k h
    simp [horth, h.ne']

/-- The reproducing property `∫_{-1}^{1} p(x) K_{n-1}(x, y) dx = p(y)` for `deg p < n`. -/
theorem integral_mul_christoffelKernel {n : ℕ} {p : ℝ[X]} (hp : p.natDegree < n) (y : ℝ) :
    ∫ x in (-1 : ℝ)..1, p.eval x * christoffelKernel n x y = p.eval y := by
  let S : Polynomial.Sequence ℝ :=
    { elems' := legendreNormed
      degree_eq' := fun j => by
        rw [legendreNormed, degree_C_mul (Real.sqrt_ne_zero'.mpr (by positivity)),
          legendre, degree_eq_natDegree (jacobi_ne_zero 0 j (by norm_num)),
          natDegree_jacobi 0 j (by norm_num)] }
  have hspan : Submodule.span ℝ (S '' Set.Iio n) = Polynomial.degreeLT ℝ n :=
    S.span_degreeLT (fun j _ => isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (S.ne_zero j)))
  have hp' : p ∈ Submodule.span ℝ (S '' Set.Iio n) := by
    rw [hspan, Polynomial.mem_degreeLT]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast hp)
  have hcont (q : ℝ[X]) : Continuous (fun x : ℝ => q.eval x * christoffelKernel n x y) := by
    unfold christoffelKernel
    exact q.continuous.mul (continuous_finsetSum _ fun i _ =>
      (legendreNormed i).continuous.mul continuous_const)
  clear hp
  induction hp' using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨j, hj, rfl⟩ := hq
    change (∫ x in (-1 : ℝ)..1, (legendreNormed j).eval x * christoffelKernel n x y) =
      (legendreNormed j).eval y
    simp only [christoffelKernel, Finset.mul_sum]
    rw [intervalIntegral.integral_finsetSum (s := range n)
      (f := fun i x => (legendreNormed j).eval x *
        ((legendreNormed i).eval x * (legendreNormed i).eval y))
      (fun i _ => ((legendreNormed j).continuous.mul ((legendreNormed i).continuous.mul
        continuous_const)).intervalIntegrable _ _)]
    simp_rw [← mul_assoc, intervalIntegral.integral_mul_const, integral_legendreNormed_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Ne.symm hij]
    · exact fun h => (h (mem_range.mpr hj)).elim
  | zero => simp
  | add p q _ _ hp hq =>
    simp only [eval_add, add_mul, intervalIntegral.integral_add
      ((hcont p).intervalIntegrable _ _) ((hcont q).intervalIntegrable _ _), hp, hq]
  | smul c p _ hp =>
    simp only [eval_smul, smul_eq_mul, mul_assoc, intervalIntegral.integral_const_mul, hp]

private theorem legendre_derivative_lowering_eval (j : ℕ) (x : ℝ) :
    (1 - x ^ 2) * (legendre (j + 1)).derivative.eval x +
      ((j : ℝ) + 1) * x * (legendre (j + 1)).eval x = ((j : ℝ) + 1) * (legendre j).eval x := by
  have h := congrArg (eval x) (jacobi_derivative_lowering 0 (by norm_num) j)
  simpa only [legendre, eval_add, eval_sub, eval_mul, eval_one, eval_pow, eval_X, eval_C,
    add_zero] using h

private theorem legendre_derivative_succ_eval (j : ℕ) (x : ℝ) :
    (legendre j).derivative.eval x =
      x * (legendre (j + 1)).derivative.eval x - ((j : ℝ) + 1) * (legendre (j + 1)).eval x := by
  have h₁ := congrArg (fun p : ℝ[X] => p.derivative.eval x)
    (jacobi_derivative_lowering 0 (by norm_num) j)
  have h₂ := congrArg (eval x) (jacobi_differential_eq 0 (j + 1))
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_C, derivative_one,
    derivative_sq, derivative_X, eval_add, eval_sub, eval_mul, eval_one, eval_pow, eval_X,
    eval_C, eval_zero, add_zero] at h₁
  norm_num [eval_add, eval_sub, eval_mul, eval_pow, eval_C, Nat.cast_add] at h₂
  apply mul_left_cancel₀ (show (j : ℝ) + 1 ≠ 0 by positivity)
  unfold legendre
  linear_combination h₂ - h₁

/-- The values at `0` (`lower_bound.md`, proof of Lemma 8.1): `P_{2m}(0) = (-1)^m g_m`,
`P_{2m+1}(0) = 0` and `P'_{2m+1}(0) = (2m + 1)(-1)^m g_m`. -/
theorem legendre_eval_zero (m : ℕ) :
    (legendre (2 * m)).eval 0 = (-1) ^ m * centralBinomRatio m ∧
      (legendre (2 * m + 1)).eval 0 = 0 ∧
      (legendre (2 * m + 1)).derivative.eval 0 = (2 * m + 1) * (-1) ^ m * centralBinomRatio m := by
  have hcenter (j : ℕ) : (legendre (j + 1)).derivative.eval 0 = ((j : ℝ) + 1) *
      (legendre j).eval 0 := by
    simpa using legendre_derivative_lowering_eval j 0
  have heven : (legendre (2 * m)).eval 0 = (-1) ^ m * centralBinomRatio m := by
    induction m with
    | zero => simp [legendre, centralBinomRatio]
    | succ m ih =>
      have h := legendre_derivative_succ_eval (2 * m + 1) 0
      rw [hcenter] at h
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, zero_mul,
        zero_sub] at h
      rw [ih] at h
      have hratio : ((m : ℝ) + 1) * centralBinomRatio (m + 1) =
          (2 * (m : ℝ) + 1) * centralBinomRatio m / 2 := by
        have h := congrArg (fun n : ℕ => (n : ℝ)) (Nat.succ_mul_centralBinom_succ m)
        push_cast at h
        simp only [centralBinomRatio, pow_succ]
        field_simp
        linear_combination 2 * h
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, pow_succ]
      apply mul_left_cancel₀ (show (2 : ℝ) * (m + 1) ≠ 0 by positivity)
      linear_combination h + 2 * (-1 : ℝ) ^ m * hratio
  refine ⟨heven, ?_, ?_⟩
  · have h := jacobi_eval_neg 0 (2 * m + 1) 0
    rw [neg_zero, pow_succ, pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, one_mul] at h
    unfold legendre
    linarith
  · rw [hcenter, heven]
    push_cast
    ring

private theorem legendre_centralBinomRatio_pos (m : ℕ) : 0 < centralBinomRatio m := by
  unfold centralBinomRatio
  exact div_pos (by exact_mod_cast Nat.centralBinom_pos m) (by positivity)

private theorem legendre_centralBinomRatio_succ (m : ℕ) :
    centralBinomRatio (m + 1) = ((m : ℝ) + 1 / 2) / (m + 1) * centralBinomRatio m := by
  have h : ((m : ℝ) + 1) * (Nat.centralBinom (m + 1) : ℝ) =
      2 * (2 * (m : ℝ) + 1) * Nat.centralBinom m := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ m
  unfold centralBinomRatio
  rw [pow_succ]
  field_simp
  linarith

private theorem legendre_wallis_centralBinomRatio (m : ℕ) :
    Real.Wallis.W m * ((2 * (m : ℝ) + 1) * centralBinomRatio m ^ 2) = 1 := by
  induction m with
  | zero => simp [Real.Wallis.W, centralBinomRatio]
  | succ m hm =>
    rw [Real.Wallis.W_succ, legendre_centralBinomRatio_succ]
    push_cast
    convert hm using 1
    field_simp
    ring

/-- The first-order corrected square of the central binomial ratio. -/
private noncomputable def legendre_centralBinomRatioSq (m : ℕ) : ℝ :=
  π * ((m : ℝ) + 1 / 4) * centralBinomRatio m ^ 2

private theorem legendre_centralBinomRatioSq_tendsto :
    Filter.Tendsto legendre_centralBinomRatioSq Filter.atTop (𝓝 1) := by
  have hc : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hcast : Tendsto (fun m : ℕ => (4 : ℝ) * m + 2) atTop atTop :=
    Tendsto.atTop_add (hc.const_mul_atTop (by norm_num)) tendsto_const_nhds
  have hinv : Filter.Tendsto (fun m : ℕ => 1 / ((4 : ℝ) * m + 2)) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hcast
  have hWallis := (tendsto_const_nhds (x := π / 2)).div Real.Wallis.tendsto_W_nhds_pi_div_two
    (ne_of_gt pi_div_two_pos)
  have ht := hWallis.mul (hinv.const_sub 1)
  rw [div_self (ne_of_gt pi_div_two_pos), sub_zero, mul_one] at ht
  refine ht.congr fun m => ?_
  change π / 2 / Real.Wallis.W m * (1 - 1 / (4 * (m : ℝ) + 2)) =
    legendre_centralBinomRatioSq m
  have hw := legendre_wallis_centralBinomRatio m
  have hwpos := Real.Wallis.W_pos m
  have hm : centralBinomRatio m ^ 2 = 1 / (Real.Wallis.W m * (2 * (m : ℝ) + 1)) := by
    apply (eq_div_iff (by positivity : Real.Wallis.W m * (2 * (m : ℝ) + 1) ≠ 0)).2
    linear_combination hw
  rw [legendre_centralBinomRatioSq, hm]
  field_simp
  ring

private theorem legendre_centralBinomRatioSq_step (m : ℕ) :
    legendre_centralBinomRatioSq (m + 1) - legendre_centralBinomRatioSq m =
      legendre_centralBinomRatioSq m / (16 * ((m : ℝ) + 1 / 4) * (m + 1) ^ 2) := by
  rw [legendre_centralBinomRatioSq, legendre_centralBinomRatioSq,
    legendre_centralBinomRatio_succ]
  push_cast
  field_simp
  ring

private theorem legendre_centralBinomRatioSq_bounds (m : ℕ) (hm : 1 ≤ m) :
    legendre_centralBinomRatioSq m ≤ 1 ∧
      1 - legendre_centralBinomRatioSq m ≤ ((m : ℝ)⁻¹) ^ 2 := by
  have hmono : Monotone legendre_centralBinomRatioSq := by
    refine monotone_nat_of_le_succ fun k => sub_nonneg.mp ?_
    rw [legendre_centralBinomRatioSq_step]
    unfold legendre_centralBinomRatioSq
    positivity
  have hle (k : ℕ) : legendre_centralBinomRatioSq k ≤ 1 :=
    hmono.ge_of_tendsto legendre_centralBinomRatioSq_tendsto k
  -- The inverse-square correction dominates the successive increments.
  let F (k : ℕ) := legendre_centralBinomRatioSq (k + 1) + (((k + 1 : ℕ) : ℝ)⁻¹) ^ 2
  have hFmono : Antitone F := by
    refine antitone_nat_of_succ_le fun k => ?_
    let x : ℝ := (k : ℝ) + 1
    have hx : 1 ≤ x := by dsimp [x]; exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    change legendre_centralBinomRatioSq (k + 1 + 1) + (((k + 1 + 1 : ℕ) : ℝ)⁻¹) ^ 2 ≤
      legendre_centralBinomRatioSq (k + 1) + (((k + 1 : ℕ) : ℝ)⁻¹) ^ 2
    suffices legendre_centralBinomRatioSq (k + 1 + 1) -
        legendre_centralBinomRatioSq (k + 1) ≤ x⁻¹ ^ 2 - (x + 1)⁻¹ ^ 2 by
      push_cast
      dsimp [x] at this
      linarith
    rw [legendre_centralBinomRatioSq_step]
    push_cast
    change legendre_centralBinomRatioSq (k + 1) / (16 * (x + 1 / 4) * (x + 1) ^ 2) ≤ _
    calc
      _ ≤ 1 / (16 * (x + 1 / 4) * (x + 1) ^ 2) :=
        div_le_div_of_nonneg_right (hle _) (by positivity)
      _ ≤ 1 / (x * (x + 1) ^ 2) := by
        apply one_div_le_one_div_of_le (by positivity)
        gcongr
        linarith
      _ ≤ (2 * x + 1) / (x ^ 2 * (x + 1) ^ 2) := by
        rw [show 1 / (x * (x + 1) ^ 2) = x / (x ^ 2 * (x + 1) ^ 2) by field_simp]
        gcongr
        linarith
      _ = _ := by field_simp; ring
  have hc : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hi : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hinv : Tendsto (fun k : ℕ => (((k + 1 : ℕ) : ℝ)⁻¹) ^ 2) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, zero_pow (by decide : 2 ≠ 0)] using
      ((hi.comp hc).comp (tendsto_add_atTop_nat 1)).pow 2
  have hFt : Filter.Tendsto F Filter.atTop (𝓝 1) := by
    simpa only [F, Function.comp_apply, add_zero] using
      (legendre_centralBinomRatioSq_tendsto.comp (Filter.tendsto_add_atTop_nat 1)).add hinv
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hk := hFmono.le_of_tendsto hFt (b := k)
  exact ⟨hle _, by dsimp [F] at hk; linarith⟩

/-- [E11] in the form used in Lemma 8.1: `g_m = (πm)^{-1/2} (1 - 1/(8m) + O(m⁻²))`. -/
theorem centralBinomRatio_asymp :
    ∃ C : ℝ, ∀ m : ℕ, 1 ≤ m →
      |centralBinomRatio m - (π * m)⁻¹ ^ (1 / 2 : ℝ) * (1 - 1 / (8 * m))| ≤
        C * (m : ℝ)⁻¹ ^ (5 / 2 : ℝ) := by
  refine ⟨4 * (√π)⁻¹, fun m hm => ?_⟩
  let x : ℝ := m
  let t : ℝ := x⁻¹
  let a := √(π * x) * centralBinomRatio m
  let b := 1 - t / 8
  have hx : 1 ≤ x := by
    change (1 : ℝ) ≤ (m : ℝ)
    exact_mod_cast hm
  have hx' : 0 < x := by linarith
  have ht : 0 ≤ t := inv_nonneg.mpr hx'.le
  have ht' : t ≤ 1 := inv_le_one_of_one_le₀ hx
  have ha : 0 ≤ a := mul_nonneg (sqrt_nonneg _) (legendre_centralBinomRatio_pos m).le
  have hb : 1 / 2 ≤ b := by dsimp [b]; linarith
  have hh := legendre_centralBinomRatioSq_bounds m hm
  have hh' : (1 + t / 4) * a ^ 2 = legendre_centralBinomRatioSq m := by
    dsimp [a, t, legendre_centralBinomRatioSq]
    rw [mul_pow, sq_sqrt (by positivity)]
    change (1 + x⁻¹ / 4) * (π * x * centralBinomRatio m ^ 2) =
      π * (x + 1 / 4) * centralBinomRatio m ^ 2
    field_simp
  have hpoly : |1 - (1 + t / 4) * b ^ 2| ≤ t ^ 2 := by
    have hprod0 := mul_nonneg ht (sq_nonneg t)
    have hprod1 := mul_le_mul_of_nonneg_right ht' (sq_nonneg t)
    apply abs_le.mpr
    constructor <;> dsimp [b] <;> nlinarith
  have hbound : |a ^ 2 - b ^ 2| ≤ 2 * t ^ 2 := by
    have hf : 1 ≤ 1 + t / 4 := by linarith
    calc
      _ ≤ (1 + t / 4) * |a ^ 2 - b ^ 2| :=
        le_mul_of_one_le_left (abs_nonneg _) hf
      _ = |legendre_centralBinomRatioSq m - (1 + t / 4) * b ^ 2| := by
        rw [← hh', ← mul_sub, abs_mul, abs_of_nonneg (le_trans zero_le_one hf)]
      _ ≤ |legendre_centralBinomRatioSq m - 1| + |1 - (1 + t / 4) * b ^ 2| :=
        abs_sub_le _ _ _
      _ ≤ _ := by
        rw [abs_of_nonpos (sub_nonpos.mpr hh.1)]
        linarith [hh.2]
  have hab : |a - b| ≤ 4 * t ^ 2 := by
    have hab' : 1 / 2 ≤ a + b := by linarith
    have hprod := mul_le_mul_of_nonneg_right hab' (abs_nonneg (a - b))
    rw [← abs_of_nonneg (by linarith : 0 ≤ a + b), ← abs_mul,
      show (a + b) * (a - b) = a ^ 2 - b ^ 2 by ring] at hprod
    linarith
  have hs : 0 < √(π * x) := sqrt_pos.2 (by positivity)
  change |centralBinomRatio m - (π * x)⁻¹ ^ (1 / 2 : ℝ) * (1 - 1 / (8 * x))| ≤
    4 * (√π)⁻¹ * t ^ (5 / 2 : ℝ)
  rw [← sqrt_eq_rpow, sqrt_inv, show 1 - 1 / (8 * x) = b by dsimp [b, t]; ring]
  calc
    _ = (√(π * x))⁻¹ * |a - b| := by
      calc
        _ = |(√(π * x))⁻¹ * (a - b)| := by
          congr 1
          dsimp only [a]
          field_simp
        _ = _ := by rw [abs_mul, abs_of_pos (inv_pos.mpr hs)]
    _ ≤ (√(π * x))⁻¹ * (4 * t ^ 2) :=
      mul_le_mul_of_nonneg_left hab (inv_nonneg.mpr hs.le)
    _ = _ := by
      rw [sqrt_mul pi_pos.le, mul_inv_rev, ← sqrt_inv, sqrt_eq_rpow]
      change t ^ (1 / 2 : ℝ) * (√π)⁻¹ * (4 * t ^ 2) = _
      rw [show (5 / 2 : ℝ) = 1 / 2 + (2 : ℕ) by norm_num,
        Real.rpow_add (inv_pos.mpr hx'), Real.rpow_natCast]
      ring

/-- Markov's inequality [E9] for Legendre polynomials, in the form used in (L1):
`|P_j(cos θ) - 1| ≤ j² θ² / 2`. -/
theorem abs_legendre_eval_cos_sub_one_le (j : ℕ) (θ : ℝ) :
    |(legendre j).eval (cos θ) - 1| ≤ (j : ℝ) ^ 2 * θ ^ 2 / 2 := by
  have hderiv (k : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
      |(legendre k).derivative.eval x| ≤ (k : ℝ) ^ 2 := by
    cases k with
    | zero => simp [legendre]
    | succ k =>
      have h := legendre_abs_jacobi_eval_le (a := 1) zero_le_one k hx
      have hone : (jacobi 1 k).eval 1 = (k : ℝ) + 1 := by
        rw [jacobi_eval_one, ← Nat.cast_succ, Ring.choose_natCast, Nat.choose_succ_self_right,
          Nat.cast_succ]
      have hk : 0 ≤ (k : ℝ) + 1 := by positivity
      rw [hone, abs_of_nonneg hk] at h
      simp only [legendre, jacobi_derivative, eval_mul, eval_C, mul_zero, add_zero, zero_add,
        Nat.cast_succ, abs_mul]
      rw [abs_of_nonneg (by positivity : 0 ≤ ((k : ℝ) + 2) / 2)]
      calc
        ((k : ℝ) + 2) / 2 * |(jacobi 1 k).eval x| ≤ ((k : ℝ) + 2) / 2 * (k + 1) := by gcongr
        _ ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hk]
  have hcos : 1 - cos θ ≤ θ ^ 2 / 2 := by
    have h := sq_le_sq.mpr (abs_sin_le_abs (x := θ / 2))
    have hc : cos θ = 1 - 2 * sin (θ / 2) ^ 2 := by
      conv_lhs => rw [show θ = 2 * (θ / 2) by ring]
      exact cos_two_mul_eq_one_sub _
    rw [hc]
    nlinarith
  have h := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (f := fun x : ℝ => (legendre j).eval x)
    (fun x _ => ((legendre j).hasDerivAt x).differentiableAt)
    (fun x hx => by rw [((legendre j).hasDerivAt x).deriv, Real.norm_eq_abs]; exact hderiv j hx)
    (right_mem_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1))
    (show cos θ ∈ Icc (-1 : ℝ) 1 from ⟨neg_one_le_cos θ, cos_le_one θ⟩)
  rw [legendre_eval_one, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr (cos_le_one θ))] at h
  calc
    _ ≤ (j : ℝ) ^ 2 * (1 - cos θ) := by linarith
    _ ≤ _ := by rw [mul_div_assoc]; gcongr

/-! ### The Liouville form and the asymptotics of `u_j` -/

private theorem legendreN_pos (j : ℕ) : 0 < legendreN j := by
  unfold legendreN
  positivity

private theorem legendre_sin_angleDist {θ : ℝ} (hθ : θ ∈ Icc 0 π) :
    2 / π * angleDist θ ≤ sin θ ∧ sin θ ≤ angleDist θ := by
  by_cases h : θ ≤ π - θ
  · rw [angleDist, min_eq_left h]
    exact ⟨mul_le_sin hθ.1 (by linarith), (Real.sin_le (show 0 ≤ θ from hθ.1))⟩
  · rw [angleDist, min_eq_right (le_of_not_ge h), ← sin_pi_sub θ]
    have hnonneg : 0 ≤ π - θ := sub_nonneg.mpr hθ.2
    exact ⟨mul_le_sin hnonneg (by linarith), Real.sin_le hnonneg⟩

private theorem legendre_sqrt_hasDerivAt (j : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    HasDerivAt (fun t => √(legendreN j * sin t))
      (cos θ / (2 * sin θ) * √(legendreN j * sin θ)) θ := by
  have hs := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hN := legendreN_pos j
  have h := ((hasDerivAt_sin θ).const_mul (legendreN j)).sqrt (mul_pos hN hs).ne'
  convert h using 1
  have hr := sq_sqrt (mul_pos hN hs).le
  have hr₀ := (sqrt_pos.2 (mul_pos hN hs)).ne'
  generalize √(legendreN j * sin θ) = R at hr hr₀ ⊢
  field_simp [hs.ne', hr₀]
  linear_combination (cos θ) * hr

private theorem legendreU_hasDerivAt (j : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    HasDerivAt (legendreU j)
      (cos θ / (2 * sin θ) * legendreU j θ -
        √(legendreN j * sin θ) * sin θ * (legendre j).derivative.eval (cos θ)) θ := by
  have hy := (legendre j).hasDerivAt (cos θ) |>.comp θ (hasDerivAt_cos θ)
  convert (legendre_sqrt_hasDerivAt j hθ).mul hy using 1
  · rfl
  · simp only [legendreU, Function.comp_apply]
    ring

private theorem legendre_cot_hasDerivAt {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    HasDerivAt (fun t => cos t / sin t) (-1 / sin θ ^ 2) θ := by
  have hs := (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  convert (hasDerivAt_cos θ).div (hasDerivAt_sin θ) hs using 1
  field_simp
  nlinarith [sin_sq_add_cos_sq θ]

/-- `lower_bound.md`, (8.1): `u_j'' + (N_j² + 1/(4 sin² θ)) u_j = 0` on `(0, π)`. -/
theorem legendreU_ode (j : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    ContDiffAt ℝ 2 (legendreU j) θ ∧
      HasDerivAt (deriv (legendreU j))
        (-((legendreN j ^ 2 + 1 / (4 * sin θ ^ 2)) * legendreU j θ)) θ := by
  have hs := (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have hN := (legendreN_pos j).ne'
  constructor
  · unfold legendreU
    apply ContDiffAt.mul
    · exact ContDiffAt.sqrt (by fun_prop) (mul_ne_zero hN hs)
    · exact (Polynomial.contDiff_aeval (legendre j) (n := 2)).contDiffAt.comp θ
        contDiff_cos.contDiffAt
  · have hc : HasDerivAt (fun t => cos t / (2 * sin t)) (-1 / (2 * sin θ ^ 2)) θ := by
      convert (legendre_cot_hasDerivAt hθ).div_const 2 using 1
      · funext t
        ring
      · ring
    have hp := (legendre j).derivative.hasDerivAt (cos θ) |>.comp θ (hasDerivAt_cos θ)
    have h := (hc.mul (legendreU_hasDerivAt j hθ)).sub
      (((legendre_sqrt_hasDerivAt j hθ).mul (hasDerivAt_sin θ)).mul hp)
    refine HasDerivAt.congr_of_eventuallyEq (f := fun t =>
      cos t / (2 * sin t) * legendreU j t -
        √(legendreN j * sin t) * sin t * (legendre j).derivative.eval (cos t)) ?_ ?_
    · convert h using 1
      · rfl
      · have hode := congrArg (fun p : ℝ[X] => p.eval (cos θ)) (jacobi_differential_eq 0 j)
        simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_C,
          eval_zero, zero_add, mul_zero, add_zero, mul_one] at hode
        rw [← show legendre j = jacobi 0 j from rfl] at hode
        have hpde : sin θ ^ 2 * (legendre j).derivative.derivative.eval (cos θ) =
            2 * cos θ * (legendre j).derivative.eval (cos θ) -
              (j : ℝ) * (j + 1) * (legendre j).eval (cos θ) := by
          rw [sin_sq]
          linarith only [hode]
        simp only [Function.comp_apply, Pi.mul_apply, legendreU]
        set R := √(legendreN j * sin θ)
        rw [show legendreN j ^ 2 = (j : ℝ) * (j + 1) + 1 / 4 by unfold legendreN; ring]
        field_simp [hs]
        linear_combination -4 * R * (4 * sin θ ^ 2 * hpde +
          (legendre j).eval (cos θ) * sin_sq_add_cos_sq θ)
    · filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with _ ht
      exact (legendreU_hasDerivAt j ht).deriv

private theorem legendre_half_pi_amplitudes (m : ℕ) (hm : 1 ≤ m) :
    |√(2 * (m : ℝ) + 1 / 2) * centralBinomRatio m - √(2 / π)| ≤
        2 * √(2 / π) / (m : ℝ) ^ 2 ∧
      |(2 * (m : ℝ) + 1) / √(2 * (m : ℝ) + 3 / 2) * centralBinomRatio m - √(2 / π)| ≤
        2 * √(2 / π) / (m : ℝ) ^ 2 := by
  let x : ℝ := m
  let g := centralBinomRatio m
  let A := √(2 / π)
  let u := √(2 * x + 1 / 2) * g
  let v := (2 * x + 1) / √(2 * x + 3 / 2) * g
  change |u - A| ≤ 2 * A / x ^ 2 ∧ |v - A| ≤ 2 * A / x ^ 2
  have hx : 0 < x := Nat.cast_pos.mpr (by omega)
  have hg : 0 < g := legendre_centralBinomRatio_pos m
  have hA : 0 < A := sqrt_pos.2 (by positivity)
  have hAA : A ^ 2 = 2 / π := sq_sqrt (by positivity)
  have hh := legendre_centralBinomRatioSq_bounds m hm
  have hu : u ^ 2 = A ^ 2 * legendre_centralBinomRatioSq m := by
    rw [hAA]
    dsimp [u, legendre_centralBinomRatioSq]
    rw [mul_pow, sq_sqrt (by positivity)]
    field_simp
    ring
  have he : |u ^ 2 - A ^ 2| ≤ A ^ 2 / x ^ 2 := by
    rw [hu, ← mul_sub_one, abs_mul, abs_of_nonneg (sq_nonneg A),
      abs_of_nonpos (sub_nonpos.mpr hh.1)]
    have h := mul_le_mul_of_nonneg_left hh.2 (sq_nonneg A)
    simpa only [inv_pow, div_eq_mul_inv, neg_sub] using h
  have hg₂ : g ^ 2 ≤ A ^ 2 / x := by
    apply (le_div_iff₀ hx).2
    calc
      _ ≤ (2 * x + 1 / 2) * g ^ 2 := by
        rw [mul_comm (g ^ 2)]
        exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg g)
      _ = u ^ 2 := by
        dsimp only [u]
        rw [mul_pow, sq_sqrt (by positivity)]
      _ ≤ A ^ 2 := by
        rw [hu]
        exact mul_le_of_le_one_right (sq_nonneg A) hh.1
  have hv : v ^ 2 - u ^ 2 = g ^ 2 / (4 * (2 * x + 3 / 2)) := by
    dsimp only [v, u]
    rw [mul_pow, div_pow, sq_sqrt (by positivity), mul_pow, sq_sqrt (by positivity)]
    field_simp
    ring
  have hvu : |v ^ 2 - u ^ 2| ≤ A ^ 2 / x ^ 2 := by
    rw [hv, abs_of_nonneg (by positivity)]
    calc
      _ ≤ (A ^ 2 / x) / (4 * (2 * x + 3 / 2)) :=
        div_le_div_of_nonneg_right hg₂ (by positivity)
      _ ≤ (A ^ 2 / x) / x := by
        exact div_le_div_of_nonneg_left (by positivity) hx (by linarith)
      _ = _ := by simp [div_div, pow_two]
  have hsq (w : ℝ) (hw : 0 ≤ w) (h : |w ^ 2 - A ^ 2| ≤ 2 * A ^ 2 / x ^ 2) :
      |w - A| ≤ 2 * A / x ^ 2 := by
    apply (mul_le_mul_iff_right₀ hA).1
    calc
      A * |w - A| ≤ (w + A) * |w - A| :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hw) (abs_nonneg _)
      _ = |w ^ 2 - A ^ 2| := by
        rw [show w ^ 2 - A ^ 2 = (w + A) * (w - A) by ring,
          abs_mul, abs_of_nonneg (by linarith : 0 ≤ w + A)]
      _ ≤ _ := by
        rw [show A * (2 * A / x ^ 2) = 2 * A ^ 2 / x ^ 2 by ring]
        exact h
  constructor
  · apply hsq u (by dsimp only [u]; positivity)
    rw [mul_div_assoc]
    linarith [div_nonneg (sq_nonneg A) (sq_nonneg x)]
  · apply hsq v (by dsimp only [v]; positivity)
    rw [mul_div_assoc]
    linarith [abs_sub_le (v ^ 2) (u ^ 2) (A ^ 2)]

private theorem legendre_half_pi_phase (j : ℕ) :
    legendrePhase j (π / 2) = (j : ℝ) * (π / 2) := by
  unfold legendrePhase legendreN
  ring

private theorem legendre_half_pi_derivative (j : ℕ) :
    deriv (legendreU j) (π / 2) / legendreN j =
      -(legendre j).derivative.eval 0 / √(legendreN j) := by
  have hθ : π / 2 ∈ Ioo 0 π := ⟨pi_div_two_pos, by linarith [pi_pos]⟩
  have hn := legendreN_pos j
  rw [(legendreU_hasDerivAt j hθ).deriv, cos_pi_div_two, sin_pi_div_two]
  simp only [zero_div, zero_mul, mul_one, zero_sub]
  have hs := sq_sqrt hn.le
  have hsp := sqrt_pos.2 hn
  field_simp
  linear_combination -(legendre j).derivative.eval 0 * hs

private theorem legendre_eval_derivative_zero_even (m : ℕ) (hm : 1 ≤ m) :
    (legendre (2 * m)).derivative.eval 0 = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
  simpa [(legendre_eval_zero k).2.1] using legendre_derivative_lowering_eval (2 * k + 1) 0

/-- `lower_bound.md`, Lemma 8.1 (data at `π/2`):
`|u_j(π/2) - √(2/π) cos Φ_j(π/2)| + |u_j'(π/2)/N_j + √(2/π) sin Φ_j(π/2)| ≤ C/j²`. -/
theorem legendreU_half_pi :
    ∃ C : ℝ, ∀ j : ℕ, 1 ≤ j →
      |legendreU j (π / 2) - √(2 / π) * cos (legendrePhase j (π / 2))| +
        |deriv (legendreU j) (π / 2) / legendreN j + √(2 / π) * sin (legendrePhase j (π / 2))| ≤
        C / (j : ℝ) ^ 2 := by
  let A := √(2 / π)
  let e := |legendreU 1 (π / 2) - A * cos (legendrePhase 1 (π / 2))| +
    |deriv (legendreU 1) (π / 2) / legendreN 1 + A * sin (legendrePhase 1 (π / 2))|
  refine ⟨max (18 * A) e, fun j hj => ?_⟩
  have hC (m : ℕ) (hm : 1 ≤ m) {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 3 * m) :
      2 * A / (m : ℝ) ^ 2 ≤ max (18 * A) e / (k : ℝ) ^ 2 := by
    have hA : 0 ≤ A := sqrt_nonneg _
    have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk₀ : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk₁ : (k : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast hk'
    calc
      _ ≤ 18 * A / (k : ℝ) ^ 2 := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        have hs : (k : ℝ) ^ 2 ≤ (3 * (m : ℝ)) ^ 2 := by gcongr
        nlinarith [mul_le_mul_of_nonneg_left hs hA]
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  rcases Nat.even_or_odd j with hj' | hj'
  · obtain ⟨m, rfl⟩ := hj'
    have hm : 1 ≤ m := by omega
    have hph : legendrePhase (m + m) (π / 2) = (m : ℝ) * π := by
      rw [legendre_half_pi_phase, Nat.cast_add]
      ring
    rw [← two_mul m] at hph ⊢
    rw [hph, sin_nat_mul_pi, cos_nat_mul_pi, legendre_half_pi_derivative,
      legendre_eval_derivative_zero_even m hm]
    simp only [neg_zero, zero_div, mul_zero, add_zero, abs_zero]
    have he := (legendre_half_pi_amplitudes m hm).1
    have hU : legendreU (2 * m) (π / 2) =
        (-1 : ℝ) ^ m * (√(2 * (m : ℝ) + 1 / 2) * centralBinomRatio m) := by
      rw [legendreU, sin_pi_div_two, cos_pi_div_two, mul_one, (legendre_eval_zero m).1]
      simp [legendreN]
      ring
    rw [hU, show √(2 / π) * (-1 : ℝ) ^ m = (-1 : ℝ) ^ m * √(2 / π) by ring,
      ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact he.trans (hC m hm (by omega) (by omega))
  · obtain ⟨m, rfl⟩ := hj'
    by_cases hm : 1 ≤ m
    · have hph : legendrePhase (2 * m + 1) (π / 2) = (m : ℝ) * π + π / 2 := by
        rw [legendre_half_pi_phase]
        push_cast
        ring
      rw [hph, sin_add, cos_add, cos_pi_div_two, sin_pi_div_two, sin_nat_mul_pi,
        cos_nat_mul_pi, legendre_half_pi_derivative]
      simp only [mul_zero, mul_one, zero_add, sub_zero]
      have hU : legendreU (2 * m + 1) (π / 2) = 0 := by
        simp [legendreU, (legendre_eval_zero m).2.1]
      rw [hU, (legendre_eval_zero m).2.2]
      simp only [abs_zero, zero_add]
      have hs : legendreN (2 * m + 1) = 2 * (m : ℝ) + 3 / 2 := by
        simp [legendreN]
        ring
      rw [hs, show √(2 / π) * (-1 : ℝ) ^ m = (-1 : ℝ) ^ m * √(2 / π) by ring,
        show -((2 * (m : ℝ) + 1) * (-1 : ℝ) ^ m * centralBinomRatio m) /
            √(2 * (m : ℝ) + 3 / 2) =
          (-1 : ℝ) ^ m * (-((2 * (m : ℝ) + 1) / √(2 * (m : ℝ) + 3 / 2) *
            centralBinomRatio m)) by ring, ← mul_add, abs_mul, abs_pow, abs_neg, abs_one,
        one_pow, one_mul, neg_add_eq_sub, abs_sub_comm]
      exact (legendre_half_pi_amplitudes m hm).2.trans (hC m hm (by omega) (by omega))
    · have h0 : m = 0 := by omega
      subst m
      simp [e, A]

private theorem legendreU_midpoint_bounds :
    ∃ C M : ℝ, 0 ≤ C ∧ 0 ≤ M ∧ ∀ j : ℕ, 1 ≤ j →
      |legendreU j (π / 2) - √(2 / π) * cos (legendrePhase j (π / 2))| +
          |deriv (legendreU j) (π / 2) / legendreN j + √(2 / π) * sin (legendrePhase j (π / 2))| ≤
        C / (j : ℝ) ^ 2 ∧
      |legendreU j (π / 2)| + |deriv (legendreU j) (π / 2) / legendreN j| ≤ M := by
  obtain ⟨D, hD⟩ := legendreU_half_pi
  refine ⟨|D|, |D| + 2 * √(2 / π), abs_nonneg D, by positivity, fun j hj => ?_⟩
  have he := (hD j hj).trans (div_le_div_of_nonneg_right (le_abs_self D) (sq_nonneg _))
  refine ⟨he, ?_⟩
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hh : |D| / (j : ℝ) ^ 2 ≤ |D| :=
    div_le_self (abs_nonneg _) (by nlinarith only [hj', sq_nonneg ((j : ℝ) - 1)])
  have ha (c x : ℝ) (hc : |c| ≤ 1) : |x| ≤ |x - √(2 / π) * c| + √(2 / π) := by
    have h := abs_sub_abs_le_abs_sub x (√(2 / π) * c)
    rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)] at h
    have hc' := mul_le_mul_of_nonneg_left hc (sqrt_nonneg (2 / π))
    linarith only [h, hc']
  have h₁ := ha _ (legendreU j (π / 2)) (abs_cos_le_one (legendrePhase j (π / 2)))
  have h₂ := ha _ (deriv (legendreU j) (π / 2) / legendreN j)
    (show |-(sin (legendrePhase j (π / 2)))| ≤ 1 by
      simpa using abs_sin_le_one (legendrePhase j (π / 2)))
  rw [mul_neg, sub_neg_eq_add] at h₂
  linarith only [h₁, h₂, he, hh]

private noncomputable def legendrePotential (θ : ℝ) : ℝ := 1 / (4 * sin θ ^ 2)

private theorem legendrePotential_pos {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    0 < legendrePotential θ := by
  have := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  unfold legendrePotential
  positivity

private theorem legendrePotential_hasDerivAt {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    HasDerivAt legendrePotential (-cos θ / (2 * sin θ ^ 3)) θ := by
  have hs := (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  convert (hasDerivAt_const θ (1 : ℝ)).div
    (((hasDerivAt_sin θ).pow 2).const_mul 4) (by positivity : 4 * sin θ ^ 2 ≠ 0) using 1
  · rfl
  · simp only [Pi.pow_apply]
    field_simp [hs]
    ring

private theorem legendre_half_pi_mem : π / 2 ∈ Ioo 0 π :=
  ⟨pi_div_two_pos, by linarith [pi_pos]⟩

private theorem legendreU_abs_le_midpoint (j : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    |legendreU j θ| ≤ |legendreU j (π / 2)| + |deriv (legendreU j) (π / 2) / legendreN j| := by
  let N := legendreN j
  let u := legendreU j
  let q : ℝ → ℝ := fun x => N ^ 2 + legendrePotential x
  -- Sonin energy is largest where the potential is smallest.
  let E : ℝ → ℝ := fun x => u x ^ 2 + deriv u x ^ 2 / q x
  have hN : 0 < N := legendreN_pos j
  have hq (x : ℝ) (hx : x ∈ Ioo 0 π) : 0 < q x := by
    have := legendrePotential_pos hx
    dsimp [q]
    positivity
  have hE (x : ℝ) (hx : x ∈ Ioo 0 π) :
      HasDerivAt E (cos x * deriv u x ^ 2 / (2 * sin x ^ 3 * q x ^ 2)) x := by
    have hu : HasDerivAt u (deriv u x) x :=
      (legendreU_hasDerivAt j hx).differentiableAt.hasDerivAt
    have hv : HasDerivAt (deriv u) (-(q x * u x)) x := (legendreU_ode j hx).2
    have hq' : HasDerivAt q (-cos x / (2 * sin x ^ 3)) x :=
      (legendrePotential_hasDerivAt hx).const_add (N ^ 2)
    convert (hu.pow 2).add ((hv.pow 2).div hq' (hq x hx).ne') using 1
    have hs := (sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne'
    simp only [Pi.pow_apply]
    field_simp [hs, (hq x hx).ne']
    ring
  have hleft (x : ℝ) (hx : x ∈ Ioc 0 (π / 2)) : x ∈ Ioo 0 π :=
    ⟨hx.1, hx.2.trans_lt legendre_half_pi_mem.2⟩
  have hright (x : ℝ) (hx : x ∈ Ico (π / 2) π) : x ∈ Ioo 0 π :=
    ⟨pi_div_two_pos.trans_le hx.1, hx.2⟩
  have hcmp : E θ ≤ E (π / 2) := by
    by_cases h : θ ≤ π / 2
    · have hm : MonotoneOn E (Ioc 0 (π / 2)) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc ..)
          (f' := fun x => cos x * deriv u x ^ 2 / (2 * sin x ^ 3 * q x ^ 2))
          (fun x hx => (hE x (hleft x hx)).continuousAt.continuousWithinAt)
          (fun x hx => (hE x (hleft x (interior_subset hx))).hasDerivWithinAt) ?_
        intro x hx
        have hx' : x ∈ Ioc 0 (π / 2) := interior_subset hx
        have hc := cos_nonneg_of_mem_Icc ⟨by linarith [hx'.1, pi_pos], hx'.2⟩
        have hs := sin_pos_of_pos_of_lt_pi hx'.1 (hleft x hx').2
        positivity
      exact hm ⟨hθ.1, h⟩ ⟨pi_div_two_pos, le_rfl⟩ h
    · have hm : AntitoneOn E (Ico (π / 2) π) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico ..)
          (f' := fun x => cos x * deriv u x ^ 2 / (2 * sin x ^ 3 * q x ^ 2))
          (fun x hx => (hE x (hright x hx)).continuousAt.continuousWithinAt)
          (fun x hx => (hE x (hright x (interior_subset hx))).hasDerivWithinAt) ?_
        intro x hx
        have hx' : x ∈ Ico (π / 2) π := interior_subset hx
        have hc := cos_nonpos_of_pi_div_two_le_of_le hx'.1 (by linarith [hx'.2, pi_pos])
        have hs := sin_pos_of_pos_of_lt_pi (hright x hx').1 hx'.2
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc (sq_nonneg _))
          (by positivity)
      exact hm ⟨le_rfl, legendre_half_pi_mem.2⟩ ⟨le_of_not_ge h, hθ.2⟩ (le_of_not_ge h)
  have hbound : u θ ^ 2 ≤ u (π / 2) ^ 2 + (deriv u (π / 2) / N) ^ 2 := by
    calc
      u θ ^ 2 ≤ E θ := le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (hq θ hθ).le)
      _ ≤ E (π / 2) := hcmp
      _ ≤ _ := by
        dsimp [E]
        rw [div_pow]
        gcongr
        exact le_add_of_nonneg_right (legendrePotential_pos legendre_half_pi_mem).le
  have hprod := mul_nonneg (abs_nonneg (u (π / 2))) (abs_nonneg (deriv u (π / 2) / N))
  apply nonneg_le_nonneg_of_sq_le_sq (by positivity)
  nlinarith only [hbound, hprod, sq_abs (u θ), sq_abs (u (π / 2)),
    sq_abs (deriv u (π / 2) / N)]

private theorem legendre_abs_sub_le_of_hasDerivAt {a b M : ℝ} {f g f' g' : ℝ → ℝ}
    (ha : a ∈ Ioo 0 π) (hb : b ∈ Ioo 0 π) (hM : 0 ≤ M)
    (hf : ∀ x ∈ Ioo 0 π, HasDerivAt f (f' x) x)
    (hg : ∀ x ∈ Ioo 0 π, HasDerivAt g (g' x) x)
    (hbound : ∀ x ∈ Ioo 0 π, |f' x| ≤ M * g' x) :
    |f b - f a| ≤ M * |g b - g a| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm (f b), abs_sub_comm (g b)]
    exact this hb ha (le_of_not_ge hab)
  have hplus : MonotoneOn (fun x => M * g x + f x) (Ioo 0 π) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo ..)
      (f' := fun x => M * g' x + f' x)
      (fun x hx => (((hg x hx).const_mul M).add (hf x hx)).continuousAt.continuousWithinAt) ?_ ?_
    · intro x hx
      exact (((hg x (interior_subset hx)).const_mul M).add
        (hf x (interior_subset hx))).hasDerivWithinAt
    · intro x hx
      linarith only [(abs_le.mp (hbound x (interior_subset hx))).1]
  have hminus : MonotoneOn (fun x => M * g x - f x) (Ioo 0 π) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo ..)
      (f' := fun x => M * g' x - f' x)
      (fun x hx => (((hg x hx).const_mul M).sub (hf x hx)).continuousAt.continuousWithinAt) ?_ ?_
    · intro x hx
      exact (((hg x (interior_subset hx)).const_mul M).sub
        (hf x (interior_subset hx))).hasDerivWithinAt
    · intro x hx
      linarith only [(abs_le.mp (hbound x (interior_subset hx))).2]
  have hp := hplus ha hb hab
  have hm := hminus ha hb hab
  have habs : |f b - f a| ≤ M * (g b - g a) := by
    exact abs_le.mpr ⟨by linarith only [hp], by linarith only [hm]⟩
  exact habs.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hM)

private theorem legendre_abs_mul_add_mul_le (a b c s : ℝ) (hc : |c| ≤ 1) (hs : |s| ≤ 1) :
    |a * c + b * s| ≤ |a| + |b| := by
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  exact add_le_add (by simpa using mul_le_mul_of_nonneg_left hc (abs_nonneg a))
    (by simpa using mul_le_mul_of_nonneg_left hs (abs_nonneg b))

/-- `lower_bound.md`, Proposition 8.2 (first order, every degree): for `θ̂ ≥ 1/N_j`,
`|u_j - √(2/π) cos Φ_j| + |u_j'/N_j + √(2/π) sin Φ_j| ≤ C₃/(N_j θ̂)` and
`|u_j| + |u_j'|/N_j ≤ C₃`. -/
theorem legendreU_first_order :
    ∃ C₃ : ℝ, ∀ j : ℕ, 1 ≤ j → ∀ θ ∈ Ioo 0 π, 1 / legendreN j ≤ angleDist θ →
      |legendreU j θ - √(2 / π) * cos (legendrePhase j θ)| +
          |deriv (legendreU j) θ / legendreN j + √(2 / π) * sin (legendrePhase j θ)| ≤
        C₃ / (legendreN j * angleDist θ) ∧
      |legendreU j θ| + |deriv (legendreU j) θ| / legendreN j ≤ C₃ := by
  obtain ⟨C, M, hC, hM, hmid⟩ := legendreU_midpoint_bounds
  let A := √(2 / π)
  let B := 2 * π * C + M * π / 4
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B + 2 * A, fun j hj θ hθ hangle => ?_⟩
  let u := legendreU j
  let N := legendreN j
  let d := angleDist θ
  have hN : 0 < N := legendreN_pos j
  have hd : 0 < d := lt_of_lt_of_le (by positivity : 0 < 1 / N) hangle
  have hNd : 0 < N * d := mul_pos hN hd
  have hNd₁ : 1 ≤ N * d := by
    simpa [mul_comm] using (div_le_iff₀ hN).mp hangle
  have hdπ : d ≤ π / 2 := by
    have h₁ := min_le_left θ (π - θ)
    have h₂ := min_le_right θ (π - θ)
    change d ≤ θ at h₁
    change d ≤ π - θ at h₂
    linarith only [h₁, h₂]
  let e : ℝ → ℝ := fun x => u x - A * cos (legendrePhase j x)
  let v : ℝ → ℝ := fun x => deriv u x / N + A * sin (legendrePhase j x)
  -- Rotate the error by the free equation, using the identity rotation at θ.
  let F : ℝ → ℝ := fun x => e x * cos (N * (x - θ)) - v x * sin (N * (x - θ))
  let G : ℝ → ℝ := fun x => e x * sin (N * (x - θ)) + v x * cos (N * (x - θ))
  let H : ℝ → ℝ := fun x => -(cos x / sin x) / 4
  have hH (x : ℝ) (hx : x ∈ Ioo 0 π) : HasDerivAt H (legendrePotential x) x := by
    convert (legendre_cot_hasDerivAt hx).neg.div_const 4 using 1
    unfold legendrePotential
    ring
  have hrot (x : ℝ) (hx : x ∈ Ioo 0 π) :
      HasDerivAt F (legendrePotential x * u x / N * sin (N * (x - θ))) x ∧
      HasDerivAt G (-(legendrePotential x * u x / N * cos (N * (x - θ)))) x := by
    have hphase : HasDerivAt (legendrePhase j) N x := by
      convert (((hasDerivAt_id x).const_mul N).sub_const (π / 4)) using 1
      · rfl
      · simp
    have hshift : HasDerivAt (fun y => N * (y - θ)) N x := by
      simpa using (((hasDerivAt_id x).sub_const θ).const_mul N)
    have hu : HasDerivAt u (deriv u x) x :=
      (legendreU_hasDerivAt j hx).differentiableAt.hasDerivAt
    have hv : HasDerivAt (deriv u) (-((N ^ 2 + legendrePotential x) * u x)) x :=
      (legendreU_ode j hx).2
    have he := hu.sub (hphase.cos.const_mul A)
    have hw := (hv.div_const N).add (hphase.sin.const_mul A)
    constructor
    · convert (he.mul hshift.cos).sub (hw.mul hshift.sin) using 1
      simp only [Pi.sub_apply, Pi.add_apply]
      field_simp [hN.ne']
      ring
    · convert (he.mul hshift.sin).add (hw.mul hshift.cos) using 1
      simp only [Pi.sub_apply, Pi.add_apply]
      field_simp [hN.ne']
      ring
  have hweighted (x : ℝ) (hx : x ∈ Ioo 0 π) (r : ℝ) (hr : |r| ≤ 1) :
      |legendrePotential x * u x / N * r| ≤ M / N * legendrePotential x := by
    have hux : |u x| ≤ M := (legendreU_abs_le_midpoint j hx).trans (hmid j hj).2
    have hQ := legendrePotential_pos hx
    rw [abs_mul, abs_div, abs_mul, abs_of_pos hN, abs_of_pos (legendrePotential_pos hx)]
    calc
      _ ≤ legendrePotential x * M / N * 1 := by gcongr
      _ = _ := by ring
  have hF := legendre_abs_sub_le_of_hasDerivAt legendre_half_pi_mem hθ (by positivity : 0 ≤ M / N)
    (fun x hx => (hrot x hx).1) hH
    (fun x hx => hweighted x hx _ (abs_sin_le_one _))
  have hG := legendre_abs_sub_le_of_hasDerivAt legendre_half_pi_mem hθ (by positivity : 0 ≤ M / N)
    (fun x hx => (hrot x hx).2) hH
    (fun x hx => by rw [abs_neg]; exact hweighted x hx _ (abs_cos_le_one _))
  have hs := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hsd := (legendre_sin_angleDist ⟨hθ.1.le, hθ.2.le⟩).1
  have hHbound : |H θ - H (π / 2)| ≤ π / (8 * d) := by
    have hp := pi_pos
    have hsd₀ : 0 < 2 / π * d := by positivity
    have hfour : |(4 : ℝ)| = 4 := abs_of_nonneg (by norm_num)
    simp only [H, cos_pi_div_two, zero_div, neg_zero, sub_zero, abs_div, abs_neg,
      abs_of_pos hs, hfour]
    calc
      _ ≤ (1 / sin θ) / 4 := div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right (abs_cos_le_one _) hs.le) (by norm_num)
      _ ≤ (1 / (2 / π * d)) / 4 := div_le_div_of_nonneg_right
        (one_div_le_one_div_of_le hsd₀ hsd) (by norm_num)
      _ = _ := by field_simp [hp.ne', hd.ne']; ring
  have hFmid : |F (π / 2)| ≤ C / (j : ℝ) ^ 2 := by
    calc
      _ ≤ |e (π / 2)| + |v (π / 2)| := by
        simpa [F, mul_neg, sub_eq_add_neg] using
          legendre_abs_mul_add_mul_le (e (π / 2)) (v (π / 2))
            (cos (N * (π / 2 - θ))) (-sin (N * (π / 2 - θ)))
            (abs_cos_le_one _) (by rw [abs_neg]; exact abs_sin_le_one _)
      _ ≤ _ := (hmid j hj).1
  have hGmid : |G (π / 2)| ≤ C / (j : ℝ) ^ 2 :=
    (legendre_abs_mul_add_mul_le _ _ _ _ (abs_sin_le_one _) (abs_cos_le_one _)).trans (hmid j hj).1
  have hFθ : F θ = e θ := by simp [F]
  have hGθ : G θ = v θ := by simp [G]
  have he := abs_sub_abs_le_abs_sub (F θ) (F (π / 2))
  have hv := abs_sub_abs_le_abs_sub (G θ) (G (π / 2))
  rw [hFθ] at he hF
  rw [hGθ] at hv hG
  have hj₁ : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hsize : N * d ≤ π * (j : ℝ) ^ 2 := by
    calc
      N * d ≤ (2 * (j : ℝ)) * (π / 2) := by
        gcongr
        change (j : ℝ) + 1 / 2 ≤ _
        linarith only [hj₁]
      _ ≤ _ := by
        nlinarith [mul_nonneg pi_pos.le (mul_nonneg (sub_nonneg.mpr hj₁)
          (show 0 ≤ (j : ℝ) by positivity))]
  have hjpos : (0 : ℝ) < j := by positivity
  have hmidscale : C / (j : ℝ) ^ 2 ≤ π * C / (N * d) := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hjpos) hNd]
    nlinarith only [mul_le_mul_of_nonneg_left hsize hC]
  have hweight := mul_le_mul_of_nonneg_left hHbound (by positivity : 0 ≤ M / N)
  have hsum : |e θ| + |v θ| ≤ B / (N * d) := by
    have hBform : B / (N * d) = 2 * (π * C / (N * d)) + 2 * (M / N * (π / (8 * d))) := by
      dsimp [B]
      field_simp [hN.ne', hd.ne']
      ring
    rw [hBform]
    linarith only [he, hv, hF, hG, hFmid, hGmid, hmidscale, hweight]
  refine ⟨hsum.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity))
    hNd.le), ?_⟩
  have hab (x c : ℝ) (hc : |c| ≤ 1) : |x| ≤ |x - A * c| + A := by
    have h := abs_sub_abs_le_abs_sub x (A * c)
    have hAc : 0 ≤ A := sqrt_nonneg _
    rw [abs_mul, abs_of_nonneg hAc] at h
    linarith only [h, mul_le_mul_of_nonneg_left hc hAc]
  have h₁ := hab (u θ) _ (abs_cos_le_one (legendrePhase j θ))
  have h₂ := hab (deriv u θ / N) _
    (show |-(sin (legendrePhase j θ))| ≤ 1 by simpa using abs_sin_le_one _)
  rw [mul_neg, sub_neg_eq_add, abs_div, abs_of_pos hN] at h₂
  have hh := hsum.trans (div_le_self hB hNd₁)
  change |u θ| + |deriv u θ| / N ≤ B + 2 * A
  change |u θ| ≤ |e θ| + A at h₁
  change |deriv u θ| / N ≤ |v θ| + A at h₂
  linarith only [h₁, h₂, hh]

/-- `lower_bound.md`, Lemma 8.3 (the energy estimate): on `[δ, π - δ]`,
`|u_j² + (u_j'/N_j)² - 2/π| ≤ C_δ / j²`. -/
theorem legendreU_energy {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ j : ℕ, 1 ≤ j → ∀ θ ∈ Icc δ (π - δ),
      |legendreU j θ ^ 2 + (deriv (legendreU j) θ / legendreN j) ^ 2 - 2 / π| ≤
        C / (j : ℝ) ^ 2 := by
  obtain ⟨C, M, hC, hM, hmid⟩ := legendreU_midpoint_bounds
  let A := √(2 / π)
  let k := 2 / π * δ
  let B := M ^ 2 / (4 * k ^ 2)
  let D := M ^ 2 / (2 * k ^ 3)
  refine ⟨2 * B + π * D + (M + A) * C, fun j hj θ hθ => ?_⟩
  let N := legendreN j
  let u := legendreU j
  let V (x : ℝ) := u x ^ 2 + (deriv u x / N) ^ 2
  let R (x : ℝ) := legendrePotential x * u x ^ 2 / N ^ 2
  -- The derivative of the correction cancels the derivative of the energy except for the Q' term.
  let F (x : ℝ) := V x + R x
  have hN : 0 < N := legendreN_pos j
  have hj' : 1 ≤ (j : ℝ) := by exact_mod_cast hj
  have hjN : (j : ℝ) ^ 2 ≤ N ^ 2 := by
    have h : (j : ℝ) ≤ N := by unfold N legendreN; linarith
    gcongr
  have hk : 0 < k := by dsimp [k]; positivity
  have hA : 0 ≤ A := sqrt_nonneg _
  have hδ' : δ ≤ π / 2 := by linarith [hθ.1, hθ.2]
  have hmidδ : π / 2 ∈ Icc δ (π - δ) := ⟨hδ', by linarith⟩
  have hδx {x : ℝ} (hx : x ∈ Icc δ (π - δ)) : x ∈ Ioo 0 π :=
    ⟨hδ.trans_le hx.1, by linarith [hx.2]⟩
  have hsin {x : ℝ} (hx : x ∈ Icc δ (π - δ)) : k ≤ sin x := by
    have hdist : δ ≤ angleDist x := le_min hx.1 (by linarith [hx.2])
    exact (mul_le_mul_of_nonneg_left hdist (by positivity)).trans
      (legendre_sin_angleDist ⟨(hδx hx).1.le, (hδx hx).2.le⟩).1
  have hu {x : ℝ} (hx : x ∈ Ioo 0 π) : |u x| ≤ M :=
    (legendreU_abs_le_midpoint j hx).trans (hmid j hj).2
  have hu₂ {x : ℝ} (hx : x ∈ Ioo 0 π) : u x ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs (u x)]
    gcongr
    exact hu hx
  have hR {x : ℝ} (hx : x ∈ Icc δ (π - δ)) : |R x| ≤ B / N ^ 2 := by
    have hs : 0 < sin x := hk.trans_le (hsin hx)
    dsimp [R, B, legendrePotential]
    rw [abs_of_nonneg (by positivity), one_div_mul_eq_div]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    refine div_le_div₀ (sq_nonneg _) (hu₂ (hδx hx)) (by positivity) ?_
    gcongr
    exact hsin hx
  have hF {x : ℝ} (hx : x ∈ Ioo 0 π) :
      HasDerivAt F ((-cos x / (2 * sin x ^ 3)) * u x ^ 2 / N ^ 2) x := by
    have hu' : HasDerivAt u (deriv u x) x :=
      (legendreU_hasDerivAt j hx).differentiableAt.hasDerivAt
    have hv' : HasDerivAt (deriv u) (-((N ^ 2 + legendrePotential x) * u x)) x :=
      (legendreU_ode j hx).2
    have hq := legendrePotential_hasDerivAt hx
    convert ((hu'.pow 2).add ((hv'.div_const N).pow 2)).add
      ((hq.mul (hu'.pow 2)).div_const (N ^ 2)) using 1
    simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp [hN.ne']
    ring
  have hDF (x : ℝ) (hx : x ∈ Icc δ (π - δ)) : ‖deriv F x‖ ≤ D / N ^ 2 := by
    have hs : 0 < sin x := hk.trans_le (hsin hx)
    rw [(hF (hδx hx)).deriv, Real.norm_eq_abs, abs_div, abs_mul, abs_div, abs_neg,
      abs_of_pos (show 0 < 2 * sin x ^ 3 by positivity), abs_sq, abs_sq]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    calc
      _ ≤ 1 / (2 * sin x ^ 3) * M ^ 2 :=
        mul_le_mul (div_le_div_of_nonneg_right (abs_cos_le_one x) (by positivity))
          (hu₂ (hδx hx)) (sq_nonneg _) (by positivity)
      _ = M ^ 2 / (2 * sin x ^ 3) := by ring
      _ ≤ D := by
        dsimp [D]
        apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        gcongr
        exact hsin hx
  have hdist : |θ - π / 2| ≤ π := by
    apply abs_le.mpr
    constructor <;> linarith [(hδx hθ).1, (hδx hθ).2, pi_pos]
  have hFdiff : |F θ - F (π / 2)| ≤ π * D / N ^ 2 := by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun x hx => (hF (hδx hx)).differentiableAt) hDF (convex_Icc δ (π - δ)) hmidδ hθ
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
    calc
      _ ≤ D / N ^ 2 * |θ - π / 2| := h
      _ ≤ D / N ^ 2 * π := mul_le_mul_of_nonneg_left hdist (by dsimp [D]; positivity)
      _ = _ := by ring
  have hVdiff : |V θ - V (π / 2)| ≤ (2 * B + π * D) / N ^ 2 := by
    have hsplit : V θ - V (π / 2) = (F θ - F (π / 2)) + (R (π / 2) - R θ) := by
      dsimp [F]
      ring
    rw [hsplit]
    calc
      _ ≤ |F θ - F (π / 2)| + |R (π / 2) - R θ| := abs_add_le _ _
      _ ≤ π * D / N ^ 2 + (B / N ^ 2 + B / N ^ 2) :=
        add_le_add hFdiff ((abs_sub _ _).trans (add_le_add (hR hmidδ) (hR hθ)))
      _ = _ := by ring
  let p := u (π / 2)
  let q := deriv u (π / 2) / N
  let α := legendrePhase j (π / 2)
  let a := A * cos α
  let b := -(A * sin α)
  have hab : a ^ 2 + b ^ 2 = 2 / π := by
    calc
      a ^ 2 + b ^ 2 = A ^ 2 * (sin α ^ 2 + cos α ^ 2) := by dsimp [a, b]; ring
      _ = _ := by rw [sin_sq_add_cos_sq, mul_one]; exact sq_sqrt (by positivity)
  have hpq : |p| + |q| ≤ M := (hmid j hj).2
  have habs : |p - a| + |q - b| ≤ C / (j : ℝ) ^ 2 := by
    simpa only [p, q, a, b, α, A, sub_neg_eq_add] using (hmid j hj).1
  have ha : |a| ≤ A := by
    dsimp only [a]
    rw [abs_mul, abs_of_nonneg hA]
    exact mul_le_of_le_one_right hA (abs_cos_le_one _)
  have hb : |b| ≤ A := by
    dsimp only [b]
    rw [abs_neg, abs_mul, abs_of_nonneg hA]
    exact mul_le_of_le_one_right hA (abs_sin_le_one _)
  have hsq {x y : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ A) :
      |x ^ 2 - y ^ 2| ≤ (M + A) * |x - y| := by
    rw [show x ^ 2 - y ^ 2 = (x + y) * (x - y) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add hx hy)) (abs_nonneg _)
  have hVmid : |V (π / 2) - 2 / π| ≤ (M + A) * C / (j : ℝ) ^ 2 := by
    change |p ^ 2 + q ^ 2 - 2 / π| ≤ _
    rw [← hab, show p ^ 2 + q ^ 2 - (a ^ 2 + b ^ 2) = (p ^ 2 - a ^ 2) + (q ^ 2 - b ^ 2)
      by ring]
    calc
      _ ≤ |p ^ 2 - a ^ 2| + |q ^ 2 - b ^ 2| := abs_add_le _ _
      _ ≤ (M + A) * |p - a| + (M + A) * |q - b| := add_le_add
        (hsq (by linarith [abs_nonneg q]) ha) (hsq (by linarith [abs_nonneg p]) hb)
      _ = (M + A) * (|p - a| + |q - b|) := by ring
      _ ≤ _ := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left habs (add_nonneg hM hA)
  change |V θ - 2 / π| ≤ _
  calc
    _ ≤ |V θ - V (π / 2)| + |V (π / 2) - 2 / π| := abs_sub_le _ _ _
    _ ≤ (2 * B + π * D) / N ^ 2 + (M + A) * C / (j : ℝ) ^ 2 := add_le_add hVdiff hVmid
    _ ≤ (2 * B + π * D) / (j : ℝ) ^ 2 + (M + A) * C / (j : ℝ) ^ 2 := by
      exact add_le_add_left
        (div_le_div_of_nonneg_left (by dsimp [B, D]; positivity) (by positivity) hjN) _
    _ = _ := by ring

/-! ### The Christoffel function -/

/-- Christoffel–Darboux on the diagonal ([E10]): `K_{n-1}(x, x) = ½((1 - x²) P_n'(x)² + n² P_n(x)²)`
for `n ≥ 1`. -/
theorem christoffelKernel_self_eq {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    christoffelKernel n x x =
      ((1 - x ^ 2) * (legendre n).derivative.eval x ^ 2 + (n : ℝ) ^ 2 * (legendre n).eval x ^ 2) /
        2 := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hprev : christoffelKernel n x x =
        ((1 - x ^ 2) * (legendre n).derivative.eval x ^ 2 + (n : ℝ) ^ 2 * (legendre n).eval x ^ 2) /
          2 := by
      cases n with
      | zero => simp [christoffelKernel, legendre]
      | succ n => exact ih (Nat.succ_pos n)
    have hstep :
        (1 - x ^ 2) * (legendre (n + 1)).derivative.eval x ^ 2 +
            ((n : ℝ) + 1) ^ 2 * (legendre (n + 1)).eval x ^ 2 =
          (1 - x ^ 2) * (legendre n).derivative.eval x ^ 2 +
            ((n : ℝ) + 1) ^ 2 * (legendre n).eval x ^ 2 := by
      rw [legendre_derivative_succ_eval n x,
        ← mul_pow ((n : ℝ) + 1) ((legendre n).eval x) 2,
        ← legendre_derivative_lowering_eval n x]
      ring
    have hterm : (legendreNormed n).eval x * (legendreNormed n).eval x =
        ((n : ℝ) + 1 / 2) * (legendre n).eval x ^ 2 := by
      simp only [legendreNormed, eval_mul, eval_C]
      rw [← pow_two, mul_pow, Real.sq_sqrt (by positivity)]
    rw [christoffelKernel, sum_range_succ, ← christoffelKernel, hprev, hterm, Nat.cast_succ, hstep]
    ring

/-- `lower_bound.md`, (8.3): with `u = u_n`, `N = N_n`, `s = sin θ`, `V = u² + (u'/N)²` and
`Q = 1/(4 s²)`, `2 N s K_{n-1}(cos θ, cos θ) = N² V - N u² - cot θ · u u' + Q u²` on `(0, π)`. -/
theorem christoffelKernel_cos_eq {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    2 * legendreN n * sin θ * christoffelKernel n (cos θ) (cos θ) =
      legendreN n ^ 2 * (legendreU n θ ^ 2 + (deriv (legendreU n) θ / legendreN n) ^ 2) -
        legendreN n * legendreU n θ ^ 2 -
        cos θ / sin θ * legendreU n θ * deriv (legendreU n) θ +
        1 / (4 * sin θ ^ 2) * legendreU n θ ^ 2 := by
  let N := legendreN n
  let s := sin θ
  let c := cos θ
  let u := legendreU n θ
  let v := deriv (legendreU n) θ
  have hN : 0 < N := legendreN_pos n
  have hs : 0 < s := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hr : √(N * s) ^ 2 = N * s := sq_sqrt (by positivity)
  have htrig : s ^ 2 + c ^ 2 = 1 := sin_sq_add_cos_sq θ
  have hsq : u ^ 2 = N * s * (legendre n).eval c ^ 2 := by
    change (√(N * s) * (legendre n).eval c) ^ 2 = _
    rw [mul_pow, hr]
  have hderiv : v - c / (2 * s) * u = -√(N * s) * s * (legendre n).derivative.eval c := by
    dsimp only [v, c, s, N, u]
    rw [(legendreU_hasDerivAt n hθ).deriv]
    ring
  have hcoef : (n : ℝ) ^ 2 + (c / (2 * s)) ^ 2 = N ^ 2 - N + 1 / (4 * s ^ 2) := by
    have h : (c / (2 * s)) ^ 2 + 1 / 4 = 1 / (4 * s ^ 2) := by
      field_simp
      linarith
    dsimp only [N]
    unfold legendreN
    linarith only [h, show ((n : ℝ) + 1 / 2) ^ 2 = (n : ℝ) ^ 2 + n + 1 / 4 by ring]
  have hcos : 1 - c ^ 2 = s ^ 2 := by linarith only [htrig]
  have hc' : 2 * (c / (2 * s)) = c / s := by field_simp
  have hN' : N ^ 2 * (v / N) ^ 2 = v ^ 2 := by
    field_simp
  calc
    _ = (v - c / (2 * s) * u) ^ 2 + (n : ℝ) ^ 2 * u ^ 2 := by
      rw [christoffelKernel_self_eq hn]
      change 2 * N * s * (((1 - c ^ 2) * (legendre n).derivative.eval c ^ 2 +
        (n : ℝ) ^ 2 * (legendre n).eval c ^ 2) / 2) =
        (v - c / (2 * s) * u) ^ 2 + (n : ℝ) ^ 2 * u ^ 2
      rw [hderiv, hsq, hcos, mul_pow, mul_pow, neg_pow, hr]
      ring
    _ = v ^ 2 - (2 * (c / (2 * s))) * u * v + ((n : ℝ) ^ 2 + (c / (2 * s)) ^ 2) * u ^ 2 := by
      ring
    _ = _ := by
      change _ = N ^ 2 * (u ^ 2 + (v / N) ^ 2) -
        N * u ^ 2 - c / s * u * v + 1 / (4 * s ^ 2) * u ^ 2
      rw [hc', hcoef, mul_add, hN']
      ring

private theorem legendreKernel_self_sum (n : ℕ) (x : ℝ) :
    christoffelKernel n x x = ∑ j ∈ range n, legendreN j * (legendre j).eval x ^ 2 := by
  unfold christoffelKernel
  apply sum_congr rfl
  intro j hj
  simp only [legendreNormed, eval_mul, eval_C]
  change (√(legendreN j) * (legendre j).eval x) *
    (√(legendreN j) * (legendre j).eval x) = _
  rw [← sq, mul_pow, sq_sqrt (legendreN_pos j).le]

private theorem legendreKernel_self_half_le {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    1 / 2 ≤ christoffelKernel n x x := by
  rw [legendreKernel_self_sum]
  have h := sum_le_sum_of_subset_of_nonneg (f := fun j =>
    legendreN j * (legendre j).eval x ^ 2) (range_mono hn)
    (fun j _ _ => mul_nonneg (legendreN_pos j).le (sq_nonneg _))
  simpa [legendreN, legendre, jacobi_zero] using h

private theorem legendre_christoffel_nonneg_le_two {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    0 ≤ christoffel n x ∧ christoffel n x ≤ 2 := by
  have h := legendreKernel_self_half_le hn x
  unfold christoffel
  refine ⟨inv_nonneg.mpr (by linarith), ?_⟩
  have hb := (inv_le_inv₀ (by linarith : 0 < christoffelKernel n x x)
    (by norm_num : (0 : ℝ) < 1 / 2)).mpr h
  norm_num at hb
  exact hb

private theorem legendre_eval_cos_angleDist_sq (j : ℕ) (θ : ℝ) :
    (legendre j).eval (cos θ) ^ 2 = (legendre j).eval (cos (angleDist θ)) ^ 2 := by
  unfold angleDist
  by_cases h : θ ≤ π - θ
  · rw [min_eq_left h]
  · rw [min_eq_right (le_of_not_ge h), cos_pi_sub]
    change (jacobi 0 j).eval (cos θ) ^ 2 = (jacobi 0 j).eval (-cos θ) ^ 2
    rw [jacobi_eval_neg, mul_pow, ← pow_mul, mul_comm j 2, pow_mul]
    norm_num

private theorem legendreN_sum_range (m : ℕ) :
    ∑ j ∈ range m, legendreN j = (m : ℝ) ^ 2 / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, Nat.cast_succ, legendreN]
    ring

private theorem legendre_christoffel_le_of_angleDist_le {A : ℝ} (hA : 2 ≤ A)
    {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hθ : θ ∈ Icc 0 π)
    (hsmall : angleDist θ ≤ A / n) :
    christoffel n (cos θ) ≤ 8 * A ^ 2 / (n : ℝ) ^ 2 := by
  let m := ⌊(n : ℝ) / A⌋₊ + 1
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hA' : 0 < A := by linarith
  have hd : 0 ≤ angleDist θ := le_min hθ.1 (sub_nonneg.mpr hθ.2)
  have hm : m ≤ n := by
    apply Nat.succ_le_of_lt
    exact (Nat.floor_lt (by positivity)).mpr (div_lt_self hn' (by linarith))
  have hmn : (n : ℝ) / A < (m : ℝ) := by
    simpa only [m, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((n : ℝ) / A)
  have hterm : ∀ j ∈ range m,
      1 / 4 * legendreN j ≤ legendreN j * (legendre j).eval (cos θ) ^ 2 := by
    intro j hj
    have hjn : (j : ℝ) ≤ (n : ℝ) / A := calc
      (j : ℝ) ≤ (⌊(n : ℝ) / A⌋₊ : ℝ) := by
        exact_mod_cast (show j ≤ ⌊(n : ℝ) / A⌋₊ by
          have := mem_range.mp hj
          dsimp [m] at this
          omega)
      _ ≤ _ := Nat.floor_le (by positivity)
    have hjd : (j : ℝ) * angleDist θ ≤ 1 := calc
      _ ≤ ((n : ℝ) / A) * (A / n) :=
        mul_le_mul hjn hsmall hd (by positivity)
      _ = 1 := by field_simp
    have hp := (abs_legendre_eval_cos_sub_one_le j (angleDist θ)).trans
      (show (j : ℝ) ^ 2 * angleDist θ ^ 2 / 2 ≤ 1 / 2 by
        have hs := pow_le_pow_left₀ (by positivity : 0 ≤ (j : ℝ) * angleDist θ) hjd 2
        rw [mul_pow, one_pow] at hs
        linarith)
    have hp' : 1 / 2 ≤ (legendre j).eval (cos (angleDist θ)) := by
      linarith only [(abs_le.mp hp).1]
    rw [legendre_eval_cos_angleDist_sq, mul_comm (1 / 4 : ℝ)]
    apply mul_le_mul_of_nonneg_left _ (legendreN_pos j).le
    exact (show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num) ▸
      pow_le_pow_left₀ (by norm_num) hp' 2
  have hK : (n : ℝ) ^ 2 / (8 * A ^ 2) ≤ christoffelKernel n (cos θ) (cos θ) := calc
    _ = (1 / 4) * (((n : ℝ) / A) ^ 2 / 2) := by ring
    _ ≤ (1 / 4) * ((m : ℝ) ^ 2 / 2) := by
      have hs := pow_le_pow_left₀ (by positivity : 0 ≤ (n : ℝ) / A) hmn.le 2
      linarith
    _ = ∑ j ∈ range m, 1 / 4 * legendreN j := by rw [← mul_sum, legendreN_sum_range]
    _ ≤ ∑ j ∈ range m, legendreN j * (legendre j).eval (cos θ) ^ 2 := sum_le_sum hterm
    _ ≤ _ := by
      rw [legendreKernel_self_sum]
      exact sum_le_sum_of_subset_of_nonneg (range_mono hm)
        (fun j _ _ => mul_nonneg (legendreN_pos j).le (sq_nonneg _))
  unfold christoffel
  rw [← inv_div]
  exact (inv_le_inv₀ (by have := legendreKernel_self_half_le hn (cos θ); linarith)
    (by positivity)).mpr hK

private theorem legendre_abs_prod_sub_le {a b a' b' B : ℝ} (hb : |b| ≤ B) (ha' : |a'| ≤ B) :
    |a * b - a' * b'| ≤ B * (|a - a'| + |b - b'|) := calc
  _ = |(a - a') * b + a' * (b - b')| := by ring_nf
  _ ≤ |(a - a') * b| + |a' * (b - b')| := abs_add_le _ _
  _ = |a - a'| * |b| + |a'| * |b - b'| := by rw [abs_mul, abs_mul]
  _ ≤ |a - a'| * B + B * |b - b'| :=
    add_le_add (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
      (mul_le_mul_of_nonneg_right ha' (abs_nonneg _))
  _ = _ := by ring

private theorem legendre_abs_sq_sub_le {a b B : ℝ} (ha : |a| ≤ B) (hb : |b| ≤ B) :
    |a ^ 2 - b ^ 2| ≤ 2 * B * |a - b| := by
  simpa only [pow_two, ← two_mul, ← mul_assoc, mul_comm B (2 : ℝ)] using
    legendre_abs_prod_sub_le ha hb (a := a) (b' := b)

private theorem legendre_firstOrder_components :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ n : ℕ, 1 ≤ n → ∀ θ ∈ Ioo 0 π, 1 / legendreN n ≤ angleDist θ →
      |legendreU n θ| ≤ B ∧ |deriv (legendreU n) θ / legendreN n| ≤ B ∧
        |√(2 / π) * cos (legendrePhase n θ)| ≤ B ∧
        |- (√(2 / π) * sin (legendrePhase n θ))| ≤ B ∧
      |legendreU n θ - √(2 / π) * cos (legendrePhase n θ)| +
        |deriv (legendreU n) θ / legendreN n - -(√(2 / π) * sin (legendrePhase n θ))|
        ≤ B / (legendreN n * angleDist θ) := by
  obtain ⟨C, hC⟩ := legendreU_first_order
  let B := |C| + √(2 / π) + 1
  have hB : 1 ≤ B := by
    dsimp [B]
    linarith only [abs_nonneg C, sqrt_nonneg (2 / π)]
  refine ⟨B, hB, ?_⟩
  intro n hn θ hθ hd
  obtain ⟨herr, hval⟩ := hC n hn θ hθ hd
  have hCB : C ≤ B := by
    dsimp [B]
    linarith only [le_abs_self C, sqrt_nonneg (2 / π)]
  have hA : √(2 / π) ≤ B := by
    dsimp [B]
    linarith only [abs_nonneg C]
  have hN := legendreN_pos n
  have hd' : 0 < angleDist θ := lt_of_lt_of_le (by positivity) hd
  have hv : |deriv (legendreU n) θ / legendreN n| =
      |deriv (legendreU n) θ| / legendreN n := by
    rw [abs_div, abs_of_pos (legendreN_pos n)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (le_add_of_nonneg_right (by have := legendreN_pos n; positivity)).trans (hval.trans hCB)
  · rw [hv]
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans (hval.trans hCB)
  · rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
    exact (mul_le_of_le_one_right (sqrt_nonneg _) (abs_cos_le_one _)).trans hA
  · rw [abs_neg, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
    exact (mul_le_of_le_one_right (sqrt_nonneg _) (abs_sin_le_one _)).trans hA
  · rw [sub_neg_eq_add]
    exact herr.trans (div_le_div_of_nonneg_right hCB (by positivity))

private theorem legendreKernel_rescaled_eq {n : ℕ} (hn : 1 ≤ n) {θ : ℝ}
    (hθ : θ ∈ Ioo 0 π) :
    (2 * sin θ / legendreN n) * christoffelKernel n (cos θ) (cos θ) =
      legendreU n θ ^ 2 + (deriv (legendreU n) θ / legendreN n) ^ 2 -
        legendreU n θ ^ 2 / legendreN n -
        cos θ / (legendreN n * sin θ) * legendreU n θ *
          (deriv (legendreU n) θ / legendreN n) +
        legendreU n θ ^ 2 / (4 * (legendreN n * sin θ) ^ 2) := by
  have hN := legendreN_pos n
  have hs := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  calc
    _ = (2 * legendreN n * sin θ * christoffelKernel n (cos θ) (cos θ)) /
        legendreN n ^ 2 := by field_simp
    _ = _ := by
      rw [christoffelKernel_cos_eq hn hθ]
      field_simp

private theorem legendreKernel_relative_bound :
    ∃ E : ℝ, 0 < E ∧ ∀ n : ℕ, 1 ≤ n → ∀ θ ∈ Ioo 0 π, 1 / legendreN n ≤ angleDist θ →
      |(π * sin θ / n) * christoffelKernel n (cos θ) (cos θ) - 1| ≤ E / (n * angleDist θ) := by
  obtain ⟨B, hB, hbounds⟩ := legendre_firstOrder_components
  let E₀ := B ^ 2 * (2 + 2 * π + π ^ 2)
  have hE₀ : 0 < E₀ := by dsimp [E₀]; positivity
  refine ⟨π * E₀ + π / 2, by positivity, ?_⟩
  intro n hn θ hθ hd
  let N := legendreN n
  let d := angleDist θ
  let s := sin θ
  let c := cos θ
  let t := N * d
  let u := legendreU n θ
  let v := deriv (legendreU n) θ / N
  let a := √(2 / π) * cos (legendrePhase n θ)
  let b := -(√(2 / π) * sin (legendrePhase n θ))
  let K := christoffelKernel n (cos θ) (cos θ)
  let W := (2 * s / N) * K
  have hN : 0 < N := legendreN_pos n
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hNd : (n : ℝ) ≤ N := by dsimp [N, legendreN]; linarith
  have hNn : N / (n : ℝ) ≤ 2 := by
    apply (div_le_iff₀ hn').mpr
    dsimp [N, legendreN]
    linarith
  have hs : 0 < s := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hd' : 0 < d := lt_of_lt_of_le (by positivity : 0 < 1 / N) hd
  have hdπ : d ≤ π := (min_le_left _ _).trans hθ.2.le
  have ht : 1 ≤ t := by
    have := (div_le_iff₀ hN).mp hd
    simpa only [t, N, d, mul_comm] using this
  have ht' : 0 < t := by linarith
  obtain ⟨hu, hv, ha, hb, herr⟩ := hbounds n hn θ hθ hd
  change |u| ≤ B at hu
  change |v| ≤ B at hv
  change |a| ≤ B at ha
  change |b| ≤ B at hb
  change |u - a| + |v - b| ≤ B / t at herr
  have hab : a ^ 2 + b ^ 2 = 2 / π := by
    dsimp [a, b]
    rw [neg_sq, mul_pow, mul_pow, sq_sqrt (by positivity : 0 ≤ 2 / π), ← mul_add,
      cos_sq_add_sin_sq, mul_one]
  have hV : |u ^ 2 + v ^ 2 - 2 / π| ≤ 2 * B ^ 2 / t := calc
    _ = |(u ^ 2 - a ^ 2) + (v ^ 2 - b ^ 2)| := by rw [← hab]; ring_nf
    _ ≤ |u ^ 2 - a ^ 2| + |v ^ 2 - b ^ 2| := abs_add_le _ _
    _ ≤ 2 * B * |u - a| + 2 * B * |v - b| :=
      add_le_add (legendre_abs_sq_sub_le hu ha) (legendre_abs_sq_sub_le hv hb)
    _ = 2 * B * (|u - a| + |v - b|) := by ring
    _ ≤ 2 * B * (B / t) := mul_le_mul_of_nonneg_left herr (by positivity)
    _ = _ := by ring
  have hu₂ : u ^ 2 ≤ B ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg u) hu 2
  have hds : d / s ≤ π := by
    have h := (legendre_sin_angleDist ⟨hθ.1.le, hθ.2.le⟩).1
    change 2 / π * d ≤ s at h
    have h' : 2 * d ≤ s * π := by
      rw [div_mul_eq_mul_div] at h
      exact (div_le_iff₀ pi_pos).mp h
    apply (div_le_iff₀ hs).mpr
    nlinarith only [h', hd'.le]
  have hUc : |c * (d / s) * u * v| ≤ π * B ^ 2 := calc
    _ = |c| * (d / s) * |u| * |v| := by simp only [abs_mul, abs_of_pos (by positivity : 0 < d / s)]
    _ ≤ 1 * π * B * B := by
      gcongr
      exact abs_cos_le_one θ
    _ = _ := by ring
  have hR : |(d / s) ^ 2 * u ^ 2 / (4 * t)| ≤ π ^ 2 * B ^ 2 := by
    rw [abs_of_nonneg (by positivity)]
    calc
      _ ≤ (d / s) ^ 2 * u ^ 2 := div_le_self (by positivity) (by linarith)
      _ ≤ _ := by gcongr
  have hW : W = u ^ 2 + v ^ 2 +
      (-(d * u ^ 2) - c * (d / s) * u * v + (d / s) ^ 2 * u ^ 2 / (4 * t)) / t := by
    change (2 * sin θ / legendreN n) * K = _
    rw [legendreKernel_rescaled_eq hn hθ]
    change u ^ 2 + v ^ 2 - u ^ 2 / N - c / (N * s) * u * v +
      u ^ 2 / (4 * (N * s) ^ 2) = _
    dsimp only [t]
    field_simp
    ring
  have hrem : |-(d * u ^ 2) - c * (d / s) * u * v + (d / s) ^ 2 * u ^ 2 / (4 * t)| ≤
      π * B ^ 2 + π * B ^ 2 + π ^ 2 * B ^ 2 := calc
    _ ≤ |-(d * u ^ 2) - c * (d / s) * u * v| + |(d / s) ^ 2 * u ^ 2 / (4 * t)| :=
      abs_add_le _ _
    _ ≤ |-(d * u ^ 2)| + |c * (d / s) * u * v| + |(d / s) ^ 2 * u ^ 2 / (4 * t)| := by
      apply add_le_add _ le_rfl
      simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le (-(d * u ^ 2)) (-(c * (d / s) * u * v))
    _ ≤ _ := by
      rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ d * u ^ 2)]
      exact add_le_add (add_le_add (by gcongr) hUc) hR
  have hW' : |W - 2 / π| ≤ E₀ / t := calc
    _ = |(u ^ 2 + v ^ 2 - 2 / π) +
        (-(d * u ^ 2) - c * (d / s) * u * v + (d / s) ^ 2 * u ^ 2 / (4 * t)) / t| := by
      rw [hW]
      ring_nf
    _ ≤ |u ^ 2 + v ^ 2 - 2 / π| +
        |(-(d * u ^ 2) - c * (d / s) * u * v + (d / s) ^ 2 * u ^ 2 / (4 * t)) / t| :=
      abs_add_le _ _
    _ ≤ 2 * B ^ 2 / t + (π * B ^ 2 + π * B ^ 2 + π ^ 2 * B ^ 2) / t := by
      rw [abs_div, abs_of_pos ht']
      exact add_le_add hV (div_le_div_of_nonneg_right hrem ht'.le)
    _ = _ := by dsimp [E₀]; ring
  have hrel : (π * s / n) * K - 1 = π / 2 * (N / n) * (W - 2 / π) + 1 / (2 * (n : ℝ)) := by
    dsimp only [W]
    have hN' : N = (n : ℝ) + 1 / 2 := rfl
    field_simp
    rw [hN']
    ring
  change |(π * s / n) * K - 1| ≤ _
  rw [hrel]
  calc
    _ ≤ |π / 2 * (N / n) * (W - 2 / π)| + |1 / (2 * (n : ℝ))| := abs_add_le _ _
    _ = (π / 2 * (N / n)) * |W - 2 / π| + 1 / (2 * (n : ℝ)) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < π / 2 * (N / n)),
        abs_of_pos (by positivity : 0 < 1 / (2 * (n : ℝ)))]
    _ ≤ (π / 2 * 2) * (E₀ / t) + 1 / (2 * (n : ℝ)) := by gcongr
    _ ≤ π * (E₀ / (n * d)) + (π / 2) / (n * d) := by
      rw [div_mul_cancel₀ _ two_ne_zero]
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ pi_pos.le
        dsimp only [t]
        gcongr
      · apply (le_div_iff₀ (by positivity : 0 < (n : ℝ) * d)).mpr
        convert (show d / 2 ≤ π / 2 by linarith) using 1
        field_simp
    _ = _ := by ring

/-- `lower_bound.md`, Proposition 8.4, (L1): `|λ_n(cos θ) - π sin θ / n| ≤ C_L / n²` for all
`n ≥ 1` and `θ ∈ [0, π]`. -/
theorem abs_christoffel_sub_le :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ θ ∈ Icc 0 π,
      |christoffel n (cos θ) - π * sin θ / n| ≤ C / (n : ℝ) ^ 2 := by
  obtain ⟨E, hE, hrel⟩ := legendreKernel_relative_bound
  let A := max 2 (2 * E)
  have hA : 2 ≤ A := le_max_left _ _
  have hEA : 2 * E ≤ A := le_max_right _ _
  refine ⟨max (8 * A ^ 2 + π * A) (2 * π * E), ?_⟩
  intro n hn θ hθ
  let d := angleDist θ
  let a := π * sin θ / n
  let K := christoffelKernel n (cos θ) (cos θ)
  let L := christoffel n (cos θ)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnN : (n : ℝ) ≤ legendreN n := by unfold legendreN; linarith
  have hs := sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hs_d : sin θ ≤ d := (legendre_sin_angleDist hθ).2
  have hL : 0 ≤ L := (legendre_christoffel_nonneg_le_two hn _).1
  change |L - a| ≤ _
  by_cases hsmall : d ≤ A / n
  · have hbound : L ≤ 8 * A ^ 2 / (n : ℝ) ^ 2 :=
      legendre_christoffel_le_of_angleDist_le hA hn hθ hsmall
    have ha' : a ≤ π * A / (n : ℝ) ^ 2 := calc
      _ ≤ π * (A / n) / n := by dsimp only [a]; gcongr; exact hs_d.trans hsmall
      _ = _ := by ring
    calc
      _ ≤ L + a := by
        simpa only [sub_eq_add_neg, abs_neg, abs_of_nonneg hL, abs_of_nonneg ha] using
          abs_add_le L (-a)
      _ ≤ 8 * A ^ 2 / (n : ℝ) ^ 2 + π * A / (n : ℝ) ^ 2 := add_le_add hbound ha'
      _ = (8 * A ^ 2 + π * A) / (n : ℝ) ^ 2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hdA : A / n ≤ d := (lt_of_not_ge hsmall).le
    have hd : 0 < d := lt_of_lt_of_le (by positivity : 0 < A / (n : ℝ)) hdA
    have hθ' : θ ∈ Ioo 0 π := by
      have hd₁ : d ≤ θ := min_le_left _ _
      have hd₂ : d ≤ π - θ := min_le_right _ _
      exact ⟨hd.trans_le hd₁, by linarith⟩
    have hN := legendreN_pos n
    have hdN : 1 / legendreN n ≤ d := calc
      _ ≤ 1 / (n : ℝ) := one_div_le_one_div_of_le hn' hnN
      _ ≤ A / n := by gcongr; linarith
      _ ≤ _ := hdA
    have hndA : A ≤ (n : ℝ) * d := by
      rw [mul_comm]
      exact (div_le_iff₀ hn').mp hdA
    have herr : |a * K - 1| ≤ E / (n * d) :=
      hrel n hn θ hθ' hdN
    have hhalf : |a * K - 1| ≤ 1 / 2 := herr.trans
      ((div_le_iff₀ (by positivity : 0 < (n : ℝ) * d)).mpr (by linarith))
    have hK : 0 < K := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
      (legendreKernel_self_half_le hn _)
    have hL' : L ≤ 2 * a := by
      change K⁻¹ ≤ _
      rw [← one_div]
      apply (div_le_iff₀ hK).mpr
      linarith only [(abs_le.mp hhalf).1]
    have hidentity : L - a = -L * (a * K - 1) := by
      change K⁻¹ - a = -K⁻¹ * (a * K - 1)
      rw [← one_div]
      field_simp
      ring
    have had : a ≤ π * d / n := by
      dsimp only [a]
      gcongr
    rw [hidentity, abs_mul, abs_neg, abs_of_nonneg hL]
    calc
      _ ≤ (2 * a) * (E / (n * d)) := by gcongr
      _ ≤ (2 * (π * d / n)) * (E / (n * d)) := by gcongr
      _ = (2 * π * E) / (n : ℝ) ^ 2 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)

private theorem legendre_abs_sub_le_add (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le a 0 b

private theorem legendre_secondOrder_phase (n : ℕ) {θ : ℝ} (hs : sin θ ≠ 0) :
    (√(2 / π) * cos (legendrePhase n θ)) ^ 2 + cos θ / sin θ *
      (√(2 / π) * cos (legendrePhase n θ)) * (-(√(2 / π) * sin (legendrePhase n θ))) =
      1 / π + cos (2 * (n : ℝ) * θ) / (π * sin θ) := by
  let φ := legendrePhase n θ
  have hφ : 2 * φ = (2 * (n : ℝ) + 1) * θ - π / 2 := by
    dsimp [φ, legendrePhase, legendreN]
    ring
  have htrig : sin θ * cos (2 * φ) - cos θ * sin (2 * φ) = cos (2 * (n : ℝ) * θ) := by
    rw [hφ, cos_sub, sin_sub, cos_pi_div_two, sin_pi_div_two]
    calc
      _ = cos (((2 * (n : ℝ) + 1) * θ) - θ) := by rw [cos_sub]; ring
      _ = _ := by congr 1; ring
  change (√(2 / π) * cos φ) ^ 2 + cos θ / sin θ * (√(2 / π) * cos φ) *
    (-(√(2 / π) * sin φ)) = _
  rw [mul_pow, sq_sqrt (by positivity)]
  calc
    _ = 1 / π + (sin θ * cos (2 * φ) - cos θ * sin (2 * φ)) / (π * sin θ) := by
      rw [cos_two_mul, sin_two_mul]
      have hr := sq_sqrt (show 0 ≤ 2 / π by positivity)
      field_simp [pi_ne_zero, hs] at hr ⊢
      linear_combination -(cos θ * cos φ * sin φ) * hr
    _ = _ := by rw [htrig]

private theorem legendreKernel_secondOrder {δ : ℝ} (hδ : 0 < δ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, 1 ≤ n → 1 / δ ≤ (n : ℝ) → ∀ θ ∈ Icc δ (π - δ),
      |christoffelKernel n (cos θ) (cos θ) - (n : ℝ) / (π * sin θ) +
        cos (2 * (n : ℝ) * θ) / (2 * π * sin θ ^ 2)| ≤ D / (n : ℝ) := by
  obtain ⟨B, hB, hFirst⟩ := legendre_firstOrder_components
  obtain ⟨E, hEnergy⟩ := legendreU_energy hδ
  let l := 2 / π * δ
  have hl : 0 < l := by dsimp [l]; positivity
  let D := 2 * |E| + 2 * B ^ 2 / δ + B ^ 2 / (δ * l) + B ^ 2 / (4 * l ^ 2)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨D / (2 * l), by positivity, ?_⟩
  intro n hn hnδ θ hθ
  have hθ' : θ ∈ Ioo 0 π := ⟨hδ.trans_le hθ.1, by linarith [hθ.2]⟩
  have hθ'' : θ ∈ Icc 0 π := ⟨hθ'.1.le, hθ'.2.le⟩
  have hdist : δ ≤ angleDist θ := le_min hθ.1 (by linarith [hθ.2])
  let r := (n : ℝ)
  let N := legendreN n
  let s := sin θ
  let u := legendreU n θ
  let v := deriv (legendreU n) θ / N
  let a := √(2 / π) * cos (legendrePhase n θ)
  let b := -(√(2 / π) * sin (legendrePhase n θ))
  let K := christoffelKernel n (cos θ) (cos θ)
  let z := cos (2 * r * θ)
  have hr : 1 ≤ r := by dsimp only [r]; exact_mod_cast hn
  have hr0 : 0 < r := by linarith
  have hN : 0 < N := legendreN_pos n
  have hrN : r ≤ N := by dsimp [r, N, legendreN]; linarith
  have hNr : N ≤ 2 * r := by dsimp [N, legendreN]; linarith only [hr]
  have hls : l ≤ s := (mul_le_mul_of_nonneg_left hdist (by positivity)).trans
    (legendre_sin_angleDist hθ'').1
  have hs : 0 < s := hl.trans_le hls
  have hsmall : 1 / N ≤ angleDist θ := by
    apply le_trans _ hdist
    apply (div_le_iff₀ hN).2
    have hnr : 1 ≤ δ * r := by
      have := (div_le_iff₀ hδ).1 hnδ
      nlinarith only [this]
    exact hnr.trans (mul_le_mul_of_nonneg_left hrN hδ.le)
  obtain ⟨hu, hv, ha, hb, hdiff⟩ := hFirst n hn θ hθ' hsmall
  have hdiff' : |u - a| + |v - b| ≤ B / (r * δ) :=
    hdiff.trans (div_le_div_of_nonneg_left (by linarith) (by positivity)
      (mul_le_mul hrN hdist hδ.le hN.le))
  have hu2 : u ^ 2 ≤ B ^ 2 := by
    calc u ^ 2 = |u| ^ 2 := by rw [sq_abs]
      _ ≤ B ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hu 2
  have hsquare : |u ^ 2 - a ^ 2| ≤ (2 * B ^ 2 / δ) / r := calc
    _ ≤ 2 * B * |u - a| := legendre_abs_sq_sub_le hu ha
    _ ≤ 2 * B * (B / (r * δ)) := by
      gcongr
      exact (le_add_of_nonneg_right (abs_nonneg (v - b))).trans hdiff'
    _ = _ := by ring
  have hprod : |u * v - a * b| ≤ (B ^ 2 / δ) / r := calc
    _ ≤ B * (|u - a| + |v - b|) := legendre_abs_prod_sub_le hv ha
    _ ≤ B * (B / (r * δ)) := by gcongr
    _ = _ := by ring
  have hcot : |cos θ / s| ≤ 1 / l := by
    rw [abs_div, abs_of_pos hs]
    exact div_le_div₀ zero_le_one (abs_cos_le_one θ) hl hls
  have henergy : |N * (u ^ 2 + v ^ 2 - 2 / π)| ≤ 2 * |E| / r := calc
    _ = N * |u ^ 2 + v ^ 2 - 2 / π| := by rw [abs_mul, abs_of_pos hN]
    _ ≤ (2 * r) * (|E| / r ^ 2) :=
      mul_le_mul hNr ((hEnergy n hn θ hθ).trans
        (div_le_div_of_nonneg_right (le_abs_self E) (by positivity))) (abs_nonneg _) (by positivity)
    _ = _ := by field_simp
  have hcotR : |cos θ / s * (u * v - a * b)| ≤ (B ^ 2 / (δ * l)) / r := calc
    _ = |cos θ / s| * |u * v - a * b| := abs_mul _ _
    _ ≤ (1 / l) * ((B ^ 2 / δ) / r) := mul_le_mul hcot hprod (abs_nonneg _) (by positivity)
    _ = _ := by ring
  have hlast : |u ^ 2 / (4 * N * s ^ 2)| ≤ (B ^ 2 / (4 * l ^ 2)) / r := calc
    _ = u ^ 2 / (4 * N * s ^ 2) := abs_of_nonneg (by positivity)
    _ ≤ B ^ 2 / (4 * r * l ^ 2) := by gcongr
    _ = _ := by ring
  have hK : 2 * s * K = N * (u ^ 2 + v ^ 2) - u ^ 2 - cos θ / s * u * v +
      u ^ 2 / (4 * N * s ^ 2) := calc
    _ = N * ((2 * s / N) * K) := by field_simp
    _ = _ := by
      change N * ((2 * sin θ / legendreN n) * christoffelKernel n (cos θ) (cos θ)) = _
      rw [legendreKernel_rescaled_eq hn hθ']
      change N * (u ^ 2 + v ^ 2 - u ^ 2 / N - cos θ / (N * s) * u * v +
        u ^ 2 / (4 * (N * s) ^ 2)) = _
      field_simp
  have hmain : 2 * r / π - z / (π * s) = N * (2 / π) - (a ^ 2 + cos θ / s * a * b) := by
    have h := legendre_secondOrder_phase n (show sin θ ≠ 0 from hs.ne')
    change a ^ 2 + cos θ / s * a * b = 1 / π + z / (π * s) at h
    rw [h]
    dsimp [N, legendreN, r]
    ring
  -- The phase identity isolates the leading and oscillatory terms of the kernel.
  have hidentity : K - r / (π * s) + z / (2 * π * s ^ 2) =
      (N * (u ^ 2 + v ^ 2 - 2 / π) - (u ^ 2 - a ^ 2) -
        cos θ / s * (u * v - a * b) + u ^ 2 / (4 * N * s ^ 2)) / (2 * s) := calc
    _ = (2 * s * K - (2 * r / π - z / (π * s))) / (2 * s) := by field_simp; ring
    _ = _ := by rw [hK, hmain]; ring
  change |K - r / (π * s) + z / (2 * π * s ^ 2)| ≤ D / (2 * l) / r
  rw [hidentity, abs_div, abs_of_pos (by positivity : 0 < 2 * s)]
  calc
    _ ≤ (D / r) / (2 * s) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      calc
        _ ≤ |N * (u ^ 2 + v ^ 2 - 2 / π) - (u ^ 2 - a ^ 2) - cos θ / s * (u * v - a * b)| +
            |u ^ 2 / (4 * N * s ^ 2)| := abs_add_le _ _
        _ ≤ (|N * (u ^ 2 + v ^ 2 - 2 / π) - (u ^ 2 - a ^ 2)| +
            |cos θ / s * (u * v - a * b)|) + |u ^ 2 / (4 * N * s ^ 2)| :=
          add_le_add (legendre_abs_sub_le_add _ _) le_rfl
        _ ≤ (|N * (u ^ 2 + v ^ 2 - 2 / π)| + |u ^ 2 - a ^ 2|) +
            |cos θ / s * (u * v - a * b)| + |u ^ 2 / (4 * N * s ^ 2)| :=
          add_le_add (add_le_add (legendre_abs_sub_le_add _ _) le_rfl) le_rfl
        _ ≤ 2 * |E| / r + (2 * B ^ 2 / δ) / r + (B ^ 2 / (δ * l)) / r +
            (B ^ 2 / (4 * l ^ 2)) / r :=
              add_le_add (add_le_add (add_le_add henergy hsquare) hcotR) hlast
        _ = D / r := by dsimp [D]; ring
    _ ≤ (D / r) / (2 * l) := by
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
    _ = _ := by ring

/-- `lower_bound.md`, Proposition 8.4, (L2): on `[δ, π - δ]`,
`λ_n(cos θ) = π sin θ / n + π cos 2nθ / (2n²) + O_δ(n⁻³)`. -/
theorem abs_christoffel_sub_second_order_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ θ ∈ Icc δ (π - δ),
      |christoffel n (cos θ) - π * sin θ / n - π * cos (2 * n * θ) / (2 * (n : ℝ) ^ 2)| ≤
        C / (n : ℝ) ^ 3 := by
  obtain ⟨D, hD, hKernel⟩ := legendreKernel_secondOrder hδ
  obtain ⟨C, hFirst⟩ := abs_christoffel_sub_le
  let l := 2 / π * δ
  let B := 1 / (2 * π * l ^ 2)
  let E := π * (|C| * B + (π + |C|) * D)
  let F := (2 + π + π / 2) * (1 / δ) ^ 3
  have hl : 0 < l := by dsimp [l]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  refine ⟨E + F, ?_⟩
  intro n hn θ hθ
  have hθ' : θ ∈ Ioo 0 π := ⟨hδ.trans_le hθ.1, by linarith [hθ.2]⟩
  have hθ'' : θ ∈ Icc 0 π := ⟨hθ'.1.le, hθ'.2.le⟩
  have hdist : δ ≤ angleDist θ := le_min hθ.1 (by linarith [hθ.2])
  let r := (n : ℝ)
  let s := sin θ
  let a := π * s
  let z := cos (2 * r * θ)
  let L := christoffel n (cos θ)
  have hr : 1 ≤ r := by dsimp only [r]; exact_mod_cast hn
  have hr0 : 0 < r := by linarith
  have hls : l ≤ s := (mul_le_mul_of_nonneg_left hdist (by positivity)).trans
    (legendre_sin_angleDist hθ'').1
  have hs : 0 < s := hl.trans_le hls
  have ha : 0 < a := by dsimp [a]; positivity
  have haz : |z| ≤ 1 := abs_cos_le_one _
  have haπ : a ≤ π := by
    dsimp [a]
    exact (mul_le_mul_of_nonneg_left (sin_le_one θ) pi_pos.le).trans_eq (mul_one π)
  have hL := legendre_christoffel_nonneg_le_two hn (cos θ)
  change 0 ≤ L ∧ L ≤ 2 at hL
  change |L - a / r - π * z / (2 * r ^ 2)| ≤ (E + F) / r ^ 3
  by_cases hnδ : 1 / δ ≤ r
  · let K := christoffelKernel n (cos θ) (cos θ)
    let b := z / (2 * π * s ^ 2)
    let R := K - r / a + b
    have hR : |R| ≤ D / r := hKernel n hn hnδ θ hθ
    have hb : |b| ≤ B := by
      dsimp [b, B]
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * π * s ^ 2)]
      gcongr
    have hL₁ : |L - a / r| ≤ |C| / r ^ 2 := by
      exact (hFirst n hn θ hθ'').trans (div_le_div_of_nonneg_right (le_abs_self C) (by positivity))
    have hL₂ : L ≤ (π + |C|) / r := by
      have hLdiff := le_abs_self (L - a / r)
      have hA : a / r ≤ π / r := by gcongr
      have hC : |C| / r ^ 2 ≤ |C| / r := by
        gcongr
        nlinarith only [hr, mul_nonneg hr0.le (sub_nonneg.mpr hr)]
      rw [add_div]
      linarith only [hLdiff, hL₁, hA, hC]
    have hK : 0 < K := by
      have h := legendreKernel_self_half_le hn (cos θ)
      change 1 / 2 ≤ K at h
      linarith
    have hLK : L * K = 1 := inv_mul_cancel₀ hK.ne'
    -- Invert the kernel expansion using the uniform estimate for the first-order error.
    have hshift : L - a / r = (a / r) * (L * b - L * R) := calc
      _ = (a / r) * (L * (r / a) - 1) := by field_simp
      _ = _ := by congr 1; dsimp [R]; linear_combination hLK
    have hsecond : π * z / (2 * r ^ 2) = a / r * (a / r * b) := by
      dsimp [a, b]
      field_simp
    have hinv : L - a / r - π * z / (2 * r ^ 2) =
        (a / r) * ((L - a / r) * b - L * R) := by
      rw [hsecond]
      nth_rewrite 1 [hshift]
      ring
    rw [hinv, abs_mul, abs_of_nonneg (by positivity : 0 ≤ a / r)]
    calc
      _ ≤ (a / r) * (|(L - a / r) * b| + |L * R|) := by
        gcongr
        exact legendre_abs_sub_le_add _ _
      _ ≤ (π / r) * ((|C| / r ^ 2) * B + ((π + |C|) / r) * (D / r)) := by
        have hL0 := hL.1
        rw [abs_mul, abs_mul, abs_of_nonneg hL0]
        gcongr
      _ = E / r ^ 3 := by dsimp [E]; field_simp
      _ ≤ _ := by gcongr; linarith
  · have hQ : r ≤ 1 / δ := le_of_not_ge hnδ
    have ha₁ : |a / r| ≤ π := by
      rw [abs_of_nonneg (by positivity : 0 ≤ a / r)]
      exact (div_le_self ha.le hr).trans haπ
    have hz₁ : |π * z / (2 * r ^ 2)| ≤ π / 2 := by
      rw [abs_div, abs_mul, abs_of_pos pi_pos, abs_of_pos (by positivity : 0 < 2 * r ^ 2)]
      calc
        _ ≤ (π * 1) / (2 * r ^ 2) := by gcongr
        _ ≤ _ := by
          simp only [mul_one]
          apply div_le_div_of_nonneg_left pi_pos.le (by norm_num)
          have hs := pow_le_pow_left₀ zero_le_one hr 2
          nlinarith
    have hb : |L - a / r - π * z / (2 * r ^ 2)| ≤ 2 + π + π / 2 := calc
      _ ≤ |L - a / r| + |π * z / (2 * r ^ 2)| := legendre_abs_sub_le_add _ _
      _ ≤ |L| + |a / r| + |π * z / (2 * r ^ 2)| :=
        add_le_add (legendre_abs_sub_le_add _ _) le_rfl
      _ ≤ _ := by rw [abs_of_nonneg hL.1]; gcongr; exact hL.2
    calc
      _ ≤ 2 + π + π / 2 := hb
      _ ≤ F / r ^ 3 := by
        apply (le_div_iff₀ (by positivity)).2
        dsimp [F]
        gcongr
      _ ≤ _ := by gcongr; linarith

private theorem legendreU_on_compact {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ j : ℕ, 1 ≤ j → ∀ θ ∈ Icc δ (π - δ),
      |legendreU j θ| ≤ B ∧
        |legendreU j θ - √(2 / π) * cos (legendrePhase j θ)| ≤ B / (legendreN j * δ) := by
  obtain ⟨B, hB, hbounds⟩ := legendre_firstOrder_components
  let B' := B + √(1 / δ) + √(2 / π)
  have hB' : 0 < B' := by dsimp [B']; positivity
  have hBB' : B ≤ B' := by dsimp [B']; linarith only [sqrt_nonneg (1 / δ), sqrt_nonneg (2 / π)]
  refine ⟨B', hB', ?_⟩
  intro j hj θ hθ
  have hθ' : θ ∈ Ioo 0 π := ⟨hδ.trans_le hθ.1, by linarith [hθ.2]⟩
  have hd : δ ≤ angleDist θ := le_min hθ.1 (by linarith [hθ.2])
  have hN := legendreN_pos j
  by_cases h : 1 / legendreN j ≤ angleDist θ
  · obtain ⟨hu, _, _, _, herr⟩ := hbounds j hj θ hθ' h
    refine ⟨hu.trans hBB', ?_⟩
    calc
      _ ≤ B / (legendreN j * angleDist θ) :=
        (le_add_of_nonneg_right (abs_nonneg _)).trans herr
      _ ≤ _ := by gcongr
  · have hNδ : legendreN j * δ ≤ 1 := by
      rw [mul_comm]
      exact (le_div_iff₀ hN).mp (hd.trans (lt_of_not_ge h).le)
    have hN' : legendreN j ≤ 1 / δ := (le_div_iff₀ hδ).mpr hNδ
    have hs := sin_pos_of_pos_of_lt_pi hθ'.1 hθ'.2
    have hp := abs_legendre_eval_le_one j (cos_mem_Icc θ)
    have hu : |legendreU j θ| ≤ √(1 / δ) := calc
      _ = √(legendreN j * sin θ) * |(legendre j).eval (cos θ)| := by
        rw [legendreU, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
      _ ≤ √(legendreN j * sin θ) * 1 := by gcongr
      _ ≤ √(1 / δ) := by
        rw [mul_one]; gcongr; exact (mul_le_of_le_one_right hN.le (sin_le_one θ)).trans hN'
    have hideal : |√(2 / π) * cos (legendrePhase j θ)| ≤ √(2 / π) := by
      rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
      exact mul_le_of_le_one_right (sqrt_nonneg _) (abs_cos_le_one _)
    constructor
    · exact hu.trans (by dsimp [B']; linarith only [hB, sqrt_nonneg (2 / π)])
    · calc
        _ ≤ |legendreU j θ| + |√(2 / π) * cos (legendrePhase j θ)| := by
          simpa only [sub_eq_add_neg, abs_neg] using
            abs_add_le (legendreU j θ) (-(√(2 / π) * cos (legendrePhase j θ)))
        _ ≤ √(1 / δ) + √(2 / π) := add_le_add hu hideal
        _ ≤ B' := by dsimp [B']; linarith
        _ ≤ B' / (legendreN j * δ) := (le_div_iff₀ (by positivity)).mpr
          (mul_le_of_le_one_right hB'.le hNδ)

/-- `lower_bound.md`, Corollary 8.5, (T2): on `[δ, π - δ]`, for fixed `k`,
`n λ_n(cos θ) φ_{n-1-k}(cos θ) = √(2π sin θ) Re(e^{inθ} e^{-i(k + 1/2)θ - iπ/4}) + O(1/n)`, that is
`√(2π sin θ) cos((n - k - 1/2)θ - π/4) + O(1/n)`. -/
theorem abs_mul_christoffel_mul_legendreNormed_sub_le (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ n : ℕ, k + 2 ≤ n → ∀ θ ∈ Icc δ (π - δ),
      |n * christoffel n (cos θ) * (legendreNormed (n - 1 - k)).eval (cos θ) -
          √(2 * π * sin θ) * cos ((n - k - 1 / 2) * θ - π / 4)| ≤ C / n := by
  obtain ⟨B, hB, hbounds⟩ := legendreU_on_compact hδ
  obtain ⟨C, hC⟩ := abs_christoffel_sub_le
  let σ := 2 * δ / π
  have hσ : 0 < σ := by dsimp [σ]; positivity
  refine ⟨|C| * (B / σ) + π * (B * (k + 2) / δ), ?_⟩
  intro n hn θ hθ
  let j := n - 1 - k
  let s := sin θ
  let r := √s
  let u := legendreU j θ
  let a := √(2 / π) * cos (legendrePhase j θ)
  let L := christoffel n (cos θ)
  have hj : 1 ≤ j := by dsimp [j]; omega
  have hn₁ : 1 ≤ n := by omega
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hN := legendreN_pos j
  have hθ' : θ ∈ Ioo 0 π := ⟨hδ.trans_le hθ.1, by linarith [hθ.2]⟩
  have hθ'' : θ ∈ Icc 0 π := ⟨hθ'.1.le, hθ'.2.le⟩
  have hd : δ ≤ angleDist θ := le_min hθ.1 (by linarith [hθ.2])
  have hs : 0 < s := sin_pos_of_pos_of_lt_pi hθ'.1 hθ'.2
  have hr : 0 < r := sqrt_pos_of_pos hs
  have hr₁ : r ≤ 1 := sqrt_le_one.mpr (sin_le_one θ)
  have hrs : r ^ 2 = s := sq_sqrt hs.le
  have hσs : σ ≤ s := calc
    _ = 2 / π * δ := by dsimp [σ]; ring
    _ ≤ 2 / π * angleDist θ := by gcongr
    _ ≤ s := (legendre_sin_angleDist hθ'').1
  have hσr : σ ≤ r := hσs.trans (by rw [← hrs, pow_two]; exact mul_le_of_le_one_right hr.le hr₁)
  obtain ⟨hu, herr⟩ := hbounds j hj θ hθ
  change |u| ≤ B at hu
  change |u - a| ≤ B / (legendreN j * δ) at herr
  have hnj : (n : ℝ) = (j : ℝ) + 1 + k := by
    exact_mod_cast (show n = j + 1 + k by dsimp [j]; omega)
  have hj₁ : 1 ≤ (j : ℝ) := by exact_mod_cast hj
  have hnN : (n : ℝ) ≤ ((k : ℝ) + 2) * legendreN j := by
    rw [hnj, legendreN]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hj₁) (show 0 ≤ (k : ℝ) by positivity),
      hj₁, Nat.cast_nonneg (α := ℝ) k]
  have hu' : |u / r| ≤ B / σ := by
    rw [abs_div, abs_of_pos hr]
    gcongr
  have herr' : |u - a| ≤ (B * (k + 2) / δ) / n := calc
    _ ≤ B / (legendreN j * δ) := herr
    _ = (B / δ) / legendreN j := by ring
    _ ≤ (B / δ) / ((n : ℝ) / ((k : ℝ) + 2)) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      apply (div_le_iff₀ (by positivity : 0 < (k : ℝ) + 2)).mpr
      rwa [mul_comm]
    _ = _ := by field_simp
  have hL : |(n : ℝ) * L - π * s| ≤ |C| / (n : ℝ) := calc
    _ = (n : ℝ) * |L - π * s / n| := by
      have h : (n : ℝ) * L - π * s = (n : ℝ) * (L - π * s / n) := by
        field_simp
      rw [h, abs_mul, abs_of_pos hn']
    _ ≤ n * (C / (n : ℝ) ^ 2) := by gcongr; exact hC n hn₁ θ hθ''
    _ ≤ n * (|C| / (n : ℝ) ^ 2) := by gcongr; exact le_abs_self C
    _ = _ := by field_simp
  have hφ : (legendreNormed j).eval (cos θ) = u / r := by
    simp only [legendreNormed, eval_mul, eval_C, u, legendreU]
    change √(legendreN j) * (legendre j).eval (cos θ) =
      √(legendreN j * s) * (legendre j).eval (cos θ) / r
    rw [sqrt_mul hN.le]
    change _ = (√(legendreN j) * r) * (legendre j).eval (cos θ) / r
    field_simp
  have hroot : π * r * √(2 / π) = √(2 * π * s) := by
    apply (sq_eq_sq₀ (by positivity) (sqrt_nonneg _)).mp
    rw [mul_pow, mul_pow, hrs, sq_sqrt (by positivity : 0 ≤ 2 / π), sq_sqrt (by positivity)]
    field_simp
  have hphase : legendrePhase j θ = ((n : ℝ) - k - 1 / 2) * θ - π / 4 := by
    rw [legendrePhase, legendreN, hnj]
    ring
  have ha : π * r * a = √(2 * π * s) * cos (((n : ℝ) - k - 1 / 2) * θ - π / 4) := by
    dsimp only [a]
    rw [← mul_assoc, hroot, hphase]
  have hsplit : (n : ℝ) * L * (u / r) - π * r * a =
      ((n : ℝ) * L - π * s) * (u / r) + π * r * (u - a) := by
    rw [← hrs]
    field_simp
    ring
  change |(n : ℝ) * L * (legendreNormed j).eval (cos θ) -
    √(2 * π * s) * cos (((n : ℝ) - k - 1 / 2) * θ - π / 4)| ≤ _
  rw [hφ, ← ha, hsplit]
  calc
    _ ≤ |((n : ℝ) * L - π * s) * (u / r)| + |π * r * (u - a)| := abs_add_le _ _
    _ = |(n : ℝ) * L - π * s| * |u / r| + (π * r) * |u - a| := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < π * r)]
    _ ≤ (|C| / n) * (B / σ) + π * (B * (k + 2) / δ / n) := by
      apply add_le_add
      · gcongr
      · gcongr
        exact mul_le_of_le_one_right pi_pos.le hr₁
    _ = _ := by ring

end Erdos1131
