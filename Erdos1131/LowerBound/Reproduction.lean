module

public import Erdos1131.Statement
public import Erdos1131.LowerBound.KernelBound
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Topology.Algebra.Polynomial

/-!
# Reproduction identities for the lower bound (blueprint §6.1)

Put `x_i = cos φ_i` and `p_i(θ) = l_i(cos θ)`, and use the measure `sin θ dθ` on `[0, π]`,
so that `I = ∑_i ‖p_i‖²` (`lagrangeIntegral_eq_sum_angleSqNorm`). Two kernels reproduce
polynomials of degree at most `n - 1`:

* interpolating Chebyshev polynomials gives `∑_i p_i(θ) K_c(θ, φ_i) = K_c(θ, θ)`
  (`sum_basis_mul_cosKernel`);
* orthogonality of sines gives `∫ p(cos θ) K_{s,+}(θ, φ) sin θ dθ = π sin φ p(cos φ)`
  (`integral_eval_cos_mul_sinKernel`).

Expanding `‖n p_i - K(·, φ_i)‖² ≥ 0` for both kernels and adding gives
`two_mul_sq_mul_two_sub_le`, the inequality `I ≥ τ_n - (1/(2n²)) ∑_i B_n(φ_i)` in the form
`2n²(2 - I) ≤ 2n + ∑_i B_n(φ_i)`.
-/

@[expose] public section

open Real Finset Polynomial

namespace Erdos1131

/-! ### The integral in the angle variable -/

/-- The substitution `t = cos θ`: `∫_{-1}^{1} g = ∫_0^π g(cos θ) sin θ dθ`. -/
theorem integral_eq_integral_comp_cos {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ t in (-1 : ℝ)..1, g t = ∫ θ in (0 : ℝ)..π, g (cos θ) * sin θ := by
  have h := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := π) (f := cos)
    (f' := fun θ => -sin θ) (g := g) (fun θ _ => hasDerivAt_cos θ)
    (continuous_sin.neg.continuousOn) hg
  simp only [cos_zero, cos_pi, Function.comp_apply, mul_neg,
    intervalIntegral.integral_neg] at h
  rw [intervalIntegral.integral_symm (a := -1) (b := 1)] at h
  linarith

/-- `I = ∑_i ‖p_i‖²` with `p_i(θ) = l_i(cos θ)`. -/
theorem lagrangeIntegral_eq_sum_angleSqNorm {n : ℕ} (x : Fin n → ℝ) :
    lagrangeIntegral x =
      ∑ i, angleSqNorm fun θ => (Lagrange.basis Finset.univ x i).eval (cos θ) := by
  unfold lagrangeIntegral angleSqNorm
  rw [integral_eq_integral_comp_cos (by fun_prop)]
  simp_rw [Finset.sum_mul]
  exact intervalIntegral.integral_finsetSum fun i _ => by interval_integrable

/-! ### Cosine reproduction -/

/-- `K_c(θ, φ) = q_θ(cos φ)` for the polynomial `q_θ(y) = 1 + 2 ∑_{k=1}^{m} cos kθ T_k(y)`. -/
noncomputable def cosKernelPoly (m : ℕ) (θ : ℝ) : ℝ[X] :=
  C 1 + ∑ k ∈ Ico 1 (m + 1), C (2 * cos (k * θ)) * Chebyshev.T ℝ k

theorem eval_cos_cosKernelPoly (m : ℕ) (θ φ : ℝ) :
    (cosKernelPoly m θ).eval (cos φ) = cosKernel m θ φ := by
  simp only [cosKernelPoly, cosKernel, eval_add, eval_C, eval_finsetSum, eval_mul,
    Chebyshev.T_real_cos, Int.cast_natCast, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

theorem natDegree_cosKernelPoly_le (m : ℕ) (θ : ℝ) : (cosKernelPoly m θ).natDegree ≤ m := by
  unfold cosKernelPoly
  apply natDegree_add_le_of_degree_le (by simp)
  apply natDegree_sum_le_of_forall_le
  intro k hk
  apply (natDegree_C_mul_le _ _).trans
  rw [Chebyshev.natDegree_T]
  have := (Finset.mem_Ico.mp hk).2
  omega

/-- Chebyshev reproduction `∑_i p_i(θ) K_c(θ, φ_i) = K_c(θ, θ)` for distinct nodes
`x_i = cos φ_i` in `[-1, 1]`, `n = m + 1`. -/
theorem sum_basis_mul_cosKernel {m : ℕ} {x : Fin (m + 1) → ℝ} (hx : x ∈ nodeSets (m + 1))
    (θ : ℝ) :
    ∑ i, (Lagrange.basis Finset.univ x i).eval (cos θ) * cosKernel m θ (arccos (x i)) =
      cosKernel m θ θ := by
  have hdeg : (cosKernelPoly m θ).degree < (Finset.univ : Finset (Fin (m + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt degree_le_natDegree
      (by exact_mod_cast Nat.lt_succ_of_le (natDegree_cosKernelPoly_le m θ))
  have h := Lagrange.eq_interpolate (s := Finset.univ) (v := x) (hx.1.injOn) hdeg
  have h' := congrArg (eval (cos θ)) h
  rw [Lagrange.interpolate_apply, eval_finsetSum, eval_cos_cosKernelPoly] at h'
  rw [h']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_mul, eval_C, mul_comm, ← eval_cos_cosKernelPoly,
    cos_arccos (hx.2 i).1 (hx.2 i).2]

/-- `K_c(θ, θ) = (m + 1) + ∑_{k=1}^{m} cos 2kθ`. -/
theorem cosKernel_self (m : ℕ) (θ : ℝ) :
    cosKernel m θ θ = (m + 1) + ∑ k ∈ Ico 1 (m + 1), cos ((2 * k : ℕ) * θ) := by
  induction m with
  | zero => simp [cosKernel]
  | succ m ih =>
    have h1 : cosKernel (m + 1) θ θ = cosKernel m θ θ + 2 * cos ((m + 1 : ℕ) * θ) ^ 2 := by
      unfold cosKernel
      rw [Finset.sum_Ico_succ_top (by omega)]
      ring
    rw [h1, ih, Finset.sum_Ico_succ_top (a := 1) (b := m + 1) (by omega), cos_sq]
    have e : ((2 * (m + 1) : ℕ) : ℝ) * θ = 2 * (((m + 1 : ℕ) : ℝ) * θ) := by
      push_cast
      ring
    rw [e]
    push_cast
    ring

/-- The telescoping sum `∑_{k=1}^{m} 2/(4k² - 1) = 1 - 1/(2m + 1)`. -/
theorem sum_two_div_four_mul_sq_sub_one (m : ℕ) :
    ∑ k ∈ Ico 1 (m + 1), 2 / (4 * (k : ℝ) ^ 2 - 1) = 1 - 1 / (2 * (m : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Ico_succ_top (by omega), ih]
    push_cast
    have h1 : (0 : ℝ) < 2 * m + 1 := by positivity
    have h2 : (0 : ℝ) < 2 * m + 3 := by positivity
    rw [show 4 * ((m : ℝ) + 1) ^ 2 - 1 = (2 * m + 1) * (2 * m + 3) by ring,
      show 2 * ((m : ℝ) + 1) + 1 = 2 * m + 3 by ring]
    field_simp
    ring

/-- `n τ_n = ∫_0^π K_c(θ, θ) sin θ dθ ≥ 2n - 1` for `n = m + 1`. -/
theorem two_mul_add_one_le_integral_cosKernel_self (m : ℕ) :
    2 * (m : ℝ) + 1 ≤ ∫ θ in (0 : ℝ)..π, cosKernel m θ θ * sin θ := by
  have hpt : ∀ θ, cosKernel m θ θ * sin θ =
      (m + 1) * sin θ + ∑ k ∈ Ico 1 (m + 1), sin θ * cos ((2 * k : ℕ) * θ) := by
    intro θ
    rw [cosKernel_self, add_mul, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_add (by interval_integrable) (by interval_integrable),
    intervalIntegral.integral_const_mul, integral_sin,
    intervalIntegral.integral_finsetSum fun k _ => by interval_integrable]
  simp_rw [integral_sin_mul_cos_two_mul]
  have h := sum_two_div_four_mul_sq_sub_one m
  have hneg : ∑ k ∈ Ico 1 (m + 1), 2 / (1 - 4 * (k : ℝ) ^ 2) =
      -∑ k ∈ Ico 1 (m + 1), 2 / (4 * (k : ℝ) ^ 2 - 1) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [← div_neg, neg_sub]
  rw [hneg, h, cos_zero, cos_pi]
  have : 0 ≤ 1 / (2 * (m : ℝ) + 1) := by positivity
  linarith

/-! ### Sine reproduction -/

/-- The sines `sin kθ` with `1 ≤ k ≤ N`. -/
def sinModes (N : ℕ) : Set (ℝ → ℝ) :=
  {f | ∃ k, 1 ≤ k ∧ k ≤ N ∧ f = fun θ => sin (k * θ)}

/-- Multiplying by `cos θ` raises the degree of a sine polynomial by one. -/
theorem cos_mul_mem_span_sinModes {N : ℕ} {f : ℝ → ℝ}
    (hf : f ∈ Submodule.span ℝ (sinModes N)) :
    (fun θ => cos θ * f θ) ∈ Submodule.span ℝ (sinModes (N + 1)) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k, hk1, hkN, rfl⟩ := hf
    have hrw : (fun θ => cos θ * sin (k * θ)) =
        (1 / 2 : ℝ) • (fun θ => sin (((k + 1 : ℕ) : ℝ) * θ)) +
          (1 / 2 : ℝ) • (fun θ => sin (((k - 1 : ℕ) : ℝ) * θ)) := by
      funext θ
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Nat.cast_sub hk1]
      push_cast
      rw [add_mul, sub_mul, one_mul, sin_add, sin_sub]
      ring
    rw [hrw]
    apply Submodule.add_mem <;> apply Submodule.smul_mem
    · exact Submodule.subset_span ⟨k + 1, by omega, by omega, rfl⟩
    · rcases Nat.lt_or_ge 1 k with h | h
      · exact Submodule.subset_span ⟨k - 1, by omega, by omega, rfl⟩
      · have hk : k - 1 = 0 := by omega
        have : (fun θ : ℝ => sin (((k - 1 : ℕ) : ℝ) * θ)) = 0 := by
          funext θ
          simp [hk]
        rw [this]
        exact Submodule.zero_mem _
  | zero =>
    have : (fun θ : ℝ => cos θ * (0 : ℝ → ℝ) θ) = 0 := by
      funext θ
      simp
    rw [this]
    exact Submodule.zero_mem _
  | add f g _ _ hf hg =>
    have : (fun θ => cos θ * (f + g) θ) = (fun θ => cos θ * f θ) + (fun θ => cos θ * g θ) := by
      funext θ
      simp only [Pi.add_apply]
      ring
    rw [this]
    exact Submodule.add_mem _ hf hg
  | smul a f _ hf =>
    have : (fun θ => cos θ * (a • f) θ) = a • (fun θ => cos θ * f θ) := by
      funext θ
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [this]
    exact Submodule.smul_mem _ _ hf

theorem sin_mul_cos_pow_mem_span_sinModes (j : ℕ) :
    (fun θ => sin θ * cos θ ^ j) ∈ Submodule.span ℝ (sinModes (j + 1)) := by
  induction j with
  | zero =>
    apply Submodule.subset_span
    exact ⟨1, le_refl _, le_refl _, by funext θ; simp⟩
  | succ j ih =>
    have h := cos_mul_mem_span_sinModes ih
    have : (fun θ => sin θ * cos θ ^ (j + 1)) = (fun θ => cos θ * (sin θ * cos θ ^ j)) := by
      funext θ
      ring
    rw [this]
    exact h

theorem span_sinModes_mono {N M : ℕ} (h : N ≤ M) :
    Submodule.span ℝ (sinModes N) ≤ Submodule.span ℝ (sinModes M) := by
  apply Submodule.span_mono
  rintro f ⟨k, hk1, hkN, rfl⟩
  exact ⟨k, hk1, hkN.trans h, rfl⟩

/-- `sin θ · p(cos θ)` is a sine polynomial of degree at most `m + 1` when `deg p ≤ m`. -/
theorem sin_mul_eval_cos_mem_span_sinModes {m : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ m) :
    (fun θ => sin θ * p.eval (cos θ)) ∈ Submodule.span ℝ (sinModes (m + 1)) := by
  have h : (fun θ => sin θ * p.eval (cos θ)) =
      ∑ j ∈ range (m + 1), p.coeff j • (fun θ => sin θ * cos θ ^ j) := by
    funext θ
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.mul_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [h]
  apply Submodule.sum_mem
  intro j hj
  apply Submodule.smul_mem
  exact span_sinModes_mono (by have := Finset.mem_range.mp hj; omega)
    (sin_mul_cos_pow_mem_span_sinModes j)

/-- Sine reproduction `∫_0^π f(θ) K_s(θ, φ) dθ = π f(φ)` for sine polynomials `f` of degree at
most `N`. -/
theorem integral_mul_sinKernel_of_mem_span {N : ℕ} {f : ℝ → ℝ}
    (hf : f ∈ Submodule.span ℝ (sinModes N)) (φ : ℝ) :
    Continuous f ∧ ∫ θ in (0 : ℝ)..π, f θ * sinKernel N θ φ = π * f φ := by
  have hK := continuous_sinKernel N φ
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k, hk1, hkN, rfl⟩ := hf
    refine ⟨by fun_prop, ?_⟩
    have hs : ∀ j ∈ Ico 1 (N + 1), 1 ≤ j := fun j hj => (Finset.mem_Ico.mp hj).1
    have hpt : ∀ θ, sin (k * θ) * sinKernel N θ φ =
        ∑ j ∈ Ico 1 (N + 1), 2 * sin (j * φ) * (sin (k * θ) * sin (j * θ)) := by
      intro θ
      simp only [sinKernel, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_finsetSum fun j _ => by interval_integrable]
    have hk : k ∈ Ico 1 (N + 1) := Finset.mem_Ico.mpr ⟨hk1, by omega⟩
    have hterm : ∀ j ∈ Ico 1 (N + 1),
        ∫ θ in (0 : ℝ)..π, 2 * sin (j * φ) * (sin (k * θ) * sin (j * θ)) =
          if k = j then π * sin (k * φ) else 0 := by
      intro j hj
      rw [intervalIntegral.integral_const_mul, integral_sin_mul_sin hk1 (hs j hj)]
      split_ifs with h
      · subst h
        ring
      · ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
    simp [hk]
  | zero =>
    refine ⟨continuous_const, ?_⟩
    simp
  | add f g _ _ hf hg =>
    refine ⟨hf.1.add hg.1, ?_⟩
    have h1 := hf.1
    have h2 := hg.1
    simp only [Pi.add_apply, add_mul]
    rw [intervalIntegral.integral_add (by interval_integrable) (by interval_integrable),
      hf.2, hg.2]
    ring
  | smul a f _ hf =>
    refine ⟨hf.1.const_smul a, ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [intervalIntegral.integral_const_mul, hf.2]
    ring

/-- Blueprint (4): `∫_0^π p(cos θ) K_{s,+}(θ, φ) sin θ dθ = π sin φ p(cos φ)` when
`deg p ≤ m`, where `K_{s,+}` has degree `m + 1`. -/
theorem integral_eval_cos_mul_sinKernel {m : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ m) (φ : ℝ) :
    ∫ θ in (0 : ℝ)..π, p.eval (cos θ) * sinKernel (m + 1) θ φ * sin θ =
      π * sin φ * p.eval (cos φ) := by
  have h := (integral_mul_sinKernel_of_mem_span (sin_mul_eval_cos_mem_span_sinModes hp) φ).2
  rw [← mul_assoc] at h
  rw [← h]
  apply intervalIntegral.integral_congr
  intro θ _
  ring

/-! ### The reproduction inequality -/

/-- Expanding `∫ (c f - g)² sin θ dθ`. -/
theorem integral_sq_sub_mul_sin {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (c : ℝ) :
    ∫ θ in (0 : ℝ)..π, (c * f θ - g θ) ^ 2 * sin θ =
      c ^ 2 * angleSqNorm f - 2 * c * (∫ θ in (0 : ℝ)..π, f θ * g θ * sin θ) +
        angleSqNorm g := by
  unfold angleSqNorm
  have hpt : ∀ θ, (c * f θ - g θ) ^ 2 * sin θ =
      c ^ 2 * (f θ ^ 2 * sin θ) - 2 * c * (f θ * g θ * sin θ) + g θ ^ 2 * sin θ := by
    intro θ
    ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_add (by interval_integrable) (by interval_integrable),
    intervalIntegral.integral_sub (by interval_integrable) (by interval_integrable),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- Blueprint (5): for `n = m + 1` distinct nodes `x_i = cos φ_i` in `[-1, 1]`,
`2n²(2 - I) ≤ 2n + ∑_i B_n(φ_i)`, that is, `I ≥ τ_n - (1/(2n²)) ∑_i B_n(φ_i)` with the bound
`n τ_n ≥ 2n - 1`. -/
theorem two_mul_sq_mul_two_sub_le {m : ℕ} {x : Fin (m + 1) → ℝ} (hx : x ∈ nodeSets (m + 1)) :
    2 * ((m : ℝ) + 1) ^ 2 * (2 - lagrangeIntegral x) ≤
      2 * ((m : ℝ) + 1) + ∑ i, kernelExcess m (arccos (x i)) := by
  set n : ℝ := (m : ℝ) + 1 with hn
  set p : Fin (m + 1) → ℝ → ℝ := fun i θ => (Lagrange.basis Finset.univ x i).eval (cos θ)
    with hp_def
  have hpc : ∀ i, Continuous (p i) := fun i => by simp only [hp_def]; fun_prop
  have hdeg : ∀ i, (Lagrange.basis Finset.univ x i).natDegree ≤ m := by
    intro i
    rw [Lagrange.natDegree_basis hx.1.injOn (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin]
    omega
  have hI := lagrangeIntegral_eq_sum_angleSqNorm x
  -- the cosine square
  have hcos : 0 ≤ n ^ 2 * lagrangeIntegral x -
      2 * n * (∫ θ in (0 : ℝ)..π, cosKernel m θ θ * sin θ) +
        ∑ i, angleSqNorm (cosKernel m · (arccos (x i))) := by
    have h0 : 0 ≤ ∑ i, ∫ θ in (0 : ℝ)..π,
        (n * p i θ - cosKernel m θ (arccos (x i))) ^ 2 * sin θ := by
      apply Finset.sum_nonneg
      intro i _
      apply intervalIntegral.integral_nonneg pi_pos.le
      intro θ hθ
      exact mul_nonneg (sq_nonneg _) (sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
    have hcross : ∑ i, ∫ θ in (0 : ℝ)..π, p i θ * cosKernel m θ (arccos (x i)) * sin θ =
        ∫ θ in (0 : ℝ)..π, cosKernel m θ θ * sin θ := by
      rw [← intervalIntegral.integral_finsetSum fun i _ => by
        have := hpc i
        have := continuous_cosKernel m (arccos (x i))
        interval_integrable]
      apply intervalIntegral.integral_congr
      intro θ _
      simp only
      rw [← Finset.sum_mul, ← sum_basis_mul_cosKernel hx θ]
    have hexp : ∀ i ∈ Finset.univ, ∫ θ in (0 : ℝ)..π,
        (n * p i θ - cosKernel m θ (arccos (x i))) ^ 2 * sin θ =
          n ^ 2 * angleSqNorm (p i) -
            2 * n * (∫ θ in (0 : ℝ)..π, p i θ * cosKernel m θ (arccos (x i)) * sin θ) +
              angleSqNorm (cosKernel m · (arccos (x i))) :=
      fun i _ => integral_sq_sub_mul_sin (hpc i) (continuous_cosKernel m _) n
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hcross] at h0
    rw [hI]
    exact h0
  -- the sine square
  have hsin : 0 ≤ n ^ 2 * lagrangeIntegral x - 2 * n * ∑ i, π * sin (arccos (x i)) +
      ∑ i, angleSqNorm (sinKernel (m + 1) · (arccos (x i))) := by
    have h0 : 0 ≤ ∑ i, ∫ θ in (0 : ℝ)..π,
        (n * p i θ - sinKernel (m + 1) θ (arccos (x i))) ^ 2 * sin θ := by
      apply Finset.sum_nonneg
      intro i _
      apply intervalIntegral.integral_nonneg pi_pos.le
      intro θ hθ
      exact mul_nonneg (sq_nonneg _) (sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
    have hcross : ∀ i, ∫ θ in (0 : ℝ)..π, p i θ * sinKernel (m + 1) θ (arccos (x i)) * sin θ =
        π * sin (arccos (x i)) := by
      intro i
      simp only [hp_def]
      rw [integral_eval_cos_mul_sinKernel (hdeg i), cos_arccos (hx.2 i).1 (hx.2 i).2,
        Lagrange.eval_basis_self hx.1.injOn (Finset.mem_univ i), mul_one]
    have hexp : ∀ i ∈ Finset.univ, ∫ θ in (0 : ℝ)..π,
        (n * p i θ - sinKernel (m + 1) θ (arccos (x i))) ^ 2 * sin θ =
          n ^ 2 * angleSqNorm (p i) - 2 * n * (π * sin (arccos (x i))) +
            angleSqNorm (sinKernel (m + 1) · (arccos (x i))) := by
      intro i _
      rw [integral_sq_sub_mul_sin (hpc i) (continuous_sinKernel (m + 1) _) n, hcross i]
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum] at h0
    rw [hI]
    exact h0
  have hτ := two_mul_add_one_le_integral_cosKernel_self m
  have hB : ∑ i, kernelExcess m (arccos (x i)) =
      ∑ i, angleSqNorm (cosKernel m · (arccos (x i))) +
        ∑ i, angleSqNorm (sinKernel (m + 1) · (arccos (x i))) -
          2 * n * ∑ i, π * sin (arccos (x i)) := by
    simp only [kernelExcess, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [hn]; ring
  rw [hB]
  have hn0 : 0 ≤ n := by positivity
  nlinarith

end Erdos1131
