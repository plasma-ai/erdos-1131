module

public import Erdos1131.Jacobi.Basic
public import Erdos1131.LowerBound.ExplicitBound
public import Erdos1131.Lower.Hardy
public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.PSeries
public import Mathlib.RingTheory.Binomial

/-!
# Finite node-set data for the sharp lower bound (lower bound, §§4–5, Lemmas 7.1 and 9.1)

For a node set `x₁, …, xₙ` with `x_i = cos φ_i` (`lower_bound.md`, §5) put

* `W_n = 2^{n-1} w`, `w = ∏ (X - x_i)`, so that `(x - x_i) l_i(x) = b_i W_n(x)`;
* the barycentric weights `b_i = 1 / W_n'(x_i)`, `t_i = n b_i`, and the phases `η_i = e^{inφ_i}`;
* the empirical law `ν_n = n⁻¹ ∑_i δ_{(φ_i, t_i, η_i)}` on `ℝ × ℝ × ℂ`;
* the circle polynomial `F_n(z) = ∏_i (1 - 2 x_i z + z²)`, with
  `F_n(e^{iθ}) = 2 e^{inθ} W_n(cos θ)`, and the Taylor coefficients of the envelope
  `A_n = (1 - z²)^{1/2} F_n`;
* the residuals `u_{n,i}(θ) = l_i(cos θ) - D_n(θ - φ_i)/(2n)`, with `D_n` the Dirichlet kernel;
* the sine deficit `Δ_n = 2n - π ∑_i sin φ_i`.

The lemmas are the finite statements of §§5.1–5.3, the coefficient formula of Lemma 7.1 and the
integral formula (D1) of Lemma 9.1. A `NodeSeq` is the standing hypothesis (H) of §5: node sets of
increasing size `n ≥ 2` with `I ≤ 2`.

The norm identity of §5.3 and the formula (D1) use Fourier series with absolutely summable
coefficients: Parseval on partial sums, and Mathlib's pointwise convergence on the circle for the
cosine series of `|sin|`. Equidistribution (Corollary 4.3) combines the power sum bound of
`PowerSums`, made two-sided by a rotation of the circle, with Weierstrass approximation.
-/

@[expose] public section

open Filter Finset MeasureTheory Polynomial Real Set Topology

namespace Erdos1131

variable {n : ℕ}

/-- `W_n = 2^{n-1} ∏_i (X - x_i)`. -/
noncomputable def nodeW (x : Fin n → ℝ) : ℝ[X] :=
  C ((2 : ℝ) ^ (n - 1)) * Lagrange.nodal univ x

/-- The barycentric weight `b_i = 1 / W_n'(x_i)`. -/
noncomputable def baryWeight (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ((nodeW x).derivative.eval (x i))⁻¹

/-- The scaled weight `t_i = n b_i`. -/
noncomputable def scaledWeight (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  n * baryWeight x i

/-- The node angle `φ_i = arccos x_i`. -/
noncomputable def nodeAngle (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  arccos (x i)

/-- The phase `η_i = e^{inφ_i}`. -/
noncomputable def nodePhase (x : Fin n → ℝ) (i : Fin n) : ℂ :=
  circlePoint (n * nodeAngle x i)

/-- The atom `(φ_i, t_i, η_i)` of the empirical law. -/
noncomputable def nodePoint (x : Fin n → ℝ) (i : Fin n) : ℝ × ℝ × ℂ :=
  (nodeAngle x i, scaledWeight x i, nodePhase x i)

/-- The empirical law `ν_n = n⁻¹ ∑_i δ_{(φ_i, t_i, η_i)}`. -/
noncomputable def empiricalLaw (x : Fin n → ℝ) : Measure (ℝ × ℝ × ℂ) :=
  (n : ENNReal)⁻¹ • ∑ i, Measure.dirac (nodePoint x i)

/-- The circle polynomial `F_n(z) = ∏_i (1 - 2 x_i z + z²)`, as a real polynomial. -/
noncomputable def envelopePoly (x : Fin n → ℝ) : ℝ[X] :=
  ∏ i, (1 - C (2 * x i) * X + X ^ 2)

/-- The Taylor coefficient `[z^k] (1 - z²)^{1/2}`. -/
noncomputable def sqrtCoeff (k : ℕ) : ℝ :=
  if Even k then (-1) ^ (k / 2) * Ring.choose (1 / 2 : ℝ) (k / 2) else 0

/-- The Taylor coefficient `[z^k] A_n` of the envelope `A_n = (1 - z²)^{1/2} F_n`. -/
noncomputable def envelopeCoeff (x : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ range (k + 1), sqrtCoeff j * (envelopePoly x).coeff (k - j)

/-- The residual `u_{n,i}(θ) = l_i(cos θ) - D_n(θ - φ_i)/(2n)`. -/
noncomputable def residual (x : Fin n → ℝ) (i : Fin n) (θ : ℝ) : ℝ :=
  (Lagrange.basis univ x i).eval (cos θ) - dirichlet n (θ - nodeAngle x i) / (2 * n)

/-- The sine deficit `Δ_n = 2n - π ∑_i sin φ_i`. -/
noncomputable def sineDeficitN (x : Fin n → ℝ) : ℝ :=
  2 * n - π * ∑ i, sin (nodeAngle x i)

/-- The standing hypothesis (H) of `lower_bound.md`, §5: node sets `x k` of strictly increasing
sizes `n k ≥ 2` with `I(x k) ≤ 2`. -/
structure NodeSeq where
  /-- The sizes `n`. -/
  n : ℕ → ℕ
  /-- The node sets. -/
  x : ∀ k, Fin (n k) → ℝ
  mono : StrictMono n
  two_le : ∀ k, 2 ≤ n k
  mem : ∀ k, x k ∈ nodeSets (n k)
  le_two : ∀ k, lagrangeIntegral (x k) ≤ 2

/-! ### §5.1–5.2: residual energy, the product identity and separate bounds -/

namespace NodeData

/-- `π² (log π + 84) ≤ 850`, from `π < 3.1416` and `log π ≤ log 4 < 1.3863`. -/
theorem pi_sq_mul_log_pi_add_le_850 : π ^ 2 * (log π + 84) ≤ 850 := by
  have hπ := Real.pi_lt_d4
  have hlog4 : log π ≤ 2 * log 2 := by
    rw [← Real.log_rpow two_pos]
    exact Real.log_le_log pi_pos (by norm_num; linarith)
  have hlog2 := Real.log_two_lt_d9
  have h1 : π ^ 2 ≤ 3.1416 ^ 2 := by nlinarith [pi_pos]
  have h0 : 0 ≤ log π + 84 := by linarith [Real.log_nonneg (by linarith [Real.pi_gt_three] : 1 ≤ π)]
  calc π ^ 2 * (log π + 84) ≤ 3.1416 ^ 2 * (2 * 0.6931471808 + 84) :=
        mul_le_mul h1 (by linarith) h0 (by norm_num)
    _ ≤ 850 := by norm_num

/-- The node average of the endpoint logarithm, for every `n ≥ 2` with `I ≤ 2`:
`∑_i log(1 / max(d_i, 1/n)) ≤ 84 n`. -/
theorem sum_log_one_div_max_le_of_two_le (hn : 2 ≤ n) {x : Fin n → ℝ} (hx : x ∈ nodeSets n)
    (hI : lagrangeIntegral x ≤ 2) :
    ∑ j, log (1 / max (min (arccos (x j)) (π - arccos (x j))) (1 / n)) ≤ 84 * n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rcases Nat.lt_or_ge n 256 with hsmall | hbig
  · -- each term is at most `log n ≤ log 256 < 84`
    have hterm : ∀ j, log (1 / max (min (arccos (x j)) (π - arccos (x j))) (1 / n)) ≤ 84 := by
      intro j
      have hmax : 1 / (n : ℝ) ≤ max (min (arccos (x j)) (π - arccos (x j))) (1 / n) :=
        le_max_right _ _
      have hle : 1 / max (min (arccos (x j)) (π - arccos (x j))) (1 / n) ≤ 256 := by
        rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hmax)]
        have h256 : (n : ℝ) ≤ 256 := by exact_mod_cast hsmall.le
        calc (1 : ℝ) = 256 * (1 / 256) := by norm_num
          _ ≤ 256 * (1 / n) := by gcongr
          _ ≤ _ := by gcongr
      calc log (1 / max (min (arccos (x j)) (π - arccos (x j))) (1 / n)) ≤ log 256 := by
            exact Real.log_le_log (one_div_pos.mpr (lt_of_lt_of_le (by positivity) hmax)) hle
        _ = 8 * log 2 := by
            rw [show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]; norm_num
        _ ≤ 84 := by linarith [Real.log_two_lt_d9]
    calc ∑ j, log (1 / max (min (arccos (x j)) (π - arccos (x j))) (1 / n))
        ≤ ∑ _j : Fin n, (84 : ℝ) := Finset.sum_le_sum fun j _ => hterm j
      _ = 84 * n := by simp [mul_comm]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hM := two_mul_abs_sin_mul_prod_le (by omega) hx hI
    have hM1 : (1 : ℝ) ≤ 32 * ((m + 1 : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
      exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ this)
    have hcount := fun t (ht0 : 0 < t) (ht1 : t ≤ 1) => card_endpoint_le hx.2 hM1 hM ht0 ht1
    exact sum_log_one_div_max_le hbig (fun j => min (arccos (x j)) (π - arccos (x j)))
      (Real.log_nonneg hM1) (log_thirtyTwo_mul_sq_le (m + 1)) hcount

/-- `D_{m+1}(θ - φ) = K_c^{(m)}(θ, φ) + K_s^{(m+1)}(θ, φ) + 2 cos((m+1)θ) cos((m+1)φ)`. -/
theorem dirichlet_succ_sub (m : ℕ) (θ φ : ℝ) :
    dirichlet (m + 1) (θ - φ) = cosKernel m θ φ + sinKernel (m + 1) θ φ +
      2 * (cos (((m + 1 : ℕ) : ℝ) * θ) * cos (((m + 1 : ℕ) : ℝ) * φ)) := by
  rw [← cosKernel_add_sinKernel]
  have h : cosKernel (m + 1) θ φ = cosKernel m θ φ +
      2 * (cos (((m + 1 : ℕ) : ℝ) * θ) * cos (((m + 1 : ℕ) : ℝ) * φ)) := by
    unfold cosKernel
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1)]
    ring
  rw [h]
  ring

end NodeData

open NodeData

/-- `lower_bound.md`, §5.1: `n ∑_i ‖u_{n,i}‖² ≤ C₀ = 1600` for `n ≥ 2` and `I ≤ 2`, from the two
reproduction identities, the kernel bound (8) and Lemma 4.5. -/
theorem residual_energy_le (hn : 2 ≤ n) {x : Fin n → ℝ} (hx : x ∈ nodeSets n)
    (hI : lagrangeIntegral x ≤ 2) :
    n * ∑ i, angleSqNorm (residual x i) ≤ 1600 := by
  have hlog := sum_log_one_div_max_le_of_two_le hn hx hI
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set N : ℝ := ((m + 1 : ℕ) : ℝ) with hN_def
  have hN : N = (m : ℝ) + 1 := by rw [hN_def]; push_cast; ring
  have hN0 : 0 < N := by rw [hN]; positivity
  set φ : Fin (m + 1) → ℝ := fun i => arccos (x i) with hφ_def
  set p : Fin (m + 1) → ℝ → ℝ := fun i θ => (Lagrange.basis univ x i).eval (cos θ) with hp_def
  set k : Fin (m + 1) → ℝ → ℝ :=
    fun i θ => (cosKernel m θ (φ i) + sinKernel (m + 1) θ (φ i)) / (2 * N) with hk_def
  have hpc : ∀ i, Continuous (p i) := fun i => by simp only [hp_def]; fun_prop
  have hkc : ∀ i, Continuous (k i) := fun i => by
    have := continuous_cosKernel m (φ i)
    have := continuous_sinKernel (m + 1) (φ i)
    simp only [hk_def]
    fun_prop
  have hdeg : ∀ i, (Lagrange.basis univ x i).natDegree ≤ m := by
    intro i
    rw [Lagrange.natDegree_basis hx.1.injOn (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin]
    omega
  -- `u_i = (p_i - k_i) - cos(Nθ) cos(Nφ_i)/N`, so `‖u_i‖² ≤ 2 ‖p_i - k_i‖² + 4/N²`
  have hres : ∀ i, angleSqNorm (residual x i) ≤
      2 * (∫ θ in (0 : ℝ)..π, (1 * p i θ - k i θ) ^ 2 * sin θ) + 4 / N ^ 2 := by
    intro i
    have hpt : ∀ θ, residual x i θ = (1 * p i θ - k i θ) -
        cos (N * θ) * cos (N * φ i) / N := by
      intro θ
      simp only [residual, nodeAngle, hp_def, hk_def, hφ_def, dirichlet_succ_sub, ← hN_def]
      field_simp
      ring
    have hbound : ∀ θ ∈ Set.Icc 0 π, residual x i θ ^ 2 * sin θ ≤
        2 * ((1 * p i θ - k i θ) ^ 2 * sin θ) + 2 / N ^ 2 * sin θ := by
      intro θ hθ
      have hs := sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
      have hc : (cos (N * θ) * cos (N * φ i) / N) ^ 2 ≤ 1 / N ^ 2 := by
        rw [div_pow, mul_pow]
        gcongr
        calc cos (N * θ) ^ 2 * cos (N * φ i) ^ 2 ≤ 1 * 1 := by
              gcongr
              · exact cos_sq_le_one _
              · exact cos_sq_le_one _
          _ = 1 := by norm_num
      rw [hpt]
      have h2 : ∀ a b : ℝ, (a - b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b => by
        nlinarith [sq_nonneg (a + b)]
      calc ((1 * p i θ - k i θ) - cos (N * θ) * cos (N * φ i) / N) ^ 2 * sin θ
          ≤ (2 * (1 * p i θ - k i θ) ^ 2 + 2 * (1 / N ^ 2)) * sin θ := by
            gcongr
            exact (h2 _ _).trans (by gcongr)
        _ = _ := by ring
    have hpc' := hpc i
    have hkc' := hkc i
    calc angleSqNorm (residual x i)
        ≤ ∫ θ in (0 : ℝ)..π,
            (2 * ((1 * p i θ - k i θ) ^ 2 * sin θ) + 2 / N ^ 2 * sin θ) := by
          apply intervalIntegral.integral_mono_on pi_pos.le
          · apply Continuous.intervalIntegrable
            simp only [residual, nodeAngle]
            have := continuous_dirichlet (m + 1)
            fun_prop
          · interval_integrable
          · exact hbound
      _ = 2 * (∫ θ in (0 : ℝ)..π, (1 * p i θ - k i θ) ^ 2 * sin θ) + 4 / N ^ 2 := by
          rw [intervalIntegral.integral_add (by interval_integrable) (by interval_integrable),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_sin]
          simp only [cos_zero, cos_pi]
          ring
  -- expanding `‖p_i - k_i‖²`
  have hexp : ∀ i, ∫ θ in (0 : ℝ)..π, (1 * p i θ - k i θ) ^ 2 * sin θ =
      angleSqNorm (p i) - 2 * (∫ θ in (0 : ℝ)..π, p i θ * k i θ * sin θ) +
        angleSqNorm (k i) := by
    intro i
    rw [integral_sq_sub_mul_sin (hpc i) (hkc i) 1]
    ring
  -- the cross terms, from the two reproduction identities
  have hcross : ∑ i, ∫ θ in (0 : ℝ)..π, p i θ * k i θ * sin θ =
      ((∫ θ in (0 : ℝ)..π, cosKernel m θ θ * sin θ) + ∑ i, π * sin (φ i)) / (2 * N) := by
    have hsplit : ∀ i, ∫ θ in (0 : ℝ)..π, p i θ * k i θ * sin θ =
        ((∫ θ in (0 : ℝ)..π, p i θ * cosKernel m θ (φ i) * sin θ) +
          ∫ θ in (0 : ℝ)..π, p i θ * sinKernel (m + 1) θ (φ i) * sin θ) / (2 * N) := by
      intro i
      have := hpc i
      have := continuous_cosKernel m (φ i)
      have := continuous_sinKernel (m + 1) (φ i)
      rw [← intervalIntegral.integral_add (by interval_integrable) (by interval_integrable),
        ← intervalIntegral.integral_div]
      apply intervalIntegral.integral_congr
      intro θ _
      simp only [hk_def]
      ring
    have hcos : ∑ i, ∫ θ in (0 : ℝ)..π, p i θ * cosKernel m θ (φ i) * sin θ =
        ∫ θ in (0 : ℝ)..π, cosKernel m θ θ * sin θ := by
      rw [← intervalIntegral.integral_finsetSum fun i _ => by
        have := hpc i
        have := continuous_cosKernel m (φ i)
        interval_integrable]
      apply intervalIntegral.integral_congr
      intro θ _
      simp only [hp_def, hφ_def]
      rw [← Finset.sum_mul, ← sum_basis_mul_cosKernel hx θ]
    have hsin : ∀ i, ∫ θ in (0 : ℝ)..π, p i θ * sinKernel (m + 1) θ (φ i) * sin θ =
        π * sin (φ i) := by
      intro i
      simp only [hp_def, hφ_def]
      rw [integral_eval_cos_mul_sinKernel (hdeg i), cos_arccos (hx.2 i).1 (hx.2 i).2,
        Lagrange.eval_basis_self hx.1.injOn (Finset.mem_univ i), mul_one]
    simp_rw [hsplit, ← Finset.sum_div, Finset.sum_add_distrib, hcos, hsin]
  -- the kernel norms
  have hknorm : ∀ i, angleSqNorm (k i) ≤
      (kernelExcess m (φ i) + 2 * π * N * sin (φ i)) / (2 * N ^ 2) := by
    intro i
    have := continuous_cosKernel m (φ i)
    have := continuous_sinKernel (m + 1) (φ i)
    have heq : (kernelExcess m (φ i) + 2 * π * N * sin (φ i)) / (2 * N ^ 2) =
        ∫ θ in (0 : ℝ)..π, (cosKernel m θ (φ i) ^ 2 * sin θ +
          sinKernel (m + 1) θ (φ i) ^ 2 * sin θ) / (2 * N ^ 2) := by
      rw [intervalIntegral.integral_div,
        intervalIntegral.integral_add (by interval_integrable) (by interval_integrable)]
      simp only [kernelExcess, angleSqNorm, hN]
      ring
    rw [heq, angleSqNorm]
    apply intervalIntegral.integral_mono_on pi_pos.le (by interval_integrable)
      (by interval_integrable)
    intro θ hθ
    have hs := sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
    simp only [hk_def]
    rw [div_pow, ← mul_div_right_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (cosKernel m θ (φ i) + sinKernel (m + 1) θ (φ i)) ^ 2 ≤
        2 * (cosKernel m θ (φ i) ^ 2 + sinKernel (m + 1) θ (φ i) ^ 2) := by
      nlinarith [sq_nonneg (cosKernel m θ (φ i) - sinKernel (m + 1) θ (φ i))]
    have hN2 : (0 : ℝ) ≤ (2 * N) ^ 2 := sq_nonneg _
    calc (cosKernel m θ (φ i) + sinKernel (m + 1) θ (φ i)) ^ 2 * sin θ * (2 * N ^ 2)
        ≤ 2 * (cosKernel m θ (φ i) ^ 2 + sinKernel (m + 1) θ (φ i) ^ 2) * sin θ *
            (2 * N ^ 2) := by gcongr
      _ = (cosKernel m θ (φ i) ^ 2 * sin θ + sinKernel (m + 1) θ (φ i) ^ 2 * sin θ) *
            (2 * N) ^ 2 := by ring
  -- the kernel excess bound, summed
  have hB : ∑ i, kernelExcess m (φ i) ≤ 22 * N + π ^ 2 * (N * log π + 84 * N) := by
    have hBi : ∀ j, kernelExcess m (φ j) ≤ 22 + π ^ 2 * (log π +
        log (1 / max (min (arccos (x j)) (π - arccos (x j))) (1 / N))) := by
      intro j
      have h := kernelExcess_le m (arccos_nonneg (x j)) (arccos_le_pi (x j))
      have hy : 0 < max (min (arccos (x j)) (π - arccos (x j))) (1 / ((m : ℝ) + 1)) :=
        lt_of_lt_of_le (by positivity) (le_max_right _ _)
      rw [div_eq_mul_one_div π, Real.log_mul pi_ne_zero (one_div_ne_zero hy.ne')] at h
      rw [hN]
      exact h
    calc ∑ i, kernelExcess m (φ i)
        ≤ ∑ j, (22 + π ^ 2 * (log π +
            log (1 / max (min (arccos (x j)) (π - arccos (x j))) (1 / N)))) :=
          Finset.sum_le_sum fun j _ => hBi j
      _ = 22 * N + π ^ 2 * (N * log π +
            ∑ j, log (1 / max (min (arccos (x j)) (π - arccos (x j))) (1 / N))) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
          simp [hN_def]
          ring
      _ ≤ 22 * N + π ^ 2 * (N * log π + 84 * N) := by gcongr
  -- combine
  have hτ := two_mul_add_one_le_integral_cosKernel_self m
  have hIsum := lagrangeIntegral_eq_sum_angleSqNorm x
  have hconst := pi_sq_mul_log_pi_add_le_850
  have hsinφ : 0 ≤ ∑ i, π * sin (φ i) := Finset.sum_nonneg fun i _ =>
    mul_nonneg pi_pos.le (sin_nonneg_of_nonneg_of_le_pi (arccos_nonneg _) (arccos_le_pi _))
  have hS : ∑ i, angleSqNorm (residual x i) ≤
      2 * (lagrangeIntegral x - 2 * (((∫ θ in (0 : ℝ)..π, cosKernel m θ θ * sin θ) +
        ∑ i, π * sin (φ i)) / (2 * N)) +
        (∑ i, kernelExcess m (φ i) + 2 * π * N * ∑ i, sin (φ i)) / (2 * N ^ 2)) +
        N * (4 / N ^ 2) := by
    calc ∑ i, angleSqNorm (residual x i)
        ≤ ∑ i, (2 * (∫ θ in (0 : ℝ)..π, (1 * p i θ - k i θ) ^ 2 * sin θ) + 4 / N ^ 2) :=
          Finset.sum_le_sum fun i _ => hres i
      _ = 2 * ((∑ i, angleSqNorm (p i)) -
            2 * (∑ i, ∫ θ in (0 : ℝ)..π, p i θ * k i θ * sin θ) +
            ∑ i, angleSqNorm (k i)) + N * (4 / N ^ 2) := by
          simp_rw [hexp]
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum]
      _ ≤ _ := by
          have hk := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hknorm i
          rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum] at hk
          have hA : ∑ i, angleSqNorm (p i) = lagrangeIntegral x := hIsum.symm
          linarith [hcross, hA, hk]
  have hτ' : 2 * N - 1 ≤ ∫ θ in (0 : ℝ)..π, cosKernel m θ θ * sin θ := by rw [hN]; linarith
  have hmain : N * ∑ i, angleSqNorm (residual x i) ≤
      6 + (∑ i, kernelExcess m (φ i)) / N := by
    have e : N * (2 * (lagrangeIntegral x - 2 * (((∫ θ in (0 : ℝ)..π, cosKernel m θ θ * sin θ) +
        ∑ i, π * sin (φ i)) / (2 * N)) +
        (∑ i, kernelExcess m (φ i) + 2 * π * N * ∑ i, sin (φ i)) / (2 * N ^ 2)) +
        N * (4 / N ^ 2)) =
        2 * N * lagrangeIntegral x - 2 * (∫ θ in (0 : ℝ)..π, cosKernel m θ θ * sin θ) +
          (∑ i, kernelExcess m (φ i)) / N + 4 := by
      rw [← Finset.mul_sum]
      field_simp
      ring
    calc N * ∑ i, angleSqNorm (residual x i) ≤ _ := mul_le_mul_of_nonneg_left hS hN0.le
      _ = _ := e
      _ ≤ 2 * N * 2 - 2 * (2 * N - 1) + (∑ i, kernelExcess m (φ i)) / N + 4 := by gcongr
      _ = 6 + (∑ i, kernelExcess m (φ i)) / N := by ring
  have hBN : (∑ i, kernelExcess m (φ i)) / N ≤ 22 + π ^ 2 * (log π + 84) := by
    rw [div_le_iff₀ hN0]
    linarith
  calc ((m + 1 : ℕ) : ℝ) * ∑ i, angleSqNorm (residual x i) ≤ 6 + (22 + 850) := by
        rw [← hN_def]; linarith
    _ ≤ 1600 := by norm_num

namespace NodeData

/-- `b_i = 1 / (2^{n-1} ∏_{j ≠ i} (x_i - x_j))`. -/
theorem baryWeight_eq (x : Fin n → ℝ) (i : Fin n) :
    baryWeight x i = (2 ^ (n - 1) * ∏ j ∈ univ.erase i, (x i - x j))⁻¹ := by
  rw [baryWeight, nodeW, derivative_C_mul, eval_mul, eval_C,
    Lagrange.eval_nodal_derivative_eval_node_eq (mem_univ i), Lagrange.eval_nodal]

/-- `(y - x_i) l_i(y) = b_i W_n(y)`. -/
theorem sub_mul_eval_basis (x : Fin n → ℝ) (i : Fin n) (y : ℝ) :
    (y - x i) * (Lagrange.basis univ x i).eval y = baryWeight x i * (nodeW x).eval y := by
  have h2 : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
  rw [baryWeight_eq, nodeW, eval_mul, eval_C, Lagrange.eval_nodal, Lagrange.basis, eval_prod,
    ← mul_prod_erase univ (fun j => y - x j) (mem_univ i)]
  simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, prod_mul_distrib,
    prod_inv_distrib, mul_inv]
  rw [mul_left_comm _ ((2 : ℝ) ^ (n - 1)), mul_assoc ((2 : ℝ) ^ (n - 1))⁻¹, mul_inv_cancel_left₀ h2]
  ring

end NodeData

open NodeData

/-- `lower_bound.md`, (P1): `n (cos θ - x_i) u_{n,i}(θ) = t_i W_n(cos θ) +
sin((θ + φ_i)/2) sin((n + 1/2)(θ - φ_i))`. -/
theorem mul_sub_mul_residual (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : x ∈ nodeSets n) (i : Fin n)
    (θ : ℝ) :
    n * (cos θ - x i) * residual x i θ =
      scaledWeight x i * (nodeW x).eval (cos θ) +
        sin ((θ + nodeAngle x i) / 2) * sin ((n + 1 / 2) * (θ - nodeAngle x i)) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hxi : x i = cos (nodeAngle x i) := (cos_arccos (hx.2 i).1 (hx.2 i).2).symm
  have hcos : cos θ - cos (nodeAngle x i) =
      -2 * sin ((θ + nodeAngle x i) / 2) * sin ((θ - nodeAngle x i) / 2) := by
    rw [cos_sub_cos]
  rw [residual, mul_sub, mul_assoc, sub_mul_eval_basis, ← dirichlet_mul_sin_half, scaledWeight,
    hxi, hcos]
  field_simp
  ring

/-- `∑_i b_i T_{n-1}(x_i) = 1/2` for `n ≥ 2`, by interpolating `T_{n-1}` (proof of Lemma 4.1). -/
theorem sum_baryWeight_mul_chebyshev (hn : 2 ≤ n) {x : Fin n → ℝ} (hx : Function.Injective x) :
    ∑ i, baryWeight x i * (Chebyshev.T ℝ ((n - 1 : ℕ) : ℤ)).eval (x i) = 1 / 2 := by
  have hdeg : (Finset.univ : Finset (Fin n)).card =
      (Chebyshev.T ℝ ((n - 1 : ℕ) : ℤ)).degree + 1 := by
    rw [Finset.card_univ, Fintype.card_fin, Chebyshev.degree_T, Int.natAbs_natCast]
    exact_mod_cast (by omega : n = n - 1 + 1)
  have hlead := Lagrange.leadingCoeff_eq_sum (s := Finset.univ) (v := x) hx.injOn hdeg
  rw [Chebyshev.leadingCoeff_T, Int.natAbs_natCast, show n - 1 - 1 = n - 2 by omega] at hlead
  simp_rw [baryWeight_eq, mul_inv, mul_assoc, ← Finset.mul_sum, inv_mul_eq_div, ← hlead]
  rw [show n - 1 = n - 2 + 1 by omega, pow_succ]
  field_simp

namespace NodeData

/-- `(2n + 1) C(2n, n)² ≤ 16ⁿ`. -/
theorem two_mul_add_one_mul_centralBinom_sq_le (n : ℕ) :
    (2 * n + 1) * n.centralBinom ^ 2 ≤ 16 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Nat.succ_mul_centralBinom_succ n
    have key : (n + 1) ^ 2 * ((2 * (n + 1) + 1) * (n + 1).centralBinom ^ 2) ≤
        (n + 1) ^ 2 * 16 ^ (n + 1) := by
      have e : (n + 1) ^ 2 * ((2 * (n + 1) + 1) * (n + 1).centralBinom ^ 2) =
          4 * ((2 * n + 1) * (2 * n + 3)) * ((2 * n + 1) * n.centralBinom ^ 2) := by
        have : (n + 1) ^ 2 * (n + 1).centralBinom ^ 2 = (2 * (2 * n + 1) * n.centralBinom) ^ 2 := by
          rw [← h]; ring
        nlinarith [this]
      rw [e, pow_succ]
      have h1 : (2 * n + 1) * (2 * n + 3) ≤ 4 * (n + 1) ^ 2 := by nlinarith
      calc 4 * ((2 * n + 1) * (2 * n + 3)) * ((2 * n + 1) * n.centralBinom ^ 2)
          ≤ 4 * (4 * (n + 1) ^ 2) * 16 ^ n := by gcongr
        _ = (n + 1) ^ 2 * (16 ^ n * 16) := by ring
    exact Nat.le_of_mul_le_mul_left key (by positivity)

end NodeData

open NodeData

/-- `lower_bound.md`, Lemma 5.1: `‖W_n‖² ≥ 1/2`, since `W_n` is `2^{n-1}` times a monic polynomial
and the monic Legendre polynomial minimizes the norm (Gautschi's inequality bounds that norm). -/
theorem half_le_integral_nodeW_sq (hn : 2 ≤ n) {x : Fin n → ℝ} (_hx : x ∈ nodeSets n) :
    1 / 2 ≤ ∫ t in (-1 : ℝ)..1, (nodeW x).eval t ^ 2 := by
  set p : ℝ[X] := Lagrange.nodal univ x with hp_def
  set P : ℝ[X] := jacobi 0 n with hP_def
  set c : ℝ := P.leadingCoeff with hc_def
  have hc : c = (2 : ℝ)⁻¹ ^ n * n.centralBinom := by
    rw [hc_def, hP_def, leadingCoeff_jacobi 0 n (by norm_num), add_zero,
      Nat.centralBinom_eq_two_mul_choose]
    rw [← Ring.choose_natCast]
    push_cast
    rfl
  have hc0 : c ≠ 0 := by rw [hc]; have := n.centralBinom_pos; positivity
  have hpm : p.Monic := Lagrange.nodal_monic
  have hpd : p.natDegree = n := by
    rw [hp_def, Lagrange.natDegree_nodal, card_univ, Fintype.card_fin]
  have hPd : P.natDegree = n := natDegree_jacobi 0 n (by norm_num)
  set q : ℝ[X] := p - C c⁻¹ * P with hq_def
  have hq : q.degree < n := by
    have hp0 : p ≠ 0 := hpm.ne_zero
    have hdeg : p.degree = (C c⁻¹ * P).degree := by
      rw [degree_C_mul (inv_ne_zero hc0), degree_eq_natDegree hp0, hpd,
        degree_eq_natDegree (jacobi_ne_zero 0 n (by norm_num)), hPd]
    have hlc : p.leadingCoeff = (C c⁻¹ * P).leadingCoeff := by
      rw [hpm.leadingCoeff, leadingCoeff_C_mul_of_isUnit (isUnit_iff_ne_zero.2 (inv_ne_zero hc0)),
        inv_mul_cancel₀ hc0]
    have := degree_sub_lt_left hdeg hp0 hlc
    rwa [degree_eq_natDegree hp0, hpd] at this
  have horth : ∫ t in (-1 : ℝ)..1, P.eval t * q.eval t = 0 := by
    have h := jacobi_orthogonal 0 (by norm_num) n q hq
    simpa only [Real.rpow_zero, one_mul] using h
  have hnorm : ∫ t in (-1 : ℝ)..1, P.eval t ^ 2 = 2 / (2 * n + 1) := by
    have h := jacobiNorm_eq_gamma 0 n (by norm_num) (by positivity)
    simp only [jacobiNorm, Real.rpow_zero, one_mul] at h
    rw [h]
    have hg : Real.Gamma (n + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    simp only [mul_zero, add_zero]
    field_simp
    norm_num
  have hsplit : ∀ t, p.eval t ^ 2 =
      c⁻¹ ^ 2 * P.eval t ^ 2 + 2 * c⁻¹ * (P.eval t * q.eval t) + q.eval t ^ 2 := by
    intro t
    have : p.eval t = c⁻¹ * P.eval t + q.eval t := by
      rw [hq_def, eval_sub, eval_mul, eval_C]; ring
    rw [this]; ring
  have hint : ∀ r s : ℝ[X], IntervalIntegrable (fun t => r.eval t * s.eval t) volume (-1) 1 :=
    fun r s => (by fun_prop : Continuous fun t => r.eval t * s.eval t).intervalIntegrable _ _
  have hp2 : c⁻¹ ^ 2 * (2 / (2 * n + 1)) ≤ ∫ t in (-1 : ℝ)..1, p.eval t ^ 2 := by
    simp_rw [hsplit]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, horth, hnorm]
    · simp only [mul_zero, add_zero, le_add_iff_nonneg_right]
      exact intervalIntegral.integral_nonneg (by norm_num) fun t _ => sq_nonneg _
    all_goals try simp only [pow_two]
    all_goals first
      | exact (hint _ _).const_mul _
      | exact ((hint _ _).const_mul _).add ((hint _ _).const_mul _)
      | exact hint _ _
  have hW : ∀ t, (nodeW x).eval t ^ 2 = 4 ^ (n - 1) * p.eval t ^ 2 := by
    intro t
    rw [nodeW, ← hp_def, eval_mul, eval_C, mul_pow, ← pow_mul, mul_comm (n - 1) 2, pow_mul]
    norm_num
  simp_rw [hW]
  rw [intervalIntegral.integral_const_mul]
  have hB := two_mul_add_one_mul_centralBinom_sq_le n
  have hB' : (2 * (n : ℝ) + 1) * (n.centralBinom : ℝ) ^ 2 ≤ 16 ^ n := by exact_mod_cast hB
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hp2 (by positivity))
  have hpos : (0 : ℝ) < n.centralBinom := by exact_mod_cast n.centralBinom_pos
  have e : (4 : ℝ) ^ (n - 1) * (c⁻¹ ^ 2 * (2 / (2 * n + 1))) =
      16 ^ n / (2 * ((2 * n + 1) * (n.centralBinom : ℝ) ^ 2)) := by
    rw [hc, show (16 : ℝ) ^ n = 4 ^ (n - 1) * 4 * 4 ^ n by
      rw [← pow_succ, ← pow_add, show n - 1 + 1 + n = 2 * n by omega, pow_mul]; norm_num]
    field_simp
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]
    ring_nf
    rw [← mul_pow]
    norm_num
  rw [e, le_div_iff₀ (by positivity)]
  linarith

namespace NodeData

/-- `n⁻¹ ∑ t_i² = n ∑ b_i²`. -/
theorem mean_sq_scaledWeight_eq (x : Fin n → ℝ) :
    (n : ℝ)⁻¹ * ∑ i, scaledWeight x i ^ 2 = n * ∑ i, baryWeight x i ^ 2 := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; simp
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  simp only [scaledWeight, mul_pow, ← Finset.mul_sum]
  field_simp

/-- `1/4 ≤ (∑ |b_i|)² ≤ n⁻¹ ∑ t_i²`, from `∑ b_i T_{n-1}(x_i) = 1/2`. -/
theorem quarter_le_sq_sum_abs_baryWeight (hn : 2 ≤ n) {x : Fin n → ℝ} (hx : x ∈ nodeSets n) :
    1 / 4 ≤ (∑ i, |baryWeight x i|) ^ 2 ∧
      (∑ i, |baryWeight x i|) ^ 2 ≤ (n : ℝ)⁻¹ * ∑ i, scaledWeight x i ^ 2 := by
  have hT := sum_baryWeight_mul_chebyshev hn hx.1
  have hhalf : 1 / 2 ≤ ∑ i, |baryWeight x i| := by
    calc (1 / 2 : ℝ) = |∑ i, baryWeight x i * (Chebyshev.T ℝ ((n - 1 : ℕ) : ℤ)).eval (x i)| := by
          rw [hT]; norm_num
      _ ≤ ∑ i, |baryWeight x i * (Chebyshev.T ℝ ((n - 1 : ℕ) : ℤ)).eval (x i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |baryWeight x i| := by
          apply Finset.sum_le_sum
          intro i _
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _)
            (Chebyshev.abs_eval_T_real_le_one _ (abs_le.mpr (hx.2 i)))
  refine ⟨by nlinarith, ?_⟩
  rw [mean_sq_scaledWeight_eq]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) fun i => |baryWeight x i|
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, sq_abs,
    nsmul_eq_mul, mul_one] at h
  exact h

/-- `(n⁻¹ ∑ t_i²) ‖W_n‖² ≤ 8 C₀ + 4`, from (P1) and the residual energy. -/
theorem mean_sq_scaledWeight_mul_integral_le (hn : 2 ≤ n) {x : Fin n → ℝ} (hx : x ∈ nodeSets n)
    (hI : lagrangeIntegral x ≤ 2) :
    ((n : ℝ)⁻¹ * ∑ i, scaledWeight x i ^ 2) * ∫ t in (-1 : ℝ)..1, (nodeW x).eval t ^ 2 ≤
      12804 := by
  have hE := residual_energy_le hn hx hI
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [integral_eq_integral_comp_cos (by fun_prop)]
  -- each node: `t_i² ‖W‖² ≤ 8 n² ‖u_i‖² + 4`
  have hnode : ∀ i, scaledWeight x i ^ 2 * ∫ θ in (0 : ℝ)..π, (nodeW x).eval (cos θ) ^ 2 * sin θ ≤
      8 * n ^ 2 * angleSqNorm (residual x i) + 4 := by
    intro i
    have hres : Continuous (residual x i) := by
      unfold residual
      have := continuous_dirichlet n
      fun_prop
    rw [← intervalIntegral.integral_const_mul, angleSqNorm, ← intervalIntegral.integral_const_mul]
    have h4 : (4 : ℝ) = ∫ θ in (0 : ℝ)..π, 2 * sin θ := by
      rw [intervalIntegral.integral_const_mul, integral_sin]; norm_num
    rw [h4, ← intervalIntegral.integral_add (by interval_integrable) (by interval_integrable)]
    apply intervalIntegral.integral_mono_on pi_pos.le (by interval_integrable)
      (by interval_integrable)
    intro θ hθ
    have hs := sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
    have hP1 := mul_sub_mul_residual (by omega) hx i θ
    have hc : (cos θ - x i) ^ 2 ≤ 4 := by
      have := neg_one_le_cos θ
      have := cos_le_one θ
      have := (hx.2 i).1
      have := (hx.2 i).2
      nlinarith
    have hss :
        (sin ((θ + nodeAngle x i) / 2) * sin ((n + 1 / 2) * (θ - nodeAngle x i))) ^ 2 ≤ 1 := by
      rw [mul_pow]
      calc sin ((θ + nodeAngle x i) / 2) ^ 2 * sin ((n + 1 / 2) * (θ - nodeAngle x i)) ^ 2
          ≤ 1 * 1 := by gcongr <;> exact sin_sq_le_one _
        _ = 1 := by norm_num
    set s := sin ((θ + nodeAngle x i) / 2) * sin ((n + 1 / 2) * (θ - nodeAngle x i))
    set w := (nodeW x).eval (cos θ)
    set u := residual x i θ
    have hkey : (scaledWeight x i * w) ^ 2 ≤ 2 * (n * (cos θ - x i) * u) ^ 2 + 2 * s ^ 2 := by
      rw [show scaledWeight x i * w = n * (cos θ - x i) * u - s by linarith]
      nlinarith [sq_nonneg (n * (cos θ - x i) * u + s)]
    have hkey2 : (scaledWeight x i * w) ^ 2 ≤ 8 * n ^ 2 * u ^ 2 + 2 := by
      have : (n * (cos θ - x i) * u) ^ 2 ≤ 4 * n ^ 2 * u ^ 2 := by
        rw [mul_pow, mul_pow]
        nlinarith [sq_nonneg (n : ℝ), sq_nonneg u, mul_nonneg (sq_nonneg (n : ℝ)) (sq_nonneg u)]
      linarith
    calc scaledWeight x i ^ 2 * (w ^ 2 * sin θ) = (scaledWeight x i * w) ^ 2 * sin θ := by ring
      _ ≤ (8 * n ^ 2 * u ^ 2 + 2) * sin θ := by gcongr
      _ = 8 * n ^ 2 * (u ^ 2 * sin θ) + 2 * sin θ := by ring
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hnode i
  rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  calc ((n : ℝ)⁻¹ * ∑ i, scaledWeight x i ^ 2) *
        ∫ θ in (0 : ℝ)..π, (nodeW x).eval (cos θ) ^ 2 * sin θ
      = (n : ℝ)⁻¹ * ((∑ i, scaledWeight x i ^ 2) *
        ∫ θ in (0 : ℝ)..π, (nodeW x).eval (cos θ) ^ 2 * sin θ) := by ring
    _ ≤ (n : ℝ)⁻¹ * (8 * n ^ 2 * ∑ i, angleSqNorm (residual x i) + n * 4) := by gcongr
    _ = 8 * (n * ∑ i, angleSqNorm (residual x i)) + 4 := by field_simp
    _ ≤ 8 * 1600 + 4 := by gcongr
    _ = 12804 := by norm_num

end NodeData

open NodeData

/-- `lower_bound.md`, Lemma 5.1: `1/4 ≤ n⁻¹ ∑ t_i² ≤ C₁` with `C₁ = 25608`. -/
theorem mean_sq_scaledWeight_bounds (hn : 2 ≤ n) {x : Fin n → ℝ} (hx : x ∈ nodeSets n)
    (hI : lagrangeIntegral x ≤ 2) :
    1 / 4 ≤ (n : ℝ)⁻¹ * ∑ i, scaledWeight x i ^ 2 ∧
      (n : ℝ)⁻¹ * ∑ i, scaledWeight x i ^ 2 ≤ 25608 := by
  obtain ⟨h1, h2⟩ := quarter_le_sq_sum_abs_baryWeight hn hx
  have hW := half_le_integral_nodeW_sq hn hx
  have hP := mean_sq_scaledWeight_mul_integral_le hn hx hI
  refine ⟨h1.trans h2, ?_⟩
  nlinarith

/-- `lower_bound.md`, Lemma 5.1: `‖W_n‖² ≤ C₂ = 51216`, from
`(n⁻¹ ∑ t_i²) ‖W_n‖² ≤ 8 C₀ + 4` and `n⁻¹ ∑ t_i² ≥ 1/4`. -/
theorem integral_nodeW_sq_le (hn : 2 ≤ n) {x : Fin n → ℝ} (hx : x ∈ nodeSets n)
    (hI : lagrangeIntegral x ≤ 2) :
    ∫ t in (-1 : ℝ)..1, (nodeW x).eval t ^ 2 ≤ 51216 := by
  have h1 := (mean_sq_scaledWeight_bounds hn hx hI).1
  have hW := half_le_integral_nodeW_sq hn hx
  have hP := mean_sq_scaledWeight_mul_integral_le hn hx hI
  nlinarith

/-- `lower_bound.md`, Lemma 5.1: `∑_i |b_i| ≤ √C₁`. -/
theorem sum_abs_baryWeight_le (hn : 2 ≤ n) {x : Fin n → ℝ} (hx : x ∈ nodeSets n)
    (hI : lagrangeIntegral x ≤ 2) :
    ∑ i, |baryWeight x i| ≤ √25608 := by
  obtain ⟨-, h2⟩ := quarter_le_sq_sum_abs_baryWeight hn hx
  have h := (mean_sq_scaledWeight_bounds hn hx hI).2
  exact Real.le_sqrt_of_sq_le (h2.trans h)

namespace NodeData

/-- `[z⁰] A_n = 1`, since `(1 - z²)^{1/2}` and `F_n` both take the value `1` at `0`. -/
theorem envelopeCoeff_zero (x : Fin n → ℝ) : envelopeCoeff x 0 = 1 := by
  simp [envelopeCoeff, sqrtCoeff, coeff_zero_eq_eval_zero, envelopePoly, eval_prod]

/-- `|C(1/2, k)| ≤ 1`. -/
theorem abs_choose_half_le_one (k : ℕ) : |Ring.choose (1 / 2 : ℝ) k| ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := choose_real_succ (1 / 2 : ℝ) k
    have hk : (0 : ℝ) < k + 1 := by positivity
    have e : Ring.choose (1 / 2 : ℝ) (k + 1) =
        (1 / 2 - k) * Ring.choose (1 / 2 : ℝ) k / (k + 1) := by
      rw [eq_div_iff hk.ne']; linarith
    rw [e, abs_div, abs_mul, abs_of_pos hk, div_le_one hk]
    have : |(1 / 2 : ℝ) - k| ≤ k + 1 := by
      rw [abs_le]; constructor <;> linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    calc |(1 / 2 : ℝ) - k| * |Ring.choose (1 / 2 : ℝ) k| ≤ (k + 1) * 1 := by
          gcongr
      _ = k + 1 := mul_one _

/-- `(-1)^k C(1/2, k) ≤ 0` for `k ≥ 1`. -/
theorem neg_one_pow_mul_choose_half_nonpos {k : ℕ} (hk : 1 ≤ k) :
    (-1) ^ k * Ring.choose (1 / 2 : ℝ) k ≤ 0 := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have h := choose_real_succ (1 / 2 : ℝ) k
    have hk1 : (0 : ℝ) < k + 1 := by positivity
    have e : Ring.choose (1 / 2 : ℝ) (k + 1) =
        (1 / 2 - k) * Ring.choose (1 / 2 : ℝ) k / (k + 1) := by
      rw [eq_div_iff hk1.ne']; linarith
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [e, pow_succ, show (-1) ^ k * -1 * ((1 / 2 - k) * Ring.choose (1 / 2 : ℝ) k / (k + 1)) =
      ((-1) ^ k * Ring.choose (1 / 2 : ℝ) k) * ((k - 1 / 2) / (k + 1)) by ring]
    exact mul_nonpos_of_nonpos_of_nonneg ih (div_nonneg (by linarith) hk1.le)

/-- `[z^k](1 - z²)^{1/2} ≤ 0` for `k ≥ 1`. -/
theorem sqrtCoeff_nonpos {k : ℕ} (hk : 1 ≤ k) : sqrtCoeff k ≤ 0 := by
  unfold sqrtCoeff
  split_ifs with he
  · obtain ⟨j, rfl⟩ := he
    rw [← two_mul, Nat.mul_div_cancel_left j two_pos]
    exact neg_one_pow_mul_choose_half_nonpos (by omega)
  · exact le_rfl

/-- `[z⁰](1 - z²)^{1/2} = 1`. -/
theorem sqrtCoeff_zero : sqrtCoeff 0 = 1 := by simp [sqrtCoeff]

/-- The binomial series `(1 - z²)^{1/2} = ∑ [z^j](1 - z²)^{1/2} z^j` on the disc. -/
theorem hasSum_sqrtCoeff {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun j => (sqrtCoeff j : ℂ) * z ^ j) ((1 - z ^ 2) ^ (1 / 2 : ℂ)) := by
  have hy : -z ^ 2 ∈ Metric.eball (0 : ℂ) 1 := by
    have : ‖-z ^ 2‖ < 1 := by rw [norm_neg, norm_pow]; nlinarith [norm_nonneg z]
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
    exact ENNReal.ofReal_lt_one.2 this
  have h := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := (1 / 2 : ℂ))).hasSum hy
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, zero_add,
    smul_eq_mul] at h
  rw [sub_eq_add_neg]
  have hodd : HasSum (fun k : ℕ => (sqrtCoeff (2 * k + 1) : ℂ) * z ^ (2 * k + 1)) 0 := by
    convert hasSum_zero with k
    simp [sqrtCoeff]
  have heven : HasSum (fun k : ℕ => (sqrtCoeff (2 * k) : ℂ) * z ^ (2 * k))
      ((1 + -z ^ 2) ^ (1 / 2 : ℂ)) := by
    convert h using 1
    funext k
    simp only [sqrtCoeff, even_two_mul, ite_true, Nat.mul_div_cancel_left k two_pos]
    push_cast
    rw [neg_pow (z ^ 2), ← pow_mul]
    ring
  have := HasSum.even_add_odd (f := fun j => (sqrtCoeff j : ℂ) * z ^ j) heven hodd
  rwa [add_zero] at this

/-- `∑_k |[z^k](1 - z²)^{1/2}| < ∞`: the coefficients after the first are nonpositive, and
their sum is `√(1 - 1) - 1 = -1`. -/
theorem summable_abs_sqrtCoeff : Summable fun k => |sqrtCoeff k| := by
  -- partial sums of `-s_k r^k` over `1 ≤ k < N` are at most `1 - √(1 - r²) ≤ 1`
  have hpart : ∀ N : ℕ, ∀ r : ℝ, 0 ≤ r → r < 1 →
      ∑ k ∈ Ico 1 N, -(sqrtCoeff k * r ^ k) ≤ 1 := by
    intro N r hr0 hr1
    have hz : ‖(r : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
    have hs := hasSum_sqrtCoeff hz
    have hre : HasSum (fun j => sqrtCoeff j * r ^ j) ((1 - (r : ℂ) ^ 2) ^ (1 / 2 : ℂ)).re := by
      have := Complex.hasSum_re hs
      simpa [← Complex.ofReal_pow] using this
    have hval : ((1 - (r : ℂ) ^ 2) ^ (1 / 2 : ℂ)).re = (1 - r ^ 2) ^ (1 / 2 : ℝ) := by
      rw [show (1 - (r : ℂ) ^ 2) = ((1 - r ^ 2 : ℝ) : ℂ) by push_cast; ring,
        show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow (by nlinarith)]
      rfl
    rw [hval] at hre
    have hnn : 0 ≤ (1 - r ^ 2) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by nlinarith) _
    -- the tail beyond `N` is nonpositive
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    have htail : (1 - r ^ 2) ^ (1 / 2 : ℝ) ≤ ∑ k ∈ range N, sqrtCoeff k * r ^ k := by
      have := sum_le_hasSum (range N) (fun k hk => ?_) hre.neg
      · rw [Finset.sum_neg_distrib] at this
        linarith
      have hk1 : 1 ≤ k := by
        by_contra h
        exact hk (Finset.mem_range.2 (by omega))
      exact neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg (sqrtCoeff_nonpos hk1) (pow_nonneg hr0 k))
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hN, sqrtCoeff_zero, pow_zero,
      mul_one] at htail
    rw [Finset.sum_neg_distrib]
    linarith
  have hpart1 : ∀ N : ℕ, ∑ k ∈ Ico 1 N, |sqrtCoeff k| ≤ 1 := by
    intro N
    have hcont : Continuous fun r : ℝ => ∑ k ∈ Ico 1 N, -(sqrtCoeff k * r ^ k) := by fun_prop
    have hlim := (hcont.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    have hle : ∑ k ∈ Ico 1 N, -(sqrtCoeff k * 1 ^ k) ≤ 1 := by
      refine le_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
      exact hpart N r hr.1.le hr.2
    convert hle using 2 with k hk
    rw [one_pow, mul_one, abs_of_nonpos (sqrtCoeff_nonpos (Finset.mem_Ico.1 hk).1)]
  refine summable_of_sum_range_le (c := 2) (fun k => abs_nonneg _) fun N => ?_
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hN, sqrtCoeff_zero, abs_one]
  linarith [hpart1 N]

/-- `(1 - w²)^{1/2}` is continuous at every `|w| ≤ 1`, where `Re(1 - w²) ≥ 0`. -/
theorem continuousAt_one_sub_sq_cpow_half {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ContinuousAt (fun w : ℂ => (1 - w ^ 2) ^ (1 / 2 : ℂ)) w := by
  have hre : 0 ≤ (1 - w ^ 2).re := by
    rw [Complex.sub_re, Complex.one_re, pow_two, Complex.mul_re]
    have h1 : w.re * w.re ≤ ‖w‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith [mul_self_nonneg w.im]
    nlinarith [mul_self_nonneg w.im, norm_nonneg w]
  exact (Complex.continuousAt_cpow_const_of_re_pos (w := (1 / 2 : ℂ)) (Or.inl hre)
    (by norm_num)).comp (f := fun w : ℂ => 1 - w ^ 2) (by fun_prop)

/-- The binomial series also converges on the circle, by Abel's theorem for an absolutely
convergent series. -/
theorem hasSum_sqrtCoeff_of_norm_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) :
    HasSum (fun j => (sqrtCoeff j : ℂ) * z ^ j) ((1 - z ^ 2) ^ (1 / 2 : ℂ)) := by
  have hsum : Summable fun j => ‖(sqrtCoeff j : ℂ) * z ^ j‖ := by
    refine Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => ?_) summable_abs_sqrtCoeff
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg z) hz)
  refine (hsum.of_norm.hasSum_iff).2 ?_
  set g : ℝ → ℂ := fun r => ∑' j, (sqrtCoeff j : ℂ) * ((r : ℂ) * z) ^ j with hg_def
  have hgc : ContinuousOn g (Icc 0 1) := by
    refine continuousOn_tsum (fun j => by fun_prop) summable_abs_sqrtCoeff fun j r hr => ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hr.1]
    refine mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (mul_nonneg hr.1 (norm_nonneg z)) ?_)
    nlinarith [norm_nonneg z, hr.2, mul_le_mul_of_nonneg_left hz hr.1]
  have hfilt : 𝓝[<] (1 : ℝ) ≤ 𝓝[Icc 0 1] 1 := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT (show (0 : ℝ) < 1 by norm_num)]
    exact nhdsWithin_mono _ Ioo_subset_Icc_self
  have h1 : Tendsto g (𝓝[<] 1) (𝓝 (g 1)) :=
    (hgc 1 ⟨zero_le_one, le_rfl⟩).tendsto.mono_left hfilt
  have h2 : Tendsto g (𝓝[<] 1) (𝓝 ((1 - z ^ 2) ^ (1 / 2 : ℂ))) := by
    have hc : Tendsto (fun r : ℝ => (1 - ((r : ℂ) * z) ^ 2) ^ (1 / 2 : ℂ)) (𝓝 1)
        (𝓝 ((1 - z ^ 2) ^ (1 / 2 : ℂ))) := by
      have ht : Tendsto (fun r : ℝ => (r : ℂ) * z) (𝓝 1) (𝓝 z) := by
        have hc : Continuous fun r : ℝ => (r : ℂ) * z := by fun_prop
        simpa using hc.tendsto (1 : ℝ)
      exact (continuousAt_one_sub_sq_cpow_half hz).tendsto.comp ht
    refine (hc.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
    have hrz : ‖(r : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
      nlinarith [norm_nonneg z, hr.2, mul_le_mul_of_nonneg_left hz hr.1.le]
    exact (hasSum_sqrtCoeff hrz).tsum_eq.symm
  have := tendsto_nhds_unique h1 h2
  simpa [hg_def] using this

/-- The coefficients of `A_n` are absolutely summable. -/
theorem summable_abs_envelopeCoeff {n : ℕ} (x : Fin n → ℝ) :
    Summable fun k => |envelopeCoeff x k| := by
  have hg : Summable fun j => ‖(envelopePoly x).coeff j‖ :=
    summable_of_ne_finset_zero (s := range ((envelopePoly x).natDegree + 1)) fun j hj => by
      rw [coeff_eq_zero_of_natDegree_lt (by simpa using hj), norm_zero]
  have := summable_norm_sum_mul_range_of_summable_norm
    (summable_abs_sqrtCoeff.congr fun k => (Real.norm_eq_abs _).symm) hg
  simpa [envelopeCoeff, Real.norm_eq_abs] using this

/-- `F_n(z) = ∏ (1 - 2 x_i z + z²)`. -/
theorem aeval_envelopePoly {n : ℕ} (x : Fin n → ℝ) (z : ℂ) :
    Polynomial.aeval z (envelopePoly x) = ∏ i, (1 - 2 * (x i : ℂ) * z + z ^ 2) := by
  simp [envelopePoly, map_prod]

/-- The Taylor series of the envelope: `∑_k [z^k]A_n z^k = (1 - z²)^{1/2} F_n(z)` on the closed
disc. -/
theorem hasSum_envelopeCoeff_mul_pow {n : ℕ} (x : Fin n → ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    HasSum (fun k => (envelopeCoeff x k : ℂ) * z ^ k)
      ((1 - z ^ 2) ^ (1 / 2 : ℂ) * Polynomial.aeval z (envelopePoly x)) := by
  set P := envelopePoly x
  have hf : Summable fun j => ‖(sqrtCoeff j : ℂ) * z ^ j‖ := by
    refine Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => ?_) summable_abs_sqrtCoeff
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg z) hz)
  have hgz : ∀ j ∉ range (P.natDegree + 1), (P.coeff j : ℂ) * z ^ j = 0 := by
    intro j hj
    rw [coeff_eq_zero_of_natDegree_lt (by simpa using hj), Complex.ofReal_zero, zero_mul]
  have hg : Summable fun j => ‖(P.coeff j : ℂ) * z ^ j‖ :=
    summable_of_ne_finset_zero (s := range (P.natDegree + 1)) fun j hj => by
      rw [hgz j hj, norm_zero]
  have h := hasSum_sum_range_mul_of_summable_norm hf hg
  rw [(hasSum_sqrtCoeff_of_norm_le_one hz).tsum_eq, tsum_eq_sum hgz] at h
  rw [aeval_eq_sum_range]
  convert h using 1
  · funext k
    rw [envelopeCoeff, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j + (k - j) = k := Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
    rw [show z ^ k = z ^ j * z ^ (k - j) by rw [← pow_add, hjk]]
    push_cast
    ring

/-- `∫_{-π}^{π} cos(mθ) dθ = 2π` for `m = 0` and `0` otherwise. -/
theorem integral_cos_int_mul_neg_pi_pi (m : ℤ) :
    ∫ θ in (-π)..π, cos (m * θ) = if m = 0 then 2 * π else 0 := by
  split_ifs with hm
  · subst hm; simp; ring
  · have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    rw [intervalIntegral.integral_comp_mul_left (fun θ => cos θ) hm', integral_cos, mul_neg,
      sin_neg, sin_int_mul_pi]
    simp

/-- `|e^{ikθ}|`-expansion: `|∑_{k<N} a_k e^{ikθ}|² = ∑_j ∑_k a_j a_k cos((j - k)θ)`. -/
theorem norm_sum_mul_circlePoint_pow_sq (a : ℕ → ℝ) (N : ℕ) (θ : ℝ) :
    ‖∑ k ∈ range N, (a k : ℂ) * circlePoint θ ^ k‖ ^ 2 =
      ∑ j ∈ range N, ∑ k ∈ range N, a j * a k * cos ((((j : ℤ) - k : ℤ) : ℝ) * θ) := by
  have hpow : ∀ k : ℕ, circlePoint θ ^ k = Complex.exp (((k * θ : ℝ) : ℂ) * Complex.I) := by
    intro k
    rw [circlePoint, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [hpow, Complex.re_sum, Complex.im_sum, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Finset.sum_mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  push_cast
  rw [sub_mul, cos_sub]
  ring

/-- Parseval for an absolutely convergent series with real coefficients:
`∑ a_k² = (2π)⁻¹ ∫_{-π}^{π} |∑ a_k e^{ikθ}|²`. -/
theorem hasSum_sq_of_summable_abs {a : ℕ → ℝ} (ha : Summable fun k => |a k|) :
    HasSum (fun k => a k ^ 2)
      ((2 * π)⁻¹ * ∫ θ in (-π)..π, ‖∑' k, (a k : ℂ) * circlePoint θ ^ k‖ ^ 2) := by
  have hnorm : ∀ θ, ‖circlePoint θ‖ = 1 := fun θ => Complex.norm_exp_ofReal_mul_I θ
  have hterm : ∀ θ k, ‖(a k : ℂ) * circlePoint θ ^ k‖ = |a k| := fun θ k => by
    rw [norm_mul, norm_pow, hnorm, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hsum : ∀ θ, Summable fun k => ‖(a k : ℂ) * circlePoint θ ^ k‖ := fun θ => by
    simpa only [hterm] using ha
  -- the partial sums
  have hpart : ∀ N, ∫ θ in (-π)..π, ‖∑ k ∈ range N, (a k : ℂ) * circlePoint θ ^ k‖ ^ 2 =
      2 * π * ∑ k ∈ range N, a k ^ 2 := by
    intro N
    have hjk : ∀ j k : ℕ, ∫ θ in (-π)..π, a j * a k * cos ((((j : ℤ) - k : ℤ) : ℝ) * θ) =
        if j = k then 2 * π * a j ^ 2 else 0 := by
      intro j k
      rw [intervalIntegral.integral_const_mul, integral_cos_int_mul_neg_pi_pi]
      by_cases h : j = k
      · subst h; simp; ring
      · have : ((j : ℤ) - k) ≠ 0 := by omega
        simp [this, h]
    simp_rw [norm_sum_mul_circlePoint_pow_sq]
    rw [intervalIntegral.integral_finsetSum fun j _ => by
      apply Continuous.intervalIntegrable; fun_prop]
    rw [Finset.sum_congr rfl fun j _ => intervalIntegral.integral_finsetSum fun k _ => by
      apply Continuous.intervalIntegrable; fun_prop]
    simp_rw [hjk, Finset.sum_ite_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [hk, ite_true]
  -- dominated convergence for the partial sums
  set M := ∑' k, |a k| with hM_def
  have hbound : ∀ N θ, ‖∑ k ∈ range N, (a k : ℂ) * circlePoint θ ^ k‖ ≤ M := by
    intro N θ
    refine (norm_sum_le _ _).trans ?_
    simp only [hterm]
    exact ha.sum_le_tsum _ (fun k _ => abs_nonneg _)
  have hlim : Tendsto (fun N => ∫ θ in (-π)..π, ‖∑ k ∈ range N, (a k : ℂ) * circlePoint θ ^ k‖ ^ 2)
      atTop (𝓝 (∫ θ in (-π)..π, ‖∑' k, (a k : ℂ) * circlePoint θ ^ k‖ ^ 2)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M ^ 2)
      (Eventually.of_forall fun N => ?_) (Eventually.of_forall fun N => ?_)
      intervalIntegrable_const (Eventually.of_forall fun θ _ => ?_)
    · exact (Continuous.aestronglyMeasurable (by unfold circlePoint; fun_prop))
    · refine Eventually.of_forall fun θ _ => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hbound N θ) 2
    · exact (((hsum θ).of_norm.hasSum.tendsto_sum_nat).norm).pow 2
  simp_rw [hpart] at hlim
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => sq_nonneg _)]
  have h2π : (2 * π)⁻¹ * (2 * π) = 1 := inv_mul_cancel₀ (by positivity)
  convert hlim.const_mul (2 * π)⁻¹ using 1
  funext N
  rw [← mul_assoc, h2π, one_mul]

/-- `|1 - e^{2iθ}| = 2 |sin θ|`. -/
theorem norm_one_sub_circlePoint_sq (θ : ℝ) : ‖1 - circlePoint θ ^ 2‖ = 2 * |sin θ| := by
  have h2 : circlePoint θ ^ 2 = Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) := by
    rw [circlePoint, ← Complex.exp_nat_mul]; push_cast; ring_nf
  have hsq : ‖1 - circlePoint θ ^ 2‖ ^ 2 = (2 * |sin θ|) ^ 2 := by
    rw [h2, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, Complex.sub_im,
      Complex.one_im, Complex.exp_ofReal_mul_I_im]
    rw [mul_pow, sq_abs, cos_two_mul, sin_two_mul]
    nlinarith [sin_sq_add_cos_sq θ]
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-- On the circle, `|F_n(e^{iθ})| = 2 |W_n(cos θ)|` for `n ≥ 1`. -/
theorem norm_aeval_circlePoint_envelopePoly {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) (θ : ℝ) :
    ‖Polynomial.aeval (circlePoint θ) (envelopePoly x)‖ = 2 * |(nodeW x).eval (cos θ)| := by
  have hfac : ∀ i, ‖1 - 2 * (x i : ℂ) * circlePoint θ + circlePoint θ ^ 2‖ =
      2 * |cos θ - x i| := by
    intro i
    have he : 1 - 2 * (x i : ℂ) * circlePoint θ + circlePoint θ ^ 2 =
        circlePoint θ * ((2 * (cos θ - x i) : ℝ) : ℂ) := by
      have hinv : circlePoint θ * Complex.exp (-(θ : ℂ) * Complex.I) = 1 := by
        rw [circlePoint, ← Complex.exp_add]; ring_nf; exact Complex.exp_zero
      rw [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_cos, Complex.cos]
      simp only [circlePoint] at hinv ⊢
      push_cast
      linear_combination (-1 : ℂ) * hinv
    rw [he, norm_mul, circlePoint, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_two]
  rw [aeval_envelopePoly, norm_prod]
  simp only [hfac]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, nodeW,
    eval_mul, eval_C, Lagrange.eval_nodal, abs_mul, abs_pow, abs_two, Finset.abs_prod]
  have h2 : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
  rw [h2]
  ring

end NodeData

open NodeData

/-- `lower_bound.md`, §5.3: `‖A_n‖²_{H²} = ∑_k [z^k]A_n² = (8/π) ‖W_n‖²`, from
`|A_n(e^{iθ})|² = 8 |sin θ| W_n(cos θ)²` and Parseval. -/
theorem hasSum_envelopeCoeff_sq (hn : 1 ≤ n) {x : Fin n → ℝ} (_hx : x ∈ nodeSets n) :
    HasSum (fun k => envelopeCoeff x k ^ 2) (8 / π * ∫ t in (-1 : ℝ)..1, (nodeW x).eval t ^ 2) := by
  have h := hasSum_sq_of_summable_abs (summable_abs_envelopeCoeff x)
  convert h using 1
  -- the boundary values: `|A_n(e^{iθ})|² = 8 |sin θ| W_n(cos θ)²`
  have hbd : ∀ θ, ‖∑' k, (envelopeCoeff x k : ℂ) * circlePoint θ ^ k‖ ^ 2 =
      8 * (|sin θ| * (nodeW x).eval (cos θ) ^ 2) := by
    intro θ
    rw [(hasSum_envelopeCoeff_mul_pow x (z := circlePoint θ)
      (le_of_eq (Complex.norm_exp_ofReal_mul_I θ))).tsum_eq,
      norm_mul, mul_pow, norm_aeval_circlePoint_envelopePoly hn,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_cpow_real,
      norm_one_sub_circlePoint_sq, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
    rw [mul_pow, sq_abs]
    ring
  simp_rw [hbd]
  have hc : Continuous fun θ => |sin θ| * (nodeW x).eval (cos θ) ^ 2 := by fun_prop
  -- the integrand is even
  have heven : ∫ θ in (-π)..π, |sin θ| * (nodeW x).eval (cos θ) ^ 2 =
      2 * ∫ θ in (0 : ℝ)..π, sin θ * (nodeW x).eval (cos θ) ^ 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
    have hneg : ∫ θ in (-π)..0, |sin θ| * (nodeW x).eval (cos θ) ^ 2 =
        ∫ θ in (0 : ℝ)..π, |sin θ| * (nodeW x).eval (cos θ) ^ 2 := by
      have := intervalIntegral.integral_comp_neg (a := 0) (b := π)
        (fun θ => |sin θ| * (nodeW x).eval (cos θ) ^ 2)
      simp only [sin_neg, abs_neg, cos_neg, neg_zero] at this
      exact this.symm
    have hpos : ∫ θ in (0 : ℝ)..π, |sin θ| * (nodeW x).eval (cos θ) ^ 2 =
        ∫ θ in (0 : ℝ)..π, sin θ * (nodeW x).eval (cos θ) ^ 2 := by
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      rw [Set.uIcc_of_le pi_pos.le] at hθ
      simp only [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)]
    rw [hneg, hpos]
    ring
  rw [intervalIntegral.integral_const_mul, heven,
    integral_eq_integral_comp_cos (g := fun t => (nodeW x).eval t ^ 2) (by fun_prop)]
  have : ∫ θ in (0 : ℝ)..π, (nodeW x).eval (cos θ) ^ 2 * sin θ =
      ∫ θ in (0 : ℝ)..π, sin θ * (nodeW x).eval (cos θ) ^ 2 :=
    intervalIntegral.integral_congr fun θ _ => mul_comm _ _
  rw [this]
  field_simp

/-! ### Lemma 7.1: the coefficients of `(1 - z²)/F_n` -/

namespace NodeData

/-- `1 - 2xz + z² = (1 - e^{iφ} z)(1 - e^{-iφ} z)` for `x = cos φ`, `φ = arccos x`. -/
theorem one_sub_two_mul_add_sq_eq_mul {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (z : ℂ) :
    1 - 2 * (x : ℂ) * z + z ^ 2 = (1 - Complex.exp (arccos x * Complex.I) * z) *
      (1 - Complex.exp (-(arccos x : ℂ) * Complex.I) * z) := by
  have hxφ : (x : ℂ) = Complex.cos (arccos x) := by
    rw [← Complex.ofReal_cos, cos_arccos hx.1 hx.2]
  have hmul :
      Complex.exp (arccos x * Complex.I) * Complex.exp (-(arccos x : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add, show (arccos x : ℂ) * Complex.I + -(arccos x : ℂ) * Complex.I = 0 by
      ring, Complex.exp_zero]
  rw [hxφ, Complex.cos]
  linear_combination (-z ^ 2) * hmul

/-- `1 - 2xz + z² ≠ 0` for `|x| ≤ 1` and `|z| < 1`: the roots `e^{±iφ}` lie on the circle. -/
theorem one_sub_two_mul_add_sq_ne_zero {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) {z : ℂ}
    (hz : ‖z‖ < 1) : 1 - 2 * (x : ℂ) * z + z ^ 2 ≠ 0 := by
  have hne : ∀ w : ℂ, ‖w‖ = 1 → 1 - w * z ≠ 0 := by
    intro w hw h
    have : ‖w * z‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
    rw [norm_mul, hw, one_mul] at this
    linarith
  rw [one_sub_two_mul_add_sq_eq_mul hx]
  refine mul_ne_zero (hne _ (Complex.norm_exp_ofReal_mul_I _)) (hne _ ?_)
  rw [show -(arccos x : ℂ) * Complex.I = ((-arccos x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- `F_n` has no zeros in the disc. -/
theorem aeval_envelopePoly_ne_zero {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ nodeSets n) {z : ℂ}
    (hz : ‖z‖ < 1) : Polynomial.aeval z (envelopePoly x) ≠ 0 := by
  rw [aeval_envelopePoly]
  exact Finset.prod_ne_zero_iff.2 fun i _ => one_sub_two_mul_add_sq_ne_zero (hx.2 i) hz

/-- The Chebyshev generating function:
`(1 - z²)/(1 - 2xz + z²) = 1 + 2 ∑_{k ≥ 1} T_k(x) z^k` for `|x| ≤ 1` and `|z| < 1`. -/
theorem hasSum_chebyshev_mul_pow {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ => (((if k = 0 then 1 else 2 * (Chebyshev.T ℝ k).eval x) : ℝ) : ℂ) * z ^ k)
      ((1 - z ^ 2) / (1 - 2 * (x : ℂ) * z + z ^ 2)) := by
  set φ := arccos x
  set a := Complex.exp (φ * Complex.I) * z with ha
  set b := Complex.exp (-(φ : ℂ) * Complex.I) * z with hb
  have hna : ‖a‖ < 1 := by
    rw [ha, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]; exact hz
  have hnb : ‖b‖ < 1 := by
    rw [hb, norm_mul, show -(φ : ℂ) * Complex.I = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]; exact hz
  have hsum := ((hasSum_geometric_of_norm_lt_one hna).add
    (hasSum_geometric_of_norm_lt_one hnb)).sub (hasSum_ite_eq 0 (1 : ℂ))
  have hab : a * b = z ^ 2 := by
    rw [ha, hb, mul_mul_mul_comm, ← Complex.exp_add,
      show (φ : ℂ) * Complex.I + -(φ : ℂ) * Complex.I = 0 by ring, Complex.exp_zero, one_mul,
      pow_two]
  have h1a : 1 - a ≠ 0 := fun h => by
    rw [sub_eq_zero] at h; rw [← h, norm_one] at hna; exact lt_irrefl _ hna
  have h1b : 1 - b ≠ 0 := fun h => by
    rw [sub_eq_zero] at h; rw [← h, norm_one] at hnb; exact lt_irrefl _ hnb
  convert hsum using 1
  · funext k
    rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    split_ifs with hk
    · subst hk; simp
    · have hT : (Chebyshev.T ℝ k).eval x = cos (k * φ) := by
        rw [show x = cos φ from (cos_arccos hx.1 hx.2).symm, Chebyshev.T_real_cos]
        simp [φ]
      rw [hT, sub_zero]
      push_cast
      rw [Complex.cos]
      ring_nf
  · rw [one_sub_two_mul_add_sq_eq_mul hx, ← ha, ← hb, ← hab]
    field_simp
    ring

/-- `∑_i b_i p(x_i) = 0` for `deg p < n - 1`: the sum is the coefficient of `X^{n-1}` in the
interpolant of `p`, which is `p` itself. -/
theorem sum_baryWeight_mul_eval_eq_zero {x : Fin n → ℝ} (hx : Function.Injective x) {p : ℝ[X]}
    (hp : p.natDegree < n - 1) : ∑ i, baryWeight x i * p.eval (x i) = 0 := by
  have hdeg : p.degree < (univ : Finset (Fin n)).card := by
    rw [card_univ, Fintype.card_fin]
    exact (degree_le_natDegree).trans_lt (by exact_mod_cast (by omega : p.natDegree < n))
  have h := Lagrange.coeff_eq_sum (s := univ) (v := x) hx.injOn hdeg
  rw [card_univ, Fintype.card_fin, coeff_eq_zero_of_natDegree_lt hp] at h
  simp_rw [baryWeight_eq, mul_inv, mul_assoc, ← Finset.mul_sum, inv_mul_eq_div]
  rw [← h, zero_div]

/-- Partial fractions for `1/W_n`: `∑_i b_i ∏_{j ≠ i} (w - x_j) = 2^{1-n}`. -/
theorem sum_baryWeight_mul_prod_sub (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : Function.Injective x)
    (w : ℂ) :
    ∑ i, (baryWeight x i : ℂ) * ∏ j ∈ univ.erase i, (w - x j) = ((2 : ℂ) ^ (n - 1))⁻¹ := by
  have hs : (univ : Finset (Fin n)).Nonempty := univ_nonempty_iff.2 ⟨⟨0, by omega⟩⟩
  have h := congrArg (Polynomial.aeval w) (Lagrange.sum_basis (s := univ) hx.injOn hs)
  simp only [map_sum, map_one, Lagrange.basis, Lagrange.basisDivisor, map_prod, map_mul,
    aeval_C, map_sub, aeval_X, Complex.coe_algebraMap] at h
  simp_rw [baryWeight_eq, Complex.ofReal_inv, Complex.ofReal_mul, mul_inv, mul_assoc,
    ← Finset.mul_sum]
  push_cast at h ⊢
  rw [Finset.sum_congr rfl fun i _ => by rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib],
    h, mul_one]

/-- `∑_i b_i ∏_{j ≠ i} (1 - 2 x_j z + z²) = z^{n-1}`, from the partial fractions at
`w = (z + z⁻¹)/2`, where `1 - 2 x_j z + z² = 2z (w - x_j)`. -/
theorem sum_baryWeight_mul_prod_erase (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : Function.Injective x)
    {z : ℂ} (hz : z ≠ 0) :
    ∑ i, (baryWeight x i : ℂ) * ∏ j ∈ univ.erase i, (1 - 2 * (x j : ℂ) * z + z ^ 2) =
      z ^ (n - 1) := by
  set w : ℂ := (z + z⁻¹) / 2
  have hq : ∀ j, 1 - 2 * (x j : ℂ) * z + z ^ 2 = 2 * z * (w - x j) := by
    intro j
    simp only [w]
    field_simp
    ring
  simp_rw [hq, Finset.prod_mul_distrib, Finset.prod_const, card_erase_of_mem (mem_univ _),
    card_univ, Fintype.card_fin, mul_left_comm (baryWeight x _ : ℂ), ← Finset.mul_sum,
    sum_baryWeight_mul_prod_sub hn hx]
  field_simp

end NodeData

open NodeData

/-- `lower_bound.md`, Lemma 7.1 (the finite identity): for `|z| < 1`,
`(1 - z²)/F_n(z) = ∑_{j ≥ 0} 2 (∑_i b_i T_{n-1+j}(x_i)) z^j`; the coefficients of the negative
powers of `z` vanish. -/
theorem hasSum_one_sub_sq_div_envelope (hn : 2 ≤ n) {x : Fin n → ℝ} (hx : x ∈ nodeSets n)
    {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun j : ℕ => ((2 * ∑ i, baryWeight x i *
        (Chebyshev.T ℝ ((n - 1 + j : ℕ) : ℤ)).eval (x i) : ℝ) : ℂ) * z ^ j)
      ((1 - z ^ 2) / Polynomial.aeval z (envelopePoly x)) := by
  have hT := sum_baryWeight_mul_chebyshev hn hx.1
  rcases eq_or_ne z 0 with rfl | hz0
  · -- at `z = 0` both sides are `1`
    have hF : Polynomial.aeval (0 : ℂ) (envelopePoly x) = 1 := by
      simp [aeval_envelopePoly]
    rw [hF]
    convert hasSum_ite_eq 0 ((1 - 0 ^ 2) / (1 : ℂ)) using 1
    funext j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [hT]
    · simp [zero_pow hj.ne', hj.ne']
  set q : Fin n → ℂ := fun j => 1 - 2 * (x j : ℂ) * z + z ^ 2 with hq_def
  have hq0 : ∀ j, q j ≠ 0 := fun j => one_sub_two_mul_add_sq_ne_zero (hx.2 j) hz
  have hF : Polynomial.aeval z (envelopePoly x) = ∏ j, q j := aeval_envelopePoly x z
  have hF0 : ∏ j, q j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hq0 j
  -- `∑_i b_i (1 - z²)/q_i(z) = z^{n-1} (1 - z²)/F_n(z)`
  have hsumq : ∑ i, (baryWeight x i : ℂ) * ((1 - z ^ 2) / q i) =
      z ^ (n - 1) * ((1 - z ^ 2) / ∏ j, q j) := by
    have hpe : ∑ i, (baryWeight x i : ℂ) * ∏ j ∈ univ.erase i, q j = z ^ (n - 1) :=
      sum_baryWeight_mul_prod_erase (by omega) hx.1 hz0
    rw [← hpe, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hP : ∏ j ∈ univ.erase i, q j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hq0 j
    rw [← Finset.mul_prod_erase univ q (mem_univ i)]
    field_simp [hq0 i]
  -- the generating functions, weighted by `b_i`
  set D : ℕ → ℝ := fun k => ∑ i, baryWeight x i *
    (if k = 0 then 1 else 2 * (Chebyshev.T ℝ k).eval (x i)) with hD_def
  have hgen : HasSum (fun k => (D k : ℂ) * z ^ k) (z ^ (n - 1) * ((1 - z ^ 2) / ∏ j, q j)) := by
    rw [← hsumq]
    have := hasSum_sum (s := univ) fun i _ =>
      (hasSum_chebyshev_mul_pow (hx.2 i) hz).mul_left (baryWeight x i : ℂ)
    convert this using 1
    funext k
    simp only [hD_def, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  -- the first `n - 1` coefficients vanish
  have hD0 : ∀ k < n - 1, D k = 0 := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · have := sum_baryWeight_mul_eval_eq_zero hx.1 (p := 1) (by simp; omega)
      simpa [hD_def] using this
    · have h := sum_baryWeight_mul_eval_eq_zero hx.1 (p := Chebyshev.T ℝ k) (by
        rw [Chebyshev.natDegree_T]; simpa using hk)
      simp only [hD_def, hk0.ne', ite_false]
      simp_rw [mul_left_comm (baryWeight x _) 2, ← Finset.mul_sum]
      rw [show ((k : ℕ) : ℤ) = (k : ℤ) from rfl] at h
      rw [h, mul_zero]
  have hshift := (hasSum_nat_add_iff' (n - 1)).2 hgen
  rw [Finset.sum_eq_zero fun k hk => by rw [hD0 k (Finset.mem_range.1 hk), Complex.ofReal_zero,
    zero_mul], sub_zero] at hshift
  rw [hF]
  refine (hasSum_mul_left_iff (pow_ne_zero (n - 1) hz0)).1 ?_
  convert hshift using 1
  funext j
  have hj : j + (n - 1) ≠ 0 := by omega
  have hre : 2 * ∑ i, baryWeight x i * (Chebyshev.T ℝ ((n - 1 + j : ℕ) : ℤ)).eval (x i) =
      D (j + (n - 1)) := by
    simp only [hD_def, hj, ite_false]
    rw [show n - 1 + j = j + (n - 1) by omega, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hre, pow_add]
  ring

/-! ### Lemma 9.1: the sine deficit as an integral -/

namespace NodeData

/-- `∫_0^π sin φ cos(2kφ) dφ = 2/(1 - 4k²)` for every integer `k`. -/
theorem integral_sin_mul_cos_two_int_mul (k : ℤ) :
    ∫ φ in (0 : ℝ)..π, sin φ * cos (2 * k * φ) = 2 / (1 - 4 * (k : ℝ) ^ 2) := by
  have h := integral_sin_mul_cos_two_mul k.natAbs
  have hab : ((k.natAbs : ℕ) : ℝ) = |(k : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have hc : ∀ φ : ℝ, cos (((2 * k.natAbs : ℕ) : ℝ) * φ) = cos (2 * k * φ) := by
    intro φ
    push_cast
    rw [hab]
    rcases abs_choice (k : ℝ) with hk | hk
    · rw [hk]
    · rw [hk, show 2 * -(k : ℝ) * φ = -(2 * k * φ) by ring, cos_neg]
  simp_rw [hc] at h
  rw [h, hab, sq_abs]

/-- `∫_0^π sin φ sin(2kφ) dφ = 0` for every integer `k`. -/
theorem integral_sin_mul_sin_two_int_mul (k : ℤ) :
    ∫ φ in (0 : ℝ)..π, sin φ * sin (2 * k * φ) = 0 := by
  have h : ∀ φ : ℝ, sin φ * sin (2 * k * φ) =
      (cos (((2 * k - 1 : ℤ) : ℝ) * φ) - cos (((2 * k + 1 : ℤ) : ℝ) * φ)) / 2 := by
    intro φ
    push_cast
    rw [show (2 * (k : ℝ) - 1) * φ = 2 * k * φ - φ by ring,
      show (2 * (k : ℝ) + 1) * φ = 2 * k * φ + φ by ring, cos_sub, cos_add]
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (by interval_integrable)
    (by interval_integrable), integral_cos_int_mul, integral_cos_int_mul]
  have h1 : 2 * k - 1 ≠ 0 := by omega
  have h2 : 2 * k + 1 ≠ 0 := by omega
  simp [h1, h2]

/-- The cosine series of `|sin|` for `φ ∈ [0, π)`:
`2 - π |sin φ| = ∑_{m ≥ 1} 4 cos(2mφ)/(4m² - 1)`. The Fourier series of `|sin|` on `ℝ/πℤ` has
summable coefficients `2/(π(1 - 4k²))`, so it converges to `|sin|` pointwise. -/
theorem hasSum_cos_div_four_mul_sq_sub_one_of_mem_Ico {φ : ℝ} (hφ : φ ∈ Ico 0 π) :
    HasSum (fun m : ℕ => 4 * cos (2 * ((m : ℝ) + 1) * φ) / (4 * ((m : ℝ) + 1) ^ 2 - 1))
      (2 - π * |sin φ|) := by
  have hT : Fact (0 < π) := ⟨pi_pos⟩
  set g : ℝ → ℂ := fun θ => ((|sin θ| : ℝ) : ℂ) with hg_def
  set c : ℤ → ℝ := fun k => 2 / (π * (1 - 4 * (k : ℝ) ^ 2)) with hc_def
  have hg0 : g 0 = g (0 + π) := by simp [hg_def]
  set f : C(AddCircle π, ℂ) := ⟨AddCircle.liftIco π 0 g,
    AddCircle.liftIco_continuous hg0 (by simp only [hg_def]; fun_prop)⟩ with hf_def
  -- the Fourier coefficients
  have hcoeff : ∀ k : ℤ, fourierCoeff f k = (c k : ℂ) := by
    intro k
    have h1 : fourierCoeff f k = fourierCoeff (AddCircle.liftIco π 0 g) k := rfl
    rw [h1, fourierCoeff_liftIco_eq, fourierCoeffOn_eq_integral]
    simp only [fourier_coe_apply, zero_add, sub_zero, smul_eq_mul]
    have hint : ∫ x in (0 : ℝ)..π, Complex.exp (2 * π * Complex.I * ((-k : ℤ) : ℂ) * x / π) * g x =
        ((∫ x in (0 : ℝ)..π, sin x * cos (2 * k * x) : ℝ) : ℂ) -
          Complex.I * ((∫ x in (0 : ℝ)..π, sin x * sin (2 * k * x) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_ofReal,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
          (by apply Continuous.intervalIntegrable; fun_prop)
          (by apply Continuous.intervalIntegrable; fun_prop)]
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le pi_pos.le] at hx
      have hs : |sin x| = sin x := abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2)
      simp only [hg_def, hs]
      have he : 2 * π * Complex.I * ((-k : ℤ) : ℂ) * x / π =
          ((-(2 * k * x) : ℝ) : ℂ) * Complex.I := by
        push_cast
        field_simp
      rw [he, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_neg, sin_neg]
      push_cast
      ring
    rw [hint, integral_sin_mul_cos_two_int_mul, integral_sin_mul_sin_two_int_mul]
    simp only [hc_def, Complex.ofReal_zero, mul_zero, sub_zero, Complex.real_smul]
    push_cast
    field_simp
  -- the coefficients are summable
  have hbound : ∀ k : ℕ, ‖c k‖ ≤ 4 / π * (1 / ((k : ℝ) + 1) ^ 2) := by
    intro k
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hden : ((k : ℝ) + 1) ^ 2 / 2 ≤ |1 - 4 * (k : ℝ) ^ 2| := by
      rcases Nat.eq_zero_or_pos k with rfl | hk1
      · norm_num
      · have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
        rw [abs_of_nonpos (by nlinarith)]
        nlinarith
    simp only [hc_def, Int.cast_natCast, Real.norm_eq_abs, abs_div, abs_mul, abs_two,
      abs_of_pos pi_pos]
    rw [div_le_iff₀ (mul_pos pi_pos (lt_of_lt_of_le (by positivity) hden))]
    calc (2 : ℝ) = 4 / π * (1 / ((k : ℝ) + 1) ^ 2) * (π * (((k : ℝ) + 1) ^ 2 / 2)) := by
          field_simp; ring
      _ ≤ _ := by gcongr
  have hsumN : Summable fun k : ℕ => c k := by
    refine Summable.of_norm_bounded (g := fun k : ℕ => 4 / π * (1 / ((k : ℝ) + 1) ^ 2)) ?_ hbound
    refine Summable.mul_left _ ?_
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    simpa using this
  have hneg : ∀ k : ℕ, c (-((k : ℤ) + 1)) = c ((k + 1 : ℕ) : ℤ) := by
    intro k; simp only [hc_def]; push_cast; ring
  have hsumZ : Summable c := by
    refine Summable.of_nat_of_neg_add_one hsumN (((summable_nat_add_iff 1).2 hsumN).congr
      fun k => ?_)
    show c ((k + 1 : ℕ) : ℤ) = c (-(((k + 1 : ℕ) : ℤ)))
    simp only [hc_def]; push_cast; ring
  have hsum : Summable (fourierCoeff f) := by
    rw [show fourierCoeff f = fun k => (c k : ℂ) from funext hcoeff]
    exact Complex.summable_ofReal.2 hsumZ
  -- the pointwise sum, folded over `±k`
  have hpt := (has_pointwise_sum_fourier_series_of_summable hsum (φ : AddCircle π)).nat_add_neg
  have hfφ : f (φ : AddCircle π) = ((|sin φ| : ℝ) : ℂ) := by
    show AddCircle.liftIco π 0 g φ = _
    rw [AddCircle.liftIco_coe_apply (by rwa [zero_add])]
  have hterm : ∀ k : ℕ, fourierCoeff f k • fourier (k : ℤ) (φ : AddCircle π) +
      fourierCoeff f (-(k : ℤ)) • fourier (-(k : ℤ)) (φ : AddCircle π) =
        ((2 * c k * cos (2 * k * φ) : ℝ) : ℂ) := by
    intro k
    rw [hcoeff, hcoeff, fourier_coe_apply, fourier_coe_apply, smul_eq_mul, smul_eq_mul]
    have hc : c (-(k : ℤ)) = c k := by simp only [hc_def]; push_cast; ring
    rw [hc]
    have e1 : 2 * π * Complex.I * ((k : ℤ) : ℂ) * φ / π = ((2 * k * φ : ℝ) : ℂ) * Complex.I := by
      push_cast; field_simp
    have e2 : 2 * π * Complex.I * ((-(k : ℤ) : ℤ) : ℂ) * φ / π =
        ((-(2 * k * φ) : ℝ) : ℂ) * Complex.I := by
      push_cast; field_simp
    rw [e1, e2, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_neg, sin_neg]
    push_cast
    ring
  have hpt' : HasSum (fun k : ℕ => ((2 * c k * cos (2 * k * φ) : ℝ) : ℂ))
      ((|sin φ| + c 0 : ℝ) : ℂ) := by
    convert hpt using 1
    · funext k; exact (hterm k).symm
    · rw [hfφ, hcoeff, fourier_zero, smul_eq_mul, mul_one]; push_cast; ring
  have hre : HasSum (fun k : ℕ => 2 * c k * cos (2 * k * φ)) (|sin φ| + c 0) :=
    Complex.hasSum_ofReal.1 hpt'
  have hshift := (hasSum_nat_add_iff' 1).2 hre
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, zero_mul,
    cos_zero, mul_one] at hshift
  have hc0 : c 0 = 2 / π := by simp [hc_def]
  convert hshift.mul_left (-π) using 1
  · funext m
    simp only [hc_def]
    push_cast
    have hm : (4 * ((m : ℝ) + 1) ^ 2 - 1) ≠ 0 := by
      have : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      nlinarith
    have hm' : (1 - 4 * ((m : ℝ) + 1) ^ 2) ≠ 0 := by
      intro h; apply hm; linarith
    field_simp
    ring
  · rw [hc0]
    field_simp
    ring

/-- The cosine series of `|sin|` on `[0, π]`. -/
theorem hasSum_cos_div_four_mul_sq_sub_one {φ : ℝ} (hφ : φ ∈ Icc 0 π) :
    HasSum (fun m : ℕ => 4 * cos (2 * ((m : ℝ) + 1) * φ) / (4 * ((m : ℝ) + 1) ^ 2 - 1))
      (2 - π * |sin φ|) := by
  rcases eq_or_lt_of_le hφ.2 with rfl | hlt
  · have h := hasSum_cos_div_four_mul_sq_sub_one_of_mem_Ico ⟨le_rfl, pi_pos⟩
    convert h using 1
    · funext m
      rw [mul_zero, cos_zero, show 2 * ((m : ℝ) + 1) * π = ((2 * (m + 1) : ℕ) : ℝ) * π by
        push_cast; ring, Real.cos_nat_mul_pi, pow_mul]
      norm_num
    · simp
  · exact hasSum_cos_div_four_mul_sq_sub_one_of_mem_Ico ⟨hφ.1, hlt⟩

/-- The even part of the logarithmic series: for `0 ≤ r < 1` and `x = cos φ`,
`log(1 - 2xr + r²) + log(1 + 2xr + r²) = -∑_{m ≥ 1} (2/m) cos(2mφ) r^{2m}`. -/
theorem hasSum_log_add_log {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {x : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) :
    HasSum (fun m : ℕ => -2 * cos (2 * ((m : ℝ) + 1) * arccos x) / ((m : ℝ) + 1) *
        r ^ (2 * (m + 1)))
      (log (1 - 2 * x * r + r ^ 2) + log (1 + 2 * x * r + r ^ 2)) := by
  set φ := arccos x
  have hcφ : cos φ = x := cos_arccos hx.1 hx.2
  have h1 := hasSum_log_one_sub_two_mul_cos hr0 hr1 φ
  have h2 := hasSum_log_one_sub_two_mul_cos hr0 hr1 (π - φ)
  rw [cos_pi_sub, hcφ] at h2
  rw [hcφ] at h1
  have h := h1.add h2
  rw [show 1 - 2 * r * -x + r ^ 2 = 1 + 2 * x * r + r ^ 2 by ring,
    show 1 - 2 * r * x + r ^ 2 = 1 - 2 * x * r + r ^ 2 by ring] at h
  -- only the even terms `k = 2(m + 1)` survive
  have hodd : ∀ k ∉ Set.range (fun m : ℕ => 2 * (m + 1)),
      -2 * (r ^ k * cos (k * φ) / k) + -2 * (r ^ k * cos (k * (π - φ)) / k) = 0 := by
    intro k hk
    rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
    · have hj0 : j = 0 := by
        by_contra hj0
        exact hk ⟨j - 1, by simp only; omega⟩
      subst hj0
      simp [hj]
    · have hc : cos (k * (π - φ)) = -cos (k * φ) := by
        rw [mul_sub, cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, hj, pow_succ, pow_mul]
        norm_num
      rw [hc]
      ring
  have hinj : Function.Injective (fun m : ℕ => 2 * (m + 1)) := fun a b h => by
    simp only at h; omega
  have := (hinj.hasSum_iff hodd).2 h
  convert this using 1
  funext m
  simp only [Function.comp_apply]
  have hc : cos (((2 * (m + 1) : ℕ) : ℝ) * (π - φ)) = cos (((2 * (m + 1) : ℕ) : ℝ) * φ) := by
    rw [mul_sub, cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, pow_mul]
    norm_num
  rw [hc]
  push_cast
  field_simp
  ring

end NodeData

open NodeData

/-- `lower_bound.md`, Lemma 9.1, (D1): `Δ_n = -½ ∫_0^1 (1 + r⁻²) log(F_n(r) F_n(-r)) dr`. -/
theorem sineDeficitN_eq_integral {x : Fin n → ℝ} (hx : x ∈ nodeSets n) :
    sineDeficitN x = -(1 / 2) * ∫ r in (0 : ℝ)..1,
      (1 + r⁻¹ ^ 2) * log ((envelopePoly x).eval r * (envelopePoly x).eval (-r)) := by
  -- the power sums `σ_{2(m+1)}` and the coefficients `c_m = -2 σ_{2(m+1)}/(m + 1)`
  set σ : ℕ → ℝ := fun m => ∑ i, cos (2 * ((m : ℝ) + 1) * arccos (x i)) with hσ_def
  have hσ : ∀ m, |σ m| ≤ n := by
    intro m
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |cos (2 * ((m : ℝ) + 1) * arccos (x i))| ≤ ∑ _i : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => abs_cos_le_one _
      _ = n := by simp
  set u : ℕ → ℝ → ℝ := fun m r => -2 * σ m / ((m : ℝ) + 1) * (r ^ (2 * (m + 1)) + r ^ (2 * m))
    with hu_def
  -- the left side as a series
  have hL : HasSum (fun m : ℕ => 4 * σ m / (4 * ((m : ℝ) + 1) ^ 2 - 1)) (sineDeficitN x) := by
    have h := hasSum_sum (s := Finset.univ) fun i _ =>
      hasSum_cos_div_four_mul_sq_sub_one ⟨arccos_nonneg (x i), arccos_le_pi (x i)⟩
    convert h using 1
    · funext m
      simp only [hσ_def, Finset.mul_sum, Finset.sum_div]
    · simp only [sineDeficitN, nodeAngle, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (arccos_nonneg _) (arccos_le_pi _))]
  -- the integrand as a series on `(0, 1)`
  have hA : ∀ r ∈ Ioo (0 : ℝ) 1, HasSum (fun m => u m r)
      ((1 + r⁻¹ ^ 2) * log ((envelopePoly x).eval r * (envelopePoly x).eval (-r))) := by
    intro r hr
    have hpos : ∀ i, 0 < 1 - 2 * x i * r + r ^ 2 ∧ 0 < 1 + 2 * x i * r + r ^ 2 := by
      intro i
      have := (hx.2 i).1
      have := (hx.2 i).2
      constructor <;> nlinarith [hr.1, hr.2]
    have heval : (envelopePoly x).eval r * (envelopePoly x).eval (-r) =
        ∏ i, ((1 - 2 * x i * r + r ^ 2) * (1 + 2 * x i * r + r ^ 2)) := by
      simp only [envelopePoly, eval_prod, eval_add, eval_sub, eval_one, eval_mul, eval_C, eval_X,
        eval_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      ring
    have hlog : log ((envelopePoly x).eval r * (envelopePoly x).eval (-r)) =
        ∑ i, (log (1 - 2 * x i * r + r ^ 2) + log (1 + 2 * x i * r + r ^ 2)) := by
      rw [heval, Real.log_prod fun i _ => (mul_pos (hpos i).1 (hpos i).2).ne']
      exact Finset.sum_congr rfl fun i _ => Real.log_mul (hpos i).1.ne' (hpos i).2.ne'
    rw [hlog]
    have h := hasSum_sum (s := Finset.univ) fun i _ => hasSum_log_add_log hr.1.le hr.2 (hx.2 i)
    convert h.mul_left (1 + r⁻¹ ^ 2) using 1
    funext m
    simp only [hu_def, hσ_def, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hr0 : r ≠ 0 := hr.1.ne'
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, pow_add]
    field_simp
  -- integrals of the terms
  have hint : ∀ m, ∫ r in (0 : ℝ)..1, u m r = -8 * σ m / (4 * ((m : ℝ) + 1) ^ 2 - 1) := by
    intro m
    simp only [hu_def]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop), integral_pow, integral_pow]
    have h1 : (4 * ((m : ℝ) + 1) ^ 2 - 1) ≠ 0 := by
      have : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      nlinarith
    have h2 : (2 * ((m : ℝ) + 1) + 1) ≠ 0 := by positivity
    have h3 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    have h4 : ((m : ℝ) + 1) ≠ 0 := by positivity
    rw [show (4 * ((m : ℝ) + 1) ^ 2 - 1) = (2 * m + 1) * (2 * ((m : ℝ) + 1) + 1) by ring]
    push_cast
    field_simp
    ring
  have hnorm : ∀ m, ∫ r in Ioc (0 : ℝ) 1, ‖u m r‖ = |2 * σ m / ((m : ℝ) + 1)| *
      (1 / (2 * (m : ℝ) + 3) + 1 / (2 * m + 1)) := by
    intro m
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have : ∀ r ∈ Set.uIcc (0 : ℝ) 1, ‖u m r‖ = |2 * σ m / ((m : ℝ) + 1)| *
        (r ^ (2 * (m + 1)) + r ^ (2 * m)) := by
      intro r hr
      rw [Set.uIcc_of_le zero_le_one] at hr
      simp only [hu_def, Real.norm_eq_abs, abs_mul, abs_neg, mul_div_assoc]
      rw [abs_of_nonneg (by have := hr.1; positivity : 0 ≤ r ^ (2 * (m + 1)) + r ^ (2 * m))]
    rw [intervalIntegral.integral_congr this, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop), integral_pow, integral_pow]
    push_cast
    ring
  -- Tonelli: the integrals of the norms are summable
  have hsum : Summable fun m => ∫ r in Ioo (0 : ℝ) 1, ‖u m r‖ := by
    have hb : ∀ m : ℕ, ∫ r in Ioo (0 : ℝ) 1, ‖u m r‖ ≤ 4 * n * (1 / ((m : ℝ) + 1) ^ 2) := by
      intro m
      rw [← integral_Ioc_eq_integral_Ioo, hnorm]
      have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have h1 : |2 * σ m / ((m : ℝ) + 1)| ≤ 2 * n / ((m : ℝ) + 1) := by
        rw [abs_div, abs_mul, abs_two, abs_of_pos hm]
        gcongr
        exact hσ m
      have h2 : 1 / (2 * (m : ℝ) + 3) + 1 / (2 * m + 1) ≤ 2 / ((m : ℝ) + 1) := by
        have : 1 / (2 * (m : ℝ) + 3) ≤ 1 / ((m : ℝ) + 1) :=
          one_div_le_one_div_of_le hm (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
        have : 1 / (2 * (m : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
          one_div_le_one_div_of_le hm (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
        have : 2 / ((m : ℝ) + 1) = 1 / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 1) := by ring
        linarith
      calc |2 * σ m / ((m : ℝ) + 1)| * (1 / (2 * (m : ℝ) + 3) + 1 / (2 * m + 1))
          ≤ 2 * n / ((m : ℝ) + 1) * (2 / ((m : ℝ) + 1)) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = 4 * n * (1 / ((m : ℝ) + 1) ^ 2) := by field_simp; ring
    refine Summable.of_nonneg_of_le (fun m => integral_nonneg fun r => norm_nonneg _) hb ?_
    refine Summable.mul_left _ ?_
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    simpa using this
  have hInt : ∀ m, Integrable (u m) (volume.restrict (Ioo (0 : ℝ) 1)) := fun m =>
    ((by simp only [hu_def]; fun_prop : Continuous (u m)).integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  have hswap := integral_tsum_of_summable_integral_norm hInt hsum
  have hrhs : ∫ r in (0 : ℝ)..1,
      (1 + r⁻¹ ^ 2) * log ((envelopePoly x).eval r * (envelopePoly x).eval (-r)) =
        ∑' m, -8 * σ m / (4 * ((m : ℝ) + 1) ^ 2 - 1) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo fun r hr => (hA r hr).tsum_eq.symm, ← hswap]
    refine tsum_congr fun m => ?_
    rw [← hint m, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  rw [hrhs, ← tsum_mul_left, ← hL.tsum_eq]
  refine tsum_congr fun m => ?_
  ring

/-! ### Corollary 4.3: equidistribution of the node angles -/

namespace NodeData

/-- The Fourier coefficient of the rotated `V(u - π/k)` against `1 - cos ku`: the rotation by
`π/k` flips the sign of `cos kψ`. -/
theorem integral_logCircle_sub_mul_one_sub_cos {n : ℕ} (x : Fin n → ℝ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) {k : ℕ} (hk : 1 ≤ k) :
    ∫ u in (0 : ℝ)..(2 * π), logCircle x r (u - π / k) * (1 - cos (k * u)) =
      -(π / k * r ^ k * (2 * ∑ j, cos (k * arccos (x j)) + 1 + cos (k * π))) := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  set c : ℝ := π / k with hc_def
  have hshift : ∀ ψ, cos (k * (ψ + c)) = -cos (k * ψ) := by
    intro ψ
    rw [hc_def, mul_add, mul_div_cancel₀ _ hk0, cos_add_pi]
  have hc := continuous_log_one_sub_two_mul_cos hr0 hr1
  have hpt : ∀ u, logCircle x r (u - c) * (1 - cos (k * u)) =
      (∑ j, (log (1 - 2 * r * cos (u - (arccos (x j) + c)) + r ^ 2) * (1 - cos (k * u)) +
          log (1 - 2 * r * cos (u - (-arccos (x j) + c)) + r ^ 2) * (1 - cos (k * u))) +
        log (1 - 2 * r * cos (u - (0 + c)) + r ^ 2) * (1 - cos (k * u)) +
          log (1 - 2 * r * cos (u - (π + c)) + r ^ 2) * (1 - cos (k * u))) / 2 := by
    intro u
    simp only [logCircle, sub_sub, add_comm c]
    rw [div_mul_eq_mul_div]
    congr 1
    simp only [add_mul, Finset.sum_mul, zero_add]
  simp_rw [hpt]
  have hcont : ∀ ψ, Continuous fun u =>
      log (1 - 2 * r * cos (u - ψ) + r ^ 2) * (1 - cos (k * u)) :=
    fun ψ => (hc ψ).mul (by fun_prop)
  have hsumc : Continuous fun u =>
      ∑ j, (log (1 - 2 * r * cos (u - (arccos (x j) + c)) + r ^ 2) * (1 - cos (k * u)) +
        log (1 - 2 * r * cos (u - (-arccos (x j) + c)) + r ^ 2) * (1 - cos (k * u))) :=
    continuous_finsetSum _ fun j _ => (hcont _).add (hcont _)
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_add
      ((hsumc.intervalIntegrable _ _).add ((hcont _).intervalIntegrable _ _))
      ((hcont _).intervalIntegrable _ _),
    intervalIntegral.integral_add (hsumc.intervalIntegrable _ _)
      ((hcont _).intervalIntegrable _ _),
    intervalIntegral.integral_finsetSum fun j _ =>
      ((hcont _).intervalIntegrable _ _).add ((hcont _).intervalIntegrable _ _),
    Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => intervalIntegral.integral_add
      ((hcont (arccos (x j) + c)).intervalIntegrable 0 (2 * π))
      ((hcont (-arccos (x j) + c)).intervalIntegrable 0 (2 * π))]
  simp only [integral_log_mul_one_sub_cos hr0 hr1 _ hk, hshift]
  have hs : ∑ j, (2 * π / k * r ^ k * -cos (k * arccos (x j)) +
      2 * π / k * r ^ k * -cos (k * -arccos (x j))) =
        -(2 * (2 * π / k * r ^ k) * ∑ j, cos (k * arccos (x j))) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_neg (k : ℝ), cos_neg]
    ring
  rw [hs, mul_zero, cos_zero]
  ring

/-- The lower half of the power sum bound: `∑_j cos(k φ_j) ≥ -k log M - 1`. -/
theorem neg_mul_log_sub_one_le_sum_cos {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ j, x j ∈ Set.Icc (-1 : ℝ) 1) {M : ℝ}
    (H : ∀ u : ℝ, 2 * |sin u| * ∏ j, (2 * |cos u - x j|) ≤ M) {k : ℕ} (hk : 1 ≤ k) :
    -(k * log M) - 1 ≤ ∑ j, cos (k * arccos (x j)) := by
  set S := ∑ j, cos (k * arccos (x j)) with hS
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hr : ∀ r : ℝ, 0 ≤ r → r < 1 → -(k * log M) - 1 ≤ r ^ k * S := by
    intro r hr0 hr1
    have hc := continuous_log_one_sub_two_mul_cos hr0 hr1
    have hlc : Continuous fun u => logCircle x r (u - π / k) * (1 - cos (k * u)) := by
      unfold logCircle
      exact ((((continuous_finsetSum _ fun j _ => ((hc _).comp (continuous_sub_right _)).add
        ((hc _).comp (continuous_sub_right _))).add ((hc _).comp (continuous_sub_right _))).add
        ((hc _).comp (continuous_sub_right _))).div_const _).mul (by fun_prop)
    have hle : ∫ u in (0 : ℝ)..(2 * π), logCircle x r (u - π / k) * (1 - cos (k * u)) ≤
        ∫ u in (0 : ℝ)..(2 * π), log M * (1 - cos (k * u)) := by
      apply intervalIntegral.integral_mono_on (by positivity) (hlc.intervalIntegrable _ _)
        (by interval_integrable)
      intro u _
      exact mul_le_mul_of_nonneg_right (logCircle_le hx H hr0 hr1 _)
        (by linarith [cos_le_one (k * u)])
    have hcos : ∫ u in (0 : ℝ)..(2 * π), cos (k * u) = 0 := by
      have := integral_cos_int_mul_add (k : ℤ) 0
      simp only [add_zero, Int.cast_natCast] at this
      rw [this]
      simp [show k ≠ 0 by omega]
    have hM : ∫ u in (0 : ℝ)..(2 * π), log M * (1 - cos (k * u)) = 2 * π * log M := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (by interval_integrable) (by interval_integrable), hcos]
      simp
      ring
    rw [integral_logCircle_sub_mul_one_sub_cos x hr0 hr1 hk, hM] at hle
    have h1 : -(π / k * r ^ k * (2 * S + 1 + cos (k * π))) =
        -(π * (r ^ k * (2 * S + 1 + cos (k * π)))) / k := by
      ring
    rw [h1, div_le_iff₀ hk'] at hle
    have h2 : -(r ^ k * (2 * S + 1 + cos (k * π))) ≤ 2 * log M * k := by
      nlinarith [pi_pos]
    have h3 : r ^ k * (1 + cos (k * π)) ≤ 2 := by
      have : r ^ k ≤ 1 := pow_le_one₀ hr0 hr1.le
      have h0 : 0 ≤ r ^ k := pow_nonneg hr0 k
      nlinarith [cos_le_one (k * π), neg_one_le_cos (k * π)]
    have h4 : r ^ k * (2 * S + 1 + cos (k * π)) = 2 * (r ^ k * S) + r ^ k * (1 + cos (k * π)) := by
      ring
    nlinarith
  have ht : Filter.Tendsto (fun r : ℝ => r ^ k * S) (nhdsWithin 1 (Set.Iio 1)) (nhds S) := by
    have h : Continuous fun r : ℝ => r ^ k * S := by fun_prop
    have := h.tendsto 1
    simp only [one_pow, one_mul] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  apply ge_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr'
  exact hr r hr'.1.le hr'.2

/-- Along a `NodeSeq`, `n⁻¹ ∑_i cos(k φ_i) → π⁻¹ ∫_0^π cos kφ`, from the two-sided power sum bound
`|σ_k| ≤ k log(32 n²) + 1`. -/
theorem _root_.Erdos1131.NodeSeq.tendsto_mean_cos (S : NodeSeq) (k : ℕ) :
    Tendsto (fun m => ((S.n m : ℝ))⁻¹ * ∑ i, cos (k * nodeAngle (S.x m) i)) atTop
      (𝓝 (π⁻¹ * ∫ φ in (0 : ℝ)..π, cos (k * φ))) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hn : ∀ m, ((S.n m : ℝ))⁻¹ *
        ∑ i : Fin (S.n m), cos (((0 : ℕ) : ℝ) * nodeAngle (S.x m) i) = 1 := fun m => by
      have : (S.n m : ℝ) ≠ 0 := by exact_mod_cast (by linarith [S.two_le m] : S.n m ≠ 0)
      simp [this]
    simp only [hn]
    simp [pi_ne_zero]
  rw [integral_cos_nat_mul hk, mul_zero]
  have hntop : Tendsto (fun m => (S.n m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp S.mono.tendsto_atTop
  -- `|n⁻¹ σ_k| ≤ (k (log 32 + 2 log n) + 1) / n`
  have hbound : ∀ m, |((S.n m : ℝ))⁻¹ * ∑ i, cos (k * nodeAngle (S.x m) i)| ≤
      (k * log 32 + 1) / (S.n m : ℝ) + 2 * k * (log (S.n m) / (S.n m : ℝ)) := by
    intro m
    have hn2 := S.two_le m
    have hn0 : (0 : ℝ) < S.n m := by exact_mod_cast (by omega : 0 < S.n m)
    have hM := two_mul_abs_sin_mul_prod_le hn2 (S.mem m) (S.le_two m)
    have hup := sum_cos_le_mul_log (S.mem m).2 hM hk
    have hlo := neg_mul_log_sub_one_le_sum_cos (S.mem m).2 hM hk
    have hlog : log (32 * (S.n m : ℝ) ^ 2) = log 32 + 2 * log (S.n m) := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
    have hlogn : 0 ≤ log (32 * (S.n m : ℝ) ^ 2) :=
      Real.log_nonneg (by have : (2 : ℝ) ≤ S.n m := by exact_mod_cast hn2
                          nlinarith)
    rw [abs_mul, abs_inv, abs_of_pos hn0, inv_mul_le_iff₀ hn0]
    have : |∑ i, cos (k * nodeAngle (S.x m) i)| ≤ k * log (32 * (S.n m : ℝ) ^ 2) + 1 := by
      rw [abs_le]
      constructor <;> simp only [nodeAngle] <;> linarith
    calc |∑ i, cos (k * nodeAngle (S.x m) i)| ≤ k * log (32 * (S.n m : ℝ) ^ 2) + 1 := this
      _ = (S.n m : ℝ) * ((k * log 32 + 1) / (S.n m : ℝ) +
            2 * k * (log (S.n m) / (S.n m : ℝ))) := by
          rw [hlog]; field_simp; ring
  have hlim : Tendsto (fun m => (k * log 32 + 1) / (S.n m : ℝ) +
      2 * k * (log (S.n m) / (S.n m : ℝ))) atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := k * log 32 + 1)).div_atTop hntop
    have h2 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hntop
    simp only [pow_one, one_mul, add_zero, Function.comp_def] at h2
    simpa using h1.add (h2.const_mul (2 * (k : ℝ)))
  exact squeeze_zero_norm hbound hlim

/-- The cosine polynomials `span {cos kφ}`. -/
def cosModes : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ (Set.range fun k : ℕ => fun φ => cos (k * φ))

/-- Multiplying by `cos φ` preserves the cosine polynomials. -/
theorem cos_mul_mem_cosModes {f : ℝ → ℝ} (hf : f ∈ cosModes) :
    (fun φ => cos φ * f φ) ∈ cosModes := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k, rfl⟩ := hf
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact Submodule.subset_span ⟨1, by funext φ; simp⟩
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have h : (fun φ => cos φ * cos (((j + 1 : ℕ) : ℝ) * φ)) =
          (1 / 2 : ℝ) • (fun φ => cos (((j + 2 : ℕ) : ℝ) * φ)) +
            (1 / 2 : ℝ) • (fun φ => cos ((j : ℝ) * φ)) := by
        funext φ
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        push_cast
        rw [show ((j : ℝ) + 2) * φ = ((j + 1) * φ) + φ by ring,
          show (j : ℝ) * φ = ((j + 1) * φ) - φ by ring, cos_add, cos_sub]
        ring
      rw [h]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j + 2, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  | zero =>
    have : (fun φ => cos φ * (0 : ℝ → ℝ) φ) = 0 := by funext φ; simp
    rw [this]
    exact Submodule.zero_mem _
  | add f g _ _ hf hg =>
    have : (fun φ => cos φ * (f + g) φ) = (fun φ => cos φ * f φ) + fun φ => cos φ * g φ := by
      funext φ; simp [mul_add]
    rw [this]
    exact Submodule.add_mem _ hf hg
  | smul c f _ hf =>
    have : (fun φ => cos φ * (c • f) φ) = c • fun φ => cos φ * f φ := by
      funext φ; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [this]
    exact Submodule.smul_mem _ _ hf

/-- Every polynomial in `cos φ` is a cosine polynomial. -/
theorem eval_cos_mem_cosModes (p : ℝ[X]) : (fun φ => p.eval (cos φ)) ∈ cosModes := by
  have hpow : ∀ j : ℕ, (fun φ => cos φ ^ j) ∈ cosModes := by
    intro j
    induction j with
    | zero => exact Submodule.subset_span ⟨0, by funext φ; simp⟩
    | succ j ih =>
      have := cos_mul_mem_cosModes ih
      simpa [pow_succ, mul_comm] using this
  have h : (fun φ => p.eval (cos φ)) =
      ∑ j ∈ range (p.natDegree + 1), p.coeff j • fun φ => cos φ ^ j := by
    funext φ
    rw [eval_eq_sum_range, Finset.sum_apply]
    simp
  rw [h]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hpow j)

/-- Equidistribution for cosine polynomials, which are continuous. -/
theorem _root_.Erdos1131.NodeSeq.tendsto_mean_of_mem_cosModes (S : NodeSeq) {f : ℝ → ℝ}
    (hf : f ∈ cosModes) :
    Continuous f ∧ Tendsto (fun m => ((S.n m : ℝ))⁻¹ * ∑ i, f (nodeAngle (S.x m) i)) atTop
      (𝓝 (π⁻¹ * ∫ φ in (0 : ℝ)..π, f φ)) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k, rfl⟩ := hf
    exact ⟨by fun_prop, S.tendsto_mean_cos k⟩
  | zero => exact ⟨continuous_const, by simp⟩
  | add f g _ _ hf hg =>
    refine ⟨hf.1.add hg.1, ?_⟩
    simp only [Pi.add_apply, Finset.sum_add_distrib, mul_add]
    rw [intervalIntegral.integral_add (hf.1.intervalIntegrable _ _) (hg.1.intervalIntegrable _ _),
      mul_add]
    exact hf.2.add hg.2
  | smul c f _ hf =>
    refine ⟨continuous_const.mul hf.1, ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, intervalIntegral.integral_const_mul]
    simpa [mul_left_comm] using hf.2.const_mul c

end NodeData

open NodeData

/-- `lower_bound.md`, Corollary 4.3 (equidistribution): along a `NodeSeq`,
`n⁻¹ ∑_i g(φ_i) → π⁻¹ ∫_0^π g` for every continuous `g`, from the power-sum bound of Lemma 4.2
and Weierstrass approximation. -/
theorem NodeSeq.tendsto_mean_angle (S : NodeSeq) {g : ℝ → ℝ} (hg : Continuous g) :
    Tendsto (fun k => ((S.n k : ℝ))⁻¹ * ∑ i, g (nodeAngle (S.x k) i)) atTop
      (𝓝 (π⁻¹ * ∫ φ in (0 : ℝ)..π, g φ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- a polynomial in `cos φ` within `ε/3` of `g` on `[0, π]`
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 (fun x => g (arccos x))
    (hg.comp continuous_arccos).continuousOn (ε / 3) (by positivity)
  have hpg : ∀ φ ∈ Icc 0 π, |p.eval (cos φ) - g φ| < ε / 3 := by
    intro φ hφ
    have := hp (cos φ) ⟨neg_one_le_cos φ, cos_le_one φ⟩
    rwa [arccos_cos hφ.1 hφ.2] at this
  obtain ⟨hpc, hplim⟩ := S.tendsto_mean_of_mem_cosModes (eval_cos_mem_cosModes p)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hplim (ε / 3) (by positivity)
  refine ⟨N, fun m hm => ?_⟩
  have h1 := hN m hm
  rw [Real.dist_eq] at h1 ⊢
  have hn0 : (0 : ℝ) < S.n m := by exact_mod_cast (by linarith [S.two_le m] : 0 < S.n m)
  -- the node averages
  have h2 : |((S.n m : ℝ))⁻¹ * ∑ i, g (nodeAngle (S.x m) i) -
      ((S.n m : ℝ))⁻¹ * ∑ i, p.eval (cos (nodeAngle (S.x m) i))| ≤ ε / 3 := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_inv, abs_of_pos hn0,
      inv_mul_le_iff₀ hn0]
    calc |∑ i, (g (nodeAngle (S.x m) i) - p.eval (cos (nodeAngle (S.x m) i)))|
        ≤ ∑ i, |g (nodeAngle (S.x m) i) - p.eval (cos (nodeAngle (S.x m) i))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin (S.n m), ε / 3 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_sub_comm]
          exact (hpg _ ⟨arccos_nonneg _, arccos_le_pi _⟩).le
      _ = S.n m * (ε / 3) := by simp
  -- the integrals
  have h3 : |(π⁻¹ * ∫ φ in (0 : ℝ)..π, g φ) - π⁻¹ * ∫ φ in (0 : ℝ)..π, p.eval (cos φ)| ≤
      ε / 3 := by
    rw [← mul_sub, ← intervalIntegral.integral_sub (hg.intervalIntegrable _ _)
      (hpc.intervalIntegrable _ _), abs_mul, abs_inv, abs_of_pos pi_pos, inv_mul_le_iff₀ pi_pos]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := π)
      (f := fun φ => g φ - p.eval (cos φ)) (C := ε / 3) fun φ hφ => by
        rw [Set.uIoc_of_le pi_pos.le] at hφ
        rw [Real.norm_eq_abs, abs_sub_comm]
        exact (hpg φ ⟨hφ.1.le, hφ.2⟩).le
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos pi_pos] at this
    linarith
  calc |((S.n m : ℝ))⁻¹ * ∑ i, g (nodeAngle (S.x m) i) - π⁻¹ * ∫ φ in (0 : ℝ)..π, g φ|
      ≤ |((S.n m : ℝ))⁻¹ * ∑ i, g (nodeAngle (S.x m) i) -
          ((S.n m : ℝ))⁻¹ * ∑ i, p.eval (cos (nodeAngle (S.x m) i))| +
        |((S.n m : ℝ))⁻¹ * ∑ i, p.eval (cos (nodeAngle (S.x m) i)) -
          π⁻¹ * ∫ φ in (0 : ℝ)..π, p.eval (cos φ)| +
        |(π⁻¹ * ∫ φ in (0 : ℝ)..π, g φ) - π⁻¹ * ∫ φ in (0 : ℝ)..π, p.eval (cos φ)| := by
        rw [abs_sub_comm (π⁻¹ * ∫ φ in (0 : ℝ)..π, g φ)]
        have t1 := abs_sub_le (((S.n m : ℝ))⁻¹ * ∑ i, g (nodeAngle (S.x m) i))
          (((S.n m : ℝ))⁻¹ * ∑ i, p.eval (cos (nodeAngle (S.x m) i)))
          (π⁻¹ * ∫ φ in (0 : ℝ)..π, g φ)
        have t2 := abs_sub_le (((S.n m : ℝ))⁻¹ * ∑ i, p.eval (cos (nodeAngle (S.x m) i)))
          (π⁻¹ * ∫ φ in (0 : ℝ)..π, p.eval (cos φ)) (π⁻¹ * ∫ φ in (0 : ℝ)..π, g φ)
        linarith
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

end Erdos1131
