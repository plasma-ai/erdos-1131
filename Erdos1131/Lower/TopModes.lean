module

public import Erdos1131.Lower.Legendre
public import Erdos1131.Lower.SineDeficit
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The top Legendre modes and the bound (T4) (lower bound, §10)

Let `r_i = l_i - λ_n(x_i) K_{n-1}(·, x_i)`. Then `E_n = ∑ ‖r_i‖² = I - ∑ λ_n(x_i) ≥ 0` and

    n (2 - I) = Δ_n - ∑_i (n λ_n(x_i) - π sin φ_i) - n E_n.                 (10.1)

The top Legendre coefficients of `l_i`, divided by `b_i`, converge to `√π α_k(x_i)` with
`α_k(x) = [z^k] A(z)/(1 - 2xz + z²)` (T1). Together with (T2) and the phase law this bounds
`liminf n E_n` below by the top-mode energy `𝓔` (T3), and with (L1), (L2) and Lemma 9.2 it gives

    limsup n (2 - I) ≤ Δ + ½ ∫_0^π Re(F*²/|F*|²) - 𝓔.                       (T4)

The admissibility of the limit envelope (`LowerLimit.admissible`) and the identity (10.1) are
proved here. (T1) solves (10.2) after convolving it with `(1 - z²)^{1/2}`: the Legendre generating
identity `z^j P_j((z + z⁻¹)/2) = ∑_b g_b g_{j-b} z^{2b}` (from Bonnet's recurrence) turns the
expansion of `R_i = W_n / (x - x_i)` into a power series identity, and the limits of its
coefficients follow from `√J g_J → 1/√π` and Chu–Vandermonde. The first half of Proposition 10.3
bounds `n E_n` below by the Bessel sum of the top coefficients, compares it atom by atom with
`ψ ∑_{k<K} h_k²` for test functions `ψ` cut off near `φ ∈ {0, π}`, `|t| = ∞` and `|η| = ∞` (by
(T1) and (T2)), passes to the limit law, and removes the cutoffs by Fatou's lemma.
-/

@[expose] public section

open Complex Filter Finset MeasureTheory Polynomial Real Set Topology

namespace Erdos1131

open PhaseLaw

/-- `α_k(x) = [z^k] A(z)/(1 - 2xz + z²) = ∑_{p ≤ k} A_p U_{k-p}(x)`. -/
noncomputable def topAlpha (A : HardyFn) (k : ℕ) (x : ℝ) : ℝ :=
  ∑ p ∈ range (k + 1), A.coeff p * (Chebyshev.U ℝ ((k - p : ℕ) : ℤ)).eval x

/-- The coefficient `⟨q, φ_j⟩ = ∫_{-1}^{1} q φ_j` of `q` on the orthonormal Legendre
polynomial `φ_j`. -/
noncomputable def legendreCoeff (q : ℝ[X]) (j : ℕ) : ℝ :=
  ∫ t in (-1 : ℝ)..1, q.eval t * (legendreNormed j).eval t

/-- The limit `h_k(φ, t, η) = √π t α_k(cos φ) - g_k(φ, η)` of the scaled top coefficient
`n ⟨r_i, φ_{n-1-k}⟩` at the atom `(φ_i, t_i, η_i)`, where
`g_k(φ, η) = √(2π sin φ) Re(η e^{-i(k + 1/2)φ - iπ/4})` is the limit of
`n λ_n(x_i) φ_{n-1-k}(x_i)` (`lower_bound.md`, proof of Proposition 10.3). -/
noncomputable def topModeLimit (A : HardyFn) (k : ℕ) (ω : ℝ × ℝ × ℂ) : ℝ :=
  √π * ω.2.1 * topAlpha A k (Real.cos ω.1) -
    √(2 * π * Real.sin ω.1) * (ω.2.2 * circlePoint (-((k + 1 / 2) * ω.1) - π / 4)).re

namespace TopModes

/-- The polynomial `x ↦ K_{n-1}(x, y)`. -/
noncomputable def christoffelKernelPoly (n : ℕ) (y : ℝ) : ℝ[X] :=
  ∑ j ∈ range n, C ((legendreNormed j).eval y) * legendreNormed j

theorem christoffelKernelPoly_eval (n : ℕ) (x y : ℝ) :
    (christoffelKernelPoly n y).eval x = christoffelKernel n x y := by
  simp [christoffelKernelPoly, christoffelKernel, Polynomial.eval_finsetSum, mul_comm]

theorem natDegree_christoffelKernelPoly_lt {n : ℕ} (hn : 1 ≤ n) (y : ℝ) :
    (christoffelKernelPoly n y).natDegree < n := by
  refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ (n := n - 1) fun j hj => ?_)
    (by omega)
  refine (natDegree_C_mul_le _ _).trans ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  exact (natDegree_jacobi_le 0 j).trans (by have := Finset.mem_range.mp hj; omega)

/-- `K_{n-1}(y, y) ≥ φ_0(y)² = 1/2 > 0`. -/
theorem christoffelKernel_self_pos {n : ℕ} (hn : 1 ≤ n) (y : ℝ) :
    0 < christoffelKernel n y y := by
  unfold christoffelKernel
  have h0 : (legendreNormed 0).eval y * (legendreNormed 0).eval y = 1 / 2 := by
    simp [legendreNormed, legendre, ← mul_inv, Real.mul_self_sqrt]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun j =>
    (legendreNormed j).eval y * (legendreNormed j).eval y) (fun j _ => mul_self_nonneg _)
    (Finset.mem_range.mpr hn))
  rw [h0]
  norm_num

/-- (L1) at one node: `|n λ_n(x_i) - π sin φ_i| ≤ C_L / n`. -/
theorem abs_mul_christoffel_sub_le {C : ℝ}
    (hC : ∀ n : ℕ, 1 ≤ n → ∀ θ ∈ Icc 0 π, |christoffel n (Real.cos θ) - π * Real.sin θ / n| ≤
      C / (n : ℝ) ^ 2) {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : x ∈ nodeSets n) (i : Fin n) :
    |n * christoffel n (x i) - π * Real.sin (nodeAngle x i)| ≤ C / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := hC n hn _ (nodeAngle_mem_Icc x i)
  rw [cos_nodeAngle hx] at h
  have he : n * christoffel n (x i) - π * Real.sin (nodeAngle x i) =
      n * (christoffel n (x i) - π * Real.sin (nodeAngle x i) / n) := by
    field_simp
  rw [he, abs_mul, abs_of_pos hn']
  calc (n : ℝ) * _ ≤ n * (C / (n : ℝ) ^ 2) := by gcongr
    _ = C / n := by field_simp

/-- (L1) summed over the nodes: `|∑_i (n λ_n(x_i) - π sin φ_i)| ≤ C_L`. -/
theorem abs_sum_christoffel_sub_le {C : ℝ}
    (hC : ∀ n : ℕ, 1 ≤ n → ∀ θ ∈ Icc 0 π, |christoffel n (Real.cos θ) - π * Real.sin θ / n| ≤
      C / (n : ℝ) ^ 2) {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : x ∈ nodeSets n) :
    |∑ i, (n * christoffel n (x i) - π * Real.sin (nodeAngle x i))| ≤ C := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => abs_mul_christoffel_sub_le hC hn hx i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  rfl

/-- The algebra of Proposition 10.3, second half, at one point: if the phase law holds at
`(φ, t, η)` then `h_k(φ, t, η)² = π (Im f*_{k+1}(φ))² / |F*(φ)|²`. -/
theorem topModeLimit_sq_of_phase (A : HardyFn) (k : ℕ) {φ t : ℝ} {η : ℂ} (hφ : φ ∈ Ioo 0 π)
    (hP : (t : ℂ) * A.envFb φ = -(I * Real.sin φ * η)) (hη : ‖η‖ = 1)
    (h10 : Real.sin φ * topAlpha A k (Real.cos φ) =
      (circlePoint ((k + 1) * φ) * (starRingEnd ℂ) (A.boundary φ)).im +
        (tailBoundary A.coeff A.boundary (k + 1) φ).im) :
    topModeLimit A k (φ, t, η) ^ 2 =
      π * (tailBoundary A.coeff A.boundary (k + 1) φ).im ^ 2 / ‖A.envFb φ‖ ^ 2 := by
  have hQ := sqrtOneSubSq_circlePoint hφ
  set s := Real.sin φ with hs_def
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
  have h2s : 0 < 2 * s := by linarith
  set I0 := (circlePoint ((k + 1) * φ) * (starRingEnd ℂ) (A.boundary φ)).im with hI0
  set f := (tailBoundary A.coeff A.boundary (k + 1) φ).im with hf
  have hη0 : η ≠ 0 := by rw [← norm_ne_zero_iff, hη]; norm_num
  have ht : t ≠ 0 := by
    rintro rfl
    simp only [Complex.ofReal_zero, zero_mul, zero_eq_neg] at hP
    exact hη0 ((mul_eq_zero.mp hP).resolve_left
      (mul_ne_zero I_ne_zero (by exact_mod_cast hs.ne')))
  -- `|t| |F*| = sin φ`
  have hnorm : |t| * ‖A.envFb φ‖ = s := by
    have := congrArg norm hP
    rw [norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_I, hη, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs] at this
    linarith
  -- `η e^{-i(k + 1/2)φ - iπ/4} = i (t / (s √(2s))) A* e^{-i(k+1)φ}`
  have hsq : (√(2 * s) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr h2s).ne'
  have hηeq : η = I * t * A.envFb φ / s := by
    rw [eq_div_iff (by exact_mod_cast hs.ne'), mul_assoc, hP]
    ring_nf
    rw [I_sq]
    ring
  have hkey : η * circlePoint (-((k + 1 / 2) * φ) - π / 4) =
      I * ((t / (s * √(2 * s)) : ℝ) : ℂ) * (A.boundary φ * circlePoint (-((k + 1) * φ))) := by
    rw [hηeq, HardyFn.envFb, hQ]
    have hE : circlePoint (-((k + 1 / 2) * φ) - π / 4) =
        circlePoint (φ / 2 - π / 4) * circlePoint (-((k + 1) * φ)) := by
      rw [← circlePoint_add]; ring_nf
    rw [hE]
    have := circlePoint_ne_zero (φ / 2 - π / 4)
    generalize circlePoint (φ / 2 - π / 4) = c at this ⊢
    push_cast
    field_simp
  have hw : (A.boundary φ * circlePoint (-((k + 1) * φ))).im = -I0 := by
    rw [hI0, ← Complex.conj_im, map_mul, Complex.conj_conj, conj_circlePoint, mul_comm]
  have hre : (η * circlePoint (-((k + 1 / 2) * φ) - π / 4)).re = t / (s * √(2 * s)) * I0 := by
    rw [hkey, I_mul_ofReal_mul_re, hw]
    ring
  have hsqrt : √(2 * π * s) = √π * √(2 * s) := by
    rw [← Real.sqrt_mul pi_pos.le]; ring_nf
  have hα : topAlpha A k (Real.cos φ) = (I0 + f) / s := by
    rw [eq_div_iff hs.ne', mul_comm]; exact h10
  have htop : topModeLimit A k (φ, t, η) = √π * t * f / s := by
    unfold topModeLimit
    simp only
    rw [hre, hα, hsqrt]
    have : √(2 * s) ≠ 0 := (Real.sqrt_pos.mpr h2s).ne'
    field_simp
    ring
  have hF : ‖A.envFb φ‖ ^ 2 = s ^ 2 / t ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 ht), ← hnorm, mul_pow, sq_abs]; ring
  rw [htop, hF, div_pow, mul_pow, mul_pow, Real.sq_sqrt pi_pos.le]
  field_simp

/-- The `j`-th term `(Im f*_{j+1})² / |F*|²` of the energy density. -/
theorem aemeasurable_topTerm (A : HardyFn) (j : ℕ) :
    AEMeasurable (fun φ => (tailBoundary A.coeff A.boundary (j + 1) φ).im ^ 2 /
      ‖A.envFb φ‖ ^ 2) (volume.restrict (Icc 0 π)) := by
  have hb := aemeasurable_boundary_Icc A
  have hF : AEMeasurable A.envFb (volume.restrict (Icc 0 π)) :=
    hb.div measurable_sqrtOneSubSq_circlePoint.aemeasurable
  refine AEMeasurable.div (AEMeasurable.pow_const ?_ 2) (hF.norm.pow_const 2)
  refine Complex.measurable_im.comp_aemeasurable ?_
  unfold tailBoundary
  refine AEMeasurable.mul (by unfold circlePoint; fun_prop) (hb.sub ?_)
  exact Continuous.aemeasurable (by unfold circlePoint; fun_prop)

/-- Integrals against `ν_n` are averages over the atoms. -/
theorem integral_empiricalLaw {n : ℕ} (x : Fin n → ℝ) (g : ℝ × ℝ × ℂ → ℝ) :
    ∫ ω, g ω ∂(empiricalLaw x) = (n : ℝ)⁻¹ * ∑ i, g (nodePoint x i) := by
  have hint : ∀ i, Integrable g (Measure.dirac (nodePoint x i)) :=
    fun i => integrable_dirac (by simp)
  rw [empiricalLaw, integral_smul_measure, integral_finsetSum_measure fun i _ => hint i]
  simp [integral_dirac]

/-- The cutoff `ψ_δ`: continuous, `0 ≤ ψ_δ ≤ 1`, `ψ_δ = 1` on `[2δ, π - 2δ]`, and `ψ_δ = 0`
outside `(δ, π - δ)`. -/
noncomputable def cutoffPsi (δ φ : ℝ) : ℝ :=
  max 0 (min 1 (min ((φ - δ) / δ) ((π - δ - φ) / δ)))

theorem continuous_cutoffPsi (δ : ℝ) : Continuous (cutoffPsi δ) := by
  unfold cutoffPsi; fun_prop

theorem cutoffPsi_mem_Icc (δ φ : ℝ) : cutoffPsi δ φ ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem mem_Icc_of_cutoffPsi_ne_zero {δ φ : ℝ} (hδ : 0 < δ) (h : cutoffPsi δ φ ≠ 0) :
    φ ∈ Icc δ (π - δ) := by
  unfold cutoffPsi at h
  by_contra hφ
  apply h
  refine max_eq_left (min_le_of_right_le ?_)
  rcases not_and_or.mp hφ with h1 | h1
  · exact min_le_of_left_le (div_nonpos_of_nonpos_of_nonneg (by linarith [not_le.mp h1]) hδ.le)
  · exact min_le_of_right_le (div_nonpos_of_nonpos_of_nonneg (by linarith [not_le.mp h1]) hδ.le)

theorem cutoffPsi_eq_one {δ φ : ℝ} (hδ : 0 < δ) (hφ : φ ∈ Icc (2 * δ) (π - 2 * δ)) :
    cutoffPsi δ φ = 1 := by
  unfold cutoffPsi
  rw [min_eq_left (le_min ((one_le_div hδ).mpr (by linarith [hφ.1]))
    ((one_le_div hδ).mpr (by linarith [hφ.2]))), max_eq_right zero_le_one]

theorem integral_one_sub_cutoffPsi_le {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π / 4) :
    ∫ φ in (0 : ℝ)..π, (1 - cutoffPsi δ φ) ≤ 4 * δ := by
  have hc : Continuous fun φ => 1 - cutoffPsi δ φ := by
    have := continuous_cutoffPsi δ; fun_prop
  have hii : ∀ a b : ℝ, IntervalIntegrable (fun φ => 1 - cutoffPsi δ φ) volume a b :=
    fun a b => hc.intervalIntegrable a b
  have hle : ∀ a b : ℝ, a ≤ b → ∫ φ in a..b, (1 - cutoffPsi δ φ) ≤ b - a := by
    intro a b hab
    have := intervalIntegral.integral_mono_on hab (hii a b) (by simp : IntervalIntegrable
      (fun _ => (1 : ℝ)) volume a b) fun φ _ => by
        linarith [(cutoffPsi_mem_Icc δ φ).1]
    simpa using this
  have hmid : ∫ φ in (2 * δ)..(π - 2 * δ), (1 - cutoffPsi δ φ) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun φ hφ => ?_]
    · simp
    rw [Set.uIcc_of_le (by linarith)] at hφ
    simp [cutoffPsi_eq_one hδ hφ]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hii 0 (2 * δ)) (hii _ π),
    ← intervalIntegral.integral_add_adjacent_intervals (hii (2 * δ) (π - 2 * δ)) (hii _ π), hmid]
  have := hle 0 (2 * δ) (by linarith)
  have := hle (π - 2 * δ) π (by linarith)
  linarith


/-- The phase function `G = Re(F*² / |F*|²)`, bounded by `1`. -/
noncomputable def phaseFn (A : HardyFn) (φ : ℝ) : ℝ :=
  (A.envFb φ ^ 2 / ((‖A.envFb φ‖ ^ 2 : ℝ) : ℂ)).re

theorem abs_phaseFn_le (A : HardyFn) (φ : ℝ) : |phaseFn A φ| ≤ 1 := by
  unfold phaseFn
  refine (Complex.abs_re_le_norm _).trans ?_
  rcases eq_or_ne (A.envFb φ) 0 with h | h
  · simp [h]
  · rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      div_self (by positivity)]

theorem aestronglyMeasurable_phaseFn (A : HardyFn) :
    AEStronglyMeasurable (phaseFn A) (volume.restrict (Icc 0 π)) := by
  have hF : AEMeasurable A.envFb (volume.restrict (Icc 0 π)) :=
    (aemeasurable_boundary_Icc A).div measurable_sqrtOneSubSq_circlePoint.aemeasurable
  refine AEMeasurable.aestronglyMeasurable ?_
  unfold phaseFn
  refine Complex.measurable_re.comp_aemeasurable ((hF.pow_const 2).div ?_)
  exact (Complex.measurable_ofReal.comp_aemeasurable (hF.norm.pow_const 2))

theorem intervalIntegrable_phaseFn_mul (A : HardyFn) {h : ℝ → ℝ} (hh : Continuous h) :
    IntervalIntegrable (fun φ => h φ * phaseFn A φ) volume 0 π := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le pi_pos.le]
  have hmeas : AEStronglyMeasurable (fun φ => h φ * phaseFn A φ) (volume.restrict (Icc 0 π)) :=
    hh.aestronglyMeasurable.mul (aestronglyMeasurable_phaseFn A)
  obtain ⟨B, hB⟩ := IsCompact.exists_bound_of_continuousOn isCompact_Icc hh.continuousOn
    (s := Icc 0 π)
  have : IntegrableOn (fun φ => h φ * phaseFn A φ) (Icc 0 π) := by
    refine Integrable.of_bound hmeas B ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with φ hφ
    rw [norm_mul]
    calc ‖h φ‖ * ‖phaseFn A φ‖ ≤ B * 1 :=
          mul_le_mul (hB φ hφ) (abs_phaseFn_le A φ) (norm_nonneg _)
            ((norm_nonneg _).trans (hB φ hφ))
      _ = B := mul_one B
  exact this.mono_set Ioc_subset_Icc_self

/-! ### The Legendre generating identity -/

/-- `g_{b+1} = (b + 1/2)/(b + 1) g_b`. -/
theorem centralBinomRatio_succ (b : ℕ) :
    centralBinomRatio (b + 1) = ((b : ℝ) + 1 / 2) / (b + 1) * centralBinomRatio b := by
  have h : ((b : ℝ) + 1) * (Nat.centralBinom (b + 1) : ℝ) =
      2 * (2 * (b : ℝ) + 1) * Nat.centralBinom b := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ b
  unfold centralBinomRatio
  rw [pow_succ]
  field_simp
  linarith

/-- `g_b = (-1)^b C(-1/2, b)`: the Taylor coefficients of `(1 - w)^{-1/2}`. -/
theorem centralBinomRatio_eq_choose (b : ℕ) :
    centralBinomRatio b = (-1) ^ b * Ring.choose (-1 / 2 : ℝ) b := by
  induction b with
  | zero => simp [centralBinomRatio]
  | succ b ih =>
    have h := choose_real_succ (-1 / 2 : ℝ) b
    rw [centralBinomRatio_succ, ih, pow_succ]
    set c0 := Ring.choose (-1 / 2 : ℝ) b
    set c1 := Ring.choose (-1 / 2 : ℝ) (b + 1)
    clear_value c0 c1
    have hb : (b : ℝ) + 1 ≠ 0 := by positivity
    rw [div_mul_eq_mul_div, div_eq_iff hb]
    linear_combination (-1 : ℝ) ^ b * h

/-- `S_j(w) = ∑_{b ≤ j} g_b g_{j-b} w^b`, so that `z^j P_j((z + z⁻¹)/2) = S_j(z²)`. -/
noncomputable def legendreSp (j : ℕ) : ℝ[X] :=
  ∑ b ∈ range (j + 1), C (centralBinomRatio b * centralBinomRatio (j - b)) * X ^ b

/-- `[w^m] S_j = g_m g_{j-m}` for `m ≤ j`, and `0` otherwise. -/
theorem coeff_legendreSp (j m : ℕ) :
    (legendreSp j).coeff m =
      if m ≤ j then centralBinomRatio m * centralBinomRatio (j - m) else 0 := by
  simp only [legendreSp, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp

/-- The lowering identity `(1 - x²) P'_{j+1} + (j + 1) x P_{j+1} = (j + 1) P_j` (as in
`Lower/Legendre.lean`, where it is private). -/
private theorem legendre_lowering_eval (j : ℕ) (x : ℝ) :
    (1 - x ^ 2) * (legendre (j + 1)).derivative.eval x +
      ((j : ℝ) + 1) * x * (legendre (j + 1)).eval x = ((j : ℝ) + 1) * (legendre j).eval x := by
  have h := congrArg (eval x) (jacobi_derivative_lowering 0 (by norm_num) j)
  simpa only [legendre, eval_add, eval_sub, eval_mul, eval_one, eval_pow, eval_X, eval_C,
    add_zero] using h

/-- `P'_j = x P'_{j+1} - (j + 1) P_{j+1}` (as in `Lower/Legendre.lean`, where it is private). -/
private theorem legendre_succ_eval (j : ℕ) (x : ℝ) :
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

/-- Bonnet's recurrence `(j + 2) P_{j+2} = (2j + 3) x P_{j+1} - (j + 1) P_j`. -/
theorem legendre_bonnet (j : ℕ) (x : ℝ) :
    ((j : ℝ) + 2) * (legendre (j + 2)).eval x =
      (2 * j + 3) * x * (legendre (j + 1)).eval x - ((j : ℝ) + 1) * (legendre j).eval x := by
  have E1 := legendre_lowering_eval (j + 1) x
  have E2 := legendre_lowering_eval j x
  have E3 := legendre_succ_eval (j + 1) x
  push_cast at E1 E3
  linear_combination (1 - x ^ 2) * E3 - E2 + x * E1

/-- `P_1(x) = x`. -/
theorem legendre_one_eval (x : ℝ) : (legendre 1).eval x = x := by
  simp [legendre, jacobi, Finset.sum_range_succ]
  ring

/-- The recurrence of `S_j`, mirroring Bonnet's. -/
theorem legendreSp_rec (j : ℕ) :
    C ((j : ℝ) + 2) * legendreSp (j + 2) =
      C ((2 * (j : ℝ) + 3) / 2) * ((1 + X) * legendreSp (j + 1)) -
        C ((j : ℝ) + 1) * (X * legendreSp j) := by
  ext m
  rcases m with _ | m
  · simp only [coeff_C_mul, coeff_sub, mul_add, add_mul, one_mul, coeff_add, coeff_X_mul_zero,
      coeff_legendreSp, add_zero, mul_zero, sub_zero, zero_le, ↓reduceIte, Nat.sub_zero]
    rw [show j + 2 = j + 1 + 1 by ring, centralBinomRatio_succ (j + 1)]
    push_cast
    field_simp
    ring
  · simp only [coeff_C_mul, coeff_sub, add_mul, one_mul, coeff_add, coeff_X_mul,
      coeff_legendreSp]
    rcases lt_trichotomy m (j + 1) with h | h | h
    · obtain ⟨d, rfl⟩ : ∃ d, j = m + d := ⟨j - m, by omega⟩
      have e1 : m + d + 2 - (m + 1) = d + 1 := by omega
      have e2 : m + d + 1 - (m + 1) = d := by omega
      have e3 : m + d + 1 - m = d + 1 := by omega
      have e4 : m + d - m = d := by omega
      simp only [show m + 1 ≤ m + d + 2 by omega, show m + 1 ≤ m + d + 1 by omega,
        show m ≤ m + d + 1 by omega, show m ≤ m + d by omega, ↓reduceIte, e1, e2, e3, e4,
        centralBinomRatio_succ]
      push_cast
      field_simp
      ring
    · subst h
      simp only [le_refl, show ¬ j + 1 + 1 ≤ j + 1 by omega,
        show ¬ j + 1 ≤ j by omega, ↓reduceIte, Nat.sub_self, add_zero, mul_zero, sub_zero]
      rw [show j + 1 + 1 = j + 2 by ring, centralBinomRatio_succ (j + 1)]
      push_cast
      field_simp
      ring
    · simp only [show ¬ m + 1 ≤ j + 2 by omega, show ¬ m + 1 ≤ j + 1 by omega,
        show ¬ m ≤ j + 1 by omega, show ¬ m ≤ j by omega, ↓reduceIte, mul_zero, add_zero,
        sub_zero]

/-- The generating identity `z^j P_j((z + z⁻¹)/2) = ∑_{b ≤ j} g_b g_{j-b} z^{2b}` for `z ≠ 0`. -/
theorem pow_mul_legendre_eval (j : ℕ) {z : ℝ} (hz : z ≠ 0) :
    z ^ j * (legendre j).eval ((z + z⁻¹) / 2) = (legendreSp j).eval (z ^ 2) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases j with _ | _ | j
    · simp [legendre, legendreSp, centralBinomRatio]
    · rw [legendre_one_eval]
      simp [legendreSp, Finset.sum_range_succ, centralBinomRatio, Nat.centralBinom]
      field_simp
      ring
    · have h1 := ih (j + 1) (by omega)
      have h0 := ih j (by omega)
      have hb := legendre_bonnet j ((z + z⁻¹) / 2)
      have hr := congrArg (eval (z ^ 2)) (legendreSp_rec j)
      simp only [eval_mul, eval_C, eval_sub, eval_add, eval_one, eval_X] at hr
      have hj : ((j : ℝ) + 2) ≠ 0 := by positivity
      apply mul_left_cancel₀ hj
      rw [hr, ← h1, ← h0]
      have : z * ((z + z⁻¹) / 2) = (1 + z ^ 2) / 2 := by field_simp; ring
      calc ((j : ℝ) + 2) * (z ^ (j + 2) * (legendre (j + 2)).eval ((z + z⁻¹) / 2))
          = z ^ (j + 2) * (((j : ℝ) + 2) * (legendre (j + 2)).eval ((z + z⁻¹) / 2)) := by ring
        _ = _ := by
          rw [hb]
          rw [show z ^ (j + 2) = z * z ^ (j + 1) by ring]
          rw [show z ^ (j + 1) = z * z ^ j by ring] at *
          linear_combination
            (2 * (j : ℝ) + 3) * z ^ (j + 1) * (legendre (j + 1)).eval ((z + z⁻¹) / 2) * this

/-- Expansion in the orthonormal Legendre basis: `p = ∑_{j < n} ⟨p, φ_j⟩ φ_j` for `deg p < n`. -/
theorem eval_eq_sum_legendreCoeff {n : ℕ} {p : ℝ[X]} (hp : p.natDegree < n) (y : ℝ) :
    p.eval y = ∑ j ∈ range n, legendreCoeff p j * (legendreNormed j).eval y := by
  rw [← integral_mul_christoffelKernel hp y]
  simp only [christoffelKernel, Finset.mul_sum, legendreCoeff]
  rw [intervalIntegral.integral_finsetSum fun j _ =>
    Continuous.intervalIntegrable (by fun_prop) _ _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← intervalIntegral.integral_mul_const]
  congr 1
  ext t
  ring

/-- `Π_J(z) = √(J + 1/2) S_J(z²)`, so that `Π_J(z) = z^J φ_J((z + z⁻¹)/2)`. -/
noncomputable def legendrePi (J : ℕ) : ℝ[X] :=
  C √((J : ℝ) + 1 / 2) * expand ℝ 2 (legendreSp J)

/-- `Π_J(z) = z^J φ_J((z + z⁻¹)/2)` for `z ≠ 0`. -/
theorem legendrePi_eval (J : ℕ) {z : ℝ} (hz : z ≠ 0) :
    (legendrePi J).eval z = z ^ J * (legendreNormed J).eval ((z + z⁻¹) / 2) := by
  simp only [legendrePi, eval_mul, eval_C, expand_eval, legendreNormed]
  rw [← pow_mul_legendre_eval J hz]
  ring

/-- `c_j = ⟨l_i, φ_j⟩ / b_i`, the Legendre coefficients of `R_i = W_n / (x - x_i)`. -/
noncomputable def topCoeff {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (j : ℕ) : ℝ :=
  legendreCoeff (Lagrange.basis univ x i) j / baryWeight x i

/-- `z^{n-1} R_i((z + z⁻¹)/2) = ∑_{j < n} c_j z^{n-1-j} Π_j(z)`. -/
noncomputable def topPoly {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ[X] :=
  ∑ j ∈ range n, C (topCoeff x i j) * X ^ (n - 1 - j) * legendrePi j

/-- `b_i ≠ 0` for distinct nodes. -/
theorem baryWeight_ne_zero {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x) (i : Fin n) :
    baryWeight x i ≠ 0 := by
  rw [NodeData.baryWeight_eq]
  refine inv_ne_zero (mul_ne_zero (by positivity) (Finset.prod_ne_zero_iff.2 fun j hj => ?_))
  exact sub_ne_zero.2 fun h => (Finset.mem_erase.1 hj).1 (hx h).symm

/-- `(1 - 2 x_i z + z²) z^{n-1} R_i((z + z⁻¹)/2) = F_n(z)`, as polynomials in `z`. -/
theorem topPoly_mul {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : x ∈ nodeSets n) (i : Fin n) :
    topPoly x i * (1 - C (2 * x i) * X + X ^ 2) = envelopePoly x := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine Set.Infinite.mono (s := {z : ℝ | z ≠ 0}) (fun z hz => ?_)
    (Set.finite_singleton (0 : ℝ)).infinite_compl
  simp only [Set.mem_ofPred_eq] at hz ⊢
  set y := (z + z⁻¹) / 2 with hy
  have hinj : Set.InjOn x (univ : Finset (Fin n)) := fun a _ b _ h => hx.1 h
  have hb := baryWeight_ne_zero hx.1 i
  have hdeg : (Lagrange.basis univ x i).natDegree < n := by
    rw [Lagrange.natDegree_basis hinj (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  have hexp := eval_eq_sum_legendreCoeff hdeg y
  have hsub := NodeData.sub_mul_eval_basis x i y
  have hG : (topPoly x i).eval z =
      z ^ (n - 1) * ((Lagrange.basis univ x i).eval y / baryWeight x i) := by
    simp only [topPoly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, legendrePi_eval _ hz]
    rw [hexp, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    have : z ^ (n - 1 - j) * z ^ j = z ^ (n - 1) := by rw [← pow_add]; congr 1; omega
    simp only [topCoeff]
    rw [← this]
    ring
  have hq : ∀ w : ℝ, 1 - 2 * w * z + z ^ 2 = 2 * z * (y - w) := fun w => by
    simp only [hy]; field_simp; ring
  have hF : (envelopePoly x).eval z = 2 * z ^ n * (nodeW x).eval y := by
    simp only [envelopePoly, eval_prod, eval_add, eval_sub, eval_one, eval_mul, eval_C, eval_X,
      eval_pow, hq]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, nodeW,
      eval_mul, eval_C, Lagrange.eval_nodal, mul_pow]
    have h2 : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
    rw [h2]
    ring
  have hQ : eval z (1 - C (2 * x i) * X + X ^ 2) = 2 * z * (y - x i) := by
    rw [← hq]; simp
  have hzn : z ^ n = z ^ (n - 1) * z := by rw [← pow_succ, Nat.sub_add_cancel hn]
  clear_value y
  rw [eval_mul, hG, hF, hQ, hzn]
  calc z ^ (n - 1) * ((Lagrange.basis univ x i).eval y / baryWeight x i) * (2 * z * (y - x i))
      = 2 * (z ^ (n - 1) * z) * ((y - x i) * (Lagrange.basis univ x i).eval y) /
          baryWeight x i := by ring
    _ = _ := by rw [hsub]; field_simp

/-! ### The triangular system (10.2), convolved with `(1 - z²)^{1/2}` -/

/-- `(1 - z²)^{1/2}` as a formal power series. -/
noncomputable def sqrtSeries : PowerSeries ℝ :=
  PowerSeries.mk sqrtCoeff

/-- `1 / (1 - 2yz + z²) = ∑_m U_m(y) z^m` as a formal power series. -/
noncomputable def chebUSeries (y : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun m => (Chebyshev.U ℝ (m : ℤ)).eval y

/-- `τ_e(J) = [z^e] (1 - z²)^{1/2} Π_J(z)`. -/
noncomputable def topTau (e J : ℕ) : ℝ :=
  PowerSeries.coeff e (sqrtSeries * (legendrePi J : PowerSeries ℝ))

/-- The Chebyshev generating function `(1 - 2yz + z²) ∑_m U_m(y) z^m = 1`, formally. -/
theorem coe_quad_mul_chebUSeries (y : ℝ) :
    ((1 - C (2 * y) * X + X ^ 2 : ℝ[X]) : PowerSeries ℝ) * chebUSeries y = 1 := by
  ext m
  simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
    Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow, sub_mul, add_mul, one_mul,
    mul_assoc, map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_one]
  rcases m with _ | _ | m
  · simp [chebUSeries, PowerSeries.coeff_zero_X_mul]
  · simp [chebUSeries, PowerSeries.coeff_succ_X_mul]
  · simp only [chebUSeries, PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul,
      show 2 ≤ m + 1 + 1 by omega, ↓reduceIte, show m + 1 + 1 - 2 = m by omega,
      show m + 1 + 1 ≠ 0 by omega]
    have h := Chebyshev.U_add_two ℝ (m : ℤ)
    have h' := congrArg (eval y) h
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X] at h'
    push_cast
    rw [show (m : ℤ) + 1 + 1 = (m : ℤ) + 2 by ring, h']
    ring

/-- `[z^K] (1 - z²)^{1/2} P(z) / (1 - 2yz + z²) = ∑_{p ≤ K} ([z^p] (1 - z²)^{1/2} P) U_{K-p}(y)`. -/
theorem coeff_sqrt_mul_mul_chebU (P : ℝ[X]) (y : ℝ) (K : ℕ) :
    PowerSeries.coeff K (sqrtSeries * (P : PowerSeries ℝ) * chebUSeries y) =
      ∑ p ∈ range (K + 1), (∑ j ∈ range (p + 1), sqrtCoeff j * P.coeff (p - j)) *
        (Chebyshev.U ℝ ((K - p : ℕ) : ℤ)).eval y := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [sqrtSeries, chebUSeries, Polynomial.coeff_coe]

/-- `[z^K] (1 - z²)^{1/2} G(z) = ∑_{k ≤ K} c_{n-1-k} τ_{K-k}(n-1-k)` for `K < n`. -/
theorem coeff_sqrt_mul_topPoly {n : ℕ} (x : Fin n → ℝ) (i : Fin n) {K : ℕ} (hK : K < n) :
    PowerSeries.coeff K (sqrtSeries * (topPoly x i : PowerSeries ℝ)) =
      ∑ k ∈ range (K + 1), topCoeff x i (n - 1 - k) * topTau (K - k) (n - 1 - k) := by
  have hcoe : ((topPoly x i : ℝ[X]) : PowerSeries ℝ) = ∑ j ∈ range n,
      PowerSeries.C (topCoeff x i j) *
        (PowerSeries.X ^ (n - 1 - j) * (legendrePi j : PowerSeries ℝ)) := by
    rw [topPoly, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Polynomial.coeToPowerSeries.ringHom_apply, mul_assoc]
  rw [hcoe, Finset.mul_sum, map_sum]
  have hterm : ∀ j ∈ range n, PowerSeries.coeff K (sqrtSeries * (PowerSeries.C (topCoeff x i j) *
      (PowerSeries.X ^ (n - 1 - j) * (legendrePi j : PowerSeries ℝ)))) =
      if n - 1 - j ≤ K then topCoeff x i j * topTau (K - (n - 1 - j)) j else 0 := by
    intro j _
    rw [show sqrtSeries * (PowerSeries.C (topCoeff x i j) * (PowerSeries.X ^ (n - 1 - j) *
        (legendrePi j : PowerSeries ℝ))) = PowerSeries.C (topCoeff x i j) *
        (PowerSeries.X ^ (n - 1 - j) * (sqrtSeries * (legendrePi j : PowerSeries ℝ))) by ring,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    split_ifs <;> simp [topTau]
  rw [Finset.sum_congr rfl hterm]
  -- reflect `j ↦ n - 1 - j`
  rw [← Finset.sum_range_reflect]
  have hsub : range (K + 1) ⊆ range n := Finset.range_subset_range.2 (by omega)
  rw [← Finset.sum_subset hsub fun k hk hk' => by
    have : ¬ (n - 1 - (n - 1 - k) ≤ K) := by
      simp only [Finset.mem_range] at hk hk'; omega
    simp [this]]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have e : n - 1 - (n - 1 - k) = k := by omega
  simp only [e, hk', ↓reduceIte]

/-- (10.2) convolved with `(1 - z²)^{1/2}`: for `K < n`,
`∑_{p ≤ K} [z^p]A_n U_{K-p}(x_i) = ∑_{k ≤ K} c_{n-1-k} τ_{K-k}(n-1-k)`. -/
theorem sum_envelopeCoeff_mul_chebyshevU_eq {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ}
    (hx : x ∈ nodeSets n) (i : Fin n) {K : ℕ} (hK : K < n) :
    ∑ p ∈ range (K + 1), envelopeCoeff x p * (Chebyshev.U ℝ ((K - p : ℕ) : ℤ)).eval (x i) =
      ∑ k ∈ range (K + 1), topCoeff x i (n - 1 - k) * topTau (K - k) (n - 1 - k) := by
  rw [← coeff_sqrt_mul_topPoly x i hK]
  have h := coeff_sqrt_mul_mul_chebU (envelopePoly x) (x i) K
  simp only [envelopeCoeff]
  rw [← h, ← topPoly_mul hn hx i, Polynomial.coe_mul, ← mul_assoc, mul_assoc _ _ (chebUSeries _),
    coe_quad_mul_chebUSeries, mul_one]

/-! ### The limits of `τ_e(J)` -/

/-- `(1 - z²)^{1/2} (1 - z²)^{-1/2} = 1`, coefficientwise (Chu–Vandermonde). -/
theorem sum_sqrtCoeff_mul_centralBinomRatio (e : ℕ) :
    ∑ p ∈ antidiagonal e, sqrtCoeff p.1 *
        (if 2 ∣ p.2 then centralBinomRatio (p.2 / 2) else 0) = if e = 0 then 1 else 0 := by
  rcases Nat.even_or_odd e with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · -- only the pairs `(2a, 2b)` with `a + b = m` contribute
    have hinj : Set.InjOn (fun p : ℕ × ℕ => (2 * p.1, 2 * p.2)) (antidiagonal m) :=
      fun p _ q _ h => by simp only [Prod.mk.injEq] at h; ext <;> omega
    have hsub : (antidiagonal m).image (fun p : ℕ × ℕ => (2 * p.1, 2 * p.2)) ⊆
        antidiagonal (m + m) := by
      intro p hp
      simp only [Finset.mem_image, Finset.mem_antidiagonal] at hp ⊢
      obtain ⟨q, hq, rfl⟩ := hp
      omega
    rw [← Finset.sum_subset hsub fun p hp hp' => ?_, Finset.sum_image hinj]
    · have hterm : ∀ q ∈ antidiagonal m, sqrtCoeff (2 * q.1) *
          (if 2 ∣ 2 * q.2 then centralBinomRatio (2 * q.2 / 2) else 0) =
          (-1) ^ m * (Ring.choose (1 / 2 : ℝ) q.1 * Ring.choose (-1 / 2 : ℝ) q.2) := by
        intro q hq
        rw [Finset.mem_antidiagonal] at hq
        simp only [sqrtCoeff, even_two_mul, ↓reduceIte, dvd_mul_right,
          Nat.mul_div_cancel_left _ two_pos, centralBinomRatio_eq_choose]
        rw [← hq, pow_add]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Ring.add_choose_eq _ (Commute.all _ _),
        show (1 / 2 : ℝ) + -1 / 2 = 0 by norm_num, Ring.choose_zero_ite]
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · simp [hm.ne']
    · -- the other pairs vanish: one of the two indices is odd
      rw [Finset.mem_antidiagonal] at hp
      by_cases h1 : Even p.1
      · by_cases h2 : 2 ∣ p.2
        · exfalso
          apply hp'
          rw [Finset.mem_image]
          obtain ⟨a, ha⟩ := h1
          obtain ⟨b, hb⟩ := h2
          refine ⟨(a, b), ?_, ?_⟩
          · rw [Finset.mem_antidiagonal]; omega
          · ext <;> simp <;> omega
        · simp [h2]
      · simp [sqrtCoeff, h1]
  · rw [ite_eq_right_iff.2 fun h => absurd h (by omega)]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    by_cases h1 : Even p.1
    · have h2 : ¬ 2 ∣ p.2 := by
        rintro ⟨b, hb⟩
        obtain ⟨a, ha⟩ := h1
        omega
      simp [h2]
    · simp [sqrtCoeff, h1]

/-- `√m g_m → 1/√π`, from `g_m = (πm)^{-1/2}(1 - 1/(8m) + O(m⁻²))`. -/
theorem tendsto_sqrt_mul_centralBinomRatio :
    Tendsto (fun m : ℕ => √(m : ℝ) * centralBinomRatio m) atTop (𝓝 (√π)⁻¹) := by
  obtain ⟨C, hC⟩ := centralBinomRatio_asymp
  have hmain : Tendsto (fun m : ℕ => (√π)⁻¹ * (1 - 1 / (8 * (m : ℝ)))) atTop (𝓝 (√π)⁻¹) := by
    have h : Tendsto (fun m : ℕ => 1 / (8 * (m : ℝ))) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (1 / 8 : ℝ)
      simp only [mul_zero] at this
      refine this.congr fun m => ?_
      simp only [Function.comp_apply]
      rw [one_div, one_div, mul_inv]
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub h
    rw [sub_zero] at this
    simpa using this.const_mul (√π)⁻¹
  have herr : Tendsto (fun m : ℕ => √(m : ℝ) * centralBinomRatio m -
      (√π)⁻¹ * (1 - 1 / (8 * (m : ℝ)))) atTop (𝓝 0) := by
    have hb : Tendsto (fun m : ℕ => |C| * ((m : ℝ) ^ 2)⁻¹) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop two_ne_zero).comp
        tendsto_natCast_atTop_atTop)).const_mul |C|
      simpa using this
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have h := hC m hm
    have e1 : (π * (m : ℝ))⁻¹ ^ (1 / 2 : ℝ) = (√π)⁻¹ * (√(m : ℝ))⁻¹ := by
      rw [Real.inv_rpow (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_mul pi_pos.le, mul_inv]
    have e2 : (m : ℝ)⁻¹ ^ (5 / 2 : ℝ) = ((m : ℝ) ^ 2)⁻¹ * (√(m : ℝ))⁻¹ := by
      rw [Real.inv_rpow hm'.le, show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num,
        Real.rpow_add hm', Real.rpow_two, ← Real.sqrt_eq_rpow, mul_inv]
    rw [e1, e2] at h
    have hs : 0 < √(m : ℝ) := Real.sqrt_pos.mpr hm'
    rw [Real.norm_eq_abs]
    have : √(m : ℝ) * centralBinomRatio m - (√π)⁻¹ * (1 - 1 / (8 * (m : ℝ))) =
        √(m : ℝ) * (centralBinomRatio m - (√π)⁻¹ * (√(m : ℝ))⁻¹ * (1 - 1 / (8 * m))) := by
      field_simp
    rw [this, abs_mul, abs_of_pos hs]
    calc √(m : ℝ) * |centralBinomRatio m - (√π)⁻¹ * (√(m : ℝ))⁻¹ * (1 - 1 / (8 * m))|
        ≤ √(m : ℝ) * (C * (((m : ℝ) ^ 2)⁻¹ * (√(m : ℝ))⁻¹)) := by gcongr
      _ = C * ((m : ℝ) ^ 2)⁻¹ := by field_simp
      _ ≤ |C| * ((m : ℝ) ^ 2)⁻¹ := by gcongr; exact le_abs_self C
  simpa using herr.add hmain

/-- `√(J + 1/2) g_{J-c} → 1/√π` as `J → ∞`, for fixed `c`. -/
theorem tendsto_sqrt_mul_centralBinomRatio_sub (c : ℕ) :
    Tendsto (fun J : ℕ => √((J : ℝ) + 1 / 2) * centralBinomRatio (J - c)) atTop (𝓝 (√π)⁻¹) := by
  rw [← tendsto_add_atTop_iff_nat c]
  simp only [Nat.add_sub_cancel]
  have hratio : Tendsto (fun m : ℕ => √(((m + c : ℕ) : ℝ) + 1 / 2) / √(m : ℝ)) atTop (𝓝 1) := by
    have h : Tendsto (fun m : ℕ => 1 + ((c : ℝ) + 1 / 2) * (m : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
        ((c : ℝ) + 1 / 2) |>.const_add 1
    have h2 := (Real.continuous_sqrt.tendsto 1).comp h
    rw [Real.sqrt_one] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    simp only [Function.comp_apply]
    rw [← Real.sqrt_div' _ hm'.le]
    congr 1
    push_cast
    field_simp
    ring
  have := hratio.mul tendsto_sqrt_mul_centralBinomRatio
  rw [one_mul] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hs : √(m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hm)).ne'
  field_simp

/-- `[z^b] Π_J = √(J + 1/2) g_{b/2} g_{J - b/2}` for even `b ≤ 2J`, and `0` otherwise. -/
theorem coeff_legendrePi (J b : ℕ) :
    (legendrePi J).coeff b = √((J : ℝ) + 1 / 2) *
      (if 2 ∣ b then (if b / 2 ≤ J then centralBinomRatio (b / 2) *
        centralBinomRatio (J - b / 2) else 0) else 0) := by
  rw [legendrePi, coeff_C_mul, coeff_expand two_pos, coeff_legendreSp]

/-- `τ_0(J) → 1/√π` and `τ_e(J) → 0` for `e ≥ 1`. -/
theorem tendsto_topTau (e : ℕ) :
    Tendsto (fun J => topTau e J) atTop (𝓝 (if e = 0 then (√π)⁻¹ else 0)) := by
  have hT : ∀ J, topTau e J = ∑ p ∈ antidiagonal e, sqrtCoeff p.1 * (legendrePi J).coeff p.2 := by
    intro J
    simp [topTau, PowerSeries.coeff_mul, sqrtSeries, Polynomial.coeff_coe]
  simp_rw [hT]
  have hlim : ∀ p ∈ antidiagonal e, Tendsto (fun J => sqrtCoeff p.1 * (legendrePi J).coeff p.2)
      atTop (𝓝 (sqrtCoeff p.1 * ((√π)⁻¹ *
        (if 2 ∣ p.2 then centralBinomRatio (p.2 / 2) else 0)))) := by
    intro p _
    refine Tendsto.const_mul _ ?_
    simp_rw [coeff_legendrePi]
    by_cases h2 : 2 ∣ p.2
    · simp only [h2, ↓reduceIte]
      have h := (tendsto_sqrt_mul_centralBinomRatio_sub (p.2 / 2)).mul_const
        (centralBinomRatio (p.2 / 2))
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop (p.2 / 2)] with J hJ
      simp only [hJ, ↓reduceIte]
      ring
    · simp [h2]
  have := tendsto_finsetSum _ hlim
  convert this using 2
  simp_rw [mul_left_comm (sqrtCoeff _) (√π)⁻¹, ← Finset.mul_sum,
    sum_sqrtCoeff_mul_centralBinomRatio]
  split_ifs <;> simp

/-! ### (T1): solving the triangular system in the limit -/

/-- `α_k` is a polynomial in `x`, hence continuous. -/
theorem continuous_topAlpha (A : HardyFn) (k : ℕ) : Continuous (topAlpha A k) := by
  unfold topAlpha
  exact continuous_finsetSum _ fun p _ => continuous_const.mul (Polynomial.continuous _)

/-- A continuous function is bounded on `[-1, 1]`. -/
theorem exists_bound_Icc {f : ℝ → ℝ} (hf : Continuous f) :
    ∃ B, ∀ y ∈ Icc (-1 : ℝ) 1, |f y| ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨B, fun y hy => by simpa [Real.norm_eq_abs] using hB y hy⟩

end TopModes

open TopModes

/-- `E_n = I - ∑_i λ_n(x_i)`. -/
noncomputable def topEnergyN {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  lagrangeIntegral x - ∑ i, christoffel n (x i)

/-- `lower_bound.md`, §10: `E_n = ∑_i ‖l_i - λ_n(x_i) K_{n-1}(·, x_i)‖²`, since
`⟨l_i, K_{n-1}(·, x_i)⟩ = l_i(x_i) = 1`; in particular `E_n ≥ 0`. -/
theorem topEnergyN_eq {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ nodeSets n) :
    topEnergyN x = ∑ i, ∫ t in (-1 : ℝ)..1,
      ((Lagrange.basis univ x i).eval t -
        christoffel n (x i) * christoffelKernel n t (x i)) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [topEnergyN, lagrangeIntegral]
  have hinj : Set.InjOn x (univ : Finset (Fin n)) := fun a _ b _ h => hx.1 h
  have hdeg : ∀ i, (Lagrange.basis univ x i).natDegree < n := fun i => by
    rw [Lagrange.natDegree_basis hinj (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  -- `‖r_i‖² = ‖l_i‖² - 2 λ ⟨l_i, K⟩ + λ² ⟨K, K⟩ = ‖l_i‖² - λ`
  have key : ∀ i, ∫ t in (-1 : ℝ)..1, ((Lagrange.basis univ x i).eval t -
      christoffel n (x i) * christoffelKernel n t (x i)) ^ 2 =
      (∫ t in (-1 : ℝ)..1, (Lagrange.basis univ x i).eval t ^ 2) - christoffel n (x i) := by
    intro i
    obtain ⟨l, hl⟩ : ∃ l, l = Lagrange.basis univ x i := ⟨_, rfl⟩
    obtain ⟨K, hK⟩ : ∃ K, K = christoffelKernelPoly n (x i) := ⟨_, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c, c = christoffel n (x i) := ⟨_, rfl⟩
    have hKe : ∀ t, K.eval t = christoffelKernel n t (x i) := fun t => by
      rw [hK, christoffelKernelPoly_eval]
    simp_rw [← hl, ← hc, ← hKe]
    have h1 : ∫ t in (-1 : ℝ)..1, l.eval t * K.eval t = 1 := by
      simp_rw [hKe]
      rw [integral_mul_christoffelKernel (hl ▸ hdeg i), hl,
        Lagrange.eval_basis_self hinj (mem_univ i)]
    have h2 : ∫ t in (-1 : ℝ)..1, K.eval t * K.eval t = christoffelKernel n (x i) (x i) := by
      simp_rw [fun t => congrArg (K.eval t * ·) (hKe t)]
      rw [integral_mul_christoffelKernel (hK ▸ natDegree_christoffelKernelPoly_lt hn _), hKe]
    have hc' : c * christoffelKernel n (x i) (x i) = 1 :=
      hc ▸ inv_mul_cancel₀ (christoffelKernel_self_pos hn _).ne'
    have hexp : (fun t => (l.eval t - c * K.eval t) ^ 2) = fun t =>
        l.eval t ^ 2 - (2 * c) * (l.eval t * K.eval t) + c ^ 2 * (K.eval t * K.eval t) := by
      ext t
      ring
    rw [hexp, intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h1, h2]
    · linear_combination c * hc'
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [Finset.sum_congr rfl fun i _ => key i, Finset.sum_sub_distrib, topEnergyN, lagrangeIntegral,
    intervalIntegral.integral_finsetSum fun i _ => Continuous.intervalIntegrable (by fun_prop) _ _]

/-- `E_n ≥ 0`. -/
theorem topEnergyN_nonneg {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ nodeSets n) : 0 ≤ topEnergyN x := by
  rw [topEnergyN_eq hx]
  exact Finset.sum_nonneg fun i _ =>
    intervalIntegral.integral_nonneg (by norm_num) fun t _ => sq_nonneg _

/-- `lower_bound.md`, (10.1): `n (2 - I) = Δ_n - ∑_i (n λ_n(x_i) - π sin φ_i) - n E_n`. -/
theorem mul_two_sub_lagrangeIntegral_eq {n : ℕ} (x : Fin n → ℝ) :
    n * (2 - lagrangeIntegral x) = sineDeficitN x -
      ∑ i, (n * christoffel n (x i) - π * Real.sin (nodeAngle x i)) - n * topEnergyN x := by
  simp only [sineDeficitN, topEnergyN, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- `lower_bound.md`, Lemma 10.2 (boundary identity): for every `k` and a.e. `θ ∈ (0, π)`,
`sin θ α_k(cos θ) = Im(e^{i(k+1)θ} conj(A*(θ))) + Im f*_{k+1}(θ)`. -/
theorem HardyFn.sin_mul_topAlpha_eq (A : HardyFn) (k : ℕ) :
    ∀ᵐ θ ∂(volume.restrict (Ioo 0 π)), Real.sin θ * topAlpha A k (Real.cos θ) =
      (circlePoint ((k + 1) * θ) * (starRingEnd ℂ) (A.boundary θ)).im +
        (tailBoundary A.coeff A.boundary (k + 1) θ).im := by
  refine Filter.Eventually.of_forall fun θ => ?_
  -- the `A*` terms cancel, leaving `-Im ∑_{p ≤ k + 1} a_p e^{i(p - k - 1)θ}`
  have hconj : circlePoint ((k + 1) * θ) * (starRingEnd ℂ) (A.boundary θ) =
      (starRingEnd ℂ) (circlePoint (-(((k + 1 : ℕ) : ℝ) * θ)) * A.boundary θ) := by
    rw [map_mul, PhaseLaw.conj_circlePoint]
    push_cast
    ring_nf
  rw [hconj, Complex.conj_im, tailBoundary, mul_sub, Complex.sub_im, Finset.mul_sum]
  simp only [PhaseLaw.circlePoint_pow, mul_left_comm (circlePoint _),
    ← PhaseLaw.circlePoint_add, Complex.im_sum, PhaseLaw.ofReal_mul_circlePoint_im, topAlpha,
    Finset.mul_sum]
  rw [Finset.sum_range_succ (n := k + 1)]
  rw [neg_add_cancel, Real.sin_zero, mul_zero, add_zero, sub_eq_add_neg, neg_add_cancel_left,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpk : p ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  rw [mul_left_comm, mul_comm (Real.sin θ), Chebyshev.U_real_cos, ← mul_neg, ← Real.sin_neg]
  congr 2
  push_cast [hpk]
  ring

namespace TopModes

/-! ### Proposition 10.3, first half: the finite Bessel bound -/

/-- Parseval for a polynomial of degree less than `n`: `∫ q² = ∑_{j < n} ⟨q, φ_j⟩²`. -/
theorem integral_sq_eq_sum_legendreCoeff_sq {n : ℕ} {q : ℝ[X]} (hq : q.natDegree < n) :
    ∫ t in (-1 : ℝ)..1, q.eval t ^ 2 = ∑ j ∈ range n, legendreCoeff q j ^ 2 := by
  have h : ∀ t, q.eval t ^ 2 = ∑ j ∈ range n, legendreCoeff q j *
      (q.eval t * (legendreNormed j).eval t) := fun t => by
    have e := eval_eq_sum_legendreCoeff hq t
    calc q.eval t ^ 2 = q.eval t * q.eval t := sq _
      _ = q.eval t * ∑ j ∈ range n, legendreCoeff q j * (legendreNormed j).eval t := by rw [← e]
      _ = _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [h]
  rw [intervalIntegral.integral_finsetSum fun j _ =>
    Continuous.intervalIntegrable (by fun_prop) _ _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_const_mul, sq]
  rfl

/-- The residual `r_i = l_i - λ_n(x_i) K_{n-1}(·, x_i)` as a polynomial. -/
noncomputable def residualPoly {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ[X] :=
  Lagrange.basis univ x i - C (christoffel n (x i)) * christoffelKernelPoly n (x i)

/-- `n ⟨r_i, φ_j⟩ = t_i c_j - n λ_n(x_i) φ_j(x_i)` for `j < n`. -/
theorem mul_legendreCoeff_residualPoly {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x)
    (i : Fin n) {j : ℕ} (hj : j < n) :
    n * legendreCoeff (residualPoly x i) j = scaledWeight x i * topCoeff x i j -
      n * christoffel n (x i) * (legendreNormed j).eval (x i) := by
  have hK : legendreCoeff (christoffelKernelPoly n (x i)) j = (legendreNormed j).eval (x i) := by
    rw [legendreCoeff, ← integral_mul_christoffelKernel (p := legendreNormed j) ?_ (x i)]
    · refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [christoffelKernelPoly_eval]
      ring
    · refine lt_of_le_of_lt (natDegree_C_mul_le _ _) ?_
      exact lt_of_le_of_lt (natDegree_jacobi_le 0 j) hj
  have hlin : legendreCoeff (residualPoly x i) j = legendreCoeff (Lagrange.basis univ x i) j -
      christoffel n (x i) * legendreCoeff (christoffelKernelPoly n (x i)) j := by
    simp only [legendreCoeff, residualPoly, eval_sub, eval_mul, eval_C, sub_mul, mul_assoc]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul]
  rw [hlin, hK, scaledWeight, topCoeff]
  have hb := baryWeight_ne_zero hx i
  field_simp

/-- The Bessel bound `n⁻¹ ∑_i ∑_{k < K} (n ⟨r_i, φ_{n-1-k}⟩)² ≤ n E_n` for `K ≤ n`. -/
theorem sum_sq_topMode_le {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ} (hx : x ∈ nodeSets n) {K : ℕ}
    (hK : K ≤ n) :
    (n : ℝ)⁻¹ * ∑ i, ∑ k ∈ range K, (scaledWeight x i * topCoeff x i (n - 1 - k) -
      n * christoffel n (x i) * (legendreNormed (n - 1 - k)).eval (x i)) ^ 2 ≤
      n * topEnergyN x := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hinj : Set.InjOn x (univ : Finset (Fin n)) := fun a _ b _ h => hx.1 h
  have hdeg : ∀ i, (residualPoly x i).natDegree < n := by
    intro i
    refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ ?_)
    · rw [Lagrange.natDegree_basis hinj (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      omega
    · exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (natDegree_christoffelKernelPoly_lt hn _)
  have hE : topEnergyN x = ∑ i, ∫ t in (-1 : ℝ)..1, (residualPoly x i).eval t ^ 2 := by
    rw [topEnergyN_eq hx]
    refine Finset.sum_congr rfl fun i _ => intervalIntegral.integral_congr fun t _ => ?_
    simp only [residualPoly, eval_sub, eval_mul, eval_C, christoffelKernelPoly_eval]
  have hterm : ∀ i, ∑ k ∈ range K, (scaledWeight x i * topCoeff x i (n - 1 - k) -
      n * christoffel n (x i) * (legendreNormed (n - 1 - k)).eval (x i)) ^ 2 ≤
      (n : ℝ) ^ 2 * ∫ t in (-1 : ℝ)..1, (residualPoly x i).eval t ^ 2 := by
    intro i
    rw [integral_sq_eq_sum_legendreCoeff_sq (hdeg i)]
    calc ∑ k ∈ range K, (scaledWeight x i * topCoeff x i (n - 1 - k) -
          n * christoffel n (x i) * (legendreNormed (n - 1 - k)).eval (x i)) ^ 2
        = ∑ k ∈ range K, (n : ℝ) ^ 2 * legendreCoeff (residualPoly x i) (n - 1 - k) ^ 2 := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [← mul_legendreCoeff_residualPoly hx.1 i (by omega), mul_pow]
      _ ≤ ∑ k ∈ range n, (n : ℝ) ^ 2 * legendreCoeff (residualPoly x i) (n - 1 - k) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hK)
            fun k _ _ => by positivity
      _ = ∑ j ∈ range n, (n : ℝ) ^ 2 * legendreCoeff (residualPoly x i) j ^ 2 :=
          Finset.sum_range_reflect (fun j => (n : ℝ) ^ 2 * legendreCoeff (residualPoly x i) j ^ 2) n
      _ = _ := (Finset.mul_sum _ _ _).symm
  rw [hE, inv_mul_le_iff₀ hn', ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => (hterm i).trans_eq ?_
  ring

/-! ### Proposition 10.3, first half: test functions -/

/-- The cutoff `χ(η) = max(0, min(1, 2 - |η|))`, equal to `1` on the unit circle. -/
noncomputable def phaseCutoff (η : ℂ) : ℝ :=
  max 0 (min 1 (2 - ‖η‖))

/-- The test function `ψ_δ(φ) χ_R(t) χ(η) ∑_{k < K} h_k²`. -/
noncomputable def topTest (A : HardyFn) (K : ℕ) (δ R : ℝ) (ω : ℝ × ℝ × ℂ) : ℝ :=
  cutoffPsi δ ω.1 * Extraction.lawCutoff R ω.2.1 * phaseCutoff ω.2.2 *
    ∑ k ∈ range K, topModeLimit A k ω ^ 2

/-- `h_k` is continuous. -/
theorem continuous_topModeLimit (A : HardyFn) (k : ℕ) : Continuous (topModeLimit A k) := by
  have h := continuous_topAlpha A k
  unfold topModeLimit circlePoint
  fun_prop

/-- The test function is continuous. -/
theorem continuous_topTest (A : HardyFn) (K : ℕ) (δ R : ℝ) : Continuous (topTest A K δ R) := by
  have h1 := continuous_cutoffPsi δ
  have h2 := Extraction.continuous_lawCutoff R
  have h3 : Continuous phaseCutoff := by unfold phaseCutoff; fun_prop
  have h4 : ∀ k, Continuous (topModeLimit A k) := continuous_topModeLimit A
  unfold topTest
  fun_prop

/-- `|h_k(φ, t, η)| ≤ √π |t| B + √(2π) |η|` with `B` a bound for `α_k` on `[-1, 1]`. -/
theorem abs_topModeLimit_le (A : HardyFn) (k : ℕ) {B : ℝ}
    (hB : ∀ y ∈ Icc (-1 : ℝ) 1, |topAlpha A k y| ≤ B) (ω : ℝ × ℝ × ℂ) :
    |topModeLimit A k ω| ≤ √π * |ω.2.1| * B + √(2 * π) * ‖ω.2.2‖ := by
  unfold topModeLimit
  have hcos : Real.cos ω.1 ∈ Icc (-1 : ℝ) 1 := ⟨neg_one_le_cos _, cos_le_one _⟩
  have h1 : |√π * ω.2.1 * topAlpha A k (Real.cos ω.1)| ≤ √π * |ω.2.1| * B := by
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hB _ hcos) (by positivity)
  have h2 : |√(2 * π * Real.sin ω.1) * (ω.2.2 * circlePoint (-((k + 1 / 2) * ω.1) - π / 4)).re| ≤
      √(2 * π) * ‖ω.2.2‖ := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine mul_le_mul (Real.sqrt_le_sqrt ?_) ?_ (abs_nonneg _) (Real.sqrt_nonneg _)
    · nlinarith [Real.sin_le_one ω.1, pi_pos]
    · refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, PhaseLaw.norm_circlePoint, mul_one]
  exact (abs_sub _ _).trans (add_le_add h1 h2)

/-- Expanding the squares: for `ψ ≤ 1`, `|H_k - h_k| ≤ e` and `|h_k| ≤ B_k`,
`ψ ∑ h_k² ≤ ∑ H_k² + ∑ e (2 B_k + e)`. -/
theorem mul_sum_sq_le {K : ℕ} {ψ e : ℝ} {h H B : ℕ → ℝ} (hψ1 : ψ ≤ 1)
    (hclose : ∀ k < K, |H k - h k| ≤ e) (hB : ∀ k < K, |h k| ≤ B k) :
    ψ * ∑ k ∈ range K, h k ^ 2 ≤ ∑ k ∈ range K, H k ^ 2 + ∑ k ∈ range K, e * (2 * B k + e) := by
  have hs : 0 ≤ ∑ k ∈ range K, h k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  calc ψ * ∑ k ∈ range K, h k ^ 2 ≤ ∑ k ∈ range K, h k ^ 2 :=
        mul_le_of_le_one_left hs hψ1
    _ ≤ ∑ k ∈ range K, (H k ^ 2 + e * (2 * B k + e)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' := Finset.mem_range.1 hk
        have h1 := hclose k hk'
        have h2 := hB k hk'
        have he : 0 ≤ e := (abs_nonneg _).trans h1
        have h3 : h k ^ 2 - H k ^ 2 ≤ |H k - h k| * (2 * |h k| + |H k - h k|) := by
          have : h k ^ 2 - H k ^ 2 = -(H k - h k) * (2 * h k + (H k - h k)) := by ring
          rw [this]
          refine (le_abs_self _).trans ?_
          rw [abs_mul, abs_neg]
          exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by
            rw [abs_mul, abs_two])) (abs_nonneg _)
        have h4 : |H k - h k| * (2 * |h k| + |H k - h k|) ≤ e * (2 * B k + e) :=
          mul_le_mul h1 (by linarith) (by positivity) he
        linarith
    _ = _ := Finset.sum_add_distrib

/-- `Re(η_i e^{-i(k + 1/2)φ_i - iπ/4}) = cos((n - k - 1/2)φ_i - π/4)`. -/
theorem re_nodePhase_mul {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (k : ℕ) :
    (nodePhase x i * circlePoint (-((k + 1 / 2) * nodeAngle x i) - π / 4)).re =
      Real.cos ((n - k - 1 / 2) * nodeAngle x i - π / 4) := by
  rw [nodePhase, ← PhaseLaw.circlePoint_add, circlePoint, Complex.exp_ofReal_mul_I_re]
  congr 1
  ring

/-- The product of the three cutoffs lies in `[0, 1]`. -/
theorem cutoffs_mem_Icc (δ R : ℝ) (ω : ℝ × ℝ × ℂ) :
    cutoffPsi δ ω.1 * Extraction.lawCutoff R ω.2.1 * phaseCutoff ω.2.2 ∈ Icc (0 : ℝ) 1 := by
  have a := cutoffPsi_mem_Icc δ ω.1
  have b := Extraction.lawCutoff_mem_Icc R ω.2.1
  have c : phaseCutoff ω.2.2 ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hab : cutoffPsi δ ω.1 * Extraction.lawCutoff R ω.2.1 ≤ 1 := by
    nlinarith [a.1, a.2, b.1, b.2]
  exact ⟨mul_nonneg (mul_nonneg a.1 b.1) c.1, by nlinarith [mul_nonneg a.1 b.1, c.1, c.2]⟩

/-- Where the cutoffs do not vanish, `φ ∈ [δ, π - δ]`, `|t| ≤ R + 1` and `|η| ≤ 2`. -/
theorem mem_of_cutoffs_ne_zero {δ R : ℝ} (hδ : 0 < δ) {ω : ℝ × ℝ × ℂ}
    (hω : cutoffPsi δ ω.1 * Extraction.lawCutoff R ω.2.1 * phaseCutoff ω.2.2 ≠ 0) :
    ω.1 ∈ Icc δ (π - δ) ∧ |ω.2.1| ≤ R + 1 ∧ ‖ω.2.2‖ ≤ 2 := by
  have h1 : cutoffPsi δ ω.1 ≠ 0 := fun h => hω (by rw [h]; ring)
  have h2 : Extraction.lawCutoff R ω.2.1 ≠ 0 := fun h => hω (by rw [h]; ring)
  have h3 : phaseCutoff ω.2.2 ≠ 0 := fun h => hω (by rw [h]; ring)
  refine ⟨mem_Icc_of_cutoffPsi_ne_zero hδ h1, ?_, ?_⟩
  · by_contra h
    apply h2
    unfold Extraction.lawCutoff
    exact max_eq_left (min_le_of_right_le (by linarith [not_le.mp h]))
  · by_contra h
    apply h3
    unfold phaseCutoff
    exact max_eq_left (min_le_of_right_le (by linarith [not_le.mp h]))

/-- The bound `B_k = √π (R + 1) B_α + 2 √(2π)` for `|h_k|` on the support of the cutoffs. -/
theorem abs_topModeLimit_le_of_le (A : HardyFn) (k : ℕ) {Bα R : ℝ} (hBα0 : 0 ≤ Bα)
    (hBα : ∀ y ∈ Icc (-1 : ℝ) 1, |topAlpha A k y| ≤ Bα) {ω : ℝ × ℝ × ℂ}
    (ht : |ω.2.1| ≤ R + 1) (hη : ‖ω.2.2‖ ≤ 2) :
    |topModeLimit A k ω| ≤ √π * (R + 1) * Bα + √(2 * π) * 2 := by
  refine (abs_topModeLimit_le A k hBα ω).trans ?_
  gcongr

/-- The test function is nonnegative. -/
theorem topTest_nonneg (A : HardyFn) (K : ℕ) (δ R : ℝ) (ω : ℝ × ℝ × ℂ) :
    0 ≤ topTest A K δ R ω :=
  mul_nonneg (cutoffs_mem_Icc δ R ω).1 (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The test function is bounded. -/
theorem exists_bound_topTest (A : HardyFn) (K : ℕ) (δ R : ℝ) :
    ∃ C, ∀ ω, |topTest A K δ R ω| ≤ C := by
  choose Bα hBα using fun k => exists_bound_Icc (continuous_topAlpha A k)
  have hBα0 : ∀ k, 0 ≤ Bα k := fun k =>
    (abs_nonneg _).trans (hBα k 0 ⟨by norm_num, by norm_num⟩)
  refine ⟨∑ k ∈ range K, (√π * (|R| + 1) * Bα k + √(2 * π) * 2) ^ 2, fun ω => ?_⟩
  rw [abs_of_nonneg (topTest_nonneg A K δ R ω)]
  by_cases hω : cutoffPsi δ ω.1 * Extraction.lawCutoff R ω.2.1 * phaseCutoff ω.2.2 = 0
  · rw [topTest, hω, zero_mul]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · -- `|t| ≤ R + 1` and `|η| ≤ 2` on the support
    have h2 : Extraction.lawCutoff R ω.2.1 ≠ 0 := fun h => hω (by rw [h]; ring)
    have h3 : phaseCutoff ω.2.2 ≠ 0 := fun h => hω (by rw [h]; ring)
    have ht : |ω.2.1| ≤ |R| + 1 := by
      by_contra h
      apply h2
      unfold Extraction.lawCutoff
      exact max_eq_left (min_le_of_right_le (by linarith [not_le.mp h, le_abs_self R]))
    have hη : ‖ω.2.2‖ ≤ 2 := by
      by_contra h
      apply h3
      unfold phaseCutoff
      exact max_eq_left (min_le_of_right_le (by linarith [not_le.mp h]))
    calc topTest A K δ R ω ≤ ∑ k ∈ range K, topModeLimit A k ω ^ 2 :=
          mul_le_of_le_one_left (Finset.sum_nonneg fun k _ => sq_nonneg _)
            (cutoffs_mem_Icc δ R ω).2
      _ ≤ _ := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (abs_topModeLimit_le_of_le A k (hBα0 k) (hBα k) ht hη) 2

end TopModes

namespace LowerLimit

variable {S : NodeSeq} (L : LowerLimit S)

/-- (T1) along the filter of node indices `(m, i)` with `m → ∞`:
`c_{n-1-K}(x_i) - √π α_K(x_i) → 0`, by strong induction on `K` from the convolved
triangular system. -/
theorem tendsto_topCoeff_sub (K : ℕ) :
    Tendsto (fun p : Σ m, Fin (L.size m) => topCoeff (L.nodes p.1) p.2 (L.size p.1 - 1 - K) -
      √π * topAlpha L.A K (L.nodes p.1 p.2)) (comap Sigma.fst atTop) (𝓝 0) := by
  induction K using Nat.strong_induction_on with
  | _ K ih =>
  set l : Filter (Σ m, Fin (L.size m)) := comap Sigma.fst atTop with hl
  have hxx : ∀ p : Σ m, Fin (L.size m), L.nodes p.1 p.2 ∈ Icc (-1 : ℝ) 1 :=
    fun p => (S.mem (L.sub p.1)).2 p.2
  have hsize : Tendsto (fun p : Σ m, Fin (L.size m) => L.size p.1) l atTop :=
    (S.mono.tendsto_atTop.comp L.sub_mono.tendsto_atTop).comp tendsto_comap
  have htau : ∀ e k', Tendsto (fun p : Σ m, Fin (L.size m) => topTau e (L.size p.1 - 1 - k')) l
      (𝓝 (if e = 0 then (√π)⁻¹ else 0)) := by
    intro e k'
    refine (tendsto_topTau e).comp ?_
    refine ((tendsto_sub_atTop_nat (1 + k')).comp hsize).congr fun p => ?_
    simp [Nat.sub_sub]
  have hαb : ∀ k (c : ℝ), IsBoundedUnder (· ≤ ·) l
      (norm ∘ fun p : Σ m, Fin (L.size m) => c * topAlpha L.A k (L.nodes p.1 p.2)) := by
    intro k c
    obtain ⟨B, hB⟩ := exists_bound_Icc (continuous_topAlpha L.A k)
    refine isBoundedUnder_of ⟨|c| * B, fun p => ?_⟩
    simp only [Function.comp_apply, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hB _ (hxx p)) (abs_nonneg c)
  -- `α_K^{(n)}(x_i) → α_K(x_i)` uniformly
  have hαn : Tendsto (fun p : Σ m, Fin (L.size m) =>
      (∑ q ∈ range (K + 1), envelopeCoeff (L.nodes p.1) q *
        (Chebyshev.U ℝ ((K - q : ℕ) : ℤ)).eval (L.nodes p.1 p.2)) -
      topAlpha L.A K (L.nodes p.1 p.2)) l (𝓝 0) := by
    have heq : ∀ p : Σ m, Fin (L.size m), (∑ q ∈ range (K + 1), envelopeCoeff (L.nodes p.1) q *
        (Chebyshev.U ℝ ((K - q : ℕ) : ℤ)).eval (L.nodes p.1 p.2)) -
        topAlpha L.A K (L.nodes p.1 p.2) = ∑ q ∈ range (K + 1),
          (envelopeCoeff (L.nodes p.1) q - L.A.coeff q) *
            (Chebyshev.U ℝ ((K - q : ℕ) : ℤ)).eval (L.nodes p.1 p.2) := by
      intro p
      simp only [topAlpha, ← Finset.sum_sub_distrib, sub_mul]
    simp_rw [heq]
    rw [show (0 : ℝ) = ∑ q ∈ range (K + 1), (0 : ℝ) by simp]
    refine tendsto_finsetSum _ fun q _ => ?_
    refine Tendsto.zero_mul_isBoundedUnder_le ?_ ?_
    · have h := ((L.tendsto_coeff q).sub_const (L.A.coeff q)).comp
        (tendsto_comap : Tendsto (fun p : Σ m, Fin (L.size m) => p.1) l atTop)
      rw [sub_self] at h
      exact h
    · obtain ⟨B, hB⟩ := exists_bound_Icc (Polynomial.continuous
        (Chebyshev.U ℝ ((K - q : ℕ) : ℤ)))
      exact isBoundedUnder_of ⟨B, fun p => by
        simpa [Real.norm_eq_abs] using hB _ (hxx p)⟩
  -- the lower-order part of the triangular system tends to `0`
  have hR : Tendsto (fun p : Σ m, Fin (L.size m) => ∑ k' ∈ range K,
      topCoeff (L.nodes p.1) p.2 (L.size p.1 - 1 - k') * topTau (K - k') (L.size p.1 - 1 - k'))
      l (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ k' ∈ range K, (0 : ℝ) by simp]
    refine tendsto_finsetSum _ fun k' hk' => ?_
    have hk'K : k' < K := Finset.mem_range.1 hk'
    have hτ : Tendsto (fun p : Σ m, Fin (L.size m) => topTau (K - k') (L.size p.1 - 1 - k')) l
        (𝓝 0) := by
      simpa [show K - k' ≠ 0 by omega] using htau (K - k') k'
    have h1 := (ih k' hk'K).mul hτ
    rw [zero_mul] at h1
    have h2 := hτ.zero_mul_isBoundedUnder_le (hαb k' √π)
    have := h1.add h2
    rw [add_zero] at this
    refine this.congr fun p => ?_
    ring
  have hT0 : Tendsto (fun p : Σ m, Fin (L.size m) => topTau 0 (L.size p.1 - 1 - K)) l
      (𝓝 (√π)⁻¹) := by
    simpa using htau 0 K
  have hpi : (√π)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr pi_pos).ne'
  have hne := hT0.eventually_ne hpi
  have hident := hsize.eventually (eventually_gt_atTop K)
  have hinv : Tendsto (fun p : Σ m, Fin (L.size m) =>
      (topTau 0 (L.size p.1 - 1 - K))⁻¹ - √π) l (𝓝 0) := by
    have := (hT0.inv₀ hpi).sub_const √π
    rwa [inv_inv, sub_self] at this
  have hE := (hαn.sub hR).mul (hT0.inv₀ hpi)
  rw [sub_zero, zero_mul] at hE
  have hmain := (hinv.zero_mul_isBoundedUnder_le (hαb K 1)).add hE
  rw [add_zero] at hmain
  refine hmain.congr' ?_
  filter_upwards [hne, hident] with p hp hK
  have h : (∑ q ∈ range (K + 1), envelopeCoeff (L.nodes p.1) q *
        (Chebyshev.U ℝ ((K - q : ℕ) : ℤ)).eval (L.nodes p.1 p.2)) =
      (∑ k' ∈ range K, topCoeff (L.nodes p.1) p.2 (L.size p.1 - 1 - k') *
        topTau (K - k') (L.size p.1 - 1 - k')) +
      topCoeff (L.nodes p.1) p.2 (L.size p.1 - 1 - K) * topTau 0 (L.size p.1 - 1 - K) :=
    (sum_envelopeCoeff_mul_chebyshevU_eq (show 1 ≤ L.size p.1 by omega) (S.mem (L.sub p.1))
      p.2 hK).trans (by rw [Finset.sum_range_succ, Nat.sub_self]; rfl)
  field_simp
  linear_combination h

/-- `lower_bound.md`, Lemma 10.1, (T1): for fixed `k`,
`max_i |⟨l_i, φ_{n-1-k}⟩ / b_i - √π α_k(x_i)| → 0`, by solving the triangular system (10.2) for the
Legendre coefficients of `W_n(x)/(x - x_i)`. -/
theorem tendsto_legendreCoeff_div (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ i,
      |legendreCoeff (Lagrange.basis univ (L.nodes m) i) (L.size m - 1 - k) /
          baryWeight (L.nodes m) i - √π * topAlpha L.A k (L.nodes m i)| ≤ ε := by
  have h := (Metric.tendsto_nhds.mp (L.tendsto_topCoeff_sub k)) ε hε
  rw [Filter.eventually_comap] at h
  filter_upwards [h] with m hm i
  have := hm ⟨m, i⟩ rfl
  rw [Real.dist_eq, sub_zero] at this
  exact this.le

/-- `n E_n = O(1)` along the subsequence (`lower_bound.md`, §10), from (10.1), `n (2 - I) ≥ 0`,
(L1) and the convergence of `Δ_n` (Lemma 9.2). -/
theorem exists_eventually_topEnergyN_le :
    ∃ M : ℝ, ∀ᶠ m in atTop, L.size m * topEnergyN (L.nodes m) ≤ M := by
  obtain ⟨C, hC⟩ := abs_christoffel_sub_le
  refine ⟨L.A.sineDeficit + 1 + C, ?_⟩
  filter_upwards [(L.tendsto_sineDeficitN.2.eventually (Iic_mem_nhds (lt_add_one _)))] with m hm
  have hn : 1 ≤ L.size m := le_trans (by norm_num) (S.two_le _)
  have h2 : 0 ≤ (L.size m : ℝ) * (2 - lagrangeIntegral (L.nodes m)) :=
    mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (S.le_two _))
  have h10 := mul_two_sub_lagrangeIntegral_eq (L.nodes m)
  have hs := (abs_le.mp (abs_sum_christoffel_sub_le hC hn (x := L.nodes m) (S.mem (L.sub m)))).1
  change sineDeficitN (L.nodes m) ≤ _ at hm
  linarith

/-- Proposition 10.3, first half, for one test function: `∫ ψ_{δ,R} ∑_{k<K} h_k² dν ≤ M` when
`n E_n ≤ M` frequently. -/
theorem integral_topTest_le (K : ℕ) {M : ℝ}
    (hM : ∃ᶠ m in atTop, L.size m * topEnergyN (L.nodes m) ≤ M) {δ R : ℝ} (hδ : 0 < δ)
    (hR : 0 ≤ R) : ∫ ω, topTest L.A K δ R ω ∂L.ν ≤ M := by
  -- bounds for `α_k` and `h_k`
  choose Bα hBα using fun k => exists_bound_Icc (continuous_topAlpha L.A k)
  have hBα0 : ∀ k, 0 ≤ Bα k := fun k =>
    (abs_nonneg _).trans (hBα k 0 ⟨by norm_num, by norm_num⟩)
  set B : ℕ → ℝ := fun k => √π * (R + 1) * Bα k + √(2 * π) * 2 with hB_def
  have hB0 : ∀ k, 0 ≤ B k := fun k => by simp only [hB_def]; have := hBα0 k; positivity
  obtain ⟨Cb, hCb⟩ := exists_bound_topTest L.A K δ R
  have hCb0 : 0 ≤ Cb := (abs_nonneg _).trans (hCb 0)
  have hlaw : Tendsto (fun m => ∫ ω, topTest L.A K δ R ω ∂(empiricalLaw (L.nodes m))) atTop
      (𝓝 (∫ ω, topTest L.A K δ R ω ∂L.ν)) :=
    L.tendsto_law (topTest L.A K δ R) (continuous_topTest L.A K δ R)
      ⟨Cb, fun ω => (hCb ω).trans (le_mul_of_one_le_right hCb0 (by linarith [abs_nonneg ω.2.1]))⟩
  -- the finite bound: eventually `∫ ψ ∑ h_k² dν_n ≤ n E_n + ε`
  have hfin : ∀ ε > 0, ∀ᶠ m in atTop,
      ∫ ω, topTest L.A K δ R ω ∂(empiricalLaw (L.nodes m)) ≤
        L.size m * topEnergyN (L.nodes m) + ε := by
    intro ε hε
    set D := ∑ k ∈ range K, (2 * B k + 1) with hD_def
    have hD : 0 ≤ D := Finset.sum_nonneg fun k _ => by have := hB0 k; positivity
    set e₀ := min 1 (ε / (D + 1)) with he₀_def
    have he₀ : 0 < e₀ := lt_min one_pos (div_pos hε (by linarith))
    have he₀1 : e₀ ≤ 1 := min_le_left _ _
    have hsum : ∑ k ∈ range K, e₀ * (2 * B k + e₀) ≤ ε := by
      calc ∑ k ∈ range K, e₀ * (2 * B k + e₀) ≤ ∑ k ∈ range K, e₀ * (2 * B k + 1) :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (by linarith) he₀.le
        _ = e₀ * D := by rw [hD_def, Finset.mul_sum]
        _ ≤ ε / (D + 1) * D := mul_le_mul_of_nonneg_right (min_le_right _ _) hD
        _ ≤ ε := by
            rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
            nlinarith
    -- (T2) constants
    choose C hC using fun k => abs_mul_christoffel_mul_legendreNormed_sub_le k hδ
    set Cm := ∑ k ∈ range K, |C k| with hCm_def
    have hCk : ∀ k < K, C k ≤ Cm := fun k hk => (le_abs_self _).trans
      (Finset.single_le_sum (f := fun k => |C k|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 hk))
    have hCm0 : 0 ≤ Cm := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hR1 : 0 < R + 1 := by linarith
    -- (T1) for all `k < K`, and `n` large
    have hT1 : ∀ᶠ m in atTop, ∀ k ∈ range K, ∀ i,
        |legendreCoeff (Lagrange.basis univ (L.nodes m) i) (L.size m - 1 - k) /
          baryWeight (L.nodes m) i - √π * topAlpha L.A k (L.nodes m i)| ≤ e₀ / (2 * (R + 1)) :=
      (eventually_all_finset _).2 fun k _ => L.tendsto_legendreCoeff_div k (by positivity)
    have hsize : Tendsto L.size atTop atTop := S.mono.tendsto_atTop.comp L.sub_mono.tendsto_atTop
    have hsz1 := hsize.eventually (eventually_ge_atTop (K + 2))
    have hsz2 := (tendsto_natCast_atTop_atTop.comp hsize).eventually
      (eventually_ge_atTop (2 * Cm / e₀ + 1))
    filter_upwards [hT1, hsz1, hsz2] with m hm1 hm2 hm3
    have hx : L.nodes m ∈ nodeSets (L.size m) := S.mem (L.sub m)
    have hn1 : 1 ≤ L.size m := le_trans (by norm_num) (S.two_le (L.sub m))
    have hn' : (0 : ℝ) < L.size m := by exact_mod_cast hn1
    have hnK : K + 2 ≤ L.size m := hm2
    have hCn : Cm / L.size m ≤ e₀ / 2 := by
      simp only [Function.comp_apply] at hm3
      rw [div_le_iff₀ hn']
      have h := (div_le_iff₀ he₀).1 (by linarith : 2 * Cm / e₀ ≤ L.size m)
      linarith
    -- one atom
    have hatom : ∀ i, topTest L.A K δ R (nodePoint (L.nodes m) i) ≤
        ∑ k ∈ range K, (scaledWeight (L.nodes m) i * topCoeff (L.nodes m) i (L.size m - 1 - k) -
          L.size m * christoffel (L.size m) (L.nodes m i) *
            (legendreNormed (L.size m - 1 - k)).eval (L.nodes m i)) ^ 2 + ε := by
      intro i
      by_cases hω : cutoffPsi δ (nodePoint (L.nodes m) i).1 *
          Extraction.lawCutoff R (nodePoint (L.nodes m) i).2.1 *
          phaseCutoff (nodePoint (L.nodes m) i).2.2 = 0
      · rw [topTest, hω, zero_mul]
        have := Finset.sum_nonneg fun k (_ : k ∈ range K) => sq_nonneg
          (scaledWeight (L.nodes m) i * topCoeff (L.nodes m) i (L.size m - 1 - k) -
            L.size m * christoffel (L.size m) (L.nodes m i) *
              (legendreNormed (L.size m - 1 - k)).eval (L.nodes m i))
        linarith
      obtain ⟨hφ, ht, -⟩ := mem_of_cutoffs_ne_zero hδ hω
      have hη : ‖(nodePoint (L.nodes m) i).2.2‖ ≤ 2 := by
        simp only [nodePoint, nodePhase, PhaseLaw.norm_circlePoint]; norm_num
      have hcos : Real.cos (nodeAngle (L.nodes m) i) = L.nodes m i := PhaseLaw.cos_nodeAngle hx i
      have hclose : ∀ k < K, |(scaledWeight (L.nodes m) i *
          topCoeff (L.nodes m) i (L.size m - 1 - k) - L.size m * christoffel (L.size m)
            (L.nodes m i) * (legendreNormed (L.size m - 1 - k)).eval (L.nodes m i)) -
          topModeLimit L.A k (nodePoint (L.nodes m) i)| ≤ e₀ := by
        intro k hk
        have h1 := hm1 k (Finset.mem_range.2 hk) i
        have h2 := hC k (L.size m) (by omega) (nodeAngle (L.nodes m) i) hφ
        rw [hcos] at h2
        have heq : (scaledWeight (L.nodes m) i * topCoeff (L.nodes m) i (L.size m - 1 - k) -
            L.size m * christoffel (L.size m) (L.nodes m i) *
              (legendreNormed (L.size m - 1 - k)).eval (L.nodes m i)) -
            topModeLimit L.A k (nodePoint (L.nodes m) i) =
            scaledWeight (L.nodes m) i * (legendreCoeff (Lagrange.basis univ (L.nodes m) i)
              (L.size m - 1 - k) / baryWeight (L.nodes m) i - √π * topAlpha L.A k (L.nodes m i)) -
            (L.size m * christoffel (L.size m) (L.nodes m i) *
              (legendreNormed (L.size m - 1 - k)).eval (L.nodes m i) -
              √(2 * π * Real.sin (nodeAngle (L.nodes m) i)) *
                Real.cos ((L.size m - k - 1 / 2) * nodeAngle (L.nodes m) i - π / 4)) := by
          simp only [topModeLimit, nodePoint, topCoeff, re_nodePhase_mul, hcos]
          ring
        rw [heq]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul]
        change |scaledWeight (L.nodes m) i| ≤ R + 1 at ht
        have h3 := mul_le_mul ht h1 (abs_nonneg _) hR1.le
        have h4 : C k / L.size m ≤ Cm / L.size m := div_le_div_of_nonneg_right (hCk k hk) hn'.le
        have h5 : (R + 1) * (e₀ / (2 * (R + 1))) = e₀ / 2 := by field_simp
        linarith
      have hBk : ∀ k < K, |topModeLimit L.A k (nodePoint (L.nodes m) i)| ≤ B k := fun k _ =>
        abs_topModeLimit_le_of_le L.A k (hBα0 k) (hBα k) ht hη
      have := mul_sum_sq_le (cutoffs_mem_Icc δ R (nodePoint (L.nodes m) i)).2 hclose hBk
      rw [topTest]
      linarith
    rw [integral_empiricalLaw]
    have hsum2 := Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin (L.size m)))) => hatom i
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum2
    have hB := sum_sq_topMode_le hn1 hx (by omega : K ≤ L.size m)
    have hinv : (0 : ℝ) ≤ (L.size m : ℝ)⁻¹ := by positivity
    have := mul_le_mul_of_nonneg_left hsum2 hinv
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hn'.ne', one_mul] at this
    linarith
  -- pass to the limit along the frequently-good subsequence
  by_contra hlt
  push Not at hlt
  set ε := (∫ ω, topTest L.A K δ R ω ∂L.ν - M) / 2 with hε_def
  have hε : 0 < ε := by rw [hε_def]; linarith
  have hev := hlaw.eventually (lt_mem_nhds (show M + ε < ∫ ω, topTest L.A K δ R ω ∂L.ν by
    rw [hε_def]; linarith))
  obtain ⟨m, ⟨hm1, hm2⟩, hm3⟩ := ((hM.and_eventually (hfin ε hε)).and_eventually hev).exists
  linarith

/-- `lower_bound.md`, Proposition 10.3, first half: for every `K`,
`∫ ∑_{k < K} h_k² dν ≤ liminf n E_n`, stated as a bound by every `M` that `n E_n` is frequently
below. From `n E_n ≥ n⁻¹ ∑_i ∑_{k < K} (n ⟨r_i, φ_{n-1-k}⟩)²`, (T1), (T2), test functions with
compact support in `(0, π) × ℝ × ℂ`, and Fatou's lemma. -/
theorem lintegral_sum_topModeLimit_sq_le (K : ℕ) {M : ℝ}
    (hM : ∃ᶠ m in atTop, L.size m * topEnergyN (L.nodes m) ≤ M) :
    ∫⁻ ω, ENNReal.ofReal (∑ k ∈ range K, topModeLimit L.A k ω ^ 2) ∂L.ν ≤ ENNReal.ofReal M := by
  have := L.isProbabilityMeasure
  set G : ℕ → ℝ × ℝ × ℂ → ℝ := fun j => topTest L.A K (1 / ((j : ℝ) + 1)) j with hG_def
  have hGm : ∀ j, AEMeasurable (fun ω => ENNReal.ofReal (G j ω)) L.ν := fun j =>
    (continuous_topTest _ _ _ _).measurable.ennreal_ofReal.aemeasurable
  have hGle : ∀ j, ∫⁻ ω, ENNReal.ofReal (G j ω) ∂L.ν ≤ ENNReal.ofReal M := by
    intro j
    obtain ⟨C, hC⟩ := exists_bound_topTest L.A K (1 / ((j : ℝ) + 1)) j
    have hint : Integrable (G j) L.ν := by
      refine Integrable.of_bound (continuous_topTest _ _ _ _).aestronglyMeasurable C
        (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs]
      exact hC ω
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun ω => topTest_nonneg _ _ _ _ ω)]
    exact ENNReal.ofReal_le_ofReal (L.integral_topTest_le K hM (by positivity) (Nat.cast_nonneg j))
  have hae : ∀ᵐ ω ∂L.ν, ENNReal.ofReal (∑ k ∈ range K, topModeLimit L.A k ω ^ 2) =
      liminf (fun j => ENNReal.ofReal (G j ω)) atTop := by
    filter_upwards [L.ae_mem_support, L.ae_of_ae_angle (ae_restrict_mem measurableSet_Ioo)]
      with ω hsupp hφ
    have hpos : 0 < min ω.1 (π - ω.1) := lt_min hφ.1 (by linarith [hφ.2])
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 2).eventually
      (gt_mem_nhds (show (2 : ℝ) * 0 < min ω.1 (π - ω.1) by rw [mul_zero]; exact hpos))
    have hev : ∀ᶠ j in atTop, G j ω = ∑ k ∈ range K, topModeLimit L.A k ω ^ 2 := by
      filter_upwards [h1, eventually_ge_atTop ⌈|ω.2.1|⌉₊] with j hj hjt
      have hc1 : cutoffPsi (1 / ((j : ℝ) + 1)) ω.1 = 1 := by
        refine cutoffPsi_eq_one (by positivity) ⟨?_, ?_⟩
        · linarith [min_le_left ω.1 (π - ω.1)]
        · linarith [min_le_right ω.1 (π - ω.1)]
      have hc2 : Extraction.lawCutoff (j : ℝ) ω.2.1 = 1 := by
        have : |ω.2.1| ≤ j := (Nat.le_ceil _).trans (by exact_mod_cast hjt)
        unfold Extraction.lawCutoff
        rw [min_eq_left (by linarith), max_eq_right zero_le_one]
      have hc3 : phaseCutoff ω.2.2 = 1 := by
        unfold phaseCutoff
        rw [hsupp.2, min_eq_left (by norm_num), max_eq_right zero_le_one]
      simp only [hG_def, topTest, hc1, hc2, hc3, one_mul]
    exact ((tendsto_const_nhds.congr' (hev.mono fun j hj => by rw [hj])).liminf_eq).symm
  calc ∫⁻ ω, ENNReal.ofReal (∑ k ∈ range K, topModeLimit L.A k ω ^ 2) ∂L.ν
      = ∫⁻ ω, liminf (fun j => ENNReal.ofReal (G j ω)) atTop ∂L.ν := lintegral_congr_ae hae
    _ ≤ liminf (fun j => ∫⁻ ω, ENNReal.ofReal (G j ω) ∂L.ν) atTop := lintegral_liminf_le' hGm
    _ ≤ ENNReal.ofReal M := liminf_le_of_frequently_le' (Frequently.of_forall hGle)

/-- `lower_bound.md`, Proposition 10.3, second half: by the phase law (P4), (5.1) and Lemma 10.2,
`h_k² = π (Im f*_{k+1}(φ))² / |F*(φ)|²` for `ν`-a.e. `(φ, t, η)`. -/
theorem ae_topModeLimit_sq_eq (k : ℕ) :
    ∀ᵐ ω ∂L.ν, topModeLimit L.A k ω ^ 2 =
      π * (tailBoundary L.A.coeff L.A.boundary (k + 1) ω.1).im ^ 2 / ‖L.A.envFb ω.1‖ ^ 2 := by
  filter_upwards [L.phase_law, L.ae_mem_support,
    L.ae_of_ae_angle (ae_restrict_mem measurableSet_Ioo),
    L.ae_of_ae_angle (HardyFn.sin_mul_topAlpha_eq L.A k)] with ω hP hsupp hφ h10
  exact topModeLimit_sq_of_phase L.A k hφ hP hsupp.2 h10

/-- The core of (T3): if `n E_n ≤ M` frequently, then
`∫_0^π ∑_{j ≥ 1} (Im f*_j)² / |F*|² ≤ M`, as a lower Lebesgue integral. -/
theorem lintegral_tsum_topTerm_le {M : ℝ}
    (hM : ∃ᶠ m in atTop, L.size m * topEnergyN (L.nodes m) ≤ M) :
    ∫⁻ φ in Icc 0 π, ∑' j : ℕ, ENNReal.ofReal
      ((tailBoundary L.A.coeff L.A.boundary (j + 1) φ).im ^ 2 / ‖L.A.envFb φ‖ ^ 2) ≤
      ENNReal.ofReal M := by
  set a : ℕ → ℝ → ℝ := fun j φ =>
    (tailBoundary L.A.coeff L.A.boundary (j + 1) φ).im ^ 2 / ‖L.A.envFb φ‖ ^ 2 with ha
  have ha0 : ∀ j φ, 0 ≤ a j φ := fun j φ => by positivity
  have ham : ∀ j, AEMeasurable (fun φ => ENNReal.ofReal (a j φ)) (volume.restrict (Icc 0 π)) :=
    fun j => (aemeasurable_topTerm L.A j).ennreal_ofReal
  rw [lintegral_tsum ham, ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun K => ?_
  rw [← lintegral_finsetSum' _ fun j _ => ham j]
  have hK := L.lintegral_sum_topModeLimit_sq_le K hM
  -- rewrite the left side of `hK` as an integral over angles
  have hae : ∀ᵐ ω ∂L.ν, ENNReal.ofReal (∑ k ∈ Finset.range K, topModeLimit L.A k ω ^ 2) =
      ENNReal.ofReal (π * ∑ k ∈ Finset.range K, a k ω.1) := by
    have := ae_all_iff.mpr fun k => L.ae_topModeLimit_sq_eq k
    filter_upwards [this] with ω hω
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hω k, ha, mul_div_assoc]
  rw [lintegral_congr_ae hae] at hK
  have hmeas : AEMeasurable (fun φ => ENNReal.ofReal (π * ∑ k ∈ Finset.range K, a k φ))
      (L.ν.map Prod.fst) := by
    rw [L.map_fst]
    refine AEMeasurable.smul_measure ?_ _
    refine (AEMeasurable.const_mul ?_ _).ennreal_ofReal
    exact Finset.aemeasurable_fun_sum _ fun k _ => aemeasurable_topTerm L.A k
  rw [← lintegral_map' hmeas measurable_fst.aemeasurable, L.map_fst, lintegral_smul_measure]
    at hK
  have hsplit : ∀ φ, ENNReal.ofReal (π * ∑ k ∈ Finset.range K, a k φ) =
      ENNReal.ofReal π * ∑ k ∈ Finset.range K, ENNReal.ofReal (a k φ) := fun φ => by
    rw [ENNReal.ofReal_mul pi_pos.le, ENNReal.ofReal_sum_of_nonneg fun k _ => ha0 k φ]
  simp_rw [hsplit] at hK
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr pi_pos.le), inv_mul_cancel₀ pi_pos.ne',
    ENNReal.ofReal_one, one_mul] at hK
  exact hK


/-- `lower_bound.md`, Proposition 10.3, (T3): the series in the energy density converges a.e.,
`𝓔 < ∞`, and `liminf n E_n ≥ 𝓔`. It combines the two halves above with the marginal of `ν` and
`n E_n = O(1)`. -/
theorem topEnergy_le :
    IntegrableOn (topDensity L.A.coeff L.A.boundary) (Ioo 0 π) ∧
      (∀ᵐ θ ∂(volume.restrict (Ioo 0 π)),
        Summable fun j : ℕ => (tailBoundary L.A.coeff L.A.boundary (j + 1) θ).im ^ 2) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, L.A.topEnergy - ε ≤ L.size m * topEnergyN (L.nodes m) := by
  set a : ℕ → ℝ → ℝ := fun j φ =>
    (tailBoundary L.A.coeff L.A.boundary (j + 1) φ).im ^ 2 / ‖L.A.envFb φ‖ ^ 2 with ha
  set T : ℝ → ENNReal := fun φ => ∑' j, ENNReal.ofReal (a j φ) with hT
  have hTm : AEMeasurable T (volume.restrict (Ioo 0 π)) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact AEMeasurable.tsum fun j => (aemeasurable_topTerm L.A j).ennreal_ofReal
  have hIcc : (volume.restrict (Ioo 0 π) : Measure ℝ) = volume.restrict (Icc 0 π) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc
  obtain ⟨M, hM⟩ := L.exists_eventually_topEnergyN_le
  have hTM : ∫⁻ φ in Ioo 0 π, T φ ≤ ENNReal.ofReal M := by
    rw [hIcc]; exact L.lintegral_tsum_topTerm_le hM.frequently
  have hTfin : ∫⁻ φ in Ioo 0 π, T φ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hTM
  have hTae : ∀ᵐ φ ∂(volume.restrict (Ioo 0 π)), T φ < ⊤ := ae_lt_top' hTm hTfin
  -- where `T < ∞` the series converges and `topDensity = ∑' a_j = T.toReal`
  have hsum : ∀ᵐ φ ∂(volume.restrict (Ioo 0 π)), Summable fun j => a j φ := by
    filter_upwards [hTae] with φ hφ
    have := ENNReal.summable_toReal hφ.ne
    refine this.congr fun j => ?_
    exact ENNReal.toReal_ofReal (by positivity)
  have hdens : ∀ᵐ φ ∂(volume.restrict (Ioo 0 π)), topDensity L.A.coeff L.A.boundary φ =
    (T φ).toReal := by
    filter_upwards [hsum] with φ hφ
    show _ = (∑' j, ENNReal.ofReal (a j φ)).toReal
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hφ,
      ENNReal.toReal_ofReal (tsum_nonneg fun j => by positivity), topDensity, tsum_div_const]
    rfl
  have hint : IntegrableOn (topDensity L.A.coeff L.A.boundary) (Ioo 0 π) :=
    (integrable_toReal_of_lintegral_ne_top hTm hTfin).congr (hdens.mono fun φ h => h.symm)
  refine ⟨hint, ?_, ?_⟩
  · filter_upwards [hsum, L.ae_envFb_ne_zero] with φ hφ hF
    refine (hφ.mul_right (‖L.A.envFb φ‖ ^ 2)).congr fun j => ?_
    simp only [ha]
    field_simp
  · intro ε hε
    have hE : L.A.topEnergy = (∫⁻ φ in Ioo 0 π, T φ).toReal := by
      rw [HardyFn.topEnergy, intervalIntegral.integral_of_le pi_pos.le,
        integral_Ioc_eq_integral_Ioo, integral_congr_ae hdens, integral_toReal hTm hTae]
    by_contra hcon
    rw [not_eventually] at hcon
    have hfreq : ∃ᶠ m in atTop, L.size m * topEnergyN (L.nodes m) ≤ L.A.topEnergy - ε :=
      hcon.mono fun m hm => (not_le.mp hm).le
    obtain ⟨m, hm⟩ := hcon.exists
    have h0 : 0 ≤ (L.size m : ℝ) * topEnergyN (L.nodes m) :=
      mul_nonneg (Nat.cast_nonneg _) (topEnergyN_nonneg (S.mem _))
    have hpos : 0 ≤ L.A.topEnergy - ε := by linarith [not_le.mp hm]
    have hle := L.lintegral_tsum_topTerm_le hfreq
    rw [← hIcc] at hle
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rw [← hE, ENNReal.toReal_ofReal hpos] at this
    linarith

/-- A function of the angle integrates against `ν` as against `dφ/π`. -/
theorem integral_comp_fst_of_aestronglyMeasurable {G : ℝ → ℝ}
    (hG : AEStronglyMeasurable G (volume.restrict (Icc 0 π))) :
    ∫ ω, G ω.1 ∂L.ν = π⁻¹ * ∫ φ in (0 : ℝ)..π, G φ := by
  rw [← integral_map measurable_fst.aemeasurable (by rw [L.map_fst]; exact hG.smul_measure _),
    L.map_fst, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr pi_pos.le),
    intervalIntegral.integral_of_le pi_pos.le, integral_Icc_eq_integral_Ioc, smul_eq_mul]

theorem tendsto_size : Tendsto L.size atTop atTop :=
  S.mono.tendsto_atTop.comp L.sub_mono.tendsto_atTop

/-- The phase part of (T4): `liminf ∑_i (n λ_n(x_i) - π sin φ_i) ≥ -½ ∫_0^π Re(F*²/|F*|²)`,
from (L1) near the endpoints and (L2) with the phase law in the interior. -/
theorem eventually_sum_christoffel_sub_ge {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m in atTop, -L.A.phaseTerm - δ ≤ ∑ i, (L.size m * christoffel (L.size m) (L.nodes m i) -
      π * Real.sin (nodeAngle (L.nodes m) i)) := by
  have := L.isProbabilityMeasure
  obtain ⟨CL, hCL⟩ := abs_christoffel_sub_le
  have hCL0 : 0 ≤ CL := by
    have := (abs_nonneg _).trans (hCL 1 le_rfl 0 ⟨le_rfl, pi_pos.le⟩)
    simpa using this
  obtain ⟨e, he⟩ : ∃ e, e = min (π / 8) (δ / (5 + 3 * CL)) := ⟨_, rfl⟩
  have he0 : 0 < e := he ▸ lt_min (by positivity) (by positivity)
  have he8 : e ≤ π / 8 := he ▸ min_le_left _ _
  have heδ : (5 + 3 * CL) * e ≤ δ := by
    have : e ≤ δ / (5 + 3 * CL) := he ▸ min_le_right _ _
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  obtain ⟨C2, hC2⟩ := abs_christoffel_sub_second_order_le he0
  have hC20 : 0 ≤ C2 := by
    have := (abs_nonneg _).trans (hC2 1 le_rfl (π / 2) ⟨by linarith, by linarith⟩)
    simpa using this
  set ψ := cutoffPsi e with hψ
  have hψc : Continuous ψ := continuous_cutoffPsi e
  have hψ01 : ∀ φ, ψ φ ∈ Icc (0 : ℝ) 1 := cutoffPsi_mem_Icc e
  -- the two test functions
  set g1 : ℝ × ℝ × ℂ → ℝ := fun ω => 1 - ψ ω.1 with hg1
  set g2 : ℝ × ℝ × ℂ → ℝ := fun ω => ψ ω.1 * (ω.2.2 ^ 2).re / max 1 (‖ω.2.2‖ ^ 2) with hg2
  have hg1c : Continuous g1 := by fun_prop
  have hg2c : Continuous g2 := by
    refine Continuous.div (by fun_prop) (by fun_prop) fun ω => ?_
    exact (zero_lt_one.trans_le (le_max_left _ _)).ne'
  have hg1b : ∀ ω, |g1 ω| ≤ 1 * (1 + |ω.2.1|) := fun ω => by
    have := hψ01 ω.1
    rw [abs_of_nonneg (by simp [hg1]; linarith [this.2])]
    simp only [hg1]
    nlinarith [this.1, abs_nonneg ω.2.1]
  have hg2b : ∀ ω, |g2 ω| ≤ 1 * (1 + |ω.2.1|) := fun ω => by
    have hm : 0 < max 1 (‖ω.2.2‖ ^ 2) := zero_lt_one.trans_le (le_max_left _ _)
    have h1 : |g2 ω| ≤ 1 := by
      simp only [hg2, abs_div, abs_mul, abs_of_pos hm]
      rw [div_le_one hm]
      calc |ψ ω.1| * |(ω.2.2 ^ 2).re| ≤ 1 * ‖ω.2.2 ^ 2‖ := by
            refine mul_le_mul ?_ (Complex.abs_re_le_norm _) (abs_nonneg _) zero_le_one
            rw [abs_of_nonneg (hψ01 _).1]; exact (hψ01 _).2
        _ ≤ max 1 (‖ω.2.2‖ ^ 2) := by rw [one_mul, norm_pow]; exact le_max_right _ _
    nlinarith [abs_nonneg ω.2.1]
  have h1 := L.tendsto_law g1 hg1c ⟨1, hg1b⟩
  have h2 := L.tendsto_law g2 hg2c ⟨1, hg2b⟩
  -- the limits
  have lim1 : ∫ ω, g1 ω ∂L.ν = π⁻¹ * ∫ φ in (0 : ℝ)..π, (1 - ψ φ) :=
    L.integral_comp_fst (g := fun φ => 1 - ψ φ) (by fun_prop)
  have lim2 : ∫ ω, g2 ω ∂L.ν = -(π⁻¹ * ∫ φ in (0 : ℝ)..π, ψ φ * phaseFn L.A φ) := by
    have hae : ∀ᵐ ω ∂L.ν, g2 ω = (fun φ => -(ψ φ * phaseFn L.A φ)) ω.1 := by
      filter_upwards [L.ae_mem_support, L.phase_law_consequences] with ω h1 h2
      simp only [hg2, h1.2, one_pow, max_self, div_one, h2.2, phaseFn, Complex.neg_re, mul_neg]
    rw [integral_congr_ae hae, L.integral_comp_fst_of_aestronglyMeasurable
      (G := fun φ => -(ψ φ * phaseFn L.A φ))
      ((hψc.aestronglyMeasurable.mul (aestronglyMeasurable_phaseFn L.A)).neg),
      intervalIntegral.integral_neg, mul_neg]
  -- the phase term against its cutoff version
  have hphase : -L.A.phaseTerm - 2 * e ≤ -((1 / 2) * ∫ φ in (0 : ℝ)..π, ψ φ * phaseFn L.A φ) := by
    have hi1 := intervalIntegrable_phaseFn_mul L.A (h := fun _ => (1 : ℝ)) continuous_const
    have hi2 := intervalIntegrable_phaseFn_mul L.A hψc
    have hi3 := intervalIntegrable_phaseFn_mul L.A (h := fun φ => 1 - ψ φ) (by fun_prop)
    have hdiff : (∫ φ in (0 : ℝ)..π, phaseFn L.A φ) - ∫ φ in (0 : ℝ)..π, ψ φ * phaseFn L.A φ =
        ∫ φ in (0 : ℝ)..π, (1 - ψ φ) * phaseFn L.A φ := by
      rw [← intervalIntegral.integral_sub (by simpa using hi1) hi2]
      congr 1; ext φ; ring
    have hle : -∫ φ in (0 : ℝ)..π, (1 - ψ φ) ≤ ∫ φ in (0 : ℝ)..π, (1 - ψ φ) * phaseFn L.A φ := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_mono_on pi_pos.le ((by fun_prop : Continuous fun φ =>
        -(1 - ψ φ)).intervalIntegrable _ _) hi3 fun φ _ => ?_
      have h1 := hψ01 φ
      have h2 := (abs_le.mp (abs_phaseFn_le L.A φ)).1
      nlinarith [mul_nonneg (show 0 ≤ 1 - ψ φ by linarith [h1.2])
        (show 0 ≤ 1 + phaseFn L.A φ by linarith)]
    have h4 := integral_one_sub_cutoffPsi_le he0 (by linarith [pi_pos])
    rw [← hψ] at h4
    have : L.A.phaseTerm = (1 / 2) * ∫ φ in (0 : ℝ)..π, phaseFn L.A φ := rfl
    linarith
  -- eventual bounds along the subsequence
  have ev1 : ∀ᶠ m in atTop, ∫ ω, g1 ω ∂empiricalLaw (L.nodes m) ≤ ∫ ω, g1 ω ∂L.ν + e :=
    h1.eventually (Iic_mem_nhds (lt_add_of_pos_right _ he0))
  have ev2 : ∀ᶠ m in atTop, ∫ ω, g2 ω ∂L.ν - e ≤ ∫ ω, g2 ω ∂empiricalLaw (L.nodes m) :=
    h2.eventually (Ici_mem_nhds (sub_lt_self _ he0))
  obtain ⟨N, hN⟩ := exists_nat_gt (C2 / e)
  have ev3 : ∀ᶠ m in atTop, N ≤ L.size m := L.tendsto_size.eventually_ge_atTop N
  filter_upwards [ev1, ev2, ev3] with m hm1 hm2 hm3
  have hn1 : 1 ≤ L.size m := le_trans (by norm_num) (S.two_le _)
  have hn : (0 : ℝ) < L.size m := by exact_mod_cast hn1
  have hx : L.nodes m ∈ nodeSets (L.size m) := S.mem _
  set n := L.size m with hn_def
  set x := L.nodes m with hx_def
  rw [integral_empiricalLaw] at hm1 hm2
  have hCn : C2 / n ≤ e := by
    rw [div_le_iff₀ hn]
    have : C2 / e < n := hN.trans_le (by exact_mod_cast hm3)
    rw [div_lt_iff₀ he0] at this
    linarith
  -- the atoms of the test functions
  have hη : ∀ i, ‖nodePhase x i‖ = 1 := fun i => norm_circlePoint _
  have hg1i : ∀ i, g1 (nodePoint x i) = 1 - ψ (nodeAngle x i) := fun i => rfl
  have hg2i : ∀ i, g2 (nodePoint x i) =
      ψ (nodeAngle x i) * Real.cos (2 * n * nodeAngle x i) := fun i => by
    simp only [hg2, nodePoint, hη i, one_pow, max_self, div_one]
    rw [nodePhase, circlePoint_pow, circlePoint_eq_cos_add_sin]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    simp only [← hn_def]
    ring_nf
  simp only [hg1i] at hm1
  simp only [hg2i] at hm2
  -- the endpoint strips
  have hA : -(CL * ((n : ℝ)⁻¹ * ∑ i, (1 - ψ (nodeAngle x i)))) ≤
      ∑ i, (1 - ψ (nodeAngle x i)) * (n * christoffel n (x i) - π * Real.sin (nodeAngle x i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hb := abs_mul_christoffel_sub_le hCL hn1 hx i
    have := hψ01 (nodeAngle x i)
    have h1ψ : 0 ≤ 1 - ψ (nodeAngle x i) := by linarith [this.2]
    have := neg_abs_le (n * christoffel n (x i) - π * Real.sin (nodeAngle x i))
    have : -(1 - ψ (nodeAngle x i)) * (CL / n) ≤
        (1 - ψ (nodeAngle x i)) * (n * christoffel n (x i) - π * Real.sin (nodeAngle x i)) := by
      nlinarith
    calc -(CL * ((n : ℝ)⁻¹ * (1 - ψ (nodeAngle x i)))) = -(1 - ψ (nodeAngle x i)) * (CL / n) := by
          ring
      _ ≤ _ := this
  -- the interior
  have hB : (π / 2) * ((n : ℝ)⁻¹ * ∑ i, ψ (nodeAngle x i) * Real.cos (2 * n * nodeAngle x i)) -
      C2 / n ≤
        ∑ i, ψ (nodeAngle x i) * (n * christoffel n (x i) - π * Real.sin (nodeAngle x i)) := by
    have hterm : ∀ i, ψ (nodeAngle x i) * (π * Real.cos (2 * n * nodeAngle x i) / (2 * n)) -
        C2 / (n : ℝ) ^ 2 ≤ ψ (nodeAngle x i) * (n * christoffel n (x i) -
          π * Real.sin (nodeAngle x i)) := by
      intro i
      have hψi := hψ01 (nodeAngle x i)
      rcases eq_or_ne (ψ (nodeAngle x i)) 0 with h0 | h0
      · rw [h0]; simp; positivity
      have hmem := mem_Icc_of_cutoffPsi_ne_zero he0 h0
      have hb := hC2 n hn1 _ hmem
      rw [cos_nodeAngle hx] at hb
      have hb' : -(C2 / (n : ℝ) ^ 2) ≤ n * christoffel n (x i) - π * Real.sin (nodeAngle x i) -
          π * Real.cos (2 * n * nodeAngle x i) / (2 * n) := by
        have := (abs_le.mp hb).1
        have e1 : n * christoffel n (x i) - π * Real.sin (nodeAngle x i) -
            π * Real.cos (2 * n * nodeAngle x i) / (2 * n) =
            n * (christoffel n (x i) - π * Real.sin (nodeAngle x i) / n -
              π * Real.cos (2 * n * nodeAngle x i) / (2 * (n : ℝ) ^ 2)) := by
          field_simp
        have e2 : C2 / (n : ℝ) ^ 2 = n * (C2 / (n : ℝ) ^ 3) := by field_simp
        rw [e1, e2, ← mul_neg]
        exact mul_le_mul_of_nonneg_left this hn.le
      have : C2 / (n : ℝ) ^ 2 * ψ (nodeAngle x i) ≤ C2 / (n : ℝ) ^ 2 :=
        mul_le_of_le_one_right (by positivity) hψi.2
      nlinarith [hψi.1]
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum
    have e3 : (n : ℝ) * (C2 / (n : ℝ) ^ 2) = C2 / n := by field_simp
    have e4 : ∑ i, ψ (nodeAngle x i) * (π * Real.cos (2 * n * nodeAngle x i) / (2 * n)) =
        (π / 2) * ((n : ℝ)⁻¹ * ∑ i, ψ (nodeAngle x i) * Real.cos (2 * n * nodeAngle x i)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
    linarith
  have hsplit : ∑ i, (n * christoffel n (x i) - π * Real.sin (nodeAngle x i)) =
      ∑ i, ψ (nodeAngle x i) * (n * christoffel n (x i) - π * Real.sin (nodeAngle x i)) +
        ∑ i, (1 - ψ (nodeAngle x i)) *
          (n * christoffel n (x i) - π * Real.sin (nodeAngle x i)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hsplit]
  -- collect the errors
  have h4 := integral_one_sub_cutoffPsi_le he0 (by linarith [pi_pos])
  rw [← hψ] at h4
  rw [lim1] at hm1
  rw [lim2] at hm2
  have hpi : π⁻¹ * ∫ φ in (0 : ℝ)..π, (1 - ψ φ) ≤ 2 * e := by
    rw [inv_mul_le_iff₀ pi_pos]
    nlinarith [pi_gt_three]
  have hmean1 : (n : ℝ)⁻¹ * ∑ i, (1 - ψ (nodeAngle x i)) ≤ 3 * e := by linarith
  have hCLm : CL * ((n : ℝ)⁻¹ * ∑ i, (1 - ψ (nodeAngle x i))) ≤ CL * (3 * e) :=
    mul_le_mul_of_nonneg_left hmean1 hCL0
  have hpi2 : (π / 2) * (-(π⁻¹ * ∫ φ in (0 : ℝ)..π, ψ φ * phaseFn L.A φ) - e) =
      -((1 / 2) * ∫ φ in (0 : ℝ)..π, ψ φ * phaseFn L.A φ) - (π / 2) * e := by
    field_simp
  have hB' : (π / 2) * (-(π⁻¹ * ∫ φ in (0 : ℝ)..π, ψ φ * phaseFn L.A φ) - e) ≤
      (π / 2) * ((n : ℝ)⁻¹ * ∑ i, ψ (nodeAngle x i) * Real.cos (2 * n * nodeAngle x i)) :=
    mul_le_mul_of_nonneg_left hm2 (by positivity)
  have hpie : (π / 2) * e ≤ 2 * e := by nlinarith [pi_lt_four]
  nlinarith

/-- `lower_bound.md`, Proposition 10.4, (T4):
`limsup n (2 - I) ≤ Δ + ½ ∫_0^π Re(F*²/|F*|²) - 𝓔`, from (10.1), (L1) at the endpoints, (L2) and
the phase law in the interior, Lemma 9.2 and (T3). -/
theorem eventually_le_lowerFunctional {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, L.size m * (2 - lagrangeIntegral (L.nodes m)) ≤ L.A.lowerFunctional + ε := by
  have hS := L.eventually_sum_christoffel_sub_ge (δ := ε / 3) (by positivity)
  have hΔ : ∀ᶠ m in atTop, sineDeficitN (L.nodes m) ≤ L.A.sineDeficit + ε / 3 :=
    L.tendsto_sineDeficitN.2.eventually (Iic_mem_nhds (by linarith))
  have hE := L.topEnergy_le.2.2 (ε / 3) (by positivity)
  filter_upwards [hS, hΔ, hE] with m h1 h2 h3
  have h10 := mul_two_sub_lagrangeIntegral_eq (L.nodes m)
  unfold HardyFn.lowerFunctional
  linarith

/-- The limit envelope of a `LowerLimit` is admissible. -/
theorem admissible : L.A.Admissible where
  coeff_zero := L.coeff_zero
  eval_ne_zero := fun _ hz => L.eval_ne_zero hz
  boundary_ne_zero := L.ae_boundary_ne_zero
  recip := L.exists_recip
  topDensity_summable := L.topEnergy_le.2.1
  topEnergy_integrable := L.topEnergy_le.1
  logModulus_memLp := L.logModulus_memLp
  logModulus_fourier := L.logModulus_fourier
  tendsto_log_dilate := L.tendsto_log_dilate

end LowerLimit

end Erdos1131
