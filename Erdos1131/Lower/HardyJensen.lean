module

public import Mathlib.Analysis.Complex.JensenFormula

/-!
# The Poisson–Jensen inequality on the unit disc

For `f` analytic on a neighborhood of the closed unit disc and `w` in the open disc with
`f(w) ≠ 0`,

    log |f(w)| ≤ (2π)⁻¹ ∫ P(w, ζ) log |f(ζ)|,

the average over the unit circle against the Poisson kernel (`log_norm_le_circleAverage_poisson`).
This is Jensen's formula with Poisson weights. The proof follows Mathlib's proof of Jensen's
formula: the zeros of `f` in the closed disc are split off (`MeromorphicOn.extract_zeros_poles`),
the zero-free factor satisfies the Poisson formula with equality, and each factor `ζ - u` satisfies
the inequality: with equality for `|u| = 1` (`circleAverage_re_herglotzRieszKernel_mul_log`), and
for `|u| < 1` because `log |ζ - u| = log |1 - ū ζ|` on the circle, where `log |1 - ū ζ|` is
harmonic on the closed disc and `|w - u| ≤ |1 - ū w|`.

This file supports `Erdos1131/Lower/Hardy.lean`.
-/

@[expose] public section

open Complex Filter MeromorphicOn Metric Real Set Topology
open scoped ComplexConjugate

namespace Erdos1131

namespace Hardy

/-- `|w - u| ≤ |1 - ū w|` for `|u|, |w| ≤ 1`: the difference of squares is
`(1 - |u|²)(1 - |w|²) ≥ 0`. -/
theorem norm_sub_le_norm_one_sub_conj_mul {u w : ℂ} (hu : ‖u‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖w - u‖ ≤ ‖1 - conj u * w‖ := by
  have hu2 : u.re ^ 2 + u.im ^ 2 ≤ 1 := by
    have := (sq_le_one_iff₀ (norm_nonneg u)).mpr hu
    rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at this
  have hw2 : w.re ^ 2 + w.im ^ 2 ≤ 1 := by
    have := (sq_le_one_iff₀ (norm_nonneg w)).mpr hw
    rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at this
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, Complex.sq_norm,
    Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im]
  nlinarith [mul_nonneg (sub_nonneg.mpr hu2) (sub_nonneg.mpr hw2)]

/-- On the unit circle, `|ζ - u| = |1 - ū ζ|`. -/
theorem norm_sub_eq_norm_one_sub_conj_mul {u ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ‖ζ - u‖ = ‖1 - conj u * ζ‖ := by
  have h1 : conj ζ * ζ = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ]
    norm_num
  calc ‖ζ - u‖ = ‖conj ζ * (ζ - u)‖ := by rw [norm_mul, Complex.norm_conj, hζ, one_mul]
    _ = ‖conj (1 - conj u * ζ)‖ := by
        congr 1
        rw [map_sub, map_one, map_mul, Complex.conj_conj, mul_sub, h1, mul_comm]
    _ = ‖1 - conj u * ζ‖ := Complex.norm_conj _

/-- The Poisson kernel is continuous on the unit circle for `w` in the open disc. -/
theorem continuousOn_poissonKernel_sphere {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ContinuousOn (poissonKernel 0 w) (sphere 0 |1|) := by
  rw [poissonKernel_eq_re_herglotzRieszKernel]
  refine Complex.continuous_re.comp_continuousOn (continuousOn_herglotzRieszKernel_sphere ?_)
  intro hw'
  rw [mem_sphere_zero_iff_norm, abs_one] at hw'
  rw [mem_ball_zero_iff] at hw
  linarith

/-- The Poisson formula for `log |ζ - u|` with `|u| = 1` (Mathlib's
`circleAverage_re_herglotzRieszKernel_mul_log`). -/
theorem circleAverage_poisson_log_norm_sub_of_norm_eq_one {u w : ℂ} (hu : ‖u‖ = 1)
    (hw : w ∈ ball (0 : ℂ) 1) :
    circleAverage (poissonKernel 0 w • fun ζ => Real.log ‖ζ - u‖) 0 1 = Real.log ‖w - u‖ := by
  have h := circleAverage_re_herglotzRieszKernel_mul_log (c := 0) (R := 1) (ρ := u)
    (by rw [mem_sphere_zero_iff_norm, hu]) hw
  rw [← poissonKernel_eq_re_herglotzRieszKernel] at h
  exact h

/-- The Poisson–Jensen inequality for one linear factor: `log |w - u| ≤ P[log |· - u|](w)` for
`|u| ≤ 1`, `|w| < 1` and `u ≠ w`. -/
theorem log_norm_sub_le_circleAverage {u w : ℂ} (hu : u ∈ closedBall (0 : ℂ) 1)
    (hw : w ∈ ball (0 : ℂ) 1) (huw : u ≠ w) :
    Real.log ‖w - u‖ ≤ circleAverage (poissonKernel 0 w • fun ζ => Real.log ‖ζ - u‖) 0 1 := by
  rw [mem_closedBall_zero_iff] at hu
  rcases hu.lt_or_eq with hu1 | hu1
  · have hne : ∀ ζ ∈ closedBall (0 : ℂ) 1, 1 - conj u * ζ ≠ 0 := fun ζ hζ h => by
      have h1 : ‖conj u * ζ‖ < 1 := by
        rw [norm_mul, Complex.norm_conj]
        exact (mul_le_of_le_one_right (norm_nonneg u) (mem_closedBall_zero_iff.mp hζ)).trans_lt hu1
      rw [sub_eq_zero] at h
      rw [← h, norm_one] at h1
      exact lt_irrefl _ h1
    have hh : InnerProductSpace.HarmonicOnNhd (fun ζ => Real.log ‖1 - conj u * ζ‖)
        (closedBall 0 1) := fun ζ hζ =>
      AnalyticAt.harmonicAt_log_norm (by fun_prop) (hne ζ hζ)
    have heq : circleAverage (poissonKernel 0 w • fun ζ => Real.log ‖ζ - u‖) 0 1 =
        Real.log ‖1 - conj u * w‖ := by
      rw [← hh.circleAverage_poissonKernel_smul hw]
      refine circleAverage_congr_sphere fun ζ hζ => ?_
      rw [mem_sphere_zero_iff_norm, abs_one] at hζ
      simp only [Pi.smul_apply', smul_eq_mul]
      rw [norm_sub_eq_norm_one_sub_conj_mul hζ]
    rw [heq]
    exact Real.log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr huw.symm))
      (norm_sub_le_norm_one_sub_conj_mul hu (mem_ball_zero_iff.mp hw).le)
  · exact (circleAverage_poisson_log_norm_sub_of_norm_eq_one hu1 hw).ge

/-- **Poisson–Jensen inequality** on the unit disc: if `f` is analytic on a neighborhood of the
closed unit disc, `|w| < 1` and `f(w) ≠ 0`, then `log |f(w)|` is at most the Poisson average of
`log |f|` over the unit circle. -/
theorem log_norm_le_circleAverage_poisson {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (closedBall 0 1))
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (hfw : f w ≠ 0) :
    Real.log ‖f w‖ ≤ circleAverage (poissonKernel 0 w • fun ζ => Real.log ‖f ζ‖) 0 1 := by
  set CB := closedBall (0 : ℂ) |1| with hCB
  have hCB1 : CB = closedBall 0 1 := by rw [hCB, abs_one]
  rw [← hCB1] at hf
  have hwCB : w ∈ CB := hCB1 ▸ ball_subset_closedBall hw
  have h₁f : MeromorphicOn f CB := hf.meromorphicOn
  have hw0 : meromorphicOrderAt f w ≠ ⊤ := by
    rw [(hf w hwCB).meromorphicOrderAt_eq, (hf w hwCB).analyticOrderAt_eq_zero.mpr hfw]
    simp
  have h₂f : ∀ u : CB, meromorphicOrderAt f u ≠ ⊤ :=
    (h₁f.exists_meromorphicOrderAt_ne_top_iff_forall
      ⟨nonempty_closedBall.mpr (abs_nonneg 1), (convex_closedBall 0 |1|).isPreconnected⟩).mp
      ⟨⟨w, hwCB⟩, hw0⟩
  have h₃f := (divisor f CB).finiteSupport (isCompact_closedBall 0 |1|)
  obtain ⟨g, h₁g, h₂g, h₃g⟩ := h₁f.extract_zeros_poles h₂f h₃f
  have h₄g := MeromorphicOn.extract_zeros_poles_log h₂g h₃g
  set D := divisor f CB with hD
  -- the divisor is nonnegative, vanishes at `w`, and is supported in the closed disc
  have hDnn : ∀ u, 0 ≤ D u := fun u => hf.divisor_nonneg u
  have hDw : D w = 0 := by
    rw [hD, divisor_apply h₁f hwCB, (hf w hwCB).meromorphicOrderAt_eq,
      (hf w hwCB).analyticOrderAt_eq_zero.mpr hfw]
    simp
  have hDsupp : ∀ u, D u ≠ 0 → u ∈ CB := fun u hu => D.supportWithinDomain hu
  -- evaluate the factorization at `w`
  have hAcc : AccPt w (𝓟 CB) := by
    apply accPt_iff_frequently_nhdsNE.mpr
    apply compl_notMem
    apply mem_nhdsWithin.mpr
    refine ⟨ball 0 1, isOpen_ball, hw, fun _ ⟨h, _⟩ => hCB1 ▸ ball_subset_closedBall h⟩
  have heval := MeromorphicOn.log_norm_meromorphicTrailingCoeffAt_extract_zeros_poles h₃f hwCB
    hAcc (h₁f w hwCB) (h₁g w hwCB) (h₂g ⟨w, hwCB⟩) h₃g
  rw [(hf w hwCB).meromorphicTrailingCoeffAt_of_ne_zero hfw] at heval
  -- integrability on the circle
  have hP := continuousOn_poissonKernel_sphere hw
  have hint : ∀ u, CircleIntegrable (poissonKernel 0 w • fun ζ => Real.log ‖ζ - u‖) 0 1 :=
    fun u => (circleIntegrable_log_norm_sub_const 1).continuousOn_smul hP
  have hintg : CircleIntegrable (poissonKernel 0 w • fun ζ => Real.log ‖g ζ‖) 0 1 :=
    ((h₁g.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm).continuousOn_smul
      hP
  have hint' : ∀ u, CircleIntegrable (poissonKernel 0 w • fun ζ => (D u : ℝ) * Real.log ‖ζ - u‖)
      0 1 := fun u => by
    have : CircleIntegrable ((D u : ℝ) • (poissonKernel 0 w • fun ζ => Real.log ‖ζ - u‖)) 0 1 :=
      (hint u).const_smul
    convert this using 1
    ext ζ
    simp only [Pi.smul_apply', Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    ring
  -- replace `log |f|` by the factorization on the circle
  have hcongr : circleAverage (poissonKernel 0 w • fun ζ => Real.log ‖f ζ‖) 0 1 =
      circleAverage (poissonKernel 0 w •
        (∑ u ∈ h₃f.toFinset, fun ζ => (D u : ℝ) * Real.log ‖ζ - u‖) +
          poissonKernel 0 w • fun ζ => Real.log ‖g ζ‖) 0 1 := by
    refine circleAverage_congr_codiscreteWithin ?_ one_ne_zero
    have h₅ := codiscreteWithin_mono sphere_subset_closedBall h₄g
    filter_upwards [h₅] with ζ hζ
    simp only [Pi.smul_apply', Pi.add_apply, smul_eq_mul] at hζ ⊢
    rw [hζ, mul_add]
    congr 2
    rw [finsum_eq_sum_of_support_subset _ (s := h₃f.toFinset) fun u hu => by
      rw [Set.Finite.coe_toFinset]
      by_contra h0
      exact hu (by ext x; simp [show D u = 0 by simpa using h0])]
  rw [hcongr, circleAverage_add, Finset.smul_sum, circleAverage_sum, heval]
  · rw [finsum_eq_sum_of_support_subset _ (s := h₃f.toFinset) fun u hu => by
      rw [Set.Finite.coe_toFinset]
      by_contra h0
      exact hu (by simp [show D u = 0 by simpa using h0])]
    gcongr with u hu
    · rw [show (poissonKernel 0 w • fun ζ => (D u : ℝ) * Real.log ‖ζ - u‖) =
        (D u : ℝ) • (poissonKernel 0 w • fun ζ => Real.log ‖ζ - u‖) by
          ext ζ
          simp only [Pi.smul_apply', Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
          ring, circleAverage_smul, smul_eq_mul]
      have hu' : D u ≠ 0 := (Set.Finite.mem_toFinset h₃f).mp hu
      exact mul_le_mul_of_nonneg_left
        (log_norm_sub_le_circleAverage (hCB1 ▸ hDsupp u hu') hw fun h => hu' (h ▸ hDw))
        (by exact_mod_cast hDnn u)
    · exact (InnerProductSpace.HarmonicOnNhd.circleAverage_poissonKernel_smul
        (fun x hx => (h₁g x (hCB1 ▸ hx)).harmonicAt_log_norm (h₂g ⟨x, hCB1 ▸ hx⟩)) hw).ge
  all_goals first
    | exact hintg
    | exact fun u _ => hint' u
    | (rw [Finset.smul_sum]; exact CircleIntegrable.sum _ fun u _ => hint' u)

end Hardy

end Erdos1131
