module

public import Erdos1131.Lower.Envelope
public import Erdos1131.Lower.NodeData
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Compactness: the limit envelope and the limit law (lower bound, §§5.3–5.4)

Along a `NodeSeq` (hypothesis (H)), the envelopes `A_n` are bounded in `H²` (Lemma 5.1 and
`‖A_n‖² = (8/π)‖W_n‖²`) and the empirical laws `ν_n` of `(φ_i, t_i, η_i)` have bounded second
moment in `t`. A `LowerLimit` records a subsequence along which the Taylor coefficients of `A_n`
converge to those of a limit `A ∈ H²`, and `ν_n` converges to a probability measure `ν` against
continuous test functions of linear growth in `t` (Lemma 5.3). From then on all limits are along
that subsequence.

The lemmas give the existence of a `LowerLimit` (Lemmas 5.2(1) and 5.3) and the properties of
the limit used later: locally uniform convergence `F_n → F`, `F(0) = 1`, `F` zero-free, `A* ≠ 0`
a.e., the modulated weak limit of Lemma 5.2(4), and the marginal, support and moment of `ν`.

The law is extracted with Mathlib's Prokhorov theorem; test functions of linear growth are cut off
in `t`, with tails bounded by the second moment. The modulated weak limit pairs the boundary values
`A_n(e^{iθ})` with a fixed `G ∈ L²` through Fourier coefficients: termwise for the absolutely
convergent `A_n`, through the `L²` convergence of partial sums for `A*`, and weak convergence in
`ℓ²` with Bessel's inequality for `G`.
-/

@[expose] public section

open Filter Finset MeasureTheory Polynomial Real Set Topology ComplexConjugate

namespace Erdos1131

open NodeData

/-- A subsequence of a `NodeSeq` along which the envelope coefficients converge to those of a
limit `A ∈ H²` and the empirical laws converge to a probability measure `ν` on `ℝ × ℝ × ℂ`
(points `(φ, t, η)`) against continuous test functions with `|g| ≤ C (1 + |t|)`
(`lower_bound.md`, Lemmas 5.2 and 5.3). -/
structure LowerLimit (S : NodeSeq) where
  /-- The subsequence. -/
  sub : ℕ → ℕ
  sub_mono : StrictMono sub
  /-- The limit envelope `A`. -/
  A : HardyFn
  /-- The limit law `ν` of `(φ, t, η)`. -/
  ν : Measure (ℝ × ℝ × ℂ)
  isProbabilityMeasure : IsProbabilityMeasure ν
  tendsto_coeff : ∀ j, Tendsto (fun k => envelopeCoeff (S.x (sub k)) j) atTop (𝓝 (A.coeff j))
  tendsto_law : ∀ g : ℝ × ℝ × ℂ → ℝ, Continuous g → (∃ C, ∀ ω, |g ω| ≤ C * (1 + |ω.2.1|)) →
    Tendsto (fun k => ∫ ω, g ω ∂(empiricalLaw (S.x (sub k)))) atTop (𝓝 (∫ ω, g ω ∂ν))

namespace LowerLimit

variable {S : NodeSeq} (L : LowerLimit S)

/-- The size `n` of the `k`-th node set along the subsequence. -/
def size (k : ℕ) : ℕ :=
  S.n (L.sub k)

/-- The `k`-th node set along the subsequence. -/
def nodes (k : ℕ) : Fin (L.size k) → ℝ :=
  S.x (L.sub k)

end LowerLimit

namespace Extraction

/-! ### Prokhorov's theorem with test functions of linear growth -/

/-- A second moment bound passes to a limit along the truncations `min(t², R)`. -/
theorem integral_sq_le_of_truncations {ν : Measure (ℝ × ℝ × ℂ)} [IsProbabilityMeasure ν]
    {C : ℝ} (h : ∀ R : ℕ, ∫ ω, min (ω.2.1 ^ 2) (R : ℝ) ∂ν ≤ C) :
    Integrable (fun ω => ω.2.1 ^ 2) ν ∧ ∫ ω, ω.2.1 ^ 2 ∂ν ≤ C := by
  have hint : ∀ R : ℕ, Integrable (fun ω : ℝ × ℝ × ℂ => min (ω.2.1 ^ 2) (R : ℝ)) ν := by
    intro R
    refine Integrable.mono' (integrable_const (R : ℝ)) (by fun_prop)
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) (Nat.cast_nonneg R))]
    exact min_le_right _ _
  have hC : 0 ≤ C := (integral_nonneg fun ω => le_min (sq_nonneg _) (Nat.cast_nonneg 0)).trans
    (h 0)
  have hsup : ∫⁻ ω, ENNReal.ofReal (ω.2.1 ^ 2) ∂ν =
      ⨆ R : ℕ, ∫⁻ ω, ENNReal.ofReal (min (ω.2.1 ^ 2) (R : ℝ)) ∂ν := by
    rw [← lintegral_iSup (f := fun (R : ℕ) (ω : ℝ × ℝ × ℂ) =>
        ENNReal.ofReal (min (ω.2.1 ^ 2) (R : ℝ)))
      (fun R => ENNReal.measurable_ofReal.comp (Continuous.measurable (by fun_prop)))
      (fun R R' hRR' ω =>
      ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.2 hRR')))]
    congr 1
    funext ω
    refine le_antisymm ?_ (iSup_le fun R => ENNReal.ofReal_le_ofReal (min_le_left _ _))
    refine le_iSup_of_le ⌈ω.2.1 ^ 2⌉₊ ?_
    rw [min_eq_left (Nat.le_ceil _)]
  have hle : ∫⁻ ω, ENNReal.ofReal (ω.2.1 ^ 2) ∂ν ≤ ENNReal.ofReal C := by
    rw [hsup]
    refine iSup_le fun R => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hint R)
      (Eventually.of_forall fun ω => le_min (sq_nonneg _) (Nat.cast_nonneg R))]
    exact ENNReal.ofReal_le_ofReal (h R)
  have hI : Integrable (fun ω : ℝ × ℝ × ℂ => ω.2.1 ^ 2) ν := by
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω => sq_nonneg _)]
    exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
  refine ⟨hI, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => sq_nonneg _)
    (by fun_prop)]
  exact ENNReal.toReal_le_of_le_ofReal hC hle

/-- The cutoff `χ_R(t) = max(0, min(1, R + 1 - |t|))`, equal to `1` for `|t| ≤ R` and `0` for
`|t| ≥ R + 1`. -/
noncomputable def lawCutoff (R t : ℝ) : ℝ :=
  max 0 (min 1 (R + 1 - |t|))

/-- The cutoff `χ_R` is continuous. -/
theorem continuous_lawCutoff (R : ℝ) : Continuous (lawCutoff R) := by
  unfold lawCutoff; fun_prop

/-- The cutoff takes values in `[0, 1]`. -/
theorem lawCutoff_mem_Icc (R t : ℝ) : lawCutoff R t ∈ Set.Icc 0 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- The tail estimate `|∫ g - ∫ g χ_R| ≤ 2 C' C / R` for `|g| ≤ C' (1 + |t|)` and `∫ t² ≤ C`. -/
theorem abs_integral_sub_integral_mul_lawCutoff_le {μ : Measure (ℝ × ℝ × ℂ)}
    [IsProbabilityMeasure μ] {C C' R : ℝ} (hR : 1 ≤ R)
    (hmom : Integrable (fun ω => ω.2.1 ^ 2) μ ∧ ∫ ω, ω.2.1 ^ 2 ∂μ ≤ C)
    {g : ℝ × ℝ × ℂ → ℝ} (hg : Continuous g) (hC' : 0 ≤ C')
    (hgb : ∀ ω, |g ω| ≤ C' * (1 + |ω.2.1|)) :
    |∫ ω, g ω ∂μ - ∫ ω, g ω * lawCutoff R ω.2.1 ∂μ| ≤ 2 * C' * C / R := by
  have hR0 : 0 < R := by linarith
  have hpt : ∀ ω : ℝ × ℝ × ℂ, |g ω - g ω * lawCutoff R ω.2.1| ≤ 2 * C' / R * ω.2.1 ^ 2 := by
    intro ω
    have hχ := lawCutoff_mem_Icc R ω.2.1
    rw [show g ω - g ω * lawCutoff R ω.2.1 = g ω * (1 - lawCutoff R ω.2.1) by ring, abs_mul,
      abs_of_nonneg (by linarith [hχ.2] : 0 ≤ 1 - lawCutoff R ω.2.1)]
    by_cases ht : |ω.2.1| ≤ R
    · have : lawCutoff R ω.2.1 = 1 := by
        unfold lawCutoff
        rw [min_eq_left (by linarith), max_eq_right zero_le_one]
      rw [this, sub_self, mul_zero]
      positivity
    · push Not at ht
      have h1 : 1 + |ω.2.1| ≤ 2 * ω.2.1 ^ 2 / R := by
        rw [le_div_iff₀ hR0, ← sq_abs]
        nlinarith
      calc |g ω| * (1 - lawCutoff R ω.2.1) ≤ |g ω| * 1 := by
            gcongr; linarith [hχ.1]
        _ ≤ C' * (1 + |ω.2.1|) := by rw [mul_one]; exact hgb ω
        _ ≤ C' * (2 * ω.2.1 ^ 2 / R) := by gcongr
        _ = 2 * C' / R * ω.2.1 ^ 2 := by ring
  have hgi : Integrable g μ := by
    refine Integrable.mono' ((integrable_const (2 * C')).add (hmom.1.const_mul C'))
      hg.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    refine (hgb ω).trans ?_
    have : |ω.2.1| ≤ 1 + ω.2.1 ^ 2 := by nlinarith [abs_nonneg ω.2.1, sq_abs ω.2.1]
    simp only [Pi.add_apply]
    nlinarith
  have hgχ : Integrable (fun ω => g ω * lawCutoff R ω.2.1) μ := by
    refine hgi.mono (hg.mul ((continuous_lawCutoff R).comp
      (continuous_fst.comp continuous_snd))).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    have hχ := lawCutoff_mem_Icc R ω.2.1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hχ.1]
    exact mul_le_of_le_one_right (abs_nonneg _) hχ.2
  rw [← integral_sub hgi hgχ]
  calc |∫ ω, (g ω - g ω * lawCutoff R ω.2.1) ∂μ|
      ≤ ∫ ω, |g ω - g ω * lawCutoff R ω.2.1| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ ω, 2 * C' / R * ω.2.1 ^ 2 ∂μ :=
        integral_mono (hgi.sub hgχ).abs (hmom.1.const_mul _) hpt
    _ = 2 * C' / R * ∫ ω, ω.2.1 ^ 2 ∂μ := integral_const_mul _ _
    _ ≤ 2 * C' / R * C := by gcongr; exact hmom.2
    _ = 2 * C' * C / R := by ring

end Extraction

open Extraction

/-- Prokhorov's theorem in the form of `lower_bound.md`, Lemma 5.3: probability measures on
`ℝ × ℝ × ℂ` supported in `[0, π] × ℝ × S¹` with `∫ t² ≤ C` have a subsequence converging to a
probability measure `ν` against continuous test functions of linear growth in `t`
([E2]: tightness, Prokhorov, uniform integrability). -/
theorem exists_subseq_tendsto_law {μ : ℕ → Measure (ℝ × ℝ × ℂ)} {C : ℝ}
    (hμ : ∀ k, IsProbabilityMeasure (μ k))
    (hsupp : ∀ k, ∀ᵐ ω ∂(μ k), ω.1 ∈ Icc 0 π ∧ ‖ω.2.2‖ = 1)
    (hmom : ∀ k, Integrable (fun ω => ω.2.1 ^ 2) (μ k) ∧ ∫ ω, ω.2.1 ^ 2 ∂(μ k) ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ν : Measure (ℝ × ℝ × ℂ), IsProbabilityMeasure ν ∧
      ∀ g : ℝ × ℝ × ℂ → ℝ, Continuous g → (∃ C', ∀ ω, |g ω| ≤ C' * (1 + |ω.2.1|)) →
        Tendsto (fun k => ∫ ω, g ω ∂(μ (φ k))) atTop (𝓝 (∫ ω, g ω ∂ν)) := by
  have hC : 0 ≤ C := (integral_nonneg fun ω => sq_nonneg ω.2.1).trans (hmom 0).2
  set P : ℕ → ProbabilityMeasure (ℝ × ℝ × ℂ) := fun k => ⟨μ k, hμ k⟩ with hP_def
  -- tightness, from the support and Markov's inequality in `t`
  have htight : IsTightMeasureSet
      {((ρ : ProbabilityMeasure (ℝ × ℝ × ℂ)) : Measure (ℝ × ℝ × ℂ)) | ρ ∈ range P} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    have hlim : Tendsto (fun R : ℝ => ENNReal.ofReal (C / R ^ 2)) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal ?_
      exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
    obtain ⟨R, hRε, hR1⟩ := ((hlim.eventually (gt_mem_nhds hε)).and
      (eventually_ge_atTop 1)).exists
    refine ⟨Icc 0 π ×ˢ (Icc (-R) R ×ˢ Metric.closedBall 0 1),
      isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall 0 1)), ?_⟩
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    have hsub : (Icc 0 π ×ˢ (Icc (-R) R ×ˢ Metric.closedBall (0 : ℂ) 1))ᶜ ⊆
        {ω : ℝ × ℝ × ℂ | ¬(ω.1 ∈ Icc 0 π ∧ ‖ω.2.2‖ = 1)} ∪ {ω : ℝ × ℝ × ℂ | R ^ 2 ≤ ω.2.1 ^ 2} := by
      intro ω hω
      by_contra hc
      simp only [mem_union, mem_ofPred_eq, not_or, not_not, not_le] at hc
      apply hω
      refine ⟨hc.1.1, ⟨?_, ?_⟩⟩
      · have := abs_lt.mp (abs_lt_of_sq_lt_sq hc.2 (by linarith))
        exact ⟨this.1.le, this.2.le⟩
      · rw [Metric.mem_closedBall, dist_zero_right, hc.1.2]
    have := hμ k
    have hbad : μ k {ω : ℝ × ℝ × ℂ | ¬(ω.1 ∈ Icc 0 π ∧ ‖ω.2.2‖ = 1)} = 0 := ae_iff.mp (hsupp k)
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun ω : ℝ × ℝ × ℂ => sq_nonneg ω.2.1) (hmom k).1 (R ^ 2)
    have hR2 : 0 < R ^ 2 := by positivity
    have hreal : (μ k).real {ω : ℝ × ℝ × ℂ | R ^ 2 ≤ ω.2.1 ^ 2} ≤ C / R ^ 2 := by
      rw [le_div_iff₀ hR2, mul_comm]
      exact hmarkov.trans (hmom k).2
    calc (μ k) (Icc 0 π ×ˢ (Icc (-R) R ×ˢ Metric.closedBall (0 : ℂ) 1))ᶜ
        ≤ μ k ({ω : ℝ × ℝ × ℂ | ¬(ω.1 ∈ Icc 0 π ∧ ‖ω.2.2‖ = 1)} ∪
            {ω : ℝ × ℝ × ℂ | R ^ 2 ≤ ω.2.1 ^ 2}) := measure_mono hsub
      _ ≤ μ k {ω : ℝ × ℝ × ℂ | ¬(ω.1 ∈ Icc 0 π ∧ ‖ω.2.2‖ = 1)} +
            μ k {ω : ℝ × ℝ × ℂ | R ^ 2 ≤ ω.2.1 ^ 2} := measure_union_le _ _
      _ = ENNReal.ofReal ((μ k).real {ω : ℝ × ℝ × ℂ | R ^ 2 ≤ ω.2.1 ^ 2}) := by
          rw [hbad, zero_add, ofReal_measureReal]
      _ ≤ ENNReal.ofReal (C / R ^ 2) := ENNReal.ofReal_le_ofReal hreal
      _ ≤ ε := hRε.le
  -- Prokhorov: a subsequence converges weakly
  obtain ⟨ν, -, φ, hφ, hconv⟩ := (isCompact_closure_of_isTightMeasureSet htight).tendsto_subseq
    (fun k => subset_closure ⟨k, rfl⟩)
  have hbc : ∀ f : BoundedContinuousFunction (ℝ × ℝ × ℂ) ℝ,
      Tendsto (fun k => ∫ ω, f ω ∂(μ (φ k))) atTop
        (𝓝 (∫ ω, f ω ∂(ν : Measure (ℝ × ℝ × ℂ)))) :=
    fun f => ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hconv f
  -- the second moment of the limit
  have hνmom : Integrable (fun ω => ω.2.1 ^ 2) (ν : Measure (ℝ × ℝ × ℂ)) ∧
      ∫ ω, ω.2.1 ^ 2 ∂(ν : Measure (ℝ × ℝ × ℂ)) ≤ C := by
    refine integral_sq_le_of_truncations fun R => ?_
    have hf : Tendsto (fun k => ∫ ω, min (ω.2.1 ^ 2) (R : ℝ) ∂(μ (φ k))) atTop
        (𝓝 (∫ ω, min (ω.2.1 ^ 2) (R : ℝ) ∂(ν : Measure (ℝ × ℝ × ℂ)))) :=
      hbc (BoundedContinuousFunction.ofNormedAddCommGroup
        (fun ω : ℝ × ℝ × ℂ => min (ω.2.1 ^ 2) (R : ℝ)) (by fun_prop) R fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) (Nat.cast_nonneg R))]
          exact min_le_right _ _)
    refine le_of_tendsto hf (Eventually.of_forall fun k => ?_)
    have := hμ (φ k)
    refine (integral_mono_of_nonneg (Eventually.of_forall fun ω =>
      le_min (sq_nonneg _) (Nat.cast_nonneg R)) (hmom (φ k)).1
      (Eventually.of_forall fun ω => min_le_left _ _)).trans (hmom (φ k)).2
  refine ⟨φ, hφ, ν, inferInstance, fun g hg ⟨C', hgb⟩ => ?_⟩
  have hC' : 0 ≤ C' := by
    have := (abs_nonneg (g 0)).trans (hgb 0)
    simp only [Prod.snd_zero, Prod.fst_zero, abs_zero, add_zero, mul_one] at this
    exact this
  rw [Metric.tendsto_atTop]
  intro ε hε
  set R : ℝ := max 1 (6 * C' * C / ε + 1) with hR_def
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRε : 2 * C' * C / R < ε / 3 := by
    rw [div_lt_iff₀ (by linarith)]
    have : 6 * C' * C / ε < R := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    rw [div_lt_iff₀ hε] at this
    linarith
  -- the truncated test function is bounded and continuous
  have hχb : ∀ ω : ℝ × ℝ × ℂ, ‖g ω * lawCutoff R ω.2.1‖ ≤ C' * (2 + R) := by
    intro ω
    have hχ := lawCutoff_mem_Icc R ω.2.1
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hχ.1]
    by_cases ht : |ω.2.1| ≤ R + 1
    · calc |g ω| * lawCutoff R ω.2.1 ≤ C' * (1 + |ω.2.1|) * 1 :=
            mul_le_mul (hgb ω) hχ.2 hχ.1 (by positivity)
        _ ≤ C' * (2 + R) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left (by linarith) hC'
    · have : lawCutoff R ω.2.1 = 0 := by
        unfold lawCutoff
        rw [max_eq_left (min_le_of_right_le (by linarith))]
      rw [this, mul_zero]
      positivity
  have hcut : Tendsto (fun k => ∫ ω, g ω * lawCutoff R ω.2.1 ∂(μ (φ k))) atTop
      (𝓝 (∫ ω, g ω * lawCutoff R ω.2.1 ∂(ν : Measure (ℝ × ℝ × ℂ)))) :=
    hbc (BoundedContinuousFunction.ofNormedAddCommGroup
      (fun ω : ℝ × ℝ × ℂ => g ω * lawCutoff R ω.2.1)
      (hg.mul ((continuous_lawCutoff R).comp (continuous_fst.comp continuous_snd)))
      (C' * (2 + R)) hχb)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hcut (ε / 3) (by positivity)
  refine ⟨N, fun k hk => ?_⟩
  have := hμ (φ k)
  have h1 := abs_integral_sub_integral_mul_lawCutoff_le hR1 (hmom (φ k)) hg hC' hgb
  have h2 := abs_integral_sub_integral_mul_lawCutoff_le hR1 hνmom hg hC' hgb
  have h3 := hN k hk
  rw [Real.dist_eq] at h3 ⊢
  calc |∫ ω, g ω ∂μ (φ k) - ∫ ω, g ω ∂(ν : Measure (ℝ × ℝ × ℂ))|
      ≤ |∫ ω, g ω ∂μ (φ k) - ∫ ω, g ω * lawCutoff R ω.2.1 ∂μ (φ k)| +
          |∫ ω, g ω * lawCutoff R ω.2.1 ∂μ (φ k) -
            ∫ ω, g ω * lawCutoff R ω.2.1 ∂(ν : Measure (ℝ × ℝ × ℂ))| +
          |∫ ω, g ω ∂(ν : Measure (ℝ × ℝ × ℂ)) -
            ∫ ω, g ω * lawCutoff R ω.2.1 ∂(ν : Measure (ℝ × ℝ × ℂ))| := by
        rw [abs_sub_comm (∫ ω, g ω ∂(ν : Measure (ℝ × ℝ × ℂ)))]
        have t1 := abs_sub_le (∫ ω, g ω ∂μ (φ k)) (∫ ω, g ω * lawCutoff R ω.2.1 ∂μ (φ k))
          (∫ ω, g ω ∂(ν : Measure (ℝ × ℝ × ℂ)))
        have t2 := abs_sub_le (∫ ω, g ω * lawCutoff R ω.2.1 ∂μ (φ k))
          (∫ ω, g ω * lawCutoff R ω.2.1 ∂(ν : Measure (ℝ × ℝ × ℂ)))
          (∫ ω, g ω ∂(ν : Measure (ℝ × ℝ × ℂ)))
        linarith
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- The empirical law of a node set of size `n ≥ 1` is a probability measure supported in
`[0, π] × ℝ × S¹`, with `∫ t² dν_n = n⁻¹ ∑ t_i²`. -/
theorem empiricalLaw_facts {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    IsProbabilityMeasure (empiricalLaw x) ∧
      (∀ᵐ ω ∂(empiricalLaw x), ω.1 ∈ Icc 0 π ∧ ‖ω.2.2‖ = 1) ∧
      Integrable (fun ω => ω.2.1 ^ 2) (empiricalLaw x) ∧
      ∫ ω, ω.2.1 ^ 2 ∂(empiricalLaw x) = (n : ℝ)⁻¹ * ∑ i, scaledWeight x i ^ 2 := by
  have hn0 : (n : ENNReal) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  refine ⟨⟨?_⟩, ?_, ?_, ?_⟩
  · simp [empiricalLaw, Measure.coe_finsetSum, ENNReal.inv_mul_cancel hn0]
  · rw [ae_iff]
    simp only [empiricalLaw, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
      Measure.dirac_apply, smul_eq_mul]
    convert mul_zero _
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Set.indicator_of_notMem]
    simp only [Set.mem_ofPred_eq, not_not, nodePoint, nodePhase, circlePoint, nodeAngle]
    refine ⟨⟨arccos_nonneg _, arccos_le_pi _⟩, ?_⟩
    exact Complex.norm_exp_ofReal_mul_I _
  · exact (integrable_finsetSum_measure.2 fun i _ => integrable_dirac enorm_lt_top).smul_measure
      (ENNReal.inv_ne_top.2 hn0)
  · rw [empiricalLaw, integral_smul_measure, integral_finsetSum_measure
      fun i _ => integrable_dirac enorm_lt_top]
    simp [nodePoint, ENNReal.toReal_inv]

namespace Extraction

/-- Integrals against the empirical law are node averages. -/
theorem integral_empiricalLaw {n : ℕ} (x : Fin n → ℝ) (f : ℝ × ℝ × ℂ → ℝ) :
    ∫ ω, f ω ∂(empiricalLaw x) = (n : ℝ)⁻¹ * ∑ i, f (nodePoint x i) := by
  rw [empiricalLaw, integral_smul_measure, integral_finsetSum_measure
    fun i _ => integrable_dirac enorm_lt_top]
  simp [ENNReal.toReal_inv]

end Extraction

open Extraction

/-- `lower_bound.md`, Lemmas 5.2(1) and 5.3: every `NodeSeq` has a `LowerLimit`. It combines
`exists_subseq_tendsto_coeff` (with the bound `‖A_n‖² ≤ 8 C₂/π`), `HardyFn.exists_of_summable`,
`exists_subseq_tendsto_law` and `empiricalLaw_facts`. -/
theorem NodeSeq.nonempty_lowerLimit (S : NodeSeq) : Nonempty (LowerLimit S) := by
  -- the envelope coefficients are bounded in `ℓ²`
  have hc : ∀ k, Summable (fun j => envelopeCoeff (S.x k) j ^ 2) ∧
      ∑' j, envelopeCoeff (S.x k) j ^ 2 ≤ 8 / π * 51216 := by
    intro k
    have hs := hasSum_envelopeCoeff_sq (by linarith [S.two_le k]) (S.mem k)
    refine ⟨hs.summable, ?_⟩
    rw [hs.tsum_eq]
    exact mul_le_mul_of_nonneg_left (integral_nodeW_sq_le (S.two_le k) (S.mem k) (S.le_two k))
      (by positivity)
  obtain ⟨φ₁, hφ₁, a, ha, -, hlim⟩ := exists_subseq_tendsto_coeff hc
  obtain ⟨A, hA⟩ := HardyFn.exists_of_summable ha
  -- the empirical laws along the first subsequence
  have hfacts : ∀ k, IsProbabilityMeasure (empiricalLaw (S.x (φ₁ k))) ∧
      (∀ᵐ ω ∂(empiricalLaw (S.x (φ₁ k))), ω.1 ∈ Icc 0 π ∧ ‖ω.2.2‖ = 1) ∧
      Integrable (fun ω => ω.2.1 ^ 2) (empiricalLaw (S.x (φ₁ k))) ∧
      ∫ ω, ω.2.1 ^ 2 ∂(empiricalLaw (S.x (φ₁ k))) ≤ 25608 := by
    intro k
    obtain ⟨h1, h2, h3, h4⟩ := empiricalLaw_facts (by linarith [S.two_le (φ₁ k)]) (S.x (φ₁ k))
    exact ⟨h1, h2, h3, h4 ▸ (mean_sq_scaledWeight_bounds (S.two_le _) (S.mem _) (S.le_two _)).2⟩
  obtain ⟨φ₂, hφ₂, ν, hν, hlaw⟩ := exists_subseq_tendsto_law (fun k => (hfacts k).1)
    (fun k => (hfacts k).2.1) (fun k => (hfacts k).2.2)
  exact ⟨{
    sub := φ₁ ∘ φ₂
    sub_mono := hφ₁.comp hφ₂
    A := A
    ν := ν
    isProbabilityMeasure := hν
    tendsto_coeff := fun j => by
      rw [hA]
      exact (hlim j).comp hφ₂.tendsto_atTop
    tendsto_law := hlaw }⟩

namespace Extraction

/-! ### The binomial series and the envelope on the disc -/

/-- `A(0) = a_0`. -/
theorem hardyFn_eval_zero (A : HardyFn) : A.eval 0 = A.coeff 0 := by
  rw [HardyFn.eval, tsum_eq_single 0 fun k hk => by simp [zero_pow hk]]
  simp

/-- `(1 - 0²)^{1/2} = 1`. -/
theorem sqrtOneSubSq_zero : sqrtOneSubSq 0 = 1 := by
  simp [sqrtOneSubSq]

/-- `(1 - z²)^{1/2}` is continuous on the disc, where `Re(1 - z²) > 0`. -/
theorem continuousOn_sqrtOneSubSq : ContinuousOn sqrtOneSubSq (Metric.ball 0 1) := by
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  exact (continuousAt_one_sub_sq_cpow_half hz.le).continuousWithinAt

/-- `(1 - z²)^{1/2} ≠ 0` on the disc. -/
theorem sqrtOneSubSq_ne_zero {z : ℂ} (hz : ‖z‖ < 1) : sqrtOneSubSq z ≠ 0 := by
  rw [sqrtOneSubSq, Ne, Complex.cpow_eq_zero_iff]
  rintro ⟨h, -⟩
  have : ‖z ^ 2‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
  rw [norm_pow] at this
  nlinarith [norm_nonneg z]

/-- `|(1 - e^{2iθ})^{1/2}|² = 2 |sin θ|`. -/
theorem norm_sqrtOneSubSq_circlePoint_sq (θ : ℝ) :
    ‖sqrtOneSubSq (circlePoint θ)‖ ^ 2 = 2 * |sin θ| := by
  rw [sqrtOneSubSq, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_cpow_real, norm_one_sub_circlePoint_sq, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity)]
  norm_num

/-! ### Weak convergence of the boundary values (Lemma 5.2(4)) -/

/-- `(e^{iθ})^j = e^{ijθ}`. -/
theorem circlePoint_pow (θ : ℝ) (j : ℕ) :
    circlePoint θ ^ j = Complex.exp (((j * θ : ℝ) : ℂ) * Complex.I) := by
  rw [circlePoint, ← Complex.exp_nat_mul]; push_cast; ring_nf

/-- `conj(e^{iθ}) = e^{-iθ}`. -/
theorem conj_circlePoint (θ : ℝ) : conj (circlePoint θ) = circlePoint (-θ) := by
  rw [circlePoint, circlePoint, ← Complex.exp_conj]
  simp [Complex.conj_ofReal]

/-- `∫_{-π}^{π} e^{imθ} dθ = 2π` for `m = 0` and `0` otherwise. -/
theorem integral_circlePoint_int_mul (m : ℤ) :
    ∫ θ in (-π)..π, circlePoint (m * θ) = if m = 0 then 2 * π else 0 := by
  have hcs : ∀ θ : ℝ, circlePoint (m * θ) = ((cos (m * θ) : ℝ) : ℂ) +
      ((sin (m * θ) : ℝ) : ℂ) * Complex.I := by
    intro θ
    rw [circlePoint, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp_rw [hcs]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
    integral_cos_int_mul_neg_pi_pi]
  have hsin : ∫ θ in (-π)..π, sin (m * θ) = 0 := by
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
      rw [intervalIntegral.integral_comp_mul_left (fun θ => sin θ) hm', integral_sin, mul_neg,
        cos_neg]
      simp
  rw [hsin]
  split_ifs <;> simp

/-- Orthogonality: `∫_{-π}^{π} |∑_{j<K} c_j e^{ijθ}|² = 2π ∑_{j<K} |c_j|²`. -/
theorem integral_norm_sum_mul_circlePoint_pow_sq (c : ℕ → ℂ) (K : ℕ) :
    ∫ θ in (-π)..π, ‖∑ j ∈ range K, c j * circlePoint θ ^ j‖ ^ 2 =
      2 * π * ∑ j ∈ range K, ‖c j‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have hpt : ∀ θ : ℝ, ((‖∑ j ∈ range K, c j * circlePoint θ ^ j‖ ^ 2 : ℝ) : ℂ) =
      ∑ j ∈ range K, ∑ l ∈ range K,
        c j * conj (c l) * circlePoint ((((j : ℤ) - l : ℤ) : ℝ) * θ) := by
    intro θ
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, map_pow, conj_circlePoint, circlePoint_pow, circlePoint_pow, circlePoint]
    rw [show (((j : ℤ) - l : ℤ) : ℝ) * θ = j * θ + l * -θ by push_cast; ring]
    push_cast
    rw [show ((j : ℂ) * θ + l * -θ) * Complex.I = j * θ * Complex.I + l * -θ * Complex.I by ring,
      Complex.exp_add]
    ring
  have hjl : ∀ j l : ℕ, ∫ θ in (-π)..π, c j * conj (c l) *
      circlePoint ((((j : ℤ) - l : ℤ) : ℝ) * θ) =
        if j = l then ((2 * π * ‖c j‖ ^ 2 : ℝ) : ℂ) else 0 := by
    intro j l
    rw [intervalIntegral.integral_const_mul, integral_circlePoint_int_mul]
    by_cases h : j = l
    · subst h
      simp only [sub_self, ite_true, Complex.mul_conj']
      push_cast; ring
    · have : ((j : ℤ) - l) ≠ 0 := by omega
      simp [this, h]
  simp_rw [hpt]
  rw [intervalIntegral.integral_finsetSum fun j _ => by
    apply Continuous.intervalIntegrable; unfold circlePoint; fun_prop]
  rw [Finset.sum_congr rfl fun j _ => intervalIntegral.integral_finsetSum fun l _ => by
    apply Continuous.intervalIntegrable; unfold circlePoint; fun_prop]
  simp_rw [hjl, Finset.sum_ite_eq, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [hk, ite_true]

/-- `|e^{iθ}| = 1`. -/
theorem norm_circlePoint (θ : ℝ) : ‖circlePoint θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ

/-- `θ ↦ e^{iθ}` is continuous. -/
theorem continuous_circlePoint : Continuous circlePoint := by unfold circlePoint; fun_prop

/-- Lebesgue measure on `(-π, π]` is finite. -/
instance isFiniteMeasure_restrict_Ioc_neg_pi_pi :
    IsFiniteMeasure (volume.restrict (Ioc (-π) π)) :=
  isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne

/-- Expanding `∫ |f - ∑_{j<K} c_j e^{ijθ}|²` over `(-π, π]` for `f ∈ L²`. -/
theorem integral_norm_sub_sum_sq {f : ℝ → ℂ} (hf : MemLp f 2 (volume.restrict (Ioc (-π) π)))
    (c : ℕ → ℂ) (K : ℕ) :
    ∫ θ in Ioc (-π) π, ‖f θ - ∑ j ∈ range K, c j * circlePoint θ ^ j‖ ^ 2 =
      (∫ θ in Ioc (-π) π, ‖f θ‖ ^ 2) -
        2 * (∑ j ∈ range K, conj (c j) * ∫ θ in Ioc (-π) π, f θ * conj (circlePoint θ) ^ j).re +
        2 * π * ∑ j ∈ range K, ‖c j‖ ^ 2 := by
  set μ := volume.restrict (Ioc (-π) π)
  set S : ℝ → ℂ := fun θ => ∑ j ∈ range K, c j * circlePoint θ ^ j with hS_def
  have hSc : Continuous S := by
    simp only [hS_def]; exact continuous_finsetSum _ fun j _ => by
      have := continuous_circlePoint; fun_prop
  have hfi : Integrable f μ := hf.integrable one_le_two
  have hSb : ∀ θ, ‖S θ‖ ≤ ∑ j ∈ range K, ‖c j‖ := fun θ => by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, norm_pow, norm_circlePoint, one_pow, mul_one]
  have hSm : MemLp S 2 μ :=
    MemLp.of_bound hSc.aestronglyMeasurable _ (Eventually.of_forall hSb)
  -- `|f - S|² = |f|² + |S|² - 2 Re(f conj S)`
  have hpt : ∀ θ, ‖f θ - S θ‖ ^ 2 = ‖f θ‖ ^ 2 + ‖S θ‖ ^ 2 - 2 * (f θ * conj (S θ)).re := by
    intro θ
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub]
  have hfS : Integrable (fun θ => f θ * conj (S θ)) μ := by
    refine Integrable.mono' (hfi.norm.mul_const (∑ j ∈ range K, ‖c j‖))
      (hfi.aestronglyMeasurable.mul (Complex.continuous_conj.comp hSc).aestronglyMeasurable)
      (Eventually.of_forall fun θ => ?_)
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left (hSb θ) (norm_nonneg _)
  have hterm : ∀ j : ℕ, Integrable (fun θ => f θ * conj (circlePoint θ) ^ j) μ := by
    intro j
    refine Integrable.mono' hfi.norm (hfi.aestronglyMeasurable.mul
      ((Complex.continuous_conj.comp continuous_circlePoint).pow j).aestronglyMeasurable)
      (Eventually.of_forall fun θ => ?_)
    rw [norm_mul, norm_pow, Complex.norm_conj, norm_circlePoint, one_pow, mul_one]
  have hcross : ∫ θ in Ioc (-π) π, f θ * conj (S θ) =
      ∑ j ∈ range K, conj (c j) * ∫ θ in Ioc (-π) π, f θ * conj (circlePoint θ) ^ j := by
    have : ∀ θ, f θ * conj (S θ) =
        ∑ j ∈ range K, conj (c j) * (f θ * conj (circlePoint θ) ^ j) := by
      intro θ
      simp only [hS_def, map_sum, map_mul, map_pow, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [this]
    rw [integral_finsetSum _ fun j _ => (hterm j).const_mul _]
    simp_rw [integral_const_mul]
    rfl
  have hSS : ∫ θ in Ioc (-π) π, ‖S θ‖ ^ 2 = 2 * π * ∑ j ∈ range K, ‖c j‖ ^ 2 := by
    rw [← intervalIntegral.integral_of_le (by linarith [pi_pos]),
      integral_norm_sum_mul_circlePoint_pow_sq]
  show ∫ θ in Ioc (-π) π, ‖f θ - S θ‖ ^ 2 = _
  simp_rw [hpt]
  have h12 : Integrable (fun θ => ‖f θ‖ ^ 2 + ‖S θ‖ ^ 2) μ :=
    (hf.integrable_norm_pow two_ne_zero).add (hSm.integrable_norm_pow two_ne_zero)
  have h3 : Integrable (fun θ => 2 * (f θ * conj (S θ)).re) μ := hfS.re.const_mul 2
  have hre : ∫ θ, (f θ * conj (S θ)).re ∂μ = (∫ θ, f θ * conj (S θ) ∂μ).re := integral_re hfS
  rw [integral_sub h12 h3,
    integral_add (hf.integrable_norm_pow two_ne_zero) (hSm.integrable_norm_pow two_ne_zero),
    integral_const_mul, hre, hcross, hSS]
  ring

/-- `∫_{-π}^{π} f(θ) e^{-ijθ} dθ = 2π f̂(j)`. -/
theorem integral_mul_conj_circlePoint_pow (f : ℝ → ℂ) (j : ℕ) :
    ∫ θ in Ioc (-π) π, f θ * conj (circlePoint θ) ^ j =
      2 * π * fourierCoeffOn (neg_lt_self pi_pos) f j := by
  rw [fourierCoeffOn_eq_integral, intervalIntegral.integral_of_le (by linarith [pi_pos]),
    Complex.real_smul, ← mul_assoc, show (2 * π : ℂ) * (((1 / (π - -π)) : ℝ) : ℂ) = 1 by
      push_cast; field_simp; ring, one_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
  rw [fourier_coe_apply, conj_circlePoint, circlePoint_pow, smul_eq_mul, mul_comm]
  congr 1
  push_cast
  field_simp
  ring_nf

/-- The partial Fourier sums of a `HardyFn` converge to its boundary function in `L²`:
`∫ |A* - ∑_{j<K} a_j e^{ijθ}|² = 2π ∑_{j ≥ K} a_j²`. -/
theorem integral_norm_boundary_sub_partialSum_sq (A : HardyFn) (K : ℕ) :
    ∫ θ in Ioc (-π) π, ‖A.boundary θ - ∑ j ∈ range K, (A.coeff j : ℂ) * circlePoint θ ^ j‖ ^ 2 =
      2 * π * ((∑' j, A.coeff j ^ 2) - ∑ j ∈ range K, A.coeff j ^ 2) := by
  have hpar := A.hasSum_coeff_sq
  have hb : ∫ θ in Ioc (-π) π, ‖A.boundary θ‖ ^ 2 = 2 * π * ∑' j, A.coeff j ^ 2 := by
    rw [hpar.tsum_eq, ← intervalIntegral.integral_of_le (by linarith [pi_pos])]
    field_simp
  rw [integral_norm_sub_sum_sq A.memLp, hb]
  simp_rw [integral_mul_conj_circlePoint_pow, A.fourierCoeffOn_eq]
  simp only [Nat.cast_nonneg, ite_true, Int.toNat_natCast, Complex.conj_ofReal,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have : (∑ j ∈ range K, ((A.coeff j : ℝ) : ℂ) * (2 * π * (A.coeff j : ℂ))).re =
      2 * π * ∑ j ∈ range K, A.coeff j ^ 2 := by
    rw [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show ((A.coeff j : ℝ) : ℂ) * (2 * π * (A.coeff j : ℂ)) =
      ((2 * π * A.coeff j ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  rw [this]
  ring

/-- Bessel's inequality: for `G ∈ L²(-π, π)` and `γ_j = (2π)⁻¹ ∫ G e^{ijθ}`,
`∑_{j<K} |γ_j|² ≤ (2π)⁻¹ ∫ |G|²`. -/
theorem sum_norm_sq_le_of_memLp {G : ℝ → ℂ} (hG : MemLp G 2 (volume.restrict (Ioc (-π) π)))
    (K : ℕ) :
    ∑ j ∈ range K, ‖(2 * π : ℂ)⁻¹ * ∫ θ in Ioc (-π) π, G θ * circlePoint θ ^ j‖ ^ 2 ≤
      (2 * π)⁻¹ * ∫ θ in Ioc (-π) π, ‖G θ‖ ^ 2 := by
  set γ : ℕ → ℂ := fun j => (2 * π : ℂ)⁻¹ * ∫ θ in Ioc (-π) π, G θ * circlePoint θ ^ j
    with hγ_def
  have hcG : MemLp (fun θ => conj (G θ)) 2 (volume.restrict (Ioc (-π) π)) := hG.star
  have h := integral_norm_sub_sum_sq hcG (fun j => conj (γ j)) K
  have hcross : ∀ j, conj (conj (γ j)) * ∫ θ in Ioc (-π) π, conj (G θ) * conj (circlePoint θ) ^ j =
      ((2 * π * ‖γ j‖ ^ 2 : ℝ) : ℂ) := by
    intro j
    rw [Complex.conj_conj]
    have : ∫ θ in Ioc (-π) π, conj (G θ) * conj (circlePoint θ) ^ j =
        conj (2 * π * γ j) := by
      simp_rw [← map_pow, ← map_mul]
      rw [integral_conj]
      congr 1
      simp only [hγ_def]
      rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)),
        one_mul]
    rw [this, map_mul, map_mul, Complex.conj_ofReal, map_ofNat,
      show γ j * (2 * π * conj (γ j)) = 2 * π * (γ j * conj (γ j)) by ring, Complex.mul_conj']
    push_cast
    ring
  simp_rw [hcross, Complex.norm_conj] at h
  rw [← Complex.ofReal_sum, Complex.ofReal_re] at h
  have h0 : 0 ≤
      ∫ θ in Ioc (-π) π, ‖conj (G θ) - ∑ j ∈ range K, conj (γ j) * circlePoint θ ^ j‖ ^ 2 :=
    integral_nonneg fun θ => sq_nonneg _
  rw [h] at h0
  rw [← Finset.mul_sum] at h0
  have hπ : (0 : ℝ) < 2 * π := by positivity
  rw [le_inv_mul_iff₀ hπ]
  linarith

/-- Termwise integration of an absolutely convergent series `∑ a_j e^{ijθ}` against
`G ∈ L¹(-π, π)`. -/
theorem integral_tsum_mul_circlePoint_pow_mul {a : ℕ → ℝ} (ha : Summable fun j => |a j|)
    {G : ℝ → ℂ} (hG : Integrable G (volume.restrict (Ioc (-π) π))) :
    ∫ θ in Ioc (-π) π, (∑' j, (a j : ℂ) * circlePoint θ ^ j) * G θ =
      ∑' j, (a j : ℂ) * ∫ θ in Ioc (-π) π, circlePoint θ ^ j * G θ := by
  set μ := volume.restrict (Ioc (-π) π)
  have hF : ∀ j, Integrable (fun θ => (a j : ℂ) * circlePoint θ ^ j * G θ) μ := by
    intro j
    refine Integrable.mono' (hG.norm.const_mul |a j|) ((Continuous.aestronglyMeasurable
      (by have := continuous_circlePoint; fun_prop)).mul hG.aestronglyMeasurable)
      (Eventually.of_forall fun θ => ?_)
    rw [norm_mul, norm_mul, norm_pow, norm_circlePoint, one_pow, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
  have hnorm : ∀ j, ∫ θ, ‖(a j : ℂ) * circlePoint θ ^ j * G θ‖ ∂μ = |a j| * ∫ θ, ‖G θ‖ ∂μ := by
    intro j
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    simp only
    rw [norm_mul, norm_mul, norm_pow, norm_circlePoint, one_pow, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
  have hsum : Summable fun j => ∫ θ, ‖(a j : ℂ) * circlePoint θ ^ j * G θ‖ ∂μ := by
    simp_rw [hnorm]
    exact Summable.mul_right _ ha
  have hs := integral_tsum_of_summable_integral_norm hF hsum
  have hpt : ∀ θ, (∑' j, (a j : ℂ) * circlePoint θ ^ j) * G θ =
      ∑' j, (a j : ℂ) * circlePoint θ ^ j * G θ := fun θ => (tsum_mul_right).symm
  simp_rw [hpt]
  rw [← hs]
  refine tsum_congr fun j => ?_
  rw [← integral_const_mul]
  simp only [mul_assoc]

/-- `∫ A* G = 2π ∑ a_j γ_j`, from the `L²` convergence of the partial Fourier sums of `A*`. -/
theorem tendsto_integral_partialSum_mul (A : HardyFn) {G : ℝ → ℂ}
    (hG : MemLp G 2 (volume.restrict (Ioc (-π) π))) :
    Tendsto (fun K => ∫ θ in Ioc (-π) π,
        (∑ j ∈ range K, (A.coeff j : ℂ) * circlePoint θ ^ j) * G θ) atTop
      (𝓝 (∫ θ in Ioc (-π) π, A.boundary θ * G θ)) := by
  set μ := volume.restrict (Ioc (-π) π)
  set S : ℕ → ℝ → ℂ := fun K θ => ∑ j ∈ range K, (A.coeff j : ℂ) * circlePoint θ ^ j with hS
  have hSc : ∀ K, Continuous (S K) := fun K => by
    simp only [hS]; exact continuous_finsetSum _ fun j _ => by
      have := continuous_circlePoint; fun_prop
  have hSm : ∀ K, MemLp (S K) 2 μ := fun K => by
    refine MemLp.of_bound (hSc K).aestronglyMeasurable (∑ j ∈ range K, |A.coeff j|)
      (Eventually.of_forall fun θ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, norm_pow, norm_circlePoint, one_pow, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
  -- Hölder: `|∫ (A* - S_K) G| ≤ ‖A* - S_K‖₂ ‖G‖₂`
  have hbound : ∀ K, ‖∫ θ, A.boundary θ * G θ ∂μ - ∫ θ, S K θ * G θ ∂μ‖ ≤
      (∫ θ, ‖A.boundary θ - S K θ‖ ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
        (∫ θ, ‖G θ‖ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
    intro K
    have hd : MemLp (fun θ => A.boundary θ - S K θ) 2 μ := A.memLp.sub (hSm K)
    have hint1 : Integrable (fun θ => A.boundary θ * G θ) μ := A.memLp.integrable_mul hG
    have hint2 : Integrable (fun θ => S K θ * G θ) μ := (hSm K).integrable_mul hG
    rw [← integral_sub hint1 hint2]
    have hh := integral_mul_norm_le_Lp_mul_Lq (μ := μ) (p := 2) (q := 2)
      Real.HolderConjugate.two_two (f := fun θ => A.boundary θ - S K θ) (g := G)
      (by rw [ENNReal.ofReal_ofNat]; exact hd) (by rw [ENNReal.ofReal_ofNat]; exact hG)
    simp only [Real.rpow_two] at hh
    calc ‖∫ θ, (A.boundary θ * G θ - S K θ * G θ) ∂μ‖
        ≤ ∫ θ, ‖A.boundary θ * G θ - S K θ * G θ‖ ∂μ := norm_integral_le_integral_norm _
      _ = ∫ θ, ‖A.boundary θ - S K θ‖ * ‖G θ‖ ∂μ := by
          congr 1; funext θ; rw [← sub_mul, norm_mul]
      _ ≤ _ := hh
  have hL2 : Tendsto (fun K => ∫ θ, ‖A.boundary θ - S K θ‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    have heq : ∀ K, ∫ θ, ‖A.boundary θ - S K θ‖ ^ 2 ∂μ =
        2 * π * ((∑' j, A.coeff j ^ 2) - ∑ j ∈ range K, A.coeff j ^ 2) :=
      fun K => integral_norm_boundary_sub_partialSum_sq A K
    simp_rw [heq]
    have := (A.summable_sq.hasSum.tendsto_sum_nat)
    have h2 := (tendsto_const_nhds (x := ∑' j, A.coeff j ^ 2)).sub this
    rw [sub_self] at h2
    simpa using h2.const_mul (2 * π)
  have hlim : Tendsto (fun K => (∫ θ, ‖A.boundary θ - S K θ‖ ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
      (∫ θ, ‖G θ‖ ^ 2 ∂μ) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    have := ((Real.continuousAt_rpow_const 0 (1 / 2) (Or.inr (by norm_num))).tendsto.comp
      hL2).mul_const ((∫ θ, ‖G θ‖ ^ 2 ∂μ) ^ (1 / 2 : ℝ))
    simpa [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun K => norm_nonneg _) (fun K => ?_) hlim
  rw [norm_sub_rev]
  exact hbound K

/-- `2 |x| y ≤ t x² + y²/t` for `t > 0`. -/
theorem two_mul_abs_mul_le {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    2 * (|x| * y) ≤ t * x ^ 2 + y ^ 2 / t := by
  rw [div_eq_mul_inv]
  have h := sq_nonneg (t * |x| - y)
  have hti : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
  have : 2 * (|x| * y) * t ≤ (t * x ^ 2 + y ^ 2 * t⁻¹) * t := by
    have e : (t * x ^ 2 + y ^ 2 * t⁻¹) * t = (t * |x|) ^ 2 + y ^ 2 := by
      rw [mul_pow, sq_abs]; field_simp
    rw [e]; nlinarith [h]
  exact le_of_mul_le_mul_right this ht

/-- Weak convergence in `ℓ²`: if `b_k → b` coefficientwise with `∑_j b_k(j)² ≤ M`, then
`∑_j b_k(j) γ_j → ∑_j b(j) γ_j` for every `γ ∈ ℓ²`. -/
theorem tendsto_tsum_mul_of_tendsto_coeff {b : ℕ → ℕ → ℝ} {b' : ℕ → ℝ} {γ : ℕ → ℂ} {M : ℝ}
    (hb : ∀ k, Summable (fun j => b k j ^ 2) ∧ ∑' j, b k j ^ 2 ≤ M)
    (hb' : Summable fun j => b' j ^ 2) (hγ : Summable fun j => ‖γ j‖ ^ 2)
    (hconv : ∀ j, Tendsto (fun k => b k j) atTop (𝓝 (b' j))) :
    Tendsto (fun k => ∑' j, (b k j : ℂ) * γ j) atTop (𝓝 (∑' j, (b' j : ℂ) * γ j)) := by
  -- summability of products in `ℓ¹`
  have hprod : ∀ c : ℕ → ℝ, Summable (fun j => c j ^ 2) →
      Summable fun j => ‖(c j : ℂ) * γ j‖ := by
    intro c hc
    refine Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => ?_)
      ((hc.add hγ).div_const 2)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have := two_mul_abs_mul_le one_pos (c j) ‖γ j‖
    simp only [one_mul, div_one] at this
    linarith
  set d : ℕ → ℕ → ℝ := fun k j => b k j - b' j with hd_def
  have hd2 : ∀ k, Summable (fun j => d k j ^ 2) ∧
      ∑' j, d k j ^ 2 ≤ 2 * M + 2 * ∑' j, b' j ^ 2 := by
    intro k
    have hle : ∀ j, d k j ^ 2 ≤ 2 * b k j ^ 2 + 2 * b' j ^ 2 := fun j => by
      simp only [hd_def]; nlinarith [sq_nonneg (b k j + b' j)]
    have hs : Summable fun j => 2 * b k j ^ 2 + 2 * b' j ^ 2 :=
      ((hb k).1.mul_left 2).add (hb'.mul_left 2)
    have hsd : Summable fun j => d k j ^ 2 :=
      Summable.of_nonneg_of_le (fun j => sq_nonneg _) hle hs
    refine ⟨hsd, (hsd.tsum_le_tsum hle hs).trans ?_⟩
    rw [((hb k).1.mul_left 2).tsum_add (hb'.mul_left 2), tsum_mul_left, tsum_mul_left]
    linarith [(hb k).2]
  set M' := 2 * M + 2 * ∑' j, b' j ^ 2
  have hM' : 0 ≤ M' := le_trans (tsum_nonneg fun j => sq_nonneg _) (hd2 0).2
  -- reduce to `∑_j d_k(j) γ_j → 0`
  have hdiff : ∀ k, ∑' j, (b k j : ℂ) * γ j - ∑' j, (b' j : ℂ) * γ j =
      ∑' j, (d k j : ℂ) * γ j := by
    intro k
    rw [← ((hprod _ (hb k).1).of_norm).tsum_sub (hprod _ hb').of_norm]
    refine tsum_congr fun j => ?_
    simp only [hd_def]; push_cast; ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [hdiff]
  rw [Metric.tendsto_atTop]
  intro ε hε
  set t : ℝ := ε / (2 * (M' + 1)) with ht_def
  have ht : 0 < t := by positivity
  have htM : t * M' / 2 < ε / 4 := by
    rw [ht_def, div_mul_eq_mul_div, div_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  -- the tail of `γ`
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 (tendsto_sum_nat_add fun j => ‖γ j‖ ^ 2)
    (t * ε / 2) (by positivity)
  have hKt : ∑' j, ‖γ (j + K)‖ ^ 2 < t * ε / 2 := by
    have := hK K le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun j => sq_nonneg _)] at this
  -- the head
  have hhead : Tendsto (fun k => ∑ j ∈ range K, (d k j : ℂ) * γ j) atTop (𝓝 0) := by
    rw [show (0 : ℂ) = ∑ j ∈ range K, ((0 : ℝ) : ℂ) * γ j by simp]
    refine tendsto_finsetSum _ fun j _ => ?_
    refine (Complex.continuous_ofReal.tendsto _).comp ?_ |>.mul_const _
    simpa [hd_def] using (hconv j).sub_const (b' j)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hhead (ε / 2) (by positivity)
  refine ⟨N, fun k hk => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hsk := (hprod _ (hd2 k).1).of_norm
  rw [← hsk.sum_add_tsum_nat_add K]
  have h1 : ‖∑ j ∈ range K, (d k j : ℂ) * γ j‖ < ε / 2 := by
    have := hN k hk; rwa [dist_zero_right] at this
  have h2 : ‖∑' j, (d k (j + K) : ℂ) * γ (j + K)‖ ≤ (t * M' + (t * ε / 2) / t) / 2 := by
    have hsum : Summable fun j => ‖(d k (j + K) : ℂ) * γ (j + K)‖ :=
      (summable_nat_add_iff (f := fun j => ‖(d k j : ℂ) * γ j‖) K).2 (hprod _ (hd2 k).1)
    have hdK : Summable fun j => d k (j + K) ^ 2 :=
      (summable_nat_add_iff (f := fun j => d k j ^ 2) K).2 (hd2 k).1
    have hγK : Summable fun j => ‖γ (j + K)‖ ^ 2 :=
      (summable_nat_add_iff (f := fun j => ‖γ j‖ ^ 2) K).2 hγ
    refine (norm_tsum_le_tsum_norm hsum).trans ?_
    have hpt : ∀ j, ‖(d k (j + K) : ℂ) * γ (j + K)‖ ≤
        (t * d k (j + K) ^ 2 + ‖γ (j + K)‖ ^ 2 / t) / 2 := by
      intro j
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have := two_mul_abs_mul_le ht (d k (j + K)) ‖γ (j + K)‖
      linarith
    have hs2 : Summable fun j => (t * d k (j + K) ^ 2 + ‖γ (j + K)‖ ^ 2 / t) / 2 :=
      ((hdK.mul_left t).add (hγK.div_const t)).div_const 2
    refine (hsum.tsum_le_tsum hpt hs2).trans ?_
    rw [tsum_div_const, (hdK.mul_left t).tsum_add (hγK.div_const t), tsum_mul_left,
      tsum_div_const]
    have htail : ∑' j, d k (j + K) ^ 2 ≤ M' := by
      refine le_trans ?_ (hd2 k).2
      have := (hd2 k).1.sum_add_tsum_nat_add K
      have h0 : 0 ≤ ∑ j ∈ range K, d k j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
      linarith
    gcongr
  have h3 : (t * M' + (t * ε / 2) / t) / 2 < ε / 2 := by
    rw [show (t * ε / 2) / t = ε / 2 by field_simp]
    linarith
  calc ‖∑ j ∈ range K, (d k j : ℂ) * γ j + ∑' j, (d k (j + K) : ℂ) * γ (j + K)‖
      ≤ ‖∑ j ∈ range K, (d k j : ℂ) * γ j‖ + ‖∑' j, (d k (j + K) : ℂ) * γ (j + K)‖ :=
        norm_add_le _ _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

/-- On the circle, `F_n(e^{iθ}) = 2 e^{inθ} W_n(cos θ)` for `n ≥ 1`. -/
theorem aeval_circlePoint_envelopePoly {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) (θ : ℝ) :
    Polynomial.aeval (circlePoint θ) (envelopePoly x) =
      2 * circlePoint (n * θ) * (((nodeW x).eval (cos θ) : ℝ) : ℂ) := by
  have hfac : ∀ i, 1 - 2 * (x i : ℂ) * circlePoint θ + circlePoint θ ^ 2 =
      circlePoint θ * ((2 * (cos θ - x i) : ℝ) : ℂ) := by
    intro i
    have hinv : circlePoint θ * Complex.exp (-(θ : ℂ) * Complex.I) = 1 := by
      rw [circlePoint, ← Complex.exp_add]; ring_nf; exact Complex.exp_zero
    rw [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_cos, Complex.cos]
    simp only [circlePoint] at hinv ⊢
    push_cast
    linear_combination (-1 : ℂ) * hinv
  have hW : (((nodeW x).eval (cos θ) : ℝ) : ℂ) =
      (2 : ℂ) ^ (n - 1) * ∏ i, (((cos θ - x i) : ℝ) : ℂ) := by
    simp only [nodeW, eval_mul, eval_C, Lagrange.eval_nodal]
    push_cast
    rfl
  have hP : ∏ i, ((2 * (cos θ - x i) : ℝ) : ℂ) = (2 : ℂ) ^ n * ∏ i, (((cos θ - x i) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have he : circlePoint θ ^ n = circlePoint (n * θ) := circlePoint_pow θ n
  have h2 : (2 : ℂ) ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
  rw [aeval_envelopePoly]
  simp only [hfac]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, he, hP, hW,
    h2]
  ring

/-- `θ ↦ (1 - e^{2iθ})^{1/2}` is continuous. -/
theorem continuous_sqrtOneSubSq_circlePoint :
    Continuous fun θ => sqrtOneSubSq (circlePoint θ) :=
  continuous_iff_continuousAt.2 fun θ =>
    (continuousAt_one_sub_sq_cpow_half (norm_circlePoint θ).le).comp
      continuous_circlePoint.continuousAt

end Extraction

open Extraction

namespace LowerLimit

variable {S : NodeSeq} (L : LowerLimit S)

/-- `lower_bound.md`, Lemma 5.2(2): `F_n → F` locally uniformly on the disc. -/
theorem tendstoLocallyUniformlyOn_envelope :
    TendstoLocallyUniformlyOn (fun k (z : ℂ) => Polynomial.aeval z (envelopePoly (L.nodes k)))
      L.A.envF atTop (Metric.ball 0 1) := by
  set M : ℝ := 8 / π * 51216
  have hc : ∀ k, Summable (fun j => envelopeCoeff (L.nodes k) j ^ 2) ∧
      ∑' j, envelopeCoeff (L.nodes k) j ^ 2 ≤ M := by
    intro k
    have hs := hasSum_envelopeCoeff_sq (by linarith [S.two_le (L.sub k)]) (S.mem (L.sub k))
    refine ⟨hs.summable, ?_⟩
    show ∑' j, envelopeCoeff (S.x (L.sub k)) j ^ 2 ≤ M
    rw [hs.tsum_eq]
    exact mul_le_mul_of_nonneg_left (integral_nodeW_sq_le (S.two_le _) (S.mem _) (S.le_two _))
      (by positivity)
  have h := tendstoLocallyUniformlyOn_of_tendsto_coeff hc L.tendsto_coeff
  have hinvu : TendstoUniformlyOn (fun (_ : ℕ) (z : ℂ) => (sqrtOneSubSq z)⁻¹)
      (fun z => (sqrtOneSubSq z)⁻¹) atTop (Metric.ball 0 1) :=
    fun _ hu => Eventually.of_forall fun _ _ _ => refl_mem_uniformity hu
  have hinv := hinvu.tendstoLocallyUniformlyOn
  have hcont : ContinuousOn (fun z => ∑' j, ((L.A.coeff j : ℝ) : ℂ) * z ^ j) (Metric.ball 0 1) :=
    L.A.differentiableOn_eval_and_norm_le.1.continuousOn
  have hinvc : ContinuousOn (fun z => (sqrtOneSubSq z)⁻¹) (Metric.ball 0 1) :=
    continuousOn_sqrtOneSubSq.inv₀ fun z hz =>
      sqrtOneSubSq_ne_zero (by rwa [Metric.mem_ball, dist_zero_right] at hz)
  have hprod := h.mul₀ hinv hcont hinvc
  refine (hprod.congr fun k z hz => ?_).congr_right fun z hz => ?_
  · rw [Metric.mem_ball, dist_zero_right] at hz
    simp only [Pi.mul_apply]
    rw [(hasSum_envelopeCoeff_mul_pow _ hz.le).tsum_eq, ← sqrtOneSubSq, mul_comm (sqrtOneSubSq z),
      mul_assoc, mul_inv_cancel₀ (sqrtOneSubSq_ne_zero hz), mul_one]
  · simp only [Pi.mul_apply, HardyFn.envF, HardyFn.eval, div_eq_mul_inv]

/-- `lower_bound.md`, Lemma 5.2(2): `A(0) = F(0) = 1`. -/
theorem coeff_zero : L.A.coeff 0 = 1 :=
  tendsto_nhds_unique (L.tendsto_coeff 0)
    (by simp only [envelopeCoeff_zero]; exact tendsto_const_nhds)

/-- `lower_bound.md`, Lemma 5.2(2): `F`, hence `A`, is zero-free on the disc, by Hurwitz's
theorem, since each `F_n` is zero-free there and `F(0) = 1`. -/
theorem eval_ne_zero {z : ℂ} (hz : ‖z‖ < 1) : L.A.eval z ≠ 0 := by
  have h := ne_zero_of_tendstoLocallyUniformlyOn
    (fun k => (Polynomial.differentiable_aeval _).differentiableOn)
    (fun k z hz => aeval_envelopePoly_ne_zero (S.mem _)
      (by rwa [Metric.mem_ball, dist_zero_right] at hz))
    L.tendstoLocallyUniformlyOn_envelope
    (by rw [HardyFn.envF, hardyFn_eval_zero, sqrtOneSubSq_zero, div_one, L.coeff_zero]; norm_num)
    z (by rwa [Metric.mem_ball, dist_zero_right])
  intro h0
  exact h (by rw [HardyFn.envF, h0, zero_div])

/-- `lower_bound.md`, Lemma 5.2(3): `A* ≠ 0` almost everywhere, by [E6] for `A ≢ 0`. -/
theorem ae_boundary_ne_zero :
    ∀ᵐ θ ∂(volume.restrict (Ioc (-π) π)), L.A.boundary θ ≠ 0 :=
  (HardyFn.ae_boundary_ne_zero L.A ⟨0, by rw [L.coeff_zero]; norm_num⟩).2

/-- `lower_bound.md`, Lemma 5.2(4): for `h` with `∫_0^π |h|² sin θ dθ < ∞`,
`∫_0^π e^{inθ} W_n(cos θ) h(θ) sin θ dθ → ½ ∫_0^π F*(θ) h(θ) sin θ dθ`. -/
theorem tendsto_modulated {h : ℝ → ℂ}
    (hh : AEStronglyMeasurable h (volume.restrict (Ioo 0 π)))
    (hh2 : IntegrableOn (fun θ => ‖h θ‖ ^ 2 * sin θ) (Ioo 0 π)) :
    Tendsto (fun k => ∫ θ in (0 : ℝ)..π,
        circlePoint (L.size k * θ) * (nodeW (L.nodes k)).eval (cos θ) * h θ * sin θ)
      atTop (𝓝 ((1 / 2) * ∫ θ in (0 : ℝ)..π, L.A.envFb θ * h θ * sin θ)) := by
  set μ := volume.restrict (Ioc (-π) π)
  set s : ℝ → ℂ := fun θ => sqrtOneSubSq (circlePoint θ) with hs_def
  have hs0 : ∀ θ ∈ Ioo 0 π, s θ ≠ 0 := by
    intro θ hθ h0
    have := norm_sqrtOneSubSq_circlePoint_sq θ
    rw [show sqrtOneSubSq (circlePoint θ) = s θ from rfl, h0, norm_zero] at this
    have := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have : |sin θ| = 0 := by linarith [abs_nonneg (sin θ)]
    rw [abs_eq_zero] at this
    linarith
  set g : ℝ → ℂ := fun θ => h θ * (sin θ / s θ) with hg_def
  set G : ℝ → ℂ := (Ioo 0 π).indicator g with hG_def
  -- `G ∈ L²(-π, π)`
  have hIoo : Ioo (0 : ℝ) π ⊆ Ioc (-π) π := fun θ hθ => ⟨by linarith [hθ.1, pi_pos], hθ.2.le⟩
  have hGm : AEStronglyMeasurable G μ := by
    rw [hG_def, aestronglyMeasurable_indicator_iff measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.2 hIoo]
    exact hh.mul ((Complex.continuous_ofReal.comp continuous_sin).measurable.div
      continuous_sqrtOneSubSq_circlePoint.measurable).aestronglyMeasurable
  have hGsq : ∀ θ, ‖G θ‖ ^ 2 = (Ioo 0 π).indicator (fun θ => ‖h θ‖ ^ 2 * sin θ / 2) θ := by
    intro θ
    by_cases hθ : θ ∈ Ioo 0 π
    · rw [hG_def, Set.indicator_of_mem hθ, Set.indicator_of_mem hθ]
      have hn := norm_sqrtOneSubSq_circlePoint_sq θ
      have hsin := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
      rw [abs_of_pos hsin] at hn
      simp only [hg_def, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hsin, div_pow, mul_pow]
      rw [show ‖s θ‖ ^ 2 = 2 * sin θ from hn]
      field_simp
    · rw [hG_def, Set.indicator_of_notMem hθ, Set.indicator_of_notMem hθ, norm_zero]
      norm_num
  have hGL2 : MemLp G 2 μ := by
    rw [memLp_two_iff_integrable_sq_norm hGm]
    simp_rw [hGsq]
    have hi : IntegrableOn (fun θ => ‖h θ‖ ^ 2 * sin θ / 2) (Ioo 0 π) := hh2.div_const 2
    exact (hi.integrable_indicator measurableSet_Ioo).restrict
  have hGi : Integrable G μ := hGL2.integrable one_le_two
  -- the coefficients `γ_j = (2π)⁻¹ ∫ G e^{ijθ}` are in `ℓ²` (Bessel)
  set γ : ℕ → ℂ := fun j => (2 * π : ℂ)⁻¹ * ∫ θ in Ioc (-π) π, G θ * circlePoint θ ^ j
    with hγ_def
  have hγ : Summable fun j => ‖γ j‖ ^ 2 :=
    summable_of_sum_range_le (fun j => sq_nonneg _) fun K => sum_norm_sq_le_of_memLp hGL2 K
  have hγint : ∀ j, ∫ θ in Ioc (-π) π, circlePoint θ ^ j * G θ = 2 * π * γ j := by
    intro j
    simp only [hγ_def]
    rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)),
      one_mul]
    exact integral_congr_ae (Eventually.of_forall fun θ => mul_comm _ _)
  -- the finite envelopes
  have hk : ∀ k, ∫ θ in (0 : ℝ)..π,
      circlePoint (L.size k * θ) * (nodeW (L.nodes k)).eval (cos θ) * h θ * sin θ =
        π * ∑' j, (envelopeCoeff (L.nodes k) j : ℂ) * γ j := by
    intro k
    have hn : 1 ≤ L.size k := by
      have := S.two_le (L.sub k); simp only [LowerLimit.size]; omega
    have habs := summable_abs_envelopeCoeff (L.nodes k)
    have h1 := integral_tsum_mul_circlePoint_pow_mul habs hGi
    simp_rw [hγint] at h1
    have h2 : ∫ θ in Ioc (-π) π, (∑' j, (envelopeCoeff (L.nodes k) j : ℂ) * circlePoint θ ^ j) *
        G θ = ∫ θ in Ioo 0 π, 2 * (circlePoint (L.size k * θ) *
          (nodeW (L.nodes k)).eval (cos θ) * h θ * sin θ) := by
      have hind : ∀ θ, (∑' j, (envelopeCoeff (L.nodes k) j : ℂ) * circlePoint θ ^ j) * G θ =
          (Ioo 0 π).indicator (fun θ =>
            (∑' j, (envelopeCoeff (L.nodes k) j : ℂ) * circlePoint θ ^ j) * g θ) θ := by
        intro θ
        by_cases hθ : θ ∈ Ioo 0 π
        · simp [hG_def, hθ]
        · simp [hG_def, hθ]
      simp_rw [hind]
      rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.2 hIoo]
      refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
      rw [(hasSum_envelopeCoeff_mul_pow (L.nodes k) (le_of_eq (norm_circlePoint θ))).tsum_eq,
        aeval_circlePoint_envelopePoly hn]
      simp only [hg_def]
      have := hs0 θ hθ
      simp only [hs_def, sqrtOneSubSq] at this ⊢
      field_simp
    rw [intervalIntegral.integral_of_le pi_pos.le, integral_Ioc_eq_integral_Ioo]
    rw [h2, integral_const_mul] at h1
    have h3 : ∑' j, (envelopeCoeff (L.nodes k) j : ℂ) * (2 * π * γ j) =
        2 * π * ∑' j, (envelopeCoeff (L.nodes k) j : ℂ) * γ j := by
      rw [← tsum_mul_left]; exact tsum_congr fun j => by ring
    rw [h3] at h1
    have h2π : (2 : ℂ) ≠ 0 := two_ne_zero
    linear_combination (1 / 2 : ℂ) * h1
  -- the limit envelope
  have hlimit : (1 / 2) * ∫ θ in (0 : ℝ)..π, L.A.envFb θ * h θ * sin θ =
      π * ∑' j, (L.A.coeff j : ℂ) * γ j := by
    have hS := tendsto_integral_partialSum_mul L.A hGL2
    have hpart : ∀ K, ∫ θ in Ioc (-π) π,
        (∑ j ∈ range K, (L.A.coeff j : ℂ) * circlePoint θ ^ j) * G θ =
          2 * π * ∑ j ∈ range K, (L.A.coeff j : ℂ) * γ j := by
      intro K
      have hint : ∀ j : ℕ, Integrable (fun θ => (L.A.coeff j : ℂ) * (circlePoint θ ^ j * G θ)) μ :=
        fun j => by
          have hm : AEStronglyMeasurable (fun θ => circlePoint θ ^ j * G θ) μ :=
            (continuous_circlePoint.pow j).aestronglyMeasurable.mul hGi.aestronglyMeasurable
          refine (Integrable.mono' hGi.norm hm (Eventually.of_forall fun θ => ?_)).const_mul _
          rw [norm_mul, norm_pow, norm_circlePoint, one_pow, one_mul]
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [integral_finsetSum _ fun j _ => hint j]
      rw [show (2 : ℂ) * (π * ∑ j ∈ range K, (L.A.coeff j : ℂ) * γ j) =
        ∑ j ∈ range K, 2 * π * ((L.A.coeff j : ℂ) * γ j) by rw [← mul_assoc, Finset.mul_sum]]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul, hγint]
      ring
    simp_rw [hpart] at hS
    have hb : ∀ j, ‖(L.A.coeff j : ℂ) * γ j‖ ≤ (L.A.coeff j ^ 2 + ‖γ j‖ ^ 2) / 2 := by
      intro j
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have := two_mul_abs_mul_le one_pos (L.A.coeff j) ‖γ j‖
      simp only [one_mul, div_one] at this
      linarith
    have hs2 : Summable fun j => (L.A.coeff j ^ 2 + ‖γ j‖ ^ 2) / 2 :=
      (L.A.summable_sq.add hγ).div_const 2
    have hsum : Summable fun j => (L.A.coeff j : ℂ) * γ j :=
      Summable.of_norm (Summable.of_nonneg_of_le (fun j => norm_nonneg _) hb hs2)
    have hS' := (hsum.hasSum.tendsto_sum_nat).const_mul (2 * π : ℂ)
    have heq := tendsto_nhds_unique hS hS'
    have h2 : ∫ θ in (0 : ℝ)..π, L.A.envFb θ * h θ * sin θ =
        ∫ θ in Ioc (-π) π, L.A.boundary θ * G θ := by
      rw [intervalIntegral.integral_of_le pi_pos.le, integral_Ioc_eq_integral_Ioo]
      have hind : ∀ θ, L.A.boundary θ * G θ =
          (Ioo 0 π).indicator (fun θ => L.A.boundary θ * g θ) θ := by
        intro θ
        by_cases hθ : θ ∈ Ioo 0 π
        · simp [hG_def, hθ]
        · simp [hG_def, hθ]
      simp_rw [hind]
      rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.2 hIoo]
      refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
      simp only [HardyFn.envFb, hg_def]
      have := hs0 θ hθ
      simp only [hs_def] at this ⊢
      field_simp
    rw [h2, heq]
    ring
  rw [hlimit]
  simp_rw [hk]
  refine Tendsto.const_mul _ ?_
  have hc : ∀ k, Summable (fun j => envelopeCoeff (L.nodes k) j ^ 2) ∧
      ∑' j, envelopeCoeff (L.nodes k) j ^ 2 ≤ 8 / π * 51216 := by
    intro k
    have hs := hasSum_envelopeCoeff_sq (by linarith [S.two_le (L.sub k)]) (S.mem (L.sub k))
    refine ⟨hs.summable, ?_⟩
    show ∑' j, envelopeCoeff (S.x (L.sub k)) j ^ 2 ≤ 8 / π * 51216
    rw [hs.tsum_eq]
    exact mul_le_mul_of_nonneg_left (integral_nodeW_sq_le (S.two_le _) (S.mem _) (S.le_two _))
      (by positivity)
  exact tendsto_tsum_mul_of_tendsto_coeff hc L.A.summable_sq hγ L.tendsto_coeff

/-- `lower_bound.md`, Lemma 5.2(3): `∫_0^π |F*|² sin θ dθ = ½ ∫_0^π |A*|² < ∞`. -/
theorem integrableOn_envFb_sq :
    IntegrableOn (fun θ => ‖L.A.envFb θ‖ ^ 2 * sin θ) (Ioo 0 π) := by
  have hI : IntegrableOn (fun θ => ‖L.A.boundary θ‖ ^ 2) (Ioc (-π) π) :=
    L.A.memLp.integrable_norm_pow two_ne_zero
  have hb : IntegrableOn (fun θ => ‖L.A.boundary θ‖ ^ 2 / 2) (Ioo 0 π) :=
    (hI.mono_set
      (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc (by linarith [pi_pos]) le_rfl))).div_const 2
  refine hb.congr_fun (fun θ hθ => ?_) measurableSet_Ioo
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hn := norm_sqrtOneSubSq_circlePoint_sq θ
  rw [abs_of_pos hs] at hn
  have hne : ‖sqrtOneSubSq (circlePoint θ)‖ ^ 2 ≠ 0 := by rw [hn]; positivity
  simp only [HardyFn.envFb, norm_div, div_pow]
  rw [hn]
  field_simp

/-- `ν` is supported in `[0, π] × ℝ × S¹`. -/
theorem ae_mem_support : ∀ᵐ ω ∂L.ν, ω.1 ∈ Icc 0 π ∧ ‖ω.2.2‖ = 1 := by
  have := L.isProbabilityMeasure
  set h : ℝ × ℝ × ℂ → ℝ :=
    fun ω => min 1 (Metric.infDist ω.1 (Icc 0 π) + |‖ω.2.2‖ - 1|) with hh_def
  have hc : Continuous h := by
    simp only [hh_def]
    exact continuous_const.min ((Metric.continuous_infDist_pt _).comp continuous_fst |>.add
      (by fun_prop))
  have h0 : ∀ ω, 0 ≤ h ω := fun ω =>
    le_min zero_le_one (add_nonneg Metric.infDist_nonneg (abs_nonneg _))
  have hb : ∃ C, ∀ ω, |h ω| ≤ C * (1 + |ω.2.1|) := ⟨1, fun ω => by
    rw [abs_of_nonneg (h0 ω)]
    exact (min_le_left _ _).trans (by linarith [abs_nonneg ω.2.1])⟩
  have hk : ∀ k, ∫ ω, h ω ∂(empiricalLaw (S.x (L.sub k))) = 0 := by
    intro k
    rw [integral_empiricalLaw]
    convert mul_zero _
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 : Metric.infDist (nodeAngle (S.x (L.sub k)) i) (Icc 0 π) = 0 :=
      Metric.infDist_zero_of_mem ⟨arccos_nonneg _, arccos_le_pi _⟩
    have h2 : ‖nodePhase (S.x (L.sub k)) i‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    simp [hh_def, nodePoint, h1, h2]
  have hlim := L.tendsto_law h hc hb
  simp only [hk] at hlim
  have hint : ∫ ω, h ω ∂L.ν = 0 := tendsto_nhds_unique hlim tendsto_const_nhds
  have hi : Integrable h L.ν := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) hc.aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 ω)]
    exact min_le_left _ _
  have hae := (integral_eq_zero_iff_of_nonneg h0 hi).mp hint
  filter_upwards [hae] with ω hω
  simp only [Pi.zero_apply, hh_def] at hω
  have hpos : 0 ≤ Metric.infDist ω.1 (Icc 0 π) := Metric.infDist_nonneg
  have habs : 0 ≤ |‖ω.2.2‖ - 1| := abs_nonneg _
  rcases min_eq_iff.mp hω with ⟨h1, -⟩ | ⟨h1, -⟩
  · norm_num at h1
  · have hd : Metric.infDist ω.1 (Icc 0 π) = 0 := by linarith
    have hn : |‖ω.2.2‖ - 1| = 0 := by linarith
    refine ⟨(isClosed_Icc.mem_iff_infDist_zero ⟨0, left_mem_Icc.2 pi_pos.le⟩).2 hd, ?_⟩
    rw [abs_eq_zero, sub_eq_zero] at hn
    exact hn

/-- `lower_bound.md`, Lemma 5.3: the `φ`-marginal of `ν` is `dφ/π` on `[0, π]`, by
equidistribution (Corollary 4.3). -/
theorem integral_comp_fst {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ ω, g ω.1 ∂L.ν = π⁻¹ * ∫ φ in (0 : ℝ)..π, g φ := by
  set c : ℝ → ℝ := fun φ => max 0 (min φ π) with hc_def
  have hcm : ∀ φ, c φ ∈ Icc 0 π := fun φ => ⟨le_max_left _ _, max_le pi_pos.le (min_le_right _ _)⟩
  have hc_eq : ∀ φ ∈ Icc 0 π, c φ = φ := fun φ hφ => by
    simp only [hc_def, min_eq_left hφ.2, max_eq_right hφ.1]
  have hcc : Continuous c := by simp only [hc_def]; fun_prop
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := π)).exists_bound_of_continuousOn
    hg.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (left_mem_Icc.2 pi_pos.le))
  have hb : ∃ C', ∀ ω : ℝ × ℝ × ℂ, |g (c ω.1)| ≤ C' * (1 + |ω.2.1|) := ⟨C, fun ω => by
    have := hC _ (hcm ω.1)
    rw [Real.norm_eq_abs] at this
    nlinarith [abs_nonneg ω.2.1]⟩
  have hlim := L.tendsto_law (fun ω => g (c ω.1)) (hg.comp (hcc.comp continuous_fst)) hb
  have hk : ∀ k, ∫ ω, g (c ω.1) ∂(empiricalLaw (S.x (L.sub k))) =
      ((S.n (L.sub k) : ℝ))⁻¹ * ∑ i, g (nodeAngle (S.x (L.sub k)) i) := by
    intro k
    rw [integral_empiricalLaw]
    simp only [nodePoint, hc_eq _ ⟨arccos_nonneg _, arccos_le_pi _⟩, nodeAngle]
  simp only [hk] at hlim
  have hmean := (S.tendsto_mean_angle hg).comp L.sub_mono.tendsto_atTop
  have heq := tendsto_nhds_unique hlim hmean
  rw [← heq]
  refine integral_congr_ae ?_
  filter_upwards [L.ae_mem_support] with ω hω
  simp only [hc_eq _ hω.1]

/-- `lower_bound.md`, Lemma 5.3, as an equality of measures: the `φ`-marginal of `ν` is
`π⁻¹ dφ` on `[0, π]`. So a measurable function of `φ` alone integrates against `ν` as against
`dφ/π`, and every Lebesgue-null set of angles is `ν`-null. -/
theorem map_fst : L.ν.map Prod.fst = ENNReal.ofReal π⁻¹ • volume.restrict (Icc 0 π) := by
  have := L.isProbabilityMeasure
  have : IsFiniteMeasure (ENNReal.ofReal π⁻¹ • volume.restrict (Icc (0 : ℝ) π)) :=
    ⟨by
      rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Icc_lt_top⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable,
    L.integral_comp_fst f.continuous, integral_smul_measure, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le pi_pos.le, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul]

/-- `lower_bound.md`, Lemma 5.3: `∫ t² dν ≤ C₁ = 25608`. -/
theorem integral_sq_le :
    Integrable (fun ω => ω.2.1 ^ 2) L.ν ∧ ∫ ω, ω.2.1 ^ 2 ∂L.ν ≤ 25608 := by
  have := L.isProbabilityMeasure
  refine integral_sq_le_of_truncations fun R => ?_
  have hb : ∃ C, ∀ ω : ℝ × ℝ × ℂ, |min (ω.2.1 ^ 2) (R : ℝ)| ≤ C * (1 + |ω.2.1|) :=
    ⟨R, fun ω => by
      rw [abs_of_nonneg (le_min (sq_nonneg _) (Nat.cast_nonneg R))]
      exact (min_le_right _ _).trans (le_mul_of_one_le_right (Nat.cast_nonneg R)
        (by linarith [abs_nonneg ω.2.1]))⟩
  have hlim := L.tendsto_law (fun ω => min (ω.2.1 ^ 2) (R : ℝ)) (by fun_prop) hb
  refine le_of_tendsto hlim (Eventually.of_forall fun k => ?_)
  have hn := S.two_le (L.sub k)
  obtain ⟨-, -, hint, heq⟩ := empiricalLaw_facts (by omega) (S.x (L.sub k))
  calc ∫ ω, min (ω.2.1 ^ 2) (R : ℝ) ∂(empiricalLaw (S.x (L.sub k)))
      ≤ ∫ ω, ω.2.1 ^ 2 ∂(empiricalLaw (S.x (L.sub k))) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun ω =>
          le_min (sq_nonneg _) (Nat.cast_nonneg R)) hint
          (Eventually.of_forall fun ω => min_le_left _ _)
    _ = _ := heq
    _ ≤ 25608 := (mean_sq_scaledWeight_bounds hn (S.mem _) (S.le_two _)).2

end LowerLimit

end Erdos1131
