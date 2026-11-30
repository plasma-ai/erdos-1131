module

public import Erdos1131.Constant
public import Erdos1131.Upper.Kernel
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# A finite Hilbert transform and the closed form of the limit (upper bound, §6)

For `γ > -1` put `M_γ = ∫_{-1}^{1} u^γ = B(1/2, γ + 1)` and

    𝓗_γ(t) = ∫_{-1}^{1} (u(x)^γ - u(t)^γ) / (t - x) dx + u(t)^γ log((1 + t)/(1 - t)),

the principal value `PV ∫ u(x)^γ / (t - x) dx` written without a principal value
(`upper_bound.md`, (6.1)). It is odd, satisfies `u 𝓗_γ' + 2γ t 𝓗_γ = (2γ + 1) M_γ`, and hence
`𝓗_γ(t) = (2γ + 1) M_γ u(t)^γ ∫_0^t u^{-γ-1}` (Lemma 6.1). The kernel integral `G` of §4 is
`𝓗_{k-1/2}` (Lemma 6.2), which gives `Λ_k = ∫ t u^{-k} G = 2k M_{k-1/2} M_{-k}` (Lemma 6.3) and
the closed form `(a - 1)/π · Λ_{2-a} = c(a)` for `1 < a < 2` (§6.2, (5.3)).

The equation is proved in real variables. For `β ≥ 2` the function `u^β` is `C²`, and
differentiating under the integral (the divided difference is Lipschitz in `t`) gives
`𝓗_β' = 𝓗(u^β')`. With `𝓗_{γ+1} = u 𝓗_γ + t M_γ` this is the equation for `γ ≥ 2`, and the
same relation carries the closed form down from `γ + 1` to `γ`. Lemma 6.3 integrates
`t u^{-1/2} ∫_0^t u^{-k-1/2}` with the antiderivative `-u^{1/2} ∫_0^t u^{-k-1/2} + ∫_0^t u^{-k}`,
whose first term tends to `0` at `±1`. Helper lemmas are in the namespace
`Erdos1131.HilbertTransform`.
-/

@[expose] public section

open MeasureTheory Real Set

namespace Erdos1131

/-- `M_γ = ∫_{-1}^{1} (1 - x²)^γ dx`. -/
noncomputable def betaM (γ : ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ γ

/-- The finite Hilbert transform `𝓗_γ(t) = PV ∫_{-1}^{1} u(x)^γ / (t - x) dx`, in the form
`upper_bound.md` (6.1), which involves no principal value. -/
noncomputable def finiteHilbert (γ t : ℝ) : ℝ :=
  (∫ x in (-1 : ℝ)..1, ((1 - x ^ 2) ^ γ - (1 - t ^ 2) ^ γ) / (t - x)) +
    (1 - t ^ 2) ^ γ * log ((1 + t) / (1 - t))

/-- `Λ_k = ∫_{-1}^{1} t u(t)^{-k} G(t) dt`, `upper_bound.md` (5.1). -/
noncomputable def lambdaK (k : ℝ) : ℝ :=
  ∫ t in (-1 : ℝ)..1, t * (1 - t ^ 2) ^ (-k) * kernelG k t

namespace HilbertTransform

/-- `u^γ` is integrable on `[-1, 1]` for `γ > -1`. -/
theorem intervalIntegrable_one_sub_sq_rpow {γ : ℝ} (hγ : -1 < γ) :
    IntervalIntegrable (fun x : ℝ => (1 - x ^ 2) ^ γ) volume (-1) 1 := by
  have hr := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hγ
  -- on `[0, 1]`, `u^γ = (1 - x)^γ (1 + x)^γ` with the second factor continuous
  have h₁ : IntervalIntegrable (fun x : ℝ => (1 - x ^ 2) ^ γ) volume 0 1 := by
    have h := ((hr.symm.comp_sub_left 1).mul_continuousOn (g := fun x : ℝ => (1 + x) ^ γ) ?_)
    · simp only [sub_zero, sub_self] at h
      refine h.congr fun x hx => ?_
      rw [uIoc_of_le zero_le_one] at hx
      rw [← mul_rpow (by linarith [hx.2]) (by linarith [hx.1])]
      ring_nf
    · simp only [sub_zero, sub_self]
      exact ContinuousOn.rpow_const (by fun_prop) fun x hx => Or.inl (by
        rw [uIcc_of_le zero_le_one] at hx; linarith [hx.1])
  -- on `[-1, 0]`, symmetrically
  have h₂ : IntervalIntegrable (fun x : ℝ => (1 - x ^ 2) ^ γ) volume (-1) 0 := by
    have h := ((hr.comp_add_right 1).mul_continuousOn (g := fun x : ℝ => (1 - x) ^ γ) ?_)
    · norm_num at h
      refine h.congr fun x hx => ?_
      rw [uIoc_of_le (by norm_num)] at hx
      rw [← mul_rpow (by linarith [hx.1]) (by linarith [hx.2])]
      ring_nf
    · norm_num
      exact ContinuousOn.rpow_const (by fun_prop) fun x hx => Or.inl (by
        linarith [hx.2])
  exact h₂.trans h₁

/-- `∫_0^1 u^γ = (1/2) ∫_0^1 s^{-1/2} (1 - s)^γ ds`, by `s = x²`. -/
theorem integral_one_sub_sq_rpow_eq (γ : ℝ) :
    ∫ x in (0 : ℝ)..1, (1 - x ^ 2) ^ γ =
      (1 / 2) * ∫ s in (0 : ℝ)..1, s ^ (-1 / 2 : ℝ) * (1 - s) ^ γ := by
  have himg : (fun x : ℝ => x ^ 2) '' Ioo 0 1 = Ioo 0 1 := by
    ext s
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨by nlinarith [hx.1], by nlinarith [hx.1, hx.2]⟩
    · intro hs
      refine ⟨√s, ⟨sqrt_pos.2 hs.1, ?_⟩, sq_sqrt hs.1.le⟩
      rw [sqrt_lt' one_pos]
      simpa using hs.2
  have h := integral_image_eq_integral_abs_deriv_smul (f := fun x : ℝ => x ^ 2)
    (f' := fun x => 2 * x) (measurableSet_Ioo (a := 0) (b := 1))
    (fun x _ => by simpa using (hasDerivAt_pow 2 x).hasDerivWithinAt)
    (fun x hx y hy hxy => (pow_left_inj₀ hx.1.le hy.1.le two_ne_zero).1 hxy)
    (fun s => s ^ (-1 / 2 : ℝ) * (1 - s) ^ γ)
  rw [himg] at h
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, h,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  have hx0 : 0 < x := hx.1
  have hsq : (x ^ 2) ^ (-1 / 2 : ℝ) = x⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, rpow_neg (by positivity), ← sqrt_eq_rpow,
      sqrt_sq hx0.le]
  simp only [smul_eq_mul, hsq, abs_of_pos (by positivity : (0 : ℝ) < 2 * x)]
  field_simp

/-- The beta integral `B(1/2, γ + 1) = √π Γ(γ + 1) / Γ(γ + 3/2)`, from Mathlib's complex beta
function. -/
theorem integral_rpow_mul_one_sub_rpow_eq {γ : ℝ} (hγ : -1 < γ) :
    ∫ s in (0 : ℝ)..1, s ^ (-1 / 2 : ℝ) * (1 - s) ^ γ =
      √π * Gamma (γ + 1) / Gamma (γ + 3 / 2) := by
  have hB := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := ((1 / 2 : ℝ) : ℂ))
    (t := ((γ + 1 : ℝ) : ℂ)) (by simp) (by simp; linarith)
  have hI : Complex.betaIntegral ((1 / 2 : ℝ) : ℂ) ((γ + 1 : ℝ) : ℂ) =
      ((∫ s in (0 : ℝ)..1, s ^ (-1 / 2 : ℝ) * (1 - s) ^ γ : ℝ) : ℂ) := by
    rw [Complex.betaIntegral, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le zero_le_one] at hs
    push_cast
    rw [Complex.ofReal_cpow hs.1, Complex.ofReal_cpow (by linarith [hs.2])]
    push_cast
    ring_nf
  rw [hI, ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul] at hB
  have hB' := Complex.ofReal_injective hB
  have hpos : 0 < Gamma (1 / 2 + (γ + 1)) := Gamma_pos_of_pos (by linarith)
  rw [eq_div_iff (by rw [show γ + 3 / 2 = 1 / 2 + (γ + 1) by ring]; exact hpos.ne'),
    ← Gamma_one_half_eq, show γ + 3 / 2 = 1 / 2 + (γ + 1) by ring, hB']
  ring

end HilbertTransform

open HilbertTransform

/-- `upper_bound.md`, (0.3): `M_γ = √π Γ(γ + 1) / Γ(γ + 3/2)` for `γ > -1`, by `s = x²` and the
beta integral. -/
theorem betaM_eq {γ : ℝ} (hγ : -1 < γ) :
    betaM γ = √π * Gamma (γ + 1) / Gamma (γ + 3 / 2) := by
  have hi := intervalIntegrable_one_sub_sq_rpow hγ
  have h₁ : IntervalIntegrable (fun x : ℝ => (1 - x ^ 2) ^ γ) volume (-1) 0 :=
    hi.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rw [mem_uIcc]; norm_num))
  have h₂ : IntervalIntegrable (fun x : ℝ => (1 - x ^ 2) ^ γ) volume 0 1 :=
    hi.mono_set (uIcc_subset_uIcc (by rw [mem_uIcc]; norm_num) right_mem_uIcc)
  -- `u^γ` is even
  have heven : ∫ x in (-1 : ℝ)..0, (1 - x ^ 2) ^ γ = ∫ x in (0 : ℝ)..1, (1 - x ^ 2) ^ γ := by
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := 1)
      (fun x : ℝ => (1 - x ^ 2) ^ γ)
    simp only [neg_sq, neg_zero] at h
    exact h.symm
  rw [betaM, ← intervalIntegral.integral_add_adjacent_intervals h₁ h₂, heven,
    integral_one_sub_sq_rpow_eq, integral_rpow_mul_one_sub_rpow_eq hγ]
  ring

namespace HilbertTransform

/-- `(2γ + 3) M_{γ+1} = (2γ + 2) M_γ`. -/
theorem betaM_add_one {γ : ℝ} (hγ : -1 < γ) :
    (2 * γ + 3) * betaM (γ + 1) = (2 * γ + 2) * betaM γ := by
  have h₁ : Gamma (γ + 1 + 1) = (γ + 1) * Gamma (γ + 1) := Gamma_add_one (by linarith)
  have h₂ : Gamma (γ + 3 / 2 + 1) = (γ + 3 / 2) * Gamma (γ + 3 / 2) := Gamma_add_one (by linarith)
  have hpos : 0 < Gamma (γ + 3 / 2) := Gamma_pos_of_pos (by linarith)
  rw [betaM_eq (by linarith), betaM_eq hγ, show γ + 1 + 3 / 2 = γ + 3 / 2 + 1 by ring, h₁, h₂,
    mul_div_assoc', mul_div_assoc', div_eq_div_iff (mul_pos (by linarith) hpos).ne' hpos.ne']
  ring

/-- `∫ x u(x)^γ = 0` by oddness. -/
theorem integral_mul_one_sub_sq_rpow (γ : ℝ) :
    ∫ x in (-1 : ℝ)..1, x * (1 - x ^ 2) ^ γ = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := -1) (b := 1)
    (fun x : ℝ => x * (1 - x ^ 2) ^ γ)
  simp only [neg_neg, neg_sq, neg_mul, intervalIntegral.integral_neg] at h
  linarith

/-- The finite Hilbert transform (6.1) of a function `f`, with the divided difference written as a
`dslope`, so that it is continuous through `x = t`. -/
noncomputable def hilbertOf (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ x in (-1 : ℝ)..1, -dslope f t x) + f t * log ((1 + t) / (1 - t))

/-- Off the diagonal, `-dslope f t x` is the divided difference `(f x - f t) / (t - x)`. -/
theorem neg_dslope_eq_div {f : ℝ → ℝ} {t x : ℝ} (h : x ≠ t) :
    -dslope f t x = (f x - f t) / (t - x) := by
  rw [dslope_of_ne f h, slope_def_field, show t - x = -(x - t) by ring, div_neg]

/-- `dslope f x s = ∫_0^1 f'(x + τ(s - x)) dτ` for `C¹` functions `f`. -/
theorem dslope_eq_integral {f : ℝ → ℝ} (hf : Differentiable ℝ f) (hf' : Continuous (deriv f))
    (x s : ℝ) :
    dslope f x s = ∫ τ in (0 : ℝ)..1, deriv f (x + τ * (s - x)) := by
  rcases eq_or_ne s x with rfl | hs
  · simp [dslope_same]
  · rw [dslope_of_ne f hs, slope_def_field]
    have hc : s - x ≠ 0 := sub_ne_zero.2 hs
    have h := intervalIntegral.integral_comp_mul_add (a := 0) (b := 1) (deriv f) hc x
    simp only [mul_zero, zero_add, mul_one, sub_add_cancel] at h
    rw [show (fun τ => deriv f (x + τ * (s - x))) = fun τ => deriv f ((s - x) * τ + x) by
      ext; ring_nf, h, intervalIntegral.integral_deriv_eq_sub' f rfl (fun y _ => hf y)
      hf'.continuousOn, smul_eq_mul]
    field_simp

/-- A Lipschitz bound for `s ↦ dslope f x s` from a bound on `f''` on a convex set. -/
theorem abs_dslope_sub_dslope_le {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (deriv f)) {S : Set ℝ} (hS : Convex ℝ S) {M : ℝ}
    (hM : ∀ y ∈ S, |deriv (deriv f) y| ≤ M) {x s₁ s₂ : ℝ} (hx : x ∈ S) (h₁ : s₁ ∈ S)
    (h₂ : s₂ ∈ S) :
    |dslope f x s₁ - dslope f x s₂| ≤ M * |s₁ - s₂| := by
  have hc : Continuous (deriv f) := hf'.continuous
  rw [dslope_eq_integral hf hc, dslope_eq_integral hf hc, ← intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun τ => deriv f (x + τ * (s₁ - x))).intervalIntegrable 0 1)
    ((by fun_prop : Continuous fun τ => deriv f (x + τ * (s₂ - x))).intervalIntegrable 0 1)]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x hx)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (C := M * |s₁ - s₂|)
    (f := fun τ => deriv f (x + τ * (s₁ - x)) - deriv f (x + τ * (s₂ - x))) ?_
  · simpa using h
  intro τ hτ
  rw [uIoc_of_le zero_le_one] at hτ
  have hmem : ∀ s ∈ S, x + τ * (s - x) ∈ S := fun s hs => by
    simpa [smul_eq_mul] using hS.add_smul_sub_mem hx hs ⟨hτ.1.le, hτ.2⟩
  have h := hS.norm_image_sub_le_of_norm_deriv_le (fun y _ => hf' y)
    (fun y hy => by simpa using hM y hy) (hmem s₂ h₂) (hmem s₁ h₁)
  simp only [Real.norm_eq_abs] at h ⊢
  refine h.trans ?_
  rw [show x + τ * (s₁ - x) - (x + τ * (s₂ - x)) = τ * (s₁ - s₂) by ring, abs_mul,
    abs_of_pos hτ.1]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) hτ.2) hM0

/-- `dslope` is symmetric in its two points. -/
theorem dslope_symm (f : ℝ → ℝ) (a b : ℝ) : dslope f a b = dslope f b a := by
  rcases eq_or_ne a b with rfl | h
  · rfl
  · rw [dslope_of_ne f h.symm, dslope_of_ne f h, slope_comm]

/-- The derivative of the finite Hilbert transform: for `f ∈ C²` vanishing at `±1`,
`(𝓗 f)' = 𝓗 f'` on `(-1, 1)`. Differentiation under the integral is justified by the Lipschitz
bound on `dslope`, and the boundary terms come from integrating `∂ₓ` of the divided difference. -/
theorem hasDerivAt_hilbertOf {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hf₁ : f 1 = 0) (hf₂ : f (-1) = 0)
    {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (hilbertOf f) (hilbertOf (deriv f) t) t := by
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hd' : Differentiable ℝ (deriv f) := (hf.deriv' (n := 1)).differentiable (by norm_num)
  have hc'' : Continuous (deriv (deriv f)) := (hf.deriv' (n := 1)).continuous_deriv le_rfl
  have hfm : Measurable f := hd.continuous.measurable
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hc''.continuousOn
  have ht₁ : t - 1 ≠ 0 := by linarith [ht.2]
  have ht₂ : t + 1 ≠ 0 := by linarith [ht.1]
  have ht₃ : 1 - t ≠ 0 := by linarith [ht.2]
  have ht₄ : 1 + t ≠ 0 := by linarith [ht.1]
  -- `-dslope g s` is continuous for differentiable `g`
  have hdslope : ∀ {g : ℝ → ℝ}, Differentiable ℝ g → ∀ s, Continuous fun x => -dslope g s x :=
    fun {g} hg s => (continuousOn_univ.1
      ((continuousOn_dslope Filter.univ_mem).2 ⟨hg.continuous.continuousOn, hg s⟩)).neg
  have hint : ∀ {g : ℝ → ℝ}, Continuous g → IntegrableOn g (Ioc (-1 : ℝ) 1) :=
    fun hg => hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  -- the `t`-derivative of the integrand, off the diagonal
  set F' : ℝ → ℝ := fun x => (f t - f x - deriv f t * (t - x)) / (t - x) ^ 2 with hF'
  have hF'meas : AEStronglyMeasurable F' (volume.restrict (Ioc (-1 : ℝ) 1)) :=
    Measurable.aestronglyMeasurable (by fun_prop)
  -- the Lipschitz bound
  have hlip : ∀ᵐ x ∂volume.restrict (Ioc (-1 : ℝ) 1),
      LipschitzOnWith (Real.nnabs M) (fun s => -dslope f s x) (Metric.ball t 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    refine LipschitzOnWith.of_dist_le_mul fun s₁ hs₁ s₂ hs₂ => ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs₁ hs₂
    have h := abs_dslope_sub_dslope_le hd hd' (convex_Icc (-2 : ℝ) 2)
      (fun y hy => by simpa using hM y hy) (x := x) (s₁ := s₁) (s₂ := s₂)
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [Real.dist_eq, Real.dist_eq, Real.coe_nnabs, dslope_symm f s₁, dslope_symm f s₂,
      show -dslope f x s₁ - -dslope f x s₂ = -(dslope f x s₁ - dslope f x s₂) by ring, abs_neg]
    exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self M) (abs_nonneg _))
  -- the derivative off the diagonal
  have hdiff : ∀ᵐ x ∂volume.restrict (Ioc (-1 : ℝ) 1),
      HasDerivAt (fun s => -dslope f s x) (F' x) t := by
    filter_upwards [(countable_singleton t).ae_notMem (volume.restrict (Ioc (-1 : ℝ) 1))]
      with x hx
    have hx : x ≠ t := hx
    have h := ((hasDerivAt_const t (f x)).sub (hd t).hasDerivAt).div
      ((hasDerivAt_id t).sub_const x) (sub_ne_zero.2 hx.symm)
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [isOpen_ne.mem_nhds hx.symm] with s hs
      exact neg_dslope_eq_div (Ne.symm hs)
    · simp only [hF', id, Pi.sub_apply]
      ring
  obtain ⟨hF'int, hI⟩ := hasDerivAt_integral_of_dominated_loc_of_lip (μ := volume.restrict
    (Ioc (-1 : ℝ) 1)) (F := fun s x => -dslope f s x) (bound := fun _ => M)
    (Metric.ball_mem_nhds t one_pos)
    (Filter.Eventually.of_forall fun s => (hdslope hd s).aestronglyMeasurable)
    (hint (hdslope hd t)) hF'meas hlip (hint continuous_const) hdiff
  -- integrate `∂ₓ` of the divided difference: `∂ₜ + ∂ₓ` is the divided difference of `f'`
  have hGd : ∀ x ∈ Ioo (-1 : ℝ) 1 \ {t},
      HasDerivAt (fun x => -dslope f t x) (-dslope (deriv f) t x - F' x) x := by
    intro x hx
    have hxt : x ≠ t := hx.2
    have h := ((hd x).hasDerivAt.sub_const (f t)).div ((hasDerivAt_id x).const_sub t)
      (sub_ne_zero.2 hxt.symm)
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [isOpen_ne.mem_nhds hxt] with y hy
      exact neg_dslope_eq_div hy
    · have hne : t - x ≠ 0 := sub_ne_zero.2 hxt.symm
      simp only [hF', id, neg_dslope_eq_div hxt]
      field_simp
      ring
  have hi₁ : IntervalIntegrable (fun x => -dslope (deriv f) t x) volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).2 (hint (hdslope hd' t))
  have hi₂ : IntervalIntegrable F' volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).2 hF'int
  have hFTC := integral_eq_of_hasDerivAt_off_countable_of_le (fun x => -dslope f t x)
    (fun x => -dslope (deriv f) t x - F' x) (by norm_num : (-1 : ℝ) ≤ 1) (countable_singleton t)
    (hdslope hd t).continuousOn hGd (hi₁.sub hi₂)
  rw [intervalIntegral.integral_sub hi₁ hi₂,
    neg_dslope_eq_div (by linarith [ht.2] : (1 : ℝ) ≠ t),
    neg_dslope_eq_div (by linarith [ht.1] : (-1 : ℝ) ≠ t), hf₁, hf₂] at hFTC
  simp only [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hFTC
  have hb : (0 - f t) / (t - 1) - (0 - f t) / (t - -1) = f t / (1 - t) + f t / (1 + t) := by
    rw [show t - -1 = 1 + t by ring]
    field_simp
    ring
  rw [hb] at hFTC
  -- the logarithmic term
  have hL := ((hasDerivAt_id t).const_add 1).div ((hasDerivAt_id t).const_sub 1) ht₃
  have hL' := (hd t).hasDerivAt.mul (hL.log (div_ne_zero ht₄ ht₃))
  have hI' : HasDerivAt (fun s => ∫ x in (-1 : ℝ)..1, -dslope f s x)
      (∫ x in Ioc (-1 : ℝ) 1, F' x) t := by
    simpa only [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using hI
  refine (hI'.add hL').congr_deriv ?_
  rw [hilbertOf, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  simp only [id, Pi.div_apply]
  rw [show (∫ x in Ioc (-1 : ℝ) 1, F' x) = (∫ x in Ioc (-1 : ℝ) 1, -dslope (deriv f) t x) -
    (f t / (1 - t) + f t / (1 + t)) by linarith]
  field_simp
  ring

/-- The divided difference `(u(x)^γ - u(t)^γ) / (t - x)` is integrable on `[-1, 1]` for
`γ > -1` and `t ∈ (-1, 1)`. -/
theorem intervalIntegrable_divDiff_rpow {γ : ℝ} (hγ : -1 < γ) {t : ℝ}
    (ht : t ∈ Ioo (-1 : ℝ) 1) :
    IntervalIntegrable (fun x => ((1 - x ^ 2) ^ γ - (1 - t ^ 2) ^ γ) / (t - x)) volume (-1) 1 := by
  set ε := (1 - |t|) / 2 with hε_def
  have htabs : |t| < 1 := abs_lt.2 ⟨ht.1, ht.2⟩
  have hε : 0 < ε := by rw [hε_def]; linarith
  have hlo : -1 < t - ε := by rw [hε_def]; linarith [neg_abs_le t]
  have hhi : t + ε < 1 := by rw [hε_def]; linarith [le_abs_self t]
  have hu := intervalIntegrable_one_sub_sq_rpow hγ
  -- away from `t`: an integrable function times a bounded continuous one
  have hfar : ∀ a b, -1 ≤ a → a ≤ b → b ≤ 1 → (∀ x ∈ Icc a b, ε ≤ |t - x|) →
      IntervalIntegrable (fun x => ((1 - x ^ 2) ^ γ - (1 - t ^ 2) ^ γ) / (t - x)) volume a b := by
    intro a b ha hab hb hx
    have hcont : ContinuousOn (fun x => (t - x)⁻¹) (uIcc a b) := by
      rw [uIcc_of_le hab]
      exact ContinuousOn.inv₀ (by fun_prop) fun x hx' =>
        abs_pos.1 (hε.trans_le (hx x hx'))
    have hsub : uIcc a b ⊆ uIcc (-1) 1 :=
      uIcc_subset_uIcc (by rw [mem_uIcc]; left; constructor <;> linarith)
        (by rw [mem_uIcc]; left; constructor <;> linarith)
    have h := ((hu.mono_set hsub).sub
      (intervalIntegrable_const (c := (1 - t ^ 2) ^ γ))).mul_continuousOn hcont
    exact h.congr fun x _ => by simp [div_eq_mul_inv]
  -- near `t`: the continuous `dslope`
  have hnear : IntervalIntegrable (fun x => ((1 - x ^ 2) ^ γ - (1 - t ^ 2) ^ γ) / (t - x)) volume
      (t - ε) (t + ε) := by
    have hpos : ∀ x ∈ Ioo (-1 : ℝ) 1, 0 < 1 - x ^ 2 := fun x hx => by nlinarith [hx.1, hx.2]
    have hc : ContinuousOn (fun x => -dslope (fun y : ℝ => (1 - y ^ 2) ^ γ) t x)
        (Icc (t - ε) (t + ε)) := by
      refine (((continuousOn_dslope (Ioo_mem_nhds ht.1 ht.2)).2 ⟨?_, ?_⟩).neg).mono
        (Icc_subset_Ioo hlo hhi)
      · exact ContinuousOn.rpow_const (by fun_prop) fun x hx => Or.inl (hpos x hx).ne'
      · exact DifferentiableAt.rpow_const (by fun_prop) (Or.inl (hpos t ht).ne')
    refine (hc.intervalIntegrable_of_Icc (by linarith)).congr_ae ?_
    filter_upwards [(countable_singleton t).ae_notMem _] with x hx
    exact neg_dslope_eq_div hx
  exact ((hfar (-1) (t - ε) le_rfl hlo.le (by linarith) fun x hx => by
    rw [abs_of_pos (by linarith [hx.2])]; linarith [hx.2]).trans hnear).trans
    (hfar (t + ε) 1 (by linarith) hhi.le le_rfl fun x hx => by
      rw [abs_of_neg (by linarith [hx.1])]; linarith [hx.1])

/-- `𝓗_γ` written with `dslope`. -/
theorem finiteHilbert_eq_hilbertOf (γ t : ℝ) :
    finiteHilbert γ t = hilbertOf (fun x => (1 - x ^ 2) ^ γ) t := by
  rw [finiteHilbert, hilbertOf]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(countable_singleton t).ae_notMem volume] with x hx _
  exact (neg_dslope_eq_div (f := fun x => (1 - x ^ 2) ^ γ) hx).symm

/-- `𝓗_γ` is odd. -/
theorem finiteHilbert_neg (γ t : ℝ) : finiteHilbert γ (-t) = -finiteHilbert γ t := by
  have h := intervalIntegral.integral_comp_neg (a := -1) (b := 1)
    (fun x : ℝ => ((1 - x ^ 2) ^ γ - (1 - (-t) ^ 2) ^ γ) / (-t - x))
  simp only [neg_neg, neg_sq] at h
  rw [finiteHilbert, finiteHilbert]
  simp only [neg_sq]
  rw [← h, show (1 + -t) / (1 - -t) = ((1 + t) / (1 - t))⁻¹ by
    rw [inv_div]; ring_nf, log_inv, neg_add, ← intervalIntegral.integral_neg]
  congr 1
  · refine intervalIntegral.integral_congr fun x _ => ?_
    rw [show -t - -x = -(t - x) by ring, div_neg]
  · ring

/-- `𝓗_{γ+1} = u 𝓗_γ + t M_γ`, from `u(x) - u(t) = (t - x)(t + x)`. -/
theorem finiteHilbert_add_one {γ : ℝ} (hγ : -1 < γ) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    finiteHilbert (γ + 1) t = (1 - t ^ 2) * finiteHilbert γ t + t * betaM γ := by
  have hD := intervalIntegrable_divDiff_rpow hγ ht
  have hu := intervalIntegrable_one_sub_sq_rpow hγ
  have hut : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hpt : ∀ᵐ x ∂volume, x ∈ uIoc (-1 : ℝ) 1 →
      ((1 - x ^ 2) ^ (γ + 1) - (1 - t ^ 2) ^ (γ + 1)) / (t - x) =
        t * (1 - x ^ 2) ^ γ + x * (1 - x ^ 2) ^ γ +
          (1 - t ^ 2) * (((1 - x ^ 2) ^ γ - (1 - t ^ 2) ^ γ) / (t - x)) := by
    filter_upwards [(countable_singleton t).ae_notMem volume] with x hxt hx
    rw [uIoc_of_le (by norm_num)] at hx
    have hne : t - x ≠ 0 := sub_ne_zero.2 (Ne.symm hxt)
    rw [rpow_add_one' (by nlinarith [hx.1, hx.2]) (by linarith),
      rpow_add_one' hut.le (by linarith)]
    field_simp
    ring
  rw [finiteHilbert, finiteHilbert, intervalIntegral.integral_congr_ae hpt,
    intervalIntegral.integral_add ((hu.const_mul t).add
      (hu.continuousOn_mul (g := fun x => x) (continuousOn_id' _))) (hD.const_mul _),
    intervalIntegral.integral_add (hu.const_mul t)
      (hu.continuousOn_mul (g := fun x => x) (continuousOn_id' _)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_mul_one_sub_sq_rpow, rpow_add_one' hut.le (by linarith), ← betaM]
  ring

/-- `𝓗(c x u(x)^γ) = c (t 𝓗_γ - M_γ)`, from `x u(x)^γ - t u(t)^γ = t (u(x)^γ - u(t)^γ) -
(t - x) u(x)^γ`. -/
theorem hilbertOf_mul_rpow {γ : ℝ} (hγ : -1 < γ) (c : ℝ) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    hilbertOf (fun x => c * (x * (1 - x ^ 2) ^ γ)) t = c * (t * finiteHilbert γ t - betaM γ) := by
  have hD := intervalIntegrable_divDiff_rpow hγ ht
  have hu := intervalIntegrable_one_sub_sq_rpow hγ
  have hpt : ∀ᵐ x ∂volume, x ∈ uIoc (-1 : ℝ) 1 →
      -dslope (fun x => c * (x * (1 - x ^ 2) ^ γ)) t x =
        c * (t * (((1 - x ^ 2) ^ γ - (1 - t ^ 2) ^ γ) / (t - x)) - (1 - x ^ 2) ^ γ) := by
    filter_upwards [(countable_singleton t).ae_notMem volume] with x hxt _
    have hne : t - x ≠ 0 := sub_ne_zero.2 (Ne.symm hxt)
    rw [neg_dslope_eq_div hxt]
    field_simp
    ring
  rw [hilbertOf, intervalIntegral.integral_congr_ae hpt, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hD.const_mul t) hu, intervalIntegral.integral_const_mul,
    finiteHilbert, ← betaM]
  ring

/-- `u^{-γ} 𝓗_γ - (2γ + 1) M_γ ∫_0^t u^{-γ-1}` has derivative zero, so the equation of
Lemma 6.1 together with `𝓗_γ(0) = 0` gives the closed form (6.2). -/
theorem finiteHilbert_eq_of_hasDerivAt {γ : ℝ}
    (hd : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt (finiteHilbert γ)
      (((2 * γ + 1) * betaM γ - 2 * γ * t * finiteHilbert γ t) / (1 - t ^ 2)) t)
    {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    finiteHilbert γ t =
      (2 * γ + 1) * betaM γ * (1 - t ^ 2) ^ γ * ∫ σ in (0 : ℝ)..t, (1 - σ ^ 2) ^ (-γ - 1) := by
  set c := (2 * γ + 1) * betaM γ
  have hpos : ∀ x ∈ Ioo (-1 : ℝ) 1, 0 < 1 - x ^ 2 := fun x hx => by nlinarith [hx.1, hx.2]
  have hsub : uIcc 0 t ⊆ Ioo (-1 : ℝ) 1 := by
    rcases le_total 0 t with h | h
    · rw [uIcc_of_le h]; exact Icc_subset_Ioo (by norm_num) ht.2
    · rw [uIcc_of_ge h]; exact Icc_subset_Ioo ht.1 (by norm_num)
  have hgc : ContinuousOn (fun σ : ℝ => (1 - σ ^ 2) ^ (-γ - 1)) (Ioo (-1) 1) :=
    ContinuousOn.rpow_const (by fun_prop) fun x hx => Or.inl (hpos x hx).ne'
  -- the derivative of `Φ = u^{-γ} 𝓗_γ - c J` vanishes
  have hΦ : ∀ s ∈ uIcc 0 t, HasDerivAt (fun s => (1 - s ^ 2) ^ (-γ) * finiteHilbert γ s -
      c * ∫ σ in (0 : ℝ)..s, (1 - σ ^ 2) ^ (-γ - 1)) 0 s := by
    intro s hs
    have hs' := hsub hs
    have hus := hpos s hs'
    have h₁ := ((hasDerivAt_pow 2 s).const_sub 1).rpow_const (p := -γ) (Or.inl hus.ne')
    have h₂ := intervalIntegral.integral_hasDerivAt_right
      (hgc.mono (hsub.trans' (uIcc_subset_uIcc_left hs))).intervalIntegrable
      (hgc.stronglyMeasurableAtFilter isOpen_Ioo s hs')
      (hgc.continuousAt (Ioo_mem_nhds hs'.1 hs'.2))
    refine ((h₁.mul (hd s hs')).sub (h₂.const_mul c)).congr_deriv ?_
    rw [show -γ - 1 = -γ - 1 by ring, rpow_sub_one hus.ne']
    push_cast
    field_simp
    ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hΦ intervalIntegrable_const
  have h0 : finiteHilbert γ 0 = 0 := by
    have := finiteHilbert_neg γ 0
    rw [neg_zero] at this
    linarith
  simp only [intervalIntegral.integral_zero, intervalIntegral.integral_same, h0, mul_zero,
    sub_zero] at hFTC
  have hut := hpos t ht
  have hinv : (1 - t ^ 2) ^ γ * (1 - t ^ 2) ^ (-γ) = 1 := by
    rw [← rpow_add hut, add_neg_cancel, rpow_zero]
  linear_combination (-(1 - t ^ 2) ^ γ) * hFTC - finiteHilbert γ t * hinv

/-- The equation of Lemma 6.1 for `β ≥ 2`, where `u^β ∈ C²`: by `hasDerivAt_hilbertOf`,
`𝓗_β' = 𝓗((u^β)') = -2β (t 𝓗_{β-1} - M_{β-1})`, and `𝓗_β = u 𝓗_{β-1} + t M_{β-1}`. -/
theorem hasDerivAt_finiteHilbert_of_two_le {β : ℝ} (hβ : 2 ≤ β) {t : ℝ}
    (ht : t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (finiteHilbert β)
      (((2 * β + 1) * betaM β - 2 * β * t * finiteHilbert β t) / (1 - t ^ 2)) t := by
  have hcd : ContDiff ℝ 2 fun x : ℝ => (1 - x ^ 2) ^ β :=
    (contDiff_rpow_const_of_le (n := 2) (by exact_mod_cast hβ)).comp (by fun_prop)
  have hderiv : deriv (fun x : ℝ => (1 - x ^ 2) ^ β) =
      fun x => -2 * β * (x * (1 - x ^ 2) ^ (β - 1)) := by
    funext x
    rw [(((hasDerivAt_pow 2 x).const_sub 1).rpow_const (p := β) (Or.inr (by linarith))).deriv]
    push_cast
    ring
  have h := hasDerivAt_hilbertOf hcd (by simp [zero_rpow (by linarith : β ≠ 0)])
    (by simp [zero_rpow (by linarith : β ≠ 0)]) ht
  rw [hderiv, hilbertOf_mul_rpow (by linarith) _ ht,
    show hilbertOf (fun x : ℝ => (1 - x ^ 2) ^ β) = finiteHilbert β from
      funext fun s => (finiteHilbert_eq_hilbertOf β s).symm] at h
  refine h.congr_deriv ?_
  have hR := finiteHilbert_add_one (γ := β - 1) (by linarith) ht
  have hM := betaM_add_one (γ := β - 1) (by linarith)
  rw [sub_add_cancel] at hR hM
  have hut : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
  rw [eq_div_iff hut]
  linear_combination (2 * β * t) * hR - hM

/-- `(2γ + 2) ∫_0^t u^{-γ-2} = (2γ + 1) ∫_0^t u^{-γ-1} + t u(t)^{-γ-1}`, by integrating
`(σ u(σ)^{-γ-1})'`. -/
theorem integral_one_sub_sq_rpow_recursion (γ : ℝ) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    (2 * γ + 2) * ∫ σ in (0 : ℝ)..t, (1 - σ ^ 2) ^ (-γ - 2) =
      (2 * γ + 1) * (∫ σ in (0 : ℝ)..t, (1 - σ ^ 2) ^ (-γ - 1)) + t * (1 - t ^ 2) ^ (-γ - 1) := by
  have hpos : ∀ x ∈ Ioo (-1 : ℝ) 1, 0 < 1 - x ^ 2 := fun x hx => by nlinarith [hx.1, hx.2]
  have hsub : uIcc 0 t ⊆ Ioo (-1 : ℝ) 1 := by
    rcases le_total 0 t with h | h
    · rw [uIcc_of_le h]; exact Icc_subset_Ioo (by norm_num) ht.2
    · rw [uIcc_of_ge h]; exact Icc_subset_Ioo ht.1 (by norm_num)
  have hc : ∀ p : ℝ, ContinuousOn (fun σ : ℝ => (1 - σ ^ 2) ^ p) (uIcc 0 t) := fun p =>
    ContinuousOn.rpow_const (by fun_prop) fun x hx => Or.inl (hpos x (hsub hx)).ne'
  have hd : ∀ s ∈ uIcc 0 t, HasDerivAt (fun s : ℝ => s * (1 - s ^ 2) ^ (-γ - 1))
      ((2 * γ + 2) * (1 - s ^ 2) ^ (-γ - 2) - (2 * γ + 1) * (1 - s ^ 2) ^ (-γ - 1)) s := by
    intro s hs
    have hus := hpos s (hsub hs)
    refine ((hasDerivAt_id s).mul (((hasDerivAt_pow 2 s).const_sub 1).rpow_const (p := -γ - 1)
      (Or.inl hus.ne'))).congr_deriv ?_
    rw [show -γ - 1 - 1 = -γ - 2 by ring, show -γ - 1 = -γ - 2 + 1 by ring,
      rpow_add_one hus.ne']
    simp only [id]
    push_cast
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((hc _).intervalIntegrable.const_mul _).sub ((hc _).intervalIntegrable.const_mul _))
  rw [intervalIntegral.integral_sub ((hc _).intervalIntegrable.const_mul _)
    ((hc _).intervalIntegrable.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  simp only [zero_mul, sub_zero] at h
  linarith

/-- The closed form passes from `γ + 1` to `γ`, by `𝓗_γ = (𝓗_{γ+1} - t M_γ)/u`. -/
theorem finiteHilbert_eq_of_add_one {γ : ℝ} (hγ : -1 < γ) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1)
    (h : finiteHilbert (γ + 1) t = (2 * (γ + 1) + 1) * betaM (γ + 1) * (1 - t ^ 2) ^ (γ + 1) *
      ∫ σ in (0 : ℝ)..t, (1 - σ ^ 2) ^ (-(γ + 1) - 1)) :
    finiteHilbert γ t =
      (2 * γ + 1) * betaM γ * (1 - t ^ 2) ^ γ * ∫ σ in (0 : ℝ)..t, (1 - σ ^ 2) ^ (-γ - 1) := by
  have hut : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hR := finiteHilbert_add_one hγ ht
  have hM := betaM_add_one hγ
  have hJ := integral_one_sub_sq_rpow_recursion γ ht
  have hA : (1 - t ^ 2) ^ (γ + 1) = (1 - t ^ 2) ^ γ * (1 - t ^ 2) := rpow_add_one hut.ne' γ
  have hB : (1 - t ^ 2) ^ (γ + 1) * (1 - t ^ 2) ^ (-γ - 1) = 1 := by
    rw [← rpow_add hut, show γ + 1 + (-γ - 1) = 0 by ring, rpow_zero]
  rw [show -(γ + 1) - 1 = -γ - 2 by ring, show 2 * (γ + 1) + 1 = 2 * γ + 3 by ring, hM] at h
  -- `u 𝓗_γ = u (2γ + 1) M_γ u^γ J_γ`
  have key : (1 - t ^ 2) * finiteHilbert γ t = (1 - t ^ 2) * ((2 * γ + 1) * betaM γ *
      (1 - t ^ 2) ^ γ * ∫ σ in (0 : ℝ)..t, (1 - σ ^ 2) ^ (-γ - 1)) := by
    linear_combination -hR + h + betaM γ * (1 - t ^ 2) ^ (γ + 1) * hJ +
      t * betaM γ * hB + (2 * γ + 1) * betaM γ * (∫ σ in (0 : ℝ)..t, (1 - σ ^ 2) ^ (-γ - 1)) * hA
  exact mul_left_cancel₀ hut.ne' key

/-- The closed form (6.2) for `γ + n ≥ 2`, by induction on `n`. -/
theorem finiteHilbert_eq_aux (n : ℕ) :
    ∀ γ : ℝ, -1 < γ → 2 ≤ γ + n → ∀ t ∈ Ioo (-1 : ℝ) 1, finiteHilbert γ t =
      (2 * γ + 1) * betaM γ * (1 - t ^ 2) ^ γ * ∫ σ in (0 : ℝ)..t, (1 - σ ^ 2) ^ (-γ - 1) := by
  induction n with
  | zero =>
    intro γ _ hγ t ht
    exact finiteHilbert_eq_of_hasDerivAt
      (fun s hs => hasDerivAt_finiteHilbert_of_two_le (by simpa using hγ) hs) ht
  | succ n ih =>
    intro γ hγ hγn t ht
    have hγn' : 2 ≤ γ + 1 + n := by push_cast at hγn; linarith
    exact finiteHilbert_eq_of_add_one hγ ht (ih (γ + 1) (by linarith) hγn' t ht)

end HilbertTransform

/-- `upper_bound.md`, Lemma 6.1, (6.2): `𝓗_γ(t) = (2γ + 1) M_γ u(t)^γ ∫_0^t u(σ)^{-γ-1} dσ`,
by integrating `(u^{-γ} 𝓗_γ)' = (2γ + 1) M_γ u^{-γ-1}` from `0`. -/
theorem finiteHilbert_eq {γ : ℝ} (hγ : -1 < γ) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    finiteHilbert γ t =
      (2 * γ + 1) * betaM γ * (1 - t ^ 2) ^ γ * ∫ σ in (0 : ℝ)..t, (1 - σ ^ 2) ^ (-γ - 1) :=
  finiteHilbert_eq_aux 3 γ hγ (by push_cast; linarith) t ht

namespace HilbertTransform

/-- The equation of Lemma 6.1 as a derivative, for every `γ > -1`, from the closed form. -/
theorem hasDerivAt_finiteHilbert {γ : ℝ} (hγ : -1 < γ) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (finiteHilbert γ)
      (((2 * γ + 1) * betaM γ - 2 * γ * t * finiteHilbert γ t) / (1 - t ^ 2)) t := by
  have hpos : ∀ x ∈ Ioo (-1 : ℝ) 1, 0 < 1 - x ^ 2 := fun x hx => by nlinarith [hx.1, hx.2]
  have hut := hpos t ht
  have hgc : ContinuousOn (fun σ : ℝ => (1 - σ ^ 2) ^ (-γ - 1)) (Ioo (-1) 1) :=
    ContinuousOn.rpow_const (by fun_prop) fun x hx => Or.inl (hpos x hx).ne'
  have hsub : uIcc 0 t ⊆ Ioo (-1 : ℝ) 1 := by
    rcases le_total 0 t with h | h
    · rw [uIcc_of_le h]; exact Icc_subset_Ioo (by norm_num) ht.2
    · rw [uIcc_of_ge h]; exact Icc_subset_Ioo ht.1 (by norm_num)
  have h₁ := ((hasDerivAt_pow 2 t).const_sub 1).rpow_const (p := γ) (Or.inl hut.ne')
  have h₂ := intervalIntegral.integral_hasDerivAt_right (hgc.mono hsub).intervalIntegrable
    (hgc.stronglyMeasurableAtFilter isOpen_Ioo t ht) (hgc.continuousAt (Ioo_mem_nhds ht.1 ht.2))
  have h := (h₁.const_mul ((2 * γ + 1) * betaM γ)).mul h₂
  refine (h.congr_of_eventuallyEq (f₁ := finiteHilbert γ) ?_).congr_deriv ?_
  · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    rw [finiteHilbert_eq hγ hs]
    rfl
  have hinv : (1 - t ^ 2) ^ γ * (1 - t ^ 2) ^ (-γ) = 1 := by
    rw [← rpow_add hut, add_neg_cancel, rpow_zero]
  rw [finiteHilbert_eq hγ ht, rpow_sub_one hut.ne', rpow_sub_one hut.ne']
  field_simp
  linear_combination ((2 * γ + 1) * betaM γ) * hinv

end HilbertTransform

/-- `upper_bound.md`, Lemma 6.1 (regularity): `𝓗_γ` is odd and `C¹` on `(-1, 1)`. -/
theorem finiteHilbert_odd_contDiffOn {γ : ℝ} (hγ : -1 < γ) :
    (∀ t ∈ Ioo (-1 : ℝ) 1, finiteHilbert γ (-t) = -finiteHilbert γ t) ∧
      ContDiffOn ℝ 1 (finiteHilbert γ) (Ioo (-1) 1) := by
  refine ⟨fun t _ => finiteHilbert_neg γ t, ?_⟩
  have hd : DifferentiableOn ℝ (finiteHilbert γ) (Ioo (-1) 1) := fun t ht =>
    (hasDerivAt_finiteHilbert hγ ht).differentiableAt.differentiableWithinAt
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨hd, by simp, ?_⟩
  rw [contDiffOn_zero]
  refine ContinuousOn.congr (f := fun t =>
    ((2 * γ + 1) * betaM γ - 2 * γ * t * finiteHilbert γ t) / (1 - t ^ 2)) ?_
    fun t ht => (hasDerivAt_finiteHilbert hγ ht).deriv
  exact ((continuousOn_const.sub ((continuousOn_const.mul continuousOn_id).mul
    hd.continuousOn)).div (by fun_prop)) fun t ht => by nlinarith [ht.1, ht.2]

/-- `upper_bound.md`, Lemma 6.1 (the equation): `u 𝓗_γ' + 2γ t 𝓗_γ = (2γ + 1) M_γ` on
`(-1, 1)`. The paper proves it from the equation `u F' + 2γ z F = (2γ + 1) M_γ` of the Cauchy
integral `F(z) = ∫ u^γ / (z - x)` and its boundary values `F(t + i0) = 𝓗_γ(t) - iπ u(t)^γ`. -/
theorem finiteHilbert_ode {γ : ℝ} (hγ : -1 < γ) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    (1 - t ^ 2) * deriv (finiteHilbert γ) t + 2 * γ * t * finiteHilbert γ t =
      (2 * γ + 1) * betaM γ := by
  have hut : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
  rw [(hasDerivAt_finiteHilbert hγ ht).deriv]
  field_simp
  ring

/-- `upper_bound.md`, Lemma 6.2: `G = 𝓗_{k-1/2}` on `(-1, 1)` for `0 < k < 1`, since the extra
term `u^k 𝓗_{-1/2}` vanishes. -/
theorem kernelG_eq_finiteHilbert {k : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1) {t : ℝ}
    (ht : t ∈ Ioo (-1 : ℝ) 1) :
    kernelG k t = finiteHilbert (k - 1 / 2) t := by
  have hut : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hA := intervalIntegrable_divDiff_rpow (γ := k - 1 / 2) (by linarith) ht
  have hB := intervalIntegrable_divDiff_rpow (γ := -1 / 2) (by norm_num) ht
  -- `𝓗_{-1/2} = 0`
  have h₀ := finiteHilbert_eq (γ := -1 / 2) (by norm_num) ht
  rw [show 2 * (-1 / 2 : ℝ) + 1 = 0 by norm_num, zero_mul, zero_mul, zero_mul] at h₀
  -- `L_k u^{-1/2}` splits into the two divided differences
  have hpt : ∀ᵐ x ∂volume, x ∈ uIoc (-1 : ℝ) 1 →
      divDiff k t x * (1 - x ^ 2) ^ (-1 / 2 : ℝ) =
        ((1 - x ^ 2) ^ (k - 1 / 2) - (1 - t ^ 2) ^ (k - 1 / 2)) / (t - x) -
          (1 - t ^ 2) ^ k *
            (((1 - x ^ 2) ^ (-1 / 2 : ℝ) - (1 - t ^ 2) ^ (-1 / 2 : ℝ)) / (t - x)) := by
    filter_upwards [(countable_singleton t).ae_notMem volume,
      (countable_singleton (1 : ℝ)).ae_notMem volume] with x hxt hx1 hx
    rw [uIoc_of_le (by norm_num)] at hx
    have hx' : x < 1 := lt_of_le_of_ne hx.2 hx1
    have hux : 0 < 1 - x ^ 2 := by nlinarith [hx.1]
    have hne : t - x ≠ 0 := sub_ne_zero.2 (Ne.symm hxt)
    rw [divDiff, neg_dslope_eq_div hxt, sub_eq_add_neg (k : ℝ) (1 / 2),
      rpow_add hux, rpow_add hut, show -(1 / 2 : ℝ) = -1 / 2 by ring]
    field_simp
    ring
  rw [kernelG, intervalIntegral.integral_congr_ae hpt, intervalIntegral.integral_sub hA
    (hB.const_mul _), intervalIntegral.integral_const_mul, finiteHilbert]
  rw [finiteHilbert] at h₀
  have hk : (1 - t ^ 2) ^ (k - 1 / 2) = (1 - t ^ 2) ^ k * (1 - t ^ 2) ^ (-1 / 2 : ℝ) := by
    rw [show k - 1 / 2 = k + -1 / 2 by ring, rpow_add hut]
  rw [hk]
  linear_combination (-(1 - t ^ 2) ^ k) * h₀

namespace HilbertTransform

/-- Near the endpoints, `|u(t)^{1/2} ∫_0^t u^{-k-1/2}| ≤ u(t)^ε M_{-k-ε}` with
`ε = (1 - k)/2`, since `u(t) ≤ u(σ)` for `σ` between `0` and `t`. -/
theorem abs_sqrt_mul_integral_le {k : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1) {t : ℝ}
    (ht : t ∈ Ioo (-1 : ℝ) 1) :
    |(1 - t ^ 2) ^ (1 / 2 : ℝ) * ∫ σ in (0 : ℝ)..t, (1 - σ ^ 2) ^ (-k - 1 / 2)| ≤
      (1 - t ^ 2) ^ ((1 - k) / 2) * betaM (-k - (1 - k) / 2) := by
  have hpos : ∀ x ∈ Ioo (-1 : ℝ) 1, 0 < 1 - x ^ 2 := fun x hx => by nlinarith [hx.1, hx.2]
  have hut := hpos t ht
  have hsub : uIcc 0 t ⊆ Ioo (-1 : ℝ) 1 := by
    rcases le_total 0 t with h | h
    · rw [uIcc_of_le h]; exact Icc_subset_Ioo (by norm_num) ht.2
    · rw [uIcc_of_ge h]; exact Icc_subset_Ioo ht.1 (by norm_num)
  have hc : ∀ p : ℝ, ContinuousOn (fun σ : ℝ => (1 - σ ^ 2) ^ p) (uIcc 0 t) := fun p =>
    ContinuousOn.rpow_const (by fun_prop) fun x hx => Or.inl (hpos x (hsub hx)).ne'
  have hg := intervalIntegrable_one_sub_sq_rpow (γ := -k - (1 - k) / 2) (by linarith)
  have hgI : IntegrableOn
      (fun σ : ℝ => (1 - t ^ 2) ^ ((1 - k) / 2) * (1 - σ ^ 2) ^ (-k - (1 - k) / 2))
      (Ioc (-1) 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).1 hg).const_mul _
  have hIoc : uIoc 0 t ⊆ Ioc (-1 : ℝ) 1 := fun x hx =>
    ⟨(hsub (uIoc_subset_uIcc hx)).1, (hsub (uIoc_subset_uIcc hx)).2.le⟩
  have hfi : IntervalIntegrable (fun σ : ℝ => (1 - t ^ 2) ^ (1 / 2 : ℝ) *
      (1 - σ ^ 2) ^ (-k - 1 / 2)) volume 0 t := (hc _).intervalIntegrable.const_mul _
  have hn := intervalIntegral.norm_integral_le_integral_norm_uIoc (a := 0) (b := t)
    (μ := volume) (f := fun σ : ℝ => (1 - t ^ 2) ^ (1 / 2 : ℝ) * (1 - σ ^ 2) ^ (-k - 1 / 2))
  rw [Real.norm_eq_abs] at hn
  rw [← intervalIntegral.integral_const_mul]
  refine hn.trans ?_
  refine (setIntegral_mono_on ?_ (hgI.mono_set hIoc) measurableSet_uIoc ?_).trans ?_
  · exact hfi.norm.def'
  · intro σ hσ
    have hσ' := hsub (uIoc_subset_uIcc hσ)
    have hus := hpos σ hσ'
    -- `u(t) ≤ u(σ)`
    have hle : 1 - t ^ 2 ≤ 1 - σ ^ 2 := by
      have : σ ^ 2 ≤ t ^ 2 := by
        rcases le_total 0 t with h | h
        · rw [uIoc_of_le h] at hσ; nlinarith [hσ.1, hσ.2]
        · rw [uIoc_of_ge h] at hσ; nlinarith [hσ.1, hσ.2]
      linarith
    have e₁ : (1 - t ^ 2) ^ (1 / 2 : ℝ) = (1 - t ^ 2) ^ ((1 - k) / 2) * (1 - t ^ 2) ^ (k / 2) := by
      rw [← rpow_add hut]
      ring_nf
    have e₂ : (1 - σ ^ 2) ^ (-k - (1 - k) / 2) =
        (1 - σ ^ 2) ^ (k / 2) * (1 - σ ^ 2) ^ (-k - 1 / 2) := by
      rw [← rpow_add hus]
      ring_nf
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_pos (rpow_pos_of_pos hut _)
      (rpow_pos_of_pos hus _)).le, e₁, e₂, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (rpow_le_rpow hut.le hle (by linarith : (0 : ℝ) ≤ k / 2)) (rpow_pos_of_pos hus _).le)
      (rpow_pos_of_pos hut _).le
  · refine (setIntegral_mono_set hgI ((ae_restrict_mem measurableSet_Ioc).mono fun x hx =>
      mul_nonneg (rpow_pos_of_pos hut _).le (rpow_nonneg (by nlinarith [hx.1, hx.2]) _))
      (ae_of_all _ hIoc)).trans_eq ?_
    rw [integral_const_mul, ← intervalIntegral.integral_of_le (by norm_num), ← betaM]

end HilbertTransform

/-- `upper_bound.md`, Lemma 6.3: `Λ_k = 2k M_{k-1/2} M_{-k}` for `0 < k < 1`. The paper uses
Tonelli; here the integrand is `2k M_{k-1/2}` times `t u^{-1/2} ∫_0^t u^{-k-1/2}`, which has the
antiderivative `-u^{1/2} ∫_0^t u^{-k-1/2} + ∫_0^t u^{-k}`. -/
theorem lambdaK_eq {k : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1) :
    lambdaK k = 2 * k * betaM (k - 1 / 2) * betaM (-k) := by
  have hpos : ∀ x ∈ Ioo (-1 : ℝ) 1, 0 < 1 - x ^ 2 := fun x hx => by nlinarith [hx.1, hx.2]
  set J : ℝ → ℝ := fun t => ∫ σ in (0 : ℝ)..t, (1 - σ ^ 2) ^ (-k - 1 / 2) with hJ
  set A : ℝ → ℝ := fun t => t * (1 - t ^ 2) ^ (-1 / 2 : ℝ) * J t with hA
  -- the integrand is `2k M_{k-1/2} A` on `(-1, 1)`
  have hpt : ∀ᵐ t ∂volume, t ∈ uIoc (-1 : ℝ) 1 →
      t * (1 - t ^ 2) ^ (-k) * kernelG k t = 2 * k * betaM (k - 1 / 2) * A t := by
    filter_upwards [(countable_singleton (1 : ℝ)).ae_notMem volume] with t ht1 ht
    rw [uIoc_of_le (by norm_num)] at ht
    have ht' : t ∈ Ioo (-1 : ℝ) 1 := ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
    have hut := hpos t ht'
    rw [kernelG_eq_finiteHilbert hk₀ hk₁ ht', finiteHilbert_eq (by linarith) ht',
      show -(k - 1 / 2) - 1 = -k - 1 / 2 by ring, show 2 * (k - 1 / 2) + 1 = 2 * k by ring, hA]
    have h : (1 - t ^ 2) ^ (-k) * (1 - t ^ 2) ^ (k - 1 / 2) = (1 - t ^ 2) ^ (-1 / 2 : ℝ) := by
      rw [← rpow_add hut]
      ring_nf
    simp only
    linear_combination (2 * k * betaM (k - 1 / 2) * t * J t) * h
  rw [lambdaK, intervalIntegral.integral_congr_ae hpt, intervalIntegral.integral_const_mul]
  congr 1
  -- `W = -u^{1/2} J + ∫_0^t u^{-k}` is an antiderivative of `A`, continuous on `[-1, 1]`
  set F : ℝ → ℝ := fun t => -((1 - t ^ 2) ^ (1 / 2 : ℝ) * J t) with hF
  set K : ℝ → ℝ := fun t => ∫ σ in (0 : ℝ)..t, (1 - σ ^ 2) ^ (-k) with hK
  have hKi := intervalIntegrable_one_sub_sq_rpow (γ := -k) (by linarith)
  have hJc : ContinuousOn (fun σ : ℝ => (1 - σ ^ 2) ^ (-k - 1 / 2)) (Ioo (-1) 1) :=
    ContinuousOn.rpow_const (by fun_prop) fun x hx => Or.inl (hpos x hx).ne'
  have hKc : ContinuousOn (fun σ : ℝ => (1 - σ ^ 2) ^ (-k)) (Ioo (-1) 1) :=
    ContinuousOn.rpow_const (by fun_prop) fun x hx => Or.inl (hpos x hx).ne'
  have hsub : ∀ t ∈ Ioo (-1 : ℝ) 1, uIcc 0 t ⊆ Ioo (-1 : ℝ) 1 := fun t ht => by
    rcases le_total 0 t with h | h
    · rw [uIcc_of_le h]; exact Icc_subset_Ioo (by norm_num) ht.2
    · rw [uIcc_of_ge h]; exact Icc_subset_Ioo ht.1 (by norm_num)
  have hderiv : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun t => F t + K t) (A t) t := by
    intro t ht
    have hut := hpos t ht
    have h₁ := ((hasDerivAt_pow 2 t).const_sub 1).rpow_const (p := 1 / 2) (Or.inl hut.ne')
    have h₂ := intervalIntegral.integral_hasDerivAt_right (hJc.mono (hsub t ht)).intervalIntegrable
      (hJc.stronglyMeasurableAtFilter isOpen_Ioo t ht) (hJc.continuousAt (Ioo_mem_nhds ht.1 ht.2))
    have h₃ := intervalIntegral.integral_hasDerivAt_right (hKc.mono (hsub t ht)).intervalIntegrable
      (hKc.stronglyMeasurableAtFilter isOpen_Ioo t ht) (hKc.continuousAt (Ioo_mem_nhds ht.1 ht.2))
    refine ((h₁.mul h₂).neg.add h₃).congr_deriv ?_
    have h : (1 - t ^ 2) ^ (1 / 2 : ℝ) * (1 - t ^ 2) ^ (-k - 1 / 2) = (1 - t ^ 2) ^ (-k) := by
      rw [← rpow_add hut]
      ring_nf
    rw [show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num, hA]
    push_cast
    linear_combination (-1) * h
  -- the bound near the endpoints gives continuity of `F` at `±1`
  have hbound : ∀ t ∈ Icc (-1 : ℝ) 1, ‖F t‖ ≤
      (1 - t ^ 2) ^ ((1 - k) / 2) * betaM (-k - (1 - k) / 2) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst h
      simp [hF, zero_rpow (by linarith : (1 - k) / 2 ≠ 0)]
    rcases eq_or_lt_of_le ht.2 with h' | h'
    · subst h'
      simp [hF, zero_rpow (by linarith : (1 - k) / 2 ≠ 0)]
    rw [hF, norm_neg, Real.norm_eq_abs]
    exact abs_sqrt_mul_integral_le hk₀ hk₁ ⟨h, h'⟩
  have hFc : ContinuousOn F (Icc (-1) 1) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst h
      have hF0 : F (-1) = 0 := by simp [hF, zero_rpow]
      rw [ContinuousWithinAt, hF0]
      refine squeeze_zero_norm' (eventually_nhdsWithin_of_forall hbound) ?_
      have hc : ContinuousAt (fun t : ℝ => (1 - t ^ 2) ^ ((1 - k) / 2) *
          betaM (-k - (1 - k) / 2)) (-1) :=
        ((continuousAt_rpow_const _ _ (Or.inr (by linarith))).comp (by fun_prop)).mul
          continuousAt_const
      simpa [zero_rpow (by linarith : (1 - k) / 2 ≠ 0)] using hc.tendsto.mono_left
        nhdsWithin_le_nhds
    rcases eq_or_lt_of_le ht.2 with h' | h'
    · subst h'
      have hF0 : F 1 = 0 := by simp [hF, zero_rpow]
      rw [ContinuousWithinAt, hF0]
      refine squeeze_zero_norm' (eventually_nhdsWithin_of_forall hbound) ?_
      have hc : ContinuousAt (fun t : ℝ => (1 - t ^ 2) ^ ((1 - k) / 2) *
          betaM (-k - (1 - k) / 2)) 1 :=
        ((continuousAt_rpow_const _ _ (Or.inr (by linarith))).comp (by fun_prop)).mul
          continuousAt_const
      simpa [zero_rpow (by linarith : (1 - k) / 2 ≠ 0)] using hc.tendsto.mono_left
        nhdsWithin_le_nhds
    have hd := (hderiv t ⟨h, h'⟩).continuousAt
    have hKt : ContinuousAt K t := (intervalIntegral.integral_hasDerivAt_right
      (hKc.mono (hsub t ⟨h, h'⟩)).intervalIntegrable
      (hKc.stronglyMeasurableAtFilter isOpen_Ioo t ⟨h, h'⟩)
      (hKc.continuousAt (Ioo_mem_nhds h h'))).continuousAt
    have e : (fun s => (F s + K s) - K s) = F := funext fun s => add_sub_cancel_right _ _
    rw [← e]
    exact (hd.sub hKt).continuousWithinAt
  have hWc : ContinuousOn (fun t => F t + K t) (Icc (-1) 1) := by
    refine hFc.add ?_
    have := intervalIntegral.continuousOn_primitive_interval' hKi
      (by rw [mem_uIcc]; norm_num : (0 : ℝ) ∈ uIcc (-1) 1)
    rwa [uIcc_of_le (by norm_num)] at this
  -- `A ≥ 0`, since `J(t)` has the sign of `t`
  have hA0 : ∀ t ∈ Ioo (-1 : ℝ) 1, 0 ≤ A t := by
    intro t ht
    have hJp : ∀ σ ∈ uIcc 0 t, 0 ≤ (1 - σ ^ 2) ^ (-k - 1 / 2) := fun σ hσ =>
      (rpow_pos_of_pos (hpos σ (hsub t ht hσ)) _).le
    have h2 : 0 ≤ (1 - t ^ 2) ^ (-1 / 2 : ℝ) := (rpow_pos_of_pos (hpos t ht) _).le
    show 0 ≤ t * (1 - t ^ 2) ^ (-1 / 2 : ℝ) * J t
    rcases le_total 0 t with h | h
    · have : 0 ≤ J t := intervalIntegral.integral_nonneg h fun σ hσ => hJp σ (by
        rw [uIcc_of_le h]; exact hσ)
      exact mul_nonneg (mul_nonneg h h2) this
    · have : J t ≤ 0 := by
        show ∫ σ in (0 : ℝ)..t, (1 - σ ^ 2) ^ (-k - 1 / 2) ≤ 0
        rw [intervalIntegral.integral_symm, neg_nonpos]
        exact intervalIntegral.integral_nonneg h fun σ hσ => hJp σ (by
          rw [uIcc_of_ge h]; exact hσ)
      exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h h2) this
  have hAi := intervalIntegral.integrableOn_deriv_of_nonneg hWc hderiv hA0
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hWc hderiv
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).2 hAi)]
  simp only [hF, hK, hJ]
  norm_num [zero_rpow]
  rw [intervalIntegral.integral_symm (-1) 0, sub_neg_eq_add, add_comm,
    intervalIntegral.integral_add_adjacent_intervals (hKi.mono_set (uIcc_subset_uIcc
      left_mem_uIcc (by rw [mem_uIcc]; norm_num))) (hKi.mono_set (uIcc_subset_uIcc
      (by rw [mem_uIcc]; norm_num) right_mem_uIcc)), betaM]

/-- `upper_bound.md`, §6.2, (5.3) for `1 < a < 2`: `(a - 1)/π · Λ_{2-a} = c(a)`, from Lemma 6.3,
`M_γ = √π Γ(γ+1)/Γ(γ+3/2)` and the recurrence of `Γ`. -/
theorem lambdaK_two_sub_eq_jacobiConstant {a : ℝ} (ha₁ : 1 < a) (ha₂ : a < 2) :
    (a - 1) / π * lambdaK (2 - a) = jacobiConstant a := by
  rw [lambdaK_eq (by linarith) (by linarith), betaM_eq (by linarith), betaM_eq (by linarith),
    jacobiConstant]
  have hπ : 0 < π := pi_pos
  have h₁ : Gamma a = (a - 1) * Gamma (a - 1) := by
    have h := Gamma_add_one (s := a - 1) (by linarith)
    rwa [sub_add_cancel] at h
  have h₂ : Gamma (2 - a + 1) = (2 - a) * Gamma (2 - a) := Gamma_add_one (by linarith)
  have hg₁ : 0 < Gamma (a - 1 / 2) := Gamma_pos_of_pos (by linarith)
  have hg₂ : 0 < Gamma (2 - a) := Gamma_pos_of_pos (by linarith)
  have hs : √π * √π = π := mul_self_sqrt hπ.le
  rw [show 2 - a - 1 / 2 + 1 = 5 / 2 - a by ring, show 2 - a - 1 / 2 + 3 / 2 = 2 - a + 1 by ring,
    show -(2 - a) + 1 = a - 1 by ring, show -(2 - a) + 3 / 2 = a - 1 / 2 by ring, h₂, h₁]
  have h2a : 2 - a ≠ 0 := by linarith
  generalize Gamma (5 / 2 - a) = g₁ at *
  generalize Gamma (a - 1) = g₂ at *
  generalize Gamma (2 - a) = g₃ at *
  generalize Gamma (a - 1 / 2) = g₄ at *
  generalize √π = r at *
  field_simp
  linear_combination ((a - 1) * g₁ * g₂) * hs

end Erdos1131
