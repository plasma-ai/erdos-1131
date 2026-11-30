module

public import Erdos1131.Upper.HilbertTransform

/-!
# The limit of the Jacobi–Lobatto family and the upper bound (upper bound, §5 and §7.2)

For `1 < a < 3/2` put `k = 2 - a ∈ (1/2, 1)` and `Ψ(θ) = cos θ sin^{1-2k} θ g(θ)`, so that
`∫_0^π Ψ = Λ_k`. By (2.1), `m D_m = m · 2E(1)v(1)V_m + ∑_j m σ_j` with the interior terms
`σ_j = 2(a - 1) t_j v_j / u_j · H_2(t_j)`. For `δ ∈ [K/N, π/4]` (`upper_bound.md`,
Proposition 5.1 and Lemma 5.2):

* the nodes with `θ̂_j < δ` contribute at most `C δ^{2-2k}`;
* the bulk nodes give `(a - 1)/π ∫_δ^{π-δ} Ψ` up to `C δ⁻⁵ / m`;
* the tail `∫_{θ̂ < δ} |Ψ|` is at most `C δ^{2-2k}`;
* the endpoint term is `O(m^{2-2a} + (1 + log m)/m)`.

With `δ = m^{-1/6}` this gives `m D_m → (a - 1)/π · Λ_{2-a} = c(a)` (Theorem 1), and at `a = 5/4`
the bound `minI n ≤ I_n(5/4) = 2 - c*/n + o(1/n)` (Corollary 3).

The edge sum is bounded through the counting bound (3.1): `x^{-β} = δ^{-β} + ∫_x^δ β r^{-β-1} dr`
summed under the integral. The endpoint term splits `[-1, 1]` at `±(1 - m⁻²)`. Helper lemmas
are in the namespace `Erdos1131.Limit`.
-/

@[expose] public section

open Filter Finset MeasureTheory Polynomial Real Set Topology

namespace Erdos1131

/-- The limiting density `Ψ(θ) = cos θ sin^{1-2k} θ g(θ)` of the interior sum. -/
noncomputable def limitDensity (k θ : ℝ) : ℝ :=
  cos θ * sin θ ^ (1 - 2 * k) * kernelAngle k θ

namespace Limit

/-- `g` is differentiable on `[δ, π - δ]`, with `|g| ≤ C δ⁻¹` and `|g'| ≤ C δ⁻⁴` there (from
`kernelAngle_bulk_bounds` on the larger interval `[δ/2, π - δ/2]`). -/
theorem kernelAngle_hasDerivAt_bounds {k : ℝ} (hk₀ : 1 / 2 < k) (hk₁ : k < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ ∈ Ioc 0 (π / 4), ∀ θ ∈ Icc δ (π - δ),
      HasDerivAt (kernelAngle k) (deriv (kernelAngle k) θ) θ ∧
        |kernelAngle k θ| ≤ C / δ ∧ |deriv (kernelAngle k) θ| ≤ C / δ ^ 4 := by
  obtain ⟨C, hC⟩ := kernelAngle_bulk_bounds hk₀ hk₁
  have hpi := pi_pos
  -- `C ≥ 0`, from the bound at `θ = π/2`
  have hC0 : 0 ≤ C := by
    have h := (hC (π / 4) ⟨by positivity, le_rfl⟩).2 (π / 2) ⟨by linarith, by linarith⟩
    have := (abs_nonneg _).trans h.1
    rwa [le_div_iff₀ (by positivity), zero_mul] at this
  refine ⟨16 * C, by positivity, fun δ hδ θ hθ => ?_⟩
  have hδ2 : δ / 2 ∈ Ioc 0 (π / 4) := ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
  obtain ⟨hcd, hb⟩ := hC (δ / 2) hδ2
  have hθ' : θ ∈ Icc (δ / 2) (π - δ / 2) := ⟨by linarith [hθ.1, hδ.1], by linarith [hθ.2, hδ.1]⟩
  have hdiff : DifferentiableAt ℝ (kernelAngle k) θ :=
    (hcd.differentiableOn (by norm_num) θ hθ').differentiableAt
      (Icc_mem_nhds (by linarith [hθ.1, hδ.1]) (by linarith [hθ.2, hδ.1]))
  obtain ⟨h₁, h₂⟩ := hb θ hθ'
  refine ⟨hdiff.hasDerivAt, h₁.trans ?_, h₂.trans ?_⟩
  · rw [div_le_div_iff₀ (by linarith [hδ.1]) hδ.1]
    nlinarith [hδ.1]
  · rw [div_pow, div_div_eq_mul_div, mul_comm]
    exact le_of_eq (by ring)

/-- `g` is continuous on `(0, π)`. -/
theorem continuousOn_kernelAngle {k : ℝ} (hk₀ : 1 / 2 < k) (hk₁ : k < 1) :
    ContinuousOn (kernelAngle k) (Ioo 0 π) := by
  obtain ⟨C, -, hC⟩ := kernelAngle_hasDerivAt_bounds hk₀ hk₁
  intro θ hθ
  have hpi := pi_pos
  set δ := min (min θ (π - θ)) (π / 4)
  have hδ : δ ∈ Ioc 0 (π / 4) := ⟨lt_min (lt_min hθ.1 (by linarith [hθ.2])) (by positivity),
    min_le_right _ _⟩
  have h₁ : δ ≤ min θ (π - θ) := min_le_left _ _
  have h₂ : min θ (π - θ) ≤ θ := min_le_left _ _
  have h₃ : min θ (π - θ) ≤ π - θ := min_le_right _ _
  have hθδ : θ ∈ Icc δ (π - δ) := ⟨by linarith, by linarith⟩
  exact (hC δ hδ θ hθδ).1.continuousAt.continuousWithinAt

/-- `Ψ` is continuous on `(0, π)`. -/
theorem continuousOn_limitDensity {k : ℝ} (hk₀ : 1 / 2 < k) (hk₁ : k < 1) :
    ContinuousOn (limitDensity k) (Ioo 0 π) := by
  refine (continuousOn_cos.mul (ContinuousOn.rpow_const continuousOn_sin fun θ hθ =>
    Or.inl (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne')).mul (continuousOn_kernelAngle hk₀ hk₁)

/-- `|Ψ(θ)| ≤ C sin^{1-2k} θ` on `(0, π)`, from (4.2). -/
theorem abs_limitDensity_le {k : ℝ} (hk₀ : 1 / 2 < k) (hk₁ : k < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ ∈ Ioo 0 π, |limitDensity k θ| ≤ C * sin θ ^ (1 - 2 * k) := by
  obtain ⟨C, hC⟩ := integral_abs_divDiff_le hk₀ hk₁
  have hC0 : 0 ≤ C := (intervalIntegral.integral_nonneg pi_pos.le fun _ _ => abs_nonneg _).trans
    (hC (π / 2) ⟨by linarith [pi_pos], by linarith [pi_pos]⟩)
  refine ⟨C, hC0, fun θ hθ => ?_⟩
  have hs := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hg : |kernelAngle k θ| ≤ C :=
    (intervalIntegral.abs_integral_le_integral_abs pi_pos.le).trans (hC θ hθ)
  rw [limitDensity, abs_mul, abs_mul, abs_of_pos (rpow_pos_of_pos hs _)]
  calc |cos θ| * sin θ ^ (1 - 2 * k) * |kernelAngle k θ| ≤ 1 * sin θ ^ (1 - 2 * k) * C := by
        gcongr
        exact abs_cos_le_one θ
    _ = C * sin θ ^ (1 - 2 * k) := by ring

/-- A sum of `x_i^{-β}` over points `0 < x_i < δ` with at most `A r` points below each
`r ≤ δ` is at most `A δ^{1-β} / (1 - β)`, by writing `x^{-β} = δ^{-β} + ∫_x^δ β r^{-β-1} dr`
and summing under the integral. -/
theorem sum_rpow_neg_le_of_card {ι : Type*} (s : Finset ι) (x : ι → ℝ) {β δ A : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β < 1) (hδ : 0 < δ) (hx : ∀ i ∈ s, 0 < x i ∧ x i < δ)
    (hA : ∀ r, 0 < r → r ≤ δ → ((s.filter fun i => x i < r).card : ℝ) ≤ A * r) :
    ∑ i ∈ s, x i ^ (-β) ≤ A * δ ^ (1 - β) / (1 - β) := by
  have hA0 : 0 ≤ A := by
    have := (Nat.cast_nonneg _).trans (hA δ hδ le_rfl)
    exact nonneg_of_mul_nonneg_left this hδ
  set φ : ℝ → ℝ := fun r => β * r ^ (-β - 1)
  -- each term is `δ^{-β}` plus an integral over `(x_i, δ]`
  have hterm : ∀ i ∈ s, x i ^ (-β) =
      δ ^ (-β) + ∫ r in Ioc 0 δ, (Ioi (x i)).indicator φ r := by
    intro i hi
    obtain ⟨hx₀, hxδ⟩ := hx i hi
    have hset : Ioc 0 δ ∩ Ioi (x i) = Ioc (x i) δ := by
      ext r
      simp only [mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi]
      constructor
      · rintro ⟨⟨-, h₂⟩, h₃⟩
        exact ⟨h₃, h₂⟩
      · rintro ⟨h₁, h₂⟩
        exact ⟨⟨hx₀.trans h₁, h₂⟩, h₁⟩
    have h0 : (0 : ℝ) ∉ uIcc (x i) δ := by
      rw [uIcc_of_le hxδ.le]
      exact fun h => by linarith [h.1]
    rw [setIntegral_indicator measurableSet_Ioi, hset, ← intervalIntegral.integral_of_le hxδ.le,
      intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by linarith, h0⟩),
      show -β - 1 + 1 = -β by ring]
    field_simp
    ring
  have hint : ∀ i ∈ s, Integrable ((Ioi (x i)).indicator φ) (volume.restrict (Ioc 0 δ)) := by
    intro i hi
    obtain ⟨hx₀, hxδ⟩ := hx i hi
    rw [integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioi]
    refine (ContinuousOn.integrableOn_Icc (a := x i) (b := δ) ?_).mono_set ?_
    · exact continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun r hr =>
        Or.inl (by linarith [hr.1]))
    · rintro r ⟨h₁, -, h₂⟩
      exact ⟨le_of_lt h₁, h₂⟩
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← integral_finsetSum s hint]
  -- the sum of indicators is the counting function times `φ`
  have hcount : ∀ r ∈ Ioc 0 δ, ∑ i ∈ s, (Ioi (x i)).indicator φ r ≤ A * β * r ^ (-β) := by
    intro r hr
    have hsum : ∑ i ∈ s, (Ioi (x i)).indicator φ r =
        ((s.filter fun i => x i < r).card : ℝ) * φ r := by
      simp only [Set.indicator_apply, Set.mem_Ioi, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul]
    rw [hsum]
    have hφ : 0 ≤ φ r := mul_nonneg hβ₀.le (rpow_nonneg hr.1.le _)
    calc ((s.filter fun i => x i < r).card : ℝ) * φ r ≤ A * r * φ r :=
          mul_le_mul_of_nonneg_right (hA r hr.1 hr.2) hφ
      _ = A * β * r ^ (-β) := by
          have hr0 : r ≠ 0 := hr.1.ne'
          simp only [φ]
          rw [show -β - 1 = -β + -1 by ring, rpow_add hr.1, rpow_neg_one]
          field_simp
  have hgi : IntegrableOn (fun r : ℝ => A * β * r ^ (-β)) (Ioc 0 δ) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le).1
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul _
  have hle := setIntegral_mono_on (integrable_finsetSum s hint) hgi measurableSet_Ioc hcount
  rw [integral_const_mul, ← intervalIntegral.integral_of_le hδ.le (f := fun r => r ^ (-β)),
    integral_rpow (Or.inl (by linarith)), zero_rpow (by linarith),
    show -β + 1 = 1 - β by ring] at hle
  have hcard : (s.card : ℝ) ≤ A * δ := by
    have h := hA δ hδ le_rfl
    rwa [Finset.filter_true_of_mem fun i hi => (hx i hi).2] at h
  have hδβ : δ ^ (-β) * δ = δ ^ (1 - β) := by
    rw [show 1 - β = -β + 1 by ring, rpow_add_one hδ.ne']
  calc (s.card : ℝ) * δ ^ (-β) + ∫ r in Ioc 0 δ, ∑ i ∈ s, (Ioi (x i)).indicator φ r
      ≤ A * δ * δ ^ (-β) + A * β * ((δ ^ (1 - β) - 0) / (1 - β)) :=
        add_le_add (mul_le_mul_of_nonneg_right hcard (rpow_nonneg hδ.le _)) hle
    _ = A * δ ^ (1 - β) / (1 - β) := by
        have h1β : 1 - β ≠ 0 := by linarith
        rw [← hδβ]
        field_simp
        ring

/-- The zeros of `P` lie in `(-1, 1)`. -/
theorem mem_Ioo_of_mem_jacobiZeros {a : ℝ} (ha : -1 < a) {m : ℕ} {t : ℝ}
    (ht : t ∈ jacobiZeros a m) : t ∈ Set.Ioo (-1 : ℝ) 1 :=
  (jacobi_roots a m ha).2.2 t (Multiset.mem_toFinset.1 ht)

/-- The angle of a zero of `P` lies in `(0, π)`. -/
theorem arccos_mem_Ioo_of_mem_jacobiZeros {a : ℝ} (ha : -1 < a) {m : ℕ} {t : ℝ}
    (ht : t ∈ jacobiZeros a m) : arccos t ∈ Set.Ioo 0 π := by
  have h := mem_Ioo_of_mem_jacobiZeros ha ht
  exact ⟨arccos_pos.2 h.2, arccos_lt_pi.2 h.1⟩

/-- (0.2): `2θ̂/π ≤ sin θ` on `[0, π]`. -/
theorem mul_angleDist_le_sin {θ : ℝ} (hθ : θ ∈ Icc 0 π) : 2 / π * angleDist θ ≤ sin θ := by
  have hpi := pi_pos
  rcases le_total θ (π / 2) with h | h
  · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans
      (mul_le_sin hθ.1 h)
  · rw [← sin_pi_sub]
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans
      (mul_le_sin (by linarith [hθ.2]) (by linarith))

/-- `θ̂ > 0` for `θ ∈ (0, π)`. -/
theorem angleDist_pos {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) : 0 < angleDist θ :=
  lt_min hθ.1 (by linarith [hθ.2])

/-- Per-node bound behind the edge estimate: `m |σ_j| ≤ (D/m) θ̂_j^{2a-3}`, from (5.2) and
Proposition 4.3(a). -/
theorem mul_abs_interiorTerm_le {a : ℝ} (ha₁ : 1 < a) (ha₂ : a < 3 / 2) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ t ∈ jacobiZeros a m,
      m * |interiorTerm a m t| ≤ D / m * angleDist (arccos t) ^ (2 * a - 3) := by
  obtain ⟨c, Cκ, hc, mκ, hκ⟩ := prueferKappa_bounds (a := a) (by linarith) (by linarith)
  obtain ⟨CH, mH, hH⟩ := abs_mul_jacobiCauchy_two_le ha₁ ha₂
  have hpi := pi_pos
  have hε : 0 < liouvilleEps a := by
    rw [liouvilleEps, liouvilleC]
    nlinarith
  set D := 2 * (a - 1) * max CH 0 / (c * liouvilleEps a) * (2 / π) ^ (2 * a - 3)
  have ha0 : 0 < a - 1 := by linarith
  have hD : 0 ≤ D := mul_nonneg (div_nonneg (mul_nonneg (by linarith) (le_max_right _ _))
    (mul_pos hc hε).le) (rpow_nonneg (by positivity) _)
  refine ⟨D, hD, max (max mκ mH) 1, fun m hm t ht => ?_⟩
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast le_of_max_le_right hm
  have hm1' : 1 ≤ m := by exact_mod_cast hm1
  have hm0 : (0 : ℝ) < m := by linarith
  have hκm := (hκ m (le_of_max_le_left (le_of_max_le_left hm))).1
  have hHm := (hH m (le_of_max_le_right (le_of_max_le_left hm)) t ht).trans (le_max_left CH 0)
  set θ := arccos t
  have hθ := arccos_mem_Ioo_of_mem_jacobiZeros (by linarith) ht
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have htI := mem_Ioo_of_mem_jacobiZeros (by linarith) ht
  have hs2 : sin θ ^ 2 = 1 - t ^ 2 := by
    rw [sin_arccos, sq_sqrt (by nlinarith [htI.1, htI.2])]
  -- `y'(θ)² ≥ N² κ ε ≥ m² c ε`
  set Y := deriv (liouvilleY a m) θ ^ 2
  have hY : (m : ℝ) ^ 2 * (c * liouvilleEps a) ≤ Y := by
    have h := (deriv_liouvilleY_sq_bounds (a := a) (by linarith) (by linarith) hm1' ht).1
    have hmin := min_le_left (1 - liouvilleEps a)
      (liouvilleC a * π ^ 2 / 4 / (liouvilleN a m * angleDist θ) ^ 2)
    have hN : (m : ℝ) ≤ liouvilleN a m := by rw [liouvilleN]; linarith
    refine le_trans ?_ h
    calc (m : ℝ) ^ 2 * (c * liouvilleEps a) ≤ liouvilleN a m ^ 2 * (prueferKappa a m *
          liouvilleEps a) := by gcongr
      _ ≤ _ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (sq_nonneg _)
            (hc.le.trans hκm))
  have hYpos : 0 < Y := lt_of_lt_of_le (mul_pos (by positivity) (mul_pos hc hε)) hY
  have hv : lobattoV a m t = m * sin θ ^ (2 * a - 1) / Y :=
    lobattoV_eq_deriv_liouvilleY (a := a) (by linarith) ht
  -- `sin^{2a-3} θ ≤ (2θ̂/π)^{2a-3}`
  have hsin : sin θ ^ (2 * a - 3) ≤ (2 / π) ^ (2 * a - 3) * angleDist θ ^ (2 * a - 3) := by
    rw [← mul_rpow (by positivity) (angleDist_pos hθ).le]
    exact rpow_le_rpow_of_nonpos (by have := angleDist_pos hθ; positivity)
      (mul_angleDist_le_sin ⟨hθ.1.le, hθ.2.le⟩) (by linarith)
  have hpow : sin θ ^ (2 * a - 1) = sin θ ^ (2 * a - 3) * (1 - t ^ 2) := by
    rw [← hs2, show 2 * a - 1 = 2 * a - 3 + 2 by ring, rpow_add hs]
    norm_cast
  have hu : 0 < 1 - t ^ 2 := by nlinarith [htI.1, htI.2]
  have hσeq : interiorTerm a m t = 2 * (a - 1) * sin θ ^ (2 * a - 3) / Y * (t * m) *
      jacobiCauchy a m 2 t := by
    rw [interiorTerm, hv, hpow]
    field_simp
  have hσ : (m : ℝ) * |interiorTerm a m t| = 2 * (a - 1) * |t| * sin θ ^ (2 * a - 3) * m / Y *
      (m * |jacobiCauchy a m 2 t|) := by
    rw [hσeq, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity :
      (0 : ℝ) ≤ 2 * (a - 1) * sin θ ^ (2 * a - 3) / Y), abs_of_pos hm0]
    ring
  rw [hσ, ← abs_of_pos hm0, ← abs_mul, abs_of_pos hm0]
  have ht1 : |t| ≤ 1 := abs_le.2 ⟨htI.1.le, htI.2.le⟩
  have hsp : 0 ≤ sin θ ^ (2 * a - 3) := (rpow_pos_of_pos hs _).le
  calc 2 * (a - 1) * |t| * sin θ ^ (2 * a - 3) * m / Y * |m * jacobiCauchy a m 2 t|
      ≤ 2 * (a - 1) * 1 * sin θ ^ (2 * a - 3) * m / ((m : ℝ) ^ 2 * (c * liouvilleEps a)) *
          max CH 0 := by
        gcongr
    _ ≤ 2 * (a - 1) * 1 * ((2 / π) ^ (2 * a - 3) * angleDist θ ^ (2 * a - 3)) * m /
          ((m : ℝ) ^ 2 * (c * liouvilleEps a)) * max CH 0 := by
        gcongr
    _ = D / m * angleDist θ ^ (2 * a - 3) := by
        simp only [D]
        field_simp

/-- `∫_h^{2-h} s^{-β} ≤ K (1 + h^{1-β} (1 + log(1/h)))` for `0 < h ≤ 1`. -/
theorem integral_rpow_neg_le (β : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∫ s in h..(2 - h), s ^ (-β) ≤ K * (1 + h ^ (1 - β) * (1 + log (1 / h))) := by
  have hextra : ∀ h : ℝ, 0 < h → h ≤ 1 → 0 ≤ h ^ (1 - β) * (1 + log (1 / h)) := fun h h₀ h₁ =>
    mul_nonneg (rpow_nonneg h₀.le _) (by
      have := log_nonneg (one_le_one_div h₀ h₁)
      linarith)
  rcases lt_or_ge β 1 with hβ | hβ
  · -- `β < 1`: the integral over `[0, 2]` converges
    refine ⟨2 ^ (1 - β) / (1 - β), div_nonneg (rpow_nonneg (by norm_num) _) (by linarith),
      fun h h₀ h₁ => ?_⟩
    have hi : IntervalIntegrable (fun s : ℝ => s ^ (-β)) volume 0 2 :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    calc ∫ s in h..(2 - h), s ^ (-β) ≤ ∫ s in (0 : ℝ)..2, s ^ (-β) :=
          intervalIntegral.integral_mono_interval h₀.le (by linarith) (by linarith)
            ((ae_restrict_mem measurableSet_Ioc).mono fun s hs =>
              rpow_nonneg (le_of_lt hs.1) _) hi
      _ = 2 ^ (1 - β) / (1 - β) := by
          rw [integral_rpow (Or.inl (by linarith)), zero_rpow (by linarith),
            show -β + 1 = 1 - β by ring, sub_zero]
      _ ≤ 2 ^ (1 - β) / (1 - β) * (1 + h ^ (1 - β) * (1 + log (1 / h))) := by
          refine le_mul_of_one_le_right (div_nonneg (rpow_nonneg (by norm_num) _)
            (by linarith)) ?_
          linarith [hextra h h₀ h₁]
  · -- `β ≥ 1`: `s^{-β} ≤ h^{1-β} / s` on `[h, 2 - h]`
    refine ⟨1, zero_le_one, fun h h₀ h₁ => ?_⟩
    have hh : h ≤ 2 - h := by linarith
    have hc : ContinuousOn (fun s : ℝ => s ^ (-β)) (Icc h (2 - h)) :=
      ContinuousOn.rpow_const continuousOn_id fun s hs => Or.inl (by linarith [hs.1])
    have hc' : ContinuousOn (fun s : ℝ => h ^ (1 - β) * s⁻¹) (Icc h (2 - h)) :=
      continuousOn_const.mul (continuousOn_inv₀.mono fun s hs => by
        simp only [mem_compl_iff, mem_singleton_iff]; linarith [hs.1])
    calc ∫ s in h..(2 - h), s ^ (-β) ≤ ∫ s in h..(2 - h), h ^ (1 - β) * s⁻¹ := by
          refine intervalIntegral.integral_mono_on hh (hc.intervalIntegrable_of_Icc hh)
            (hc'.intervalIntegrable_of_Icc hh) fun s hs => ?_
          have hs₀ : 0 < s := h₀.trans_le hs.1
          rw [show -β = (1 - β) + -1 by ring, rpow_add hs₀, rpow_neg_one]
          exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_nonpos h₀ hs.1 (by linarith))
            (inv_nonneg.2 hs₀.le)
      _ = h ^ (1 - β) * log ((2 - h) / h) := by
          rw [intervalIntegral.integral_const_mul, integral_inv_of_pos h₀ (by linarith)]
      _ ≤ h ^ (1 - β) * (1 + log (1 / h)) := by
          refine mul_le_mul_of_nonneg_left ?_ (rpow_nonneg h₀.le _)
          rw [show (2 - h) / h = (2 - h) * (1 / h) by ring,
            log_mul (by linarith) (by positivity)]
          have h2 : log (2 - h) ≤ log 2 := log_le_log (by linarith) (by linarith)
          linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 1 * (1 + h ^ (1 - β) * (1 + log (1 / h))) := by
          linarith

/-- `y(arccos x)² = m u(x)^{a+1/2} P(x)²` on `[-1, 1]`. -/
theorem liouvilleY_arccos_sq (a : ℝ) (m : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    liouvilleY a m (arccos x) ^ 2 = m * (1 - x ^ 2) ^ (a + 1 / 2) * (jacobi a m).eval x ^ 2 := by
  have hu : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  rw [liouvilleY, cos_arccos hx.1 hx.2, sin_arccos, mul_pow, mul_pow,
    sq_sqrt (Nat.cast_nonneg m), sqrt_eq_rpow, ← rpow_mul hu, ← rpow_mul_natCast hu]
  congr 2
  push_cast
  ring_nf

/-- (Lemma 5.2) `m V_m ≤ C (1 + m^{2a-3} (1 + log m))` for `1 < a < 2`: split `[-1, 1]` at
`±(1 - m⁻²)`; near the ends `|P| ≤ P(1) ≤ C m^a`, and in between
`m u P² = y² u^{1/2-a} ≤ C u^{1/2-a}`. -/
theorem mul_jacobiV_le {a : ℝ} (ha₁ : 1 < a) (ha₂ : a < 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      (m : ℝ) * jacobiV a m ≤ C * (1 + (m : ℝ) ^ (2 * a - 3) * (1 + log m)) := by
  obtain ⟨cP, CP, hcP, hP⟩ := jacobi_eval_one_asymp (a := a) (by linarith)
  obtain ⟨c, A, hc, mκ, hκ⟩ := prueferKappa_bounds (a := a) (by linarith) ha₂
  obtain ⟨K, hK, hJ⟩ := integral_rpow_neg_le (a - 1 / 2)
  -- `A ≥ 0`
  have hA : 0 ≤ A := (sq_nonneg _).trans ((hκ mκ le_rfl).2.2 0 ⟨le_rfl, pi_pos.le⟩)
  refine ⟨4 * CP ^ 2 + 4 * A * K, by positivity, max mκ 1, fun m hm => ?_⟩
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast le_of_max_le_right hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hm1' : 1 ≤ m := by exact_mod_cast hm1
  set P : ℝ → ℝ := fun x => (jacobi a m).eval x
  set h : ℝ := (m : ℝ) ^ (-2 : ℝ) with hh
  have hh₀ : 0 < h := rpow_pos_of_pos hm0 _
  have hh₁ : h ≤ 1 := rpow_le_one_of_one_le_of_nonpos hm1 (by norm_num)
  -- `P(x)² ≤ C_P² m^{2a}` on `[-1, 1]`
  have hP1 := hP m hm1'
  have hPx : ∀ x ∈ Icc (-1 : ℝ) 1, P x ^ 2 ≤ CP ^ 2 * (m : ℝ) ^ (2 * a) := by
    intro x hx
    have h₁ := abs_jacobi_eval_le (a := a) (by linarith) m hx
    have h₀ : 0 ≤ (jacobi a m).eval 1 :=
      le_trans (mul_nonneg hcP.le (rpow_nonneg hm0.le _)) hP1.1
    calc P x ^ 2 = |P x| ^ 2 := (sq_abs _).symm
      _ ≤ (CP * (m : ℝ) ^ a) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (h₁.trans hP1.2) 2
      _ = CP ^ 2 * (m : ℝ) ^ (2 * a) := by
          rw [mul_pow, ← rpow_natCast ((m : ℝ) ^ a) 2, ← rpow_mul hm0.le]
          push_cast
          ring_nf
  have hf : Continuous fun x => (1 - x ^ 2) * P x ^ 2 := by
    simp only [P]
    fun_prop
  -- the two ends: `f ≤ 2h C_P² m^{2a}` on intervals of length `h`
  have hend : ∀ a₀ b₀ : ℝ, -1 ≤ a₀ → a₀ ≤ b₀ → b₀ ≤ 1 → b₀ - a₀ = h →
      (∀ x ∈ Icc a₀ b₀, 1 - x ^ 2 ≤ 2 * h) →
      ∫ x in a₀..b₀, (1 - x ^ 2) * P x ^ 2 ≤ h * (2 * h * (CP ^ 2 * (m : ℝ) ^ (2 * a))) := by
    intro a₀ b₀ ha₀ hab hb₀ hlen hu
    have := intervalIntegral.integral_mono_on hab (hf.intervalIntegrable a₀ b₀)
      (continuous_const.intervalIntegrable (μ := volume) a₀ b₀)
      (g := fun _ => 2 * h * (CP ^ 2 * (m : ℝ) ^ (2 * a))) fun x hx => by
        have hx' : x ∈ Icc (-1 : ℝ) 1 := ⟨ha₀.trans hx.1, hx.2.trans hb₀⟩
        exact mul_le_mul (hu x hx) (hPx x hx') (sq_nonneg _) (by linarith [hx'.1, hx'.2,
          (show 0 ≤ 1 - x ^ 2 by nlinarith [hx'.1, hx'.2])])
    rwa [intervalIntegral.integral_const, hlen, smul_eq_mul] at this
  have he₁ := hend (-1) (-1 + h) le_rfl (by linarith) (by linarith) (by ring) fun x hx => by
    nlinarith [hx.1, hx.2]
  have he₂ := hend (1 - h) 1 (by linarith) (by linarith) le_rfl (by ring) fun x hx => by
    nlinarith [hx.1, hx.2]
  -- the middle: `m f ≤ A ((1 - x)^{-β} + (x + 1)^{-β})` with `β = a - 1/2`
  set β := a - 1 / 2
  have hmid : ∀ x ∈ Icc (-1 + h) (1 - h),
      (m : ℝ) * ((1 - x ^ 2) * P x ^ 2) ≤ A * ((1 - x) ^ (-β) + (x + 1) ^ (-β)) := by
    intro x hx
    have hx' : x ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h₁ : 0 < 1 - x := by linarith [hx.2]
    have h₂ : 0 < x + 1 := by linarith [hx.1]
    have hu : 0 < 1 - x ^ 2 := by nlinarith
    have hY := (hκ m (le_of_max_le_left hm)).2.2 (arccos x) ⟨arccos_nonneg x, arccos_le_pi x⟩
    rw [liouvilleY_arccos_sq a m hx'] at hY
    have hsplit : (m : ℝ) * ((1 - x ^ 2) * P x ^ 2) =
        m * (1 - x ^ 2) ^ (a + 1 / 2) * P x ^ 2 * (1 - x ^ 2) ^ (-β) := by
      rw [show (1 - x ^ 2) * P x ^ 2 = P x ^ 2 * (1 - x ^ 2) ^ ((a + 1 / 2) + -β) by
        rw [show a + 1 / 2 + -β = 1 by simp only [β]; ring, rpow_one]; ring, rpow_add hu]
      ring
    have hub : (1 - x ^ 2) ^ (-β) ≤ (1 - x) ^ (-β) + (x + 1) ^ (-β) := by
      rcases le_total 0 x with h0 | h0
      · have : (1 - x) ^ (-β) ≥ (1 - x ^ 2) ^ (-β) :=
          rpow_le_rpow_of_nonpos h₁ (by nlinarith) (by simp only [β]; linarith)
        linarith [rpow_nonneg h₂.le (-β)]
      · have : (x + 1) ^ (-β) ≥ (1 - x ^ 2) ^ (-β) :=
          rpow_le_rpow_of_nonpos h₂ (by nlinarith) (by simp only [β]; linarith)
        linarith [rpow_nonneg h₁.le (-β)]
    rw [hsplit]
    exact mul_le_mul hY hub (rpow_nonneg hu.le _) hA
  have hcm : ContinuousOn (fun x : ℝ => A * ((1 - x) ^ (-β) + (x + 1) ^ (-β)))
      (Icc (-1 + h) (1 - h)) :=
    continuousOn_const.mul ((ContinuousOn.rpow_const (by fun_prop) fun x hx => Or.inl (by
      linarith [hx.2])).add (ContinuousOn.rpow_const (by fun_prop) fun x hx => Or.inl (by
      linarith [hx.1])))
  have hmid' := intervalIntegral.integral_mono_on (μ := volume) (by linarith)
    ((hf.intervalIntegrable _ _).const_mul (m : ℝ)) (hcm.intervalIntegrable_of_Icc (by linarith))
    hmid
  have hs₁ : ∫ x in (-1 + h)..(1 - h), (1 - x) ^ (-β) = ∫ s in h..(2 - h), s ^ (-β) := by
    rw [intervalIntegral.integral_comp_sub_left (fun s => s ^ (-β))]
    ring_nf
  have hs₂ : ∫ x in (-1 + h)..(1 - h), (x + 1) ^ (-β) = ∫ s in h..(2 - h), s ^ (-β) := by
    rw [intervalIntegral.integral_comp_add_right (fun s => s ^ (-β))]
    ring_nf
  have hci : ∀ g : ℝ → ℝ, ContinuousOn g (Icc (-1 + h) (1 - h)) →
      IntervalIntegrable g volume (-1 + h) (1 - h) := fun g hg =>
    hg.intervalIntegrable_of_Icc (by linarith)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add
      (hci _ (ContinuousOn.rpow_const (by fun_prop) fun x hx => Or.inl (by linarith [hx.2])))
    (hci _ (ContinuousOn.rpow_const (by fun_prop) fun x hx => Or.inl (by linarith [hx.1]))),
    hs₁, hs₂] at hmid'
  -- the powers of `m`
  have hJm := hJ h hh₀ hh₁
  have hpow₁ : h ^ (1 - β) = (m : ℝ) ^ (2 * a - 3) := by
    rw [hh, ← rpow_mul hm0.le]
    simp only [β]
    ring_nf
  have hlog : log (1 / h) = 2 * log m := by
    rw [hh, one_div, ← rpow_neg hm0.le, neg_neg, log_rpow hm0]
  have hpow₂ : (m : ℝ) * (h * (2 * h * (CP ^ 2 * (m : ℝ) ^ (2 * a)))) =
      2 * CP ^ 2 * (m : ℝ) ^ (2 * a - 3) := by
    rw [hh, show (2 * a - 3) = 1 + (-2 : ℝ) + (-2) + 2 * a by ring, rpow_add hm0, rpow_add hm0,
      rpow_add hm0, rpow_one]
    ring
  rw [hpow₁, hlog] at hJm
  have hlogm : 0 ≤ log (m : ℝ) := log_nonneg hm1
  have hmp : 0 ≤ (m : ℝ) ^ (2 * a - 3) := rpow_nonneg hm0.le _
  rw [jacobiV, ← intervalIntegral.integral_add_adjacent_intervals (b := -1 + h)
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (a := -1 + h) (b := 1 - h)
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  have hX : 0 ≤ (m : ℝ) ^ (2 * a - 3) * (1 + log m) := mul_nonneg hmp (by linarith)
  calc (m : ℝ) * ((∫ x in (-1 : ℝ)..(-1 + h), (1 - x ^ 2) * P x ^ 2) +
        ((∫ x in (-1 + h)..(1 - h), (1 - x ^ 2) * P x ^ 2) +
          ∫ x in (1 - h)..1, (1 - x ^ 2) * P x ^ 2))
      = (m : ℝ) * (∫ x in (-1 : ℝ)..(-1 + h), (1 - x ^ 2) * P x ^ 2) +
        (m : ℝ) * (∫ x in (-1 + h)..(1 - h), (1 - x ^ 2) * P x ^ 2) +
        (m : ℝ) * (∫ x in (1 - h)..1, (1 - x ^ 2) * P x ^ 2) := by ring
    _ ≤ 2 * CP ^ 2 * (m : ℝ) ^ (2 * a - 3) +
        A * ((K * (1 + (m : ℝ) ^ (2 * a - 3) * (1 + 2 * log m))) +
          (K * (1 + (m : ℝ) ^ (2 * a - 3) * (1 + 2 * log m)))) +
        2 * CP ^ 2 * (m : ℝ) ^ (2 * a - 3) := by
        have e₁ : (m : ℝ) * (∫ x in (-1 : ℝ)..(-1 + h), (1 - x ^ 2) * P x ^ 2) ≤
            2 * CP ^ 2 * (m : ℝ) ^ (2 * a - 3) := by
          rw [← hpow₂]
          exact mul_le_mul_of_nonneg_left he₁ hm0.le
        have e₂ : (m : ℝ) * (∫ x in (1 - h)..1, (1 - x ^ 2) * P x ^ 2) ≤
            2 * CP ^ 2 * (m : ℝ) ^ (2 * a - 3) := by
          rw [← hpow₂]
          exact mul_le_mul_of_nonneg_left he₂ hm0.le
        have e₃ := hmid'.trans (mul_le_mul_of_nonneg_left (add_le_add hJm hJm) hA)
        exact add_le_add (add_le_add e₁ e₃) e₂
    _ ≤ (4 * CP ^ 2 + 4 * A * K) * (1 + (m : ℝ) ^ (2 * a - 3) * (1 + log m)) := by
        rw [← sub_nonneg]
        have e : (4 * CP ^ 2 + 4 * A * K) * (1 + (m : ℝ) ^ (2 * a - 3) * (1 + log m)) -
            (2 * CP ^ 2 * (m : ℝ) ^ (2 * a - 3) +
              A * ((K * (1 + (m : ℝ) ^ (2 * a - 3) * (1 + 2 * log m))) +
                (K * (1 + (m : ℝ) ^ (2 * a - 3) * (1 + 2 * log m)))) +
              2 * CP ^ 2 * (m : ℝ) ^ (2 * a - 3)) =
            4 * CP ^ 2 * (1 + (m : ℝ) ^ (2 * a - 3) * log m) +
              2 * (A * K) * (1 + (m : ℝ) ^ (2 * a - 3)) := by ring
        rw [e]
        exact add_nonneg (mul_nonneg (by positivity) (by nlinarith [mul_nonneg hmp hlogm]))
          (mul_nonneg (mul_nonneg zero_le_two (mul_nonneg hA hK)) (by linarith))

/-- On `[δ, π - δ]`, `sin^p θ ≤ π/(2δ)`, `sin^{p-1} θ ≤ (π/(2δ))²` and `sin^{p+1} θ ≤ 1` for
`p ≥ -1`. -/
theorem rpow_sin_le {δ θ p : ℝ} (hδ : δ ∈ Ioc 0 (π / 4)) (hθ : θ ∈ Icc δ (π - δ))
    (hp₁ : -1 ≤ p) :
    0 < sin θ ∧ sin θ ^ p ≤ π / (2 * δ) ∧ sin θ ^ (p - 1) ≤ (π / (2 * δ)) ^ 2 ∧
      sin θ ^ (p + 1) ≤ 1 := by
  have hpi := pi_pos
  have hθ' : θ ∈ Icc 0 π := ⟨by linarith [hθ.1, hδ.1], by linarith [hθ.2, hδ.1]⟩
  have hd : δ ≤ angleDist θ := le_min hθ.1 (by linarith [hθ.2])
  have hs : 2 * δ / π ≤ sin θ := by
    have := mul_angleDist_le_sin hθ'
    calc 2 * δ / π = 2 / π * δ := by ring
      _ ≤ 2 / π * angleDist θ := by gcongr
      _ ≤ sin θ := this
  have hs₀ : 0 < sin θ := lt_of_lt_of_le (by have := hδ.1; positivity) hs
  have hs₁ : sin θ ≤ 1 := sin_le_one θ
  have hinv : (sin θ)⁻¹ ≤ π / (2 * δ) := by
    rw [show π / (2 * δ) = (2 * δ / π)⁻¹ by field_simp]
    exact inv_anti₀ (by have := hδ.1; positivity) hs
  refine ⟨hs₀, ?_, ?_, rpow_le_one hs₀.le hs₁ (by linarith)⟩
  · calc sin θ ^ p ≤ sin θ ^ (-1 : ℝ) := rpow_le_rpow_of_exponent_ge hs₀ hs₁ hp₁
      _ = (sin θ)⁻¹ := rpow_neg_one _
      _ ≤ π / (2 * δ) := hinv
  · calc sin θ ^ (p - 1) ≤ sin θ ^ (-2 : ℝ) := rpow_le_rpow_of_exponent_ge hs₀ hs₁ (by linarith)
      _ = (sin θ)⁻¹ ^ 2 := by
          rw [show (-2 : ℝ) = -1 * 2 by norm_num, rpow_mul hs₀.le, rpow_neg_one]
          norm_cast
      _ ≤ (π / (2 * δ)) ^ 2 := pow_le_pow_left₀ (inv_nonneg.2 hs₀.le) hinv 2

/-- Bulk regularity of `Ψ`: on `[δ, π - δ]`, `Ψ ∈ C¹` with `|Ψ| ≤ C δ⁻²` and `|Ψ'| ≤ C δ⁻⁵`. -/
theorem limitDensity_bulk_bounds {k : ℝ} (hk₀ : 1 / 2 < k) (hk₁ : k < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ ∈ Ioc 0 (π / 4),
      ContDiffOn ℝ 1 (limitDensity k) (Icc δ (π - δ)) ∧ ∀ θ ∈ Icc δ (π - δ),
        |limitDensity k θ| ≤ C / δ ^ 2 ∧ |deriv (limitDensity k) θ| ≤ C / δ ^ 5 := by
  obtain ⟨Cg, hCg, hg⟩ := kernelAngle_hasDerivAt_bounds hk₀ hk₁
  obtain ⟨C', hC'⟩ := kernelAngle_bulk_bounds hk₀ hk₁
  have hpi := pi_pos
  have hpi4 := pi_le_four
  set p := 1 - 2 * k
  refine ⟨8 * Cg, by positivity, fun δ hδ => ⟨?_, fun θ hθ => ?_⟩⟩
  · refine (contDiff_cos.contDiffOn.mul (contDiff_sin.contDiffOn.rpow_const_of_ne fun θ hθ =>
      (rpow_sin_le hδ hθ (p := p) (by linarith)).1.ne')).mul (hC' δ hδ).1
  obtain ⟨hs₀, hsp, hsp₁, hsp₂⟩ := rpow_sin_le hδ hθ (p := p) (by linarith)
  obtain ⟨hgd, hg₀, hg₁⟩ := hg δ hδ θ hθ
  have hδ₀ := hδ.1
  have hδ₁ : δ ≤ 1 := by linarith [hδ.2]
  set D := δ⁻¹ with hD
  have hD₁ : 1 ≤ D := one_le_inv₀ hδ₀ |>.2 hδ₁
  have hcos : |cos θ| ≤ 1 := abs_cos_le_one θ
  have hspn : 0 ≤ sin θ ^ p := (rpow_pos_of_pos hs₀ _).le
  have hp : |p| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  -- powers of `δ` through `D = δ⁻¹`
  have e₂ : Cg / δ ^ 2 = Cg * D ^ 2 := by rw [hD, inv_pow, div_eq_mul_inv]
  have e₅ : Cg / δ ^ 5 = Cg * D ^ 5 := by rw [hD, inv_pow, div_eq_mul_inv]
  have hπδ : π / (2 * δ) ≤ 2 * D := by
    rw [hD, div_le_iff₀ (by positivity)]
    field_simp
    linarith
  have hg₀' : |kernelAngle k θ| ≤ Cg * D := by rwa [hD, ← div_eq_mul_inv]
  have hg₁' : |deriv (kernelAngle k) θ| ≤ Cg * D ^ 4 := by
    rwa [hD, inv_pow, ← div_eq_mul_inv]
  have hD2 : D ^ 2 ≤ D ^ 5 := pow_le_pow_right₀ hD₁ (by norm_num)
  have hD3 : D ^ 3 ≤ D ^ 5 := pow_le_pow_right₀ hD₁ (by norm_num)
  have hD1 : D ≤ D ^ 5 := by simpa using pow_le_pow_right₀ hD₁ (by norm_num : 1 ≤ 5)
  constructor
  · -- `|Ψ| ≤ |cos| sin^p |g| ≤ 2D · Cg D`
    rw [limitDensity, abs_mul, abs_mul, abs_of_nonneg hspn]
    calc |cos θ| * sin θ ^ p * |kernelAngle k θ| ≤ 1 * (2 * D) * (Cg * D) :=
          mul_le_mul (mul_le_mul hcos (hsp.trans hπδ) hspn zero_le_one) hg₀' (abs_nonneg _)
            (by positivity)
      _ = 2 * Cg * D ^ 2 := by ring
      _ ≤ 8 * Cg / δ ^ 2 := by rw [mul_div_assoc, e₂]; nlinarith [sq_nonneg D]
  · -- the derivative, by the product rule
    have hd := ((hasDerivAt_cos θ).mul ((hasDerivAt_sin θ).rpow_const (p := p)
      (Or.inl hs₀.ne'))).mul hgd
    rw [show limitDensity k = (cos * fun y => sin y ^ p) * kernelAngle k from rfl, hd.deriv]
    have hb₁ : |(-sin θ * sin θ ^ p + cos θ * (cos θ * p * sin θ ^ (p - 1)))| ≤
        1 + (2 * D) ^ 2 := by
      have h₁ : sin θ * sin θ ^ p = sin θ ^ (p + 1) := by
        rw [rpow_add hs₀, rpow_one, mul_comm]
      calc |(-sin θ * sin θ ^ p + cos θ * (cos θ * p * sin θ ^ (p - 1)))|
          ≤ |sin θ * sin θ ^ p| + |cos θ| * (|cos θ| * |p| * sin θ ^ (p - 1)) := by
            refine (abs_add_le _ _).trans (le_of_eq ?_)
            rw [neg_mul, abs_neg, abs_mul (cos θ), abs_mul (cos θ * p), abs_mul (cos θ) p,
              abs_of_nonneg (rpow_pos_of_pos hs₀ (p - 1)).le]
        _ ≤ 1 + 1 * (1 * 1 * (2 * D) ^ 2) := by
            rw [h₁, abs_of_nonneg (rpow_pos_of_pos hs₀ _).le]
            gcongr
            exact hsp₁.trans (pow_le_pow_left₀ (by positivity) hπδ 2)
        _ = 1 + (2 * D) ^ 2 := by ring
    calc |(-sin θ * sin θ ^ p + cos θ * (cos θ * p * sin θ ^ (p - 1))) * kernelAngle k θ +
          cos θ * sin θ ^ p * deriv (kernelAngle k) θ|
        ≤ (1 + (2 * D) ^ 2) * (Cg * D) + 1 * (2 * D) * (Cg * D ^ 4) := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hspn]
          gcongr
          exact hsp.trans hπδ
      _ = Cg * (D + 4 * D ^ 3 + 2 * D ^ 5) := by ring
      _ ≤ 8 * Cg / δ ^ 5 := by
          rw [mul_div_assoc, e₅]
          nlinarith [mul_le_mul_of_nonneg_left hD1 hCg, mul_le_mul_of_nonneg_left hD3 hCg]

/-- Per-node bound behind the bulk estimate: for `θ̂_j ≥ δ`,
`|m σ_j - (a - 1) (m/N²) Ψ(θ_j)| ≤ E δ⁻⁵ m⁻²`, from (3.5), (3.4), Proposition 4.3(b) and
Lemma 4.2. -/
theorem abs_mul_interiorTerm_sub_le {a : ℝ} (ha₁ : 1 < a) (ha₂ : a < 3 / 2) :
    ∃ K E : ℝ, π ≤ K ∧ 0 ≤ E ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ δ : ℝ,
      K / liouvilleN a m ≤ δ → δ ≤ π / 4 → ∀ t ∈ jacobiZeros a m, δ ≤ angleDist (arccos t) →
      |m * interiorTerm a m t - (a - 1) * (m / liouvilleN a m ^ 2) *
          limitDensity (2 - a) (arccos t)| ≤ E / δ ^ 5 / m ^ 2 := by
  obtain ⟨K₁, C₁, hK₁, m₁, hQ⟩ := abs_mul_jacobiCauchy_two_sub_le ha₁ ha₂
  obtain ⟨c, Cκ, hc, mκ, hκ⟩ := prueferKappa_bounds (a := a) (by linarith) (by linarith)
  obtain ⟨Cg, hCg, hg⟩ := kernelAngle_hasDerivAt_bounds (k := 2 - a) (by linarith) (by linarith)
  have hpi := pi_pos
  have hpi4 := pi_le_four
  have hε : 0 < liouvilleEps a := by
    rw [liouvilleEps, liouvilleC]
    nlinarith
  set ε := liouvilleEps a
  set C₆ := liouvilleC a * π ^ 2 / 4
  have hC₆ : 0 ≤ C₆ := by
    simp only [C₆, liouvilleC]
    have : 0 ≤ a ^ 2 - 1 / 4 := by nlinarith
    positivity
  have hCκ : 0 ≤ Cκ := hc.le.trans ((hκ mκ le_rfl).1.trans (hκ mκ le_rfl).2.1)
  have ha0 : 0 < a - 1 := by linarith
  set E := (4 * (a - 1) * |C₁| + 2 * (a - 1) * (Cg * Cκ * C₆)) / (c * ε)
  have hE : 0 ≤ E := div_nonneg (by positivity) (mul_pos hc hε).le
  refine ⟨K₁, E, hK₁, hE, max (max m₁ mκ) 1, fun m hm δ hKδ hδ t ht hθδ => ?_⟩
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast le_of_max_le_right hm
  have hm1' : 1 ≤ m := by exact_mod_cast hm1
  have hm0 : (0 : ℝ) < m := by linarith
  set N := liouvilleN a m
  have hmN : (m : ℝ) ≤ N := by simp only [N, liouvilleN]; linarith
  have hN0 : 0 < N := hm0.trans_le hmN
  have hδ₀ : 0 < δ := lt_of_lt_of_le (div_pos (by linarith) hN0) hKδ
  have hδ' : δ ∈ Ioc 0 (π / 4) := ⟨hδ₀, hδ⟩
  set D := δ⁻¹ with hD
  have hD₁ : 1 ≤ D := (one_le_inv₀ hδ₀).2 (by linarith)
  set θ := arccos t
  have hθ := arccos_mem_Ioo_of_mem_jacobiZeros (by linarith) ht
  have hθI : θ ∈ Icc δ (π - δ) := ⟨hθδ.trans (min_le_left _ _), by
    have := hθδ.trans (min_le_right θ (π - θ)); linarith⟩
  set p := 1 - 2 * (2 - a) with hp
  obtain ⟨hs₀, hsp, -, -⟩ := rpow_sin_le hδ' hθI (p := p) (by linarith)
  have hS : sin θ ^ p ≤ 2 * D := hsp.trans (by
    rw [hD, div_le_iff₀ (by positivity)]
    field_simp
    linarith)
  have hS0 : 0 ≤ sin θ ^ p := (rpow_pos_of_pos hs₀ _).le
  obtain ⟨-, hg₀, -⟩ := hg δ hδ' θ hθI
  have hG : |kernelAngle (2 - a) θ| ≤ Cg * D := by rwa [hD, ← div_eq_mul_inv]
  -- `mH - (κ/2) G(t)`
  have htI := mem_Ioo_of_mem_jacobiZeros (by linarith) ht
  have hct : cos θ = t := cos_arccos htI.1.le htI.2.le
  have hGθ : kernelG (2 - a) t = kernelAngle (2 - a) θ := by
    rw [← hct]
    exact kernelG_cos (by linarith) (by linarith) hθ
  have he := hQ m (le_of_max_le_left (le_of_max_le_left hm)) δ hKδ hδ t ht hθδ
  rw [hGθ] at he
  set κ := prueferKappa a m
  set e := m * jacobiCauchy a m 2 t - κ / 2 * kernelAngle (2 - a) θ
  have he' : |e| ≤ |C₁| * D ^ 4 / m := by
    refine he.trans ?_
    rw [hD, inv_pow, ← div_eq_mul_inv]
    gcongr
    exact le_abs_self _
  -- `y'²` between `N² κ (1 - C₆/(Nδ)²)` and `N² κ`
  have hκm := hκ m (le_of_max_le_right (le_of_max_le_left hm))
  have hκ0 : 0 < κ := hc.trans_le hκm.1
  set Y := deriv (liouvilleY a m) θ ^ 2
  obtain ⟨hY₁, hY₂⟩ := deriv_liouvilleY_sq_bounds (a := a) (by linarith) (by linarith) hm1' ht
  have hYε : N ^ 2 * (c * ε) ≤ Y := by
    refine le_trans ?_ hY₁
    have hmin := min_le_left (1 - ε) (liouvilleC a * π ^ 2 / 4 / (N * angleDist θ) ^ 2)
    calc N ^ 2 * (c * ε) ≤ N ^ 2 * (κ * ε) := by gcongr; exact hκm.1
      _ ≤ _ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (sq_nonneg _) hκ0.le)
  have hY0 : 0 < Y := lt_of_lt_of_le (by positivity) hYε
  have hgap : N ^ 2 * κ - Y ≤ Cκ * C₆ * D ^ 2 := by
    have hmin := min_le_right (1 - ε) (liouvilleC a * π ^ 2 / 4 / (N * angleDist θ) ^ 2)
    have h₁ : N ^ 2 * κ - Y ≤ N ^ 2 * κ * (C₆ / (N * angleDist θ) ^ 2) := by
      linarith [mul_le_mul_of_nonneg_left hmin (mul_nonneg (sq_nonneg N) hκ0.le)]
    have hθd : 0 < angleDist θ := angleDist_pos hθ
    have h₂ : N ^ 2 * κ * (C₆ / (N * angleDist θ) ^ 2) = κ * C₆ / angleDist θ ^ 2 := by
      field_simp
    have h₃ : κ * C₆ / angleDist θ ^ 2 ≤ Cκ * C₆ * D ^ 2 := by
      rw [hD, inv_pow, ← div_eq_mul_inv]
      exact div_le_div₀ (mul_nonneg hCκ hC₆) (mul_le_mul_of_nonneg_right hκm.2.1 hC₆)
        (by positivity) (pow_le_pow_left₀ hδ₀.le hθδ 2)
    linarith
  have hgap0 : 0 ≤ N ^ 2 * κ - Y := by linarith
  -- the exact decomposition of the error
  have hv : lobattoV a m t = m * sin θ ^ (2 * a - 1) / Y :=
    lobattoV_eq_deriv_liouvilleY (a := a) (by linarith) ht
  have hu : 0 < 1 - t ^ 2 := by
    have := (sq_lt_one_iff_abs_lt_one t).2 (abs_lt.2 ⟨htI.1, htI.2⟩)
    linarith
  have hs2 : sin θ ^ 2 = 1 - t ^ 2 := by
    rw [sin_arccos, sq_sqrt hu.le]
  have hpow : sin θ ^ (2 * a - 1) = sin θ ^ p * (1 - t ^ 2) := by
    rw [← hs2, show 2 * a - 1 = p + 2 by simp only [p]; ring, rpow_add hs₀]
    norm_cast
  have hdec : (m : ℝ) * interiorTerm a m t - (a - 1) * (m / N ^ 2) *
      limitDensity (2 - a) θ = 2 * (a - 1) * cos θ * sin θ ^ p * m *
        (e / Y + kernelAngle (2 - a) θ * (N ^ 2 * κ - Y) / (2 * Y * N ^ 2)) := by
    rw [interiorTerm, hv, hpow, limitDensity, ← hp, hct]
    simp only [e]
    field_simp
    ring
  rw [hdec, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (a - 1)),
    abs_of_nonneg hS0, abs_of_pos hm0]
  have hcos : |cos θ| ≤ 1 := abs_cos_le_one θ
  have hY' : (m : ℝ) ^ 2 * (c * ε) ≤ Y :=
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm0.le hmN 2)
      (mul_pos hc hε).le) hYε
  have hcε : 0 < c * ε := mul_pos hc hε
  have hb₁ : |e / Y| ≤ |C₁| * D ^ 4 / m / ((m : ℝ) ^ 2 * (c * ε)) := by
    rw [abs_div, abs_of_pos hY0]
    exact div_le_div₀ (by positivity) he' (by positivity) hY'
  have hb₂ : |kernelAngle (2 - a) θ * (N ^ 2 * κ - Y) / (2 * Y * N ^ 2)| ≤
      Cg * D * (Cκ * C₆ * D ^ 2) / (2 * ((m : ℝ) ^ 2 * (c * ε)) * (m : ℝ) ^ 2) := by
    have hD0 : 0 ≤ D := by linarith
    rw [abs_div, abs_mul (kernelAngle (2 - a) θ), abs_of_nonneg hgap0,
      abs_of_pos (mul_pos (mul_pos two_pos hY0) (pow_pos hN0 2))]
    exact div_le_div₀ (mul_nonneg (mul_nonneg hCg hD0) (mul_nonneg (mul_nonneg hCκ hC₆)
      (pow_nonneg hD0 2))) (mul_le_mul hG hgap hgap0 (mul_nonneg hCg hD0))
      (mul_pos (mul_pos two_pos (mul_pos (pow_pos hm0 2) hcε)) (pow_pos hm0 2))
      (mul_le_mul (by linarith) (pow_le_pow_left₀ hm0.le hmN 2) (pow_pos hm0 2).le
        (mul_pos two_pos hY0).le)
  have hD45 : D ^ 4 ≤ D ^ 5 := pow_le_pow_right₀ hD₁ (by norm_num)
  calc 2 * (a - 1) * |cos θ| * sin θ ^ p * m *
        |e / Y + kernelAngle (2 - a) θ * (N ^ 2 * κ - Y) / (2 * Y * N ^ 2)|
      ≤ 2 * (a - 1) * 1 * (2 * D) * m * (|C₁| * D ^ 4 / m / ((m : ℝ) ^ 2 * (c * ε)) +
          Cg * D * (Cκ * C₆ * D ^ 2) / (2 * ((m : ℝ) ^ 2 * (c * ε)) * (m : ℝ) ^ 2)) := by
        gcongr
        exact (abs_add_le _ _).trans (add_le_add hb₁ hb₂)
    _ = (4 * (a - 1) * |C₁| * D ^ 5 + 2 * (a - 1) * (Cg * Cκ * C₆) * D ^ 4 / m) /
          (c * ε) / m ^ 2 := by
        field_simp
        ring
    _ ≤ (4 * (a - 1) * |C₁| * D ^ 5 + 2 * (a - 1) * (Cg * Cκ * C₆) * D ^ 5) / (c * ε) / m ^ 2 := by
        gcongr
        calc 2 * (a - 1) * (Cg * Cκ * C₆) * D ^ 4 / m ≤ 2 * (a - 1) * (Cg * Cκ * C₆) * D ^ 4 / 1 :=
              div_le_div_of_nonneg_left (by positivity) one_pos hm1
          _ ≤ 2 * (a - 1) * (Cg * Cκ * C₆) * D ^ 5 := by rw [div_one]; gcongr
    _ = E / δ ^ 5 / m ^ 2 := by
        simp only [E, hD, inv_pow]
        field_simp

/-- `∫_0^π Ψ = Λ_k` (proof of `integral_limitDensity`). -/
theorem integral_limitDensity_eq {k : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1) :
    ∫ θ in (0 : ℝ)..π, limitDensity k θ = lambdaK k := by
  have h := integral_image_eq_integral_abs_deriv_smul (f := cos) (f' := fun θ => -sin θ)
    (measurableSet_Ioo (a := 0) (b := π))
    (fun θ _ => (hasDerivAt_cos θ).hasDerivWithinAt) (injOn_cos.mono Ioo_subset_Icc_self)
    (fun t => t * (1 - t ^ 2) ^ (-k) * kernelG k t)
  have himg : cos '' Set.Ioo 0 π = Set.Ioo (-1) 1 := by
    ext t
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      have h₁ := strictAntiOn_cos ⟨le_rfl, pi_pos.le⟩ ⟨hθ.1.le, hθ.2.le⟩ hθ.1
      have h₂ := strictAntiOn_cos ⟨hθ.1.le, hθ.2.le⟩ ⟨pi_pos.le, le_rfl⟩ hθ.2
      rw [cos_zero] at h₁
      rw [cos_pi] at h₂
      exact ⟨h₂, h₁⟩
    · intro ht
      exact ⟨arccos t, ⟨arccos_pos.2 ht.2, arccos_lt_pi.2 ht.1⟩, cos_arccos ht.1.le ht.2.le⟩
  rw [himg] at h
  rw [lambdaK, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    intervalIntegral.integral_of_le
    pi_pos.le, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, h]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  have hs := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  simp only [smul_eq_mul, abs_neg, abs_of_pos hs, limitDensity]
  rw [kernelG_cos hk₀ hk₁ hθ, show 1 - cos θ ^ 2 = sin θ ^ 2 by rw [sin_sq], ← rpow_natCast,
    ← rpow_mul hs.le, sub_eq_add_neg, rpow_add hs, rpow_one]
  push_cast
  ring_nf

/-- The tails of `∫_0^π Ψ` (proof of `abs_integral_limitDensity_tail_le`). -/
theorem abs_integral_limitDensity_tail_le_aux {k : ℝ} (hk₀ : 1 / 2 < k) (hk₁ : k < 1) :
    ∃ C : ℝ, ∀ δ ∈ Ioc 0 (π / 4),
      |(∫ θ in (0 : ℝ)..π, limitDensity k θ) - ∫ θ in δ..(π - δ), limitDensity k θ| ≤
        C * δ ^ (2 - 2 * k) := by
  obtain ⟨C₀, hC₀, hb⟩ := abs_limitDensity_le hk₀ hk₁
  have hpi := pi_pos
  set p := 1 - 2 * k with hp
  have hp₁ : -1 < p := by rw [hp]; linarith
  set B := C₀ * (2 / π) ^ p
  have hB : 0 ≤ B := mul_nonneg hC₀ (rpow_nonneg (by positivity) _)
  -- the two tails, for `Ψ` and for `Ψ(π - ·)`
  have tail : ∀ h : ℝ → ℝ, ContinuousOn h (Set.Ioo 0 π) →
      (∀ θ ∈ Set.Ioo 0 π, |h θ| ≤ C₀ * sin θ ^ p) → ∀ δ ∈ Ioc 0 (π / 4),
      IntervalIntegrable h volume 0 δ ∧ |∫ θ in (0 : ℝ)..δ, h θ| ≤ B * (δ ^ (p + 1) / (p + 1)) := by
    intro h hc hh δ hδ
    have hsub : Ioc 0 δ ⊆ Set.Ioo 0 π := fun θ hθ => ⟨hθ.1, by linarith [hθ.2, hδ.2]⟩
    have hpt : ∀ θ ∈ Ioc 0 δ, ‖h θ‖ ≤ B * θ ^ p := by
      intro θ hθ
      have hs : 2 / π * θ ≤ sin θ := mul_le_sin hθ.1.le (by linarith [hθ.2, hδ.2])
      rw [Real.norm_eq_abs]
      refine (hh θ (hsub hθ)).trans ?_
      rw [mul_assoc, ← mul_rpow (by positivity) hθ.1.le]
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (by have := hθ.1; positivity) hs
        (by rw [hp]; linarith)) hC₀
    have hg : IntervalIntegrable (fun θ => B * θ ^ p) volume 0 δ :=
      (intervalIntegral.intervalIntegrable_rpow' hp₁).const_mul _
    refine ⟨hg.mono_fun' ((hc.mono (by rw [uIoc_of_le hδ.1.le]; exact hsub)).aestronglyMeasurable
      measurableSet_uIoc) ?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with θ hθ
      rw [uIoc_of_le hδ.1.le] at hθ
      exact hpt θ hθ
    · refine (intervalIntegral.norm_integral_le_of_norm_le hδ.1.le
        (ae_of_all _ fun θ hθ => hpt θ hθ) hg).trans_eq ?_
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl hp₁),
        zero_rpow (by linarith)]
      ring
  refine ⟨2 * B / (p + 1), fun δ hδ => ?_⟩
  obtain ⟨hi₁, hb₁⟩ := tail (limitDensity k) (continuousOn_limitDensity hk₀ hk₁) hb δ hδ
  obtain ⟨hi₂, hb₂⟩ := tail (fun θ => limitDensity k (π - θ))
    ((continuousOn_limitDensity hk₀ hk₁).comp (by fun_prop) fun θ hθ =>
      ⟨by linarith [hθ.2], by linarith [hθ.1]⟩)
    (fun θ hθ => by
      have := hb (π - θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
      rwa [sin_pi_sub] at this) δ hδ
  have hδπ : δ ≤ π - δ := by linarith [hδ.2]
  have hi₃ : IntervalIntegrable (limitDensity k) volume δ (π - δ) :=
    ((continuousOn_limitDensity hk₀ hk₁).mono (by
      rw [uIcc_of_le hδπ]; exact Icc_subset_Ioo hδ.1 (by linarith [hδ.1]))).intervalIntegrable
  have hi₄ : IntervalIntegrable (limitDensity k) volume (π - δ) π := by
    have := hi₂.comp_sub_left π
    simp only [sub_sub_cancel, sub_zero] at this
    exact this.symm
  have hrefl : ∫ θ in (π - δ)..π, limitDensity k θ = ∫ θ in (0 : ℝ)..δ, limitDensity k (π - θ) := by
    rw [intervalIntegral.integral_comp_sub_left, sub_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi₁.trans hi₃) hi₄,
    ← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₃, hrefl]
  have hδp : 0 ≤ δ ^ (p + 1) / (p + 1) := div_nonneg (rpow_nonneg hδ.1.le _) (by linarith)
  calc |(∫ θ in (0 : ℝ)..δ, limitDensity k θ) + (∫ θ in δ..(π - δ), limitDensity k θ) +
        (∫ θ in (0 : ℝ)..δ, limitDensity k (π - θ)) - ∫ θ in δ..(π - δ), limitDensity k θ|
      = |(∫ θ in (0 : ℝ)..δ, limitDensity k θ) + ∫ θ in (0 : ℝ)..δ, limitDensity k (π - θ)| := by
        ring_nf
    _ ≤ B * (δ ^ (p + 1) / (p + 1)) + B * (δ ^ (p + 1) / (p + 1)) := (abs_add_le _ _).trans
        (add_le_add hb₁ hb₂)
    _ = 2 * B / (p + 1) * δ ^ (2 - 2 * k) := by
        rw [show p + 1 = 2 - 2 * k by rw [hp]; ring]
        ring

end Limit

open Limit

/-- `upper_bound.md`, Proposition 5.1 (edge nodes), case `1/2 < k = 2 - a < 1`: the nodes with
`θ̂_j < δ` contribute at most `C δ^{2-2k}` to `m S_m`. -/
theorem sum_abs_interiorTerm_edge_le {a : ℝ} (ha₁ : 1 < a) (ha₂ : a < 3 / 2) :
    ∃ C : ℝ, ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ δ ∈ Ioc 0 (π / 4),
      m * ∑ t ∈ (jacobiZeros a m).filter (fun t => angleDist (arccos t) < δ),
          |interiorTerm a m t| ≤ C * δ ^ (2 * a - 2) := by
  obtain ⟨D, hD, m₀, hnode⟩ := mul_abs_interiorTerm_le ha₁ ha₂
  have hpi := pi_pos
  refine ⟨D * (6 / π) / (2 * a - 2), max m₀ 1, fun m hm δ hδ => ?_⟩
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast le_of_max_le_right hm
  have hm0 : (0 : ℝ) < m := by linarith
  set N := liouvilleN a m
  have hN3 : N ≤ 3 * m := by simp only [N, liouvilleN]; linarith
  set E := (jacobiZeros a m).filter (fun t => angleDist (arccos t) < δ)
  -- the counting bound `#{θ̂ < r} ≤ (2N/π) r`
  have hcount := sum_rpow_neg_le_of_card E (fun t => angleDist (arccos t))
    (β := 3 - 2 * a) (A := 2 * N / π) (by linarith) (by linarith) hδ.1
    (fun t ht => ⟨angleDist_pos (arccos_mem_Ioo_of_mem_jacobiZeros (by linarith)
      (Finset.mem_filter.1 ht).1), (Finset.mem_filter.1 ht).2⟩)
    (fun r hr _ => by
      have h := card_angleDist_lt (a := a) (by linarith) m hr
      have hsub := Finset.card_le_card (Finset.filter_subset_filter
        (fun t => angleDist (arccos t) < r) (Finset.filter_subset _ (jacobiZeros a m) : E ⊆ _))
      calc ((E.filter fun t => angleDist (arccos t) < r).card : ℝ)
          ≤ ((jacobiZeros a m).filter fun t => angleDist (arccos t) < r).card := by
            exact_mod_cast hsub
        _ ≤ 2 * N / π * r := by
            rw [show 2 * N / π * r = 2 * N * r / π by ring]
            exact h.le)
  rw [show 1 - (3 - 2 * a) = 2 * a - 2 by ring] at hcount
  rw [Finset.mul_sum]
  calc ∑ t ∈ E, (m : ℝ) * |interiorTerm a m t|
      ≤ ∑ t ∈ E, D / m * angleDist (arccos t) ^ (-(3 - 2 * a)) :=
        Finset.sum_le_sum fun t ht => by
          rw [show -(3 - 2 * a) = 2 * a - 3 by ring]
          exact hnode m (le_of_max_le_left hm) t (Finset.mem_filter.1 ht).1
    _ = D / m * ∑ t ∈ E, angleDist (arccos t) ^ (-(3 - 2 * a)) := by rw [Finset.mul_sum]
    _ ≤ D / m * (2 * N / π * δ ^ (2 * a - 2) / (2 * a - 2)) :=
        mul_le_mul_of_nonneg_left hcount (by positivity)
    _ ≤ D / m * (2 * (3 * m) / π * δ ^ (2 * a - 2) / (2 * a - 2)) := by
        have : 0 < 2 * a - 2 := by linarith
        have := rpow_nonneg hδ.1.le (2 * a - 2)
        gcongr
    _ = D * (6 / π) / (2 * a - 2) * δ ^ (2 * a - 2) := by
        field_simp
        ring

/-- `upper_bound.md`, Proposition 5.1 (bulk nodes): for `δ ∈ [K/N, π/4]`,
`|m ∑_{θ̂_j ≥ δ} σ_j - (a - 1)/π ∫_δ^{π-δ} Ψ| ≤ C δ⁻⁵ / m`, from (3.5), Proposition 4.3(b),
Lemma 4.2 and the Riemann sums of Lemma 3.8(c). -/
theorem abs_sum_interiorTerm_bulk_sub_le {a : ℝ} (ha₁ : 1 < a) (ha₂ : a < 3 / 2) :
    ∃ K C : ℝ, π ≤ K ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ δ : ℝ,
      K / liouvilleN a m ≤ δ → δ ≤ π / 4 →
      |m * ∑ t ∈ (jacobiZeros a m).filter (fun t => δ ≤ angleDist (arccos t)),
            interiorTerm a m t -
          (a - 1) / π * ∫ θ in δ..(π - δ), limitDensity (2 - a) θ| ≤ C / δ ^ 5 / m := by
  obtain ⟨K₁, E, hK₁, hE, m₁, hnode⟩ := abs_mul_interiorTerm_sub_le ha₁ ha₂
  obtain ⟨K₂, C₂, hK₂, m₂, hR⟩ := abs_riemannSum_sub_integral_le (a := a) (by linarith)
    (by linarith)
  obtain ⟨CΨ, hCΨ, hΨ⟩ := limitDensity_bulk_bounds (k := 2 - a) (by linarith) (by linarith)
  obtain ⟨CT, hT⟩ := abs_integral_limitDensity_tail_le_aux (k := 2 - a) (by linarith) (by linarith)
  have hpi := pi_pos
  have hpi4 := pi_le_four
  have ha0 : 0 < (a - 1) / π := div_pos (by linarith) hpi
  set Λ := lambdaK (2 - a)
  set C := E + (a - 1) / π * (3 * |C₂| * CΨ) + (a - 1) / π * (2 * (|Λ| + |CT|))
  refine ⟨max K₁ K₂, C, hK₁.trans (le_max_left _ _), max (max m₁ m₂) 1,
    fun m hm δ hKδ hδ => ?_⟩
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast le_of_max_le_right hm
  have hm0 : (0 : ℝ) < m := by linarith
  set N := liouvilleN a m
  have hmN : (m : ℝ) ≤ N := by simp only [N, liouvilleN]; linarith
  have hN0 : 0 < N := hm0.trans_le hmN
  have hK₁δ : K₁ / N ≤ δ := le_trans (div_le_div_of_nonneg_right (le_max_left _ _) hN0.le) hKδ
  have hK₂δ : K₂ / N ≤ δ := le_trans (div_le_div_of_nonneg_right (le_max_right _ _) hN0.le) hKδ
  have hδ₀ : 0 < δ := lt_of_lt_of_le (div_pos (by linarith) hN0) hK₁δ
  have hδ' : δ ∈ Ioc 0 (π / 4) := ⟨hδ₀, hδ⟩
  set D := δ⁻¹ with hD
  have hD₁ : 1 ≤ D := (one_le_inv₀ hδ₀).2 (by linarith)
  have hD0 : 0 ≤ D := by linarith
  -- the bulk nodes are those with `θ ∈ [δ, π - δ]`
  set B := (jacobiZeros a m).filter (fun t => δ ≤ angleDist (arccos t))
  have hB : B = (jacobiZeros a m).filter (fun t => arccos t ∈ Icc δ (π - δ)) := by
    refine Finset.filter_congr fun t _ => ?_
    rw [angleDist, le_min_iff, Set.mem_Icc]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨h₁, by linarith⟩
  have hcard : (B.card : ℝ) ≤ m := by
    have h₁ : B.card ≤ (jacobiZeros a m).card := Finset.card_filter_le _ _
    have h₂ : (jacobiZeros a m).card ≤ m := by
      have := Multiset.toFinset_card_le (jacobi a m).roots
      rw [(jacobi_roots a m (by linarith)).2.1] at this
      exact this
    exact_mod_cast h₁.trans h₂
  -- the Riemann sum
  set RS := ∑ t ∈ B, limitDensity (2 - a) (arccos t)
  set I := ∫ θ in δ..(π - δ), limitDensity (2 - a) θ
  have hRS := hR m (le_of_max_le_right (le_of_max_le_left hm)) δ (CΨ / δ ^ 2) (CΨ / δ ^ 5)
    (limitDensity (2 - a)) hK₂δ hδ (hΨ δ hδ').1 fun θ hθ => (hΨ δ hδ').2 θ hθ
  rw [← hB] at hRS
  have hRS' : |π / N * RS - I| ≤ |C₂| * (3 * CΨ * D ^ 5 / m) := by
    refine hRS.trans ?_
    have hX : CΨ / δ ^ 2 * ((N * δ)⁻¹ ^ 2 + N⁻¹) + CΨ / δ ^ 5 * N⁻¹ ≤ 3 * CΨ * D ^ 5 / m := by
      have hNi : N⁻¹ ≤ (m : ℝ)⁻¹ := inv_anti₀ hm0 hmN
      have hN2 : N⁻¹ ^ 2 ≤ (m : ℝ)⁻¹ := by
        calc N⁻¹ ^ 2 ≤ (m : ℝ)⁻¹ ^ 2 := pow_le_pow_left₀ (by positivity) hNi 2
          _ ≤ (m : ℝ)⁻¹ := by
              have : (m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm1
              nlinarith [inv_nonneg.2 hm0.le]
      have hD2 : D ^ 2 ≤ D ^ 5 := pow_le_pow_right₀ hD₁ (by norm_num)
      have hD4 : D ^ 4 ≤ D ^ 5 := pow_le_pow_right₀ hD₁ (by norm_num)
      have e : CΨ / δ ^ 2 * ((N * δ)⁻¹ ^ 2 + N⁻¹) + CΨ / δ ^ 5 * N⁻¹ =
          CΨ * (D ^ 4 * N⁻¹ ^ 2 + D ^ 2 * N⁻¹ + D ^ 5 * N⁻¹) := by
        simp only [hD]
        rw [mul_inv]
        ring
      rw [e, div_eq_mul_inv]
      have h₁ : D ^ 4 * N⁻¹ ^ 2 ≤ D ^ 5 * (m : ℝ)⁻¹ := mul_le_mul hD4 hN2 (by positivity)
        (by positivity)
      have h₂ : D ^ 2 * N⁻¹ ≤ D ^ 5 * (m : ℝ)⁻¹ := mul_le_mul hD2 hNi (by positivity)
        (by positivity)
      have h₃ : D ^ 5 * N⁻¹ ≤ D ^ 5 * (m : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hNi (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁ h₂) h₃) hCΨ]
    have hX0 : 0 ≤ CΨ / δ ^ 2 * ((N * δ)⁻¹ ^ 2 + N⁻¹) + CΨ / δ ^ 5 * N⁻¹ := by positivity
    calc C₂ * (CΨ / δ ^ 2 * ((N * δ)⁻¹ ^ 2 + N⁻¹) + CΨ / δ ^ 5 * N⁻¹)
        ≤ |C₂| * (CΨ / δ ^ 2 * ((N * δ)⁻¹ ^ 2 + N⁻¹) + CΨ / δ ^ 5 * N⁻¹) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hX0
      _ ≤ |C₂| * (3 * CΨ * D ^ 5 / m) := mul_le_mul_of_nonneg_left hX (abs_nonneg _)
  -- `|I| ≤ |Λ| + |C_T|`
  have hI : |I| ≤ |Λ| + |CT| := by
    have h := hT δ hδ'
    rw [integral_limitDensity_eq (by linarith) (by linarith)] at h
    have hδp : δ ^ (2 - 2 * (2 - a)) ≤ 1 := rpow_le_one hδ₀.le (by linarith) (by linarith)
    have h' : |Λ - I| ≤ |CT| := h.trans (by
      calc CT * δ ^ (2 - 2 * (2 - a)) ≤ |CT| * δ ^ (2 - 2 * (2 - a)) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (rpow_nonneg hδ₀.le _)
        _ ≤ |CT| * 1 := mul_le_mul_of_nonneg_left hδp (abs_nonneg _)
        _ = |CT| := mul_one _)
    calc |I| = |Λ - (Λ - I)| := by ring_nf
      _ ≤ |Λ| + |Λ - I| := abs_sub _ _
      _ ≤ |Λ| + |CT| := by linarith
  -- the decomposition
  have hsum : (m : ℝ) * ∑ t ∈ B, interiorTerm a m t - (a - 1) / π * I =
      ∑ t ∈ B, ((m : ℝ) * interiorTerm a m t - (a - 1) * (m / N ^ 2) *
        limitDensity (2 - a) (arccos t)) +
      (a - 1) / π * (m / N) * (π / N * RS - I) + (a - 1) / π * (m / N - 1) * I := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    simp only [RS]
    field_simp
    ring
  have hS₁ : |∑ t ∈ B, ((m : ℝ) * interiorTerm a m t - (a - 1) * (m / N ^ 2) *
      limitDensity (2 - a) (arccos t))| ≤ E * D ^ 5 / m := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ t ∈ B, |(m : ℝ) * interiorTerm a m t - (a - 1) * (m / N ^ 2) *
          limitDensity (2 - a) (arccos t)|
        ≤ ∑ t ∈ B, E / δ ^ 5 / m ^ 2 := Finset.sum_le_sum fun t ht =>
          hnode m (le_of_max_le_left (le_of_max_le_left hm)) δ hK₁δ hδ t
            (Finset.mem_filter.1 ht).1 (Finset.mem_filter.1 ht).2
      _ = B.card * (E / δ ^ 5 / m ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ m * (E / δ ^ 5 / m ^ 2) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = E * D ^ 5 / m := by
          simp only [hD, inv_pow]
          field_simp
  have hmN1 : (m : ℝ) / N ≤ 1 := (div_le_one hN0).2 hmN
  have hS₂ : |(a - 1) / π * (m / N) * (π / N * RS - I)| ≤
      (a - 1) / π * (|C₂| * (3 * CΨ * D ^ 5 / m)) := by
    rw [abs_mul, abs_mul, abs_of_pos ha0, abs_of_nonneg (by positivity)]
    calc (a - 1) / π * (m / N) * |π / N * RS - I| ≤ (a - 1) / π * 1 * |π / N * RS - I| := by
          gcongr
      _ ≤ (a - 1) / π * (|C₂| * (3 * CΨ * D ^ 5 / m)) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left hRS' ha0.le
  have hS₃ : |(a - 1) / π * (m / N - 1) * I| ≤ (a - 1) / π * (2 * (|Λ| + |CT|) * D ^ 5 / m) := by
    rw [abs_mul, abs_mul, abs_of_pos ha0]
    have h₁ : |(m : ℝ) / N - 1| ≤ 2 / m := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      rw [show (1 : ℝ) - m / N = (N - m) / N by field_simp]
      rw [div_le_div_iff₀ hN0 hm0]
      simp only [N, liouvilleN]
      nlinarith
    have hD5 : 1 ≤ D ^ 5 := one_le_pow₀ hD₁
    calc (a - 1) / π * |(m : ℝ) / N - 1| * |I| ≤ (a - 1) / π * (2 / m) * (|Λ| + |CT|) := by
          gcongr
      _ ≤ (a - 1) / π * (2 * (|Λ| + |CT|) * D ^ 5 / m) := by
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ ha0.le
          rw [div_mul_eq_mul_div, mul_comm (2 : ℝ), mul_assoc]
          refine div_le_div_of_nonneg_right ?_ hm0.le
          have : 0 ≤ |Λ| + |CT| := by positivity
          nlinarith
  rw [hsum]
  calc |∑ t ∈ B, ((m : ℝ) * interiorTerm a m t - (a - 1) * (m / N ^ 2) *
        limitDensity (2 - a) (arccos t)) +
      (a - 1) / π * (m / N) * (π / N * RS - I) + (a - 1) / π * (m / N - 1) * I|
      ≤ E * D ^ 5 / m + (a - 1) / π * (|C₂| * (3 * CΨ * D ^ 5 / m)) +
        (a - 1) / π * (2 * (|Λ| + |CT|) * D ^ 5 / m) :=
        (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hS₁ hS₂)) hS₃)
    _ = C / δ ^ 5 / m := by
        simp only [C, hD, inv_pow]
        field_simp

/-- `upper_bound.md`, Proposition 5.1 (tail of the limit), case `1/2 < k < 1`:
`|∫_0^π Ψ - ∫_δ^{π-δ} Ψ| ≤ C δ^{2-2k}`. -/
theorem abs_integral_limitDensity_tail_le {k : ℝ} (hk₀ : 1 / 2 < k) (hk₁ : k < 1) :
    ∃ C : ℝ, ∀ δ ∈ Ioc 0 (π / 4),
      |(∫ θ in (0 : ℝ)..π, limitDensity k θ) - ∫ θ in δ..(π - δ), limitDensity k θ| ≤
        C * δ ^ (2 - 2 * k) := by
  exact abs_integral_limitDensity_tail_le_aux hk₀ hk₁

/-- `∫_0^π Ψ = Λ_k`, by `t = cos θ` and `sin^{-2k} θ = u(t)^{-k}`. -/
theorem integral_limitDensity {k : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1) :
    ∫ θ in (0 : ℝ)..π, limitDensity k θ = lambdaK k := by
  exact integral_limitDensity_eq hk₀ hk₁

/-- `upper_bound.md`, Proposition 5.1 for `1 < a < 3/2`:
`|m S_m - (a - 1)/π · Λ_{2-a}| ≤ C (δ^{2a-2} + δ⁻⁵ / m)` for `δ ∈ [K/N, π/4]`. It combines the
three previous lemmas. -/
theorem abs_mul_interiorSum_sub_le {a : ℝ} (ha₁ : 1 < a) (ha₂ : a < 3 / 2) :
    ∃ K C : ℝ, π ≤ K ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ δ : ℝ,
      K / liouvilleN a m ≤ δ → δ ≤ π / 4 →
      |m * ∑ t ∈ jacobiZeros a m, interiorTerm a m t - (a - 1) / π * lambdaK (2 - a)| ≤
        C * (δ ^ (2 * a - 2) + δ⁻¹ ^ 5 / m) := by
  obtain ⟨C₁, m₁, hedge⟩ := sum_abs_interiorTerm_edge_le ha₁ ha₂
  obtain ⟨K, C₂, hK, m₂, hbulk⟩ := abs_sum_interiorTerm_bulk_sub_le ha₁ ha₂
  obtain ⟨C₃, htail⟩ := abs_integral_limitDensity_tail_le (k := 2 - a) (by linarith) (by linarith)
  have hpi := pi_pos
  refine ⟨K, |C₁| + |C₂| + (a - 1) / π * |C₃|, hK, max m₁ m₂, fun m hm δ hKδ hδ => ?_⟩
  have hN : 0 < liouvilleN a m := by rw [liouvilleN]; positivity
  have hδ₀ : 0 < δ := lt_of_lt_of_le (div_pos (by linarith) hN) hKδ
  have hδ' : δ ∈ Ioc 0 (π / 4) := ⟨hδ₀, hδ⟩
  have hm₀ : (0 : ℝ) ≤ m := m.cast_nonneg
  have hE := hedge m (le_of_max_le_left hm) δ hδ'
  have hB := hbulk m (le_of_max_le_right hm) δ hKδ hδ
  have hT := htail δ hδ'
  rw [show 2 - 2 * (2 - a) = 2 * a - 2 by ring, integral_limitDensity (by linarith)
    (by linarith)] at hT
  -- split the nodes at `θ̂ = δ`
  have hsplit := Finset.sum_filter_add_sum_filter_not (jacobiZeros a m)
    (fun t => angleDist (arccos t) < δ) (interiorTerm a m)
  have hfilt : (jacobiZeros a m).filter (fun t => ¬angleDist (arccos t) < δ) =
      (jacobiZeros a m).filter (fun t => δ ≤ angleDist (arccos t)) :=
    Finset.filter_congr fun t _ => not_lt
  rw [hfilt] at hsplit
  set Se := ∑ t ∈ (jacobiZeros a m).filter (fun t => angleDist (arccos t) < δ), interiorTerm a m t
  set Sb := ∑ t ∈ (jacobiZeros a m).filter (fun t => δ ≤ angleDist (arccos t)),
    interiorTerm a m t
  set I := ∫ θ in δ..(π - δ), limitDensity (2 - a) θ
  have hSe : |m * Se| ≤ C₁ * δ ^ (2 * a - 2) := by
    rw [abs_mul, abs_of_nonneg hm₀]
    exact (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hm₀).trans hE
  have hx : 0 ≤ δ ^ (2 * a - 2) := rpow_nonneg hδ₀.le _
  have hy : 0 ≤ δ⁻¹ ^ 5 / m := by positivity
  have hB' : C₂ / δ ^ 5 / m = C₂ * (δ⁻¹ ^ 5 / m) := by rw [inv_pow]; ring
  rw [← hsplit, mul_add]
  have ha : 0 ≤ (a - 1) / π := div_nonneg (by linarith) hpi.le
  calc |m * Se + m * Sb - (a - 1) / π * lambdaK (2 - a)|
      = |m * Se + (m * Sb - (a - 1) / π * I) + (a - 1) / π * (I - lambdaK (2 - a))| := by ring_nf
    _ ≤ |m * Se| + |m * Sb - (a - 1) / π * I| + (a - 1) / π * |I - lambdaK (2 - a)| := by
        refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) ?_)
        rw [abs_mul, abs_of_nonneg ha]
    _ ≤ C₁ * δ ^ (2 * a - 2) + C₂ * (δ⁻¹ ^ 5 / m) + (a - 1) / π * (C₃ * δ ^ (2 * a - 2)) := by
        rw [abs_sub_comm I] at *
        rw [← hB']
        gcongr
    _ ≤ |C₁| * δ ^ (2 * a - 2) + |C₂| * (δ⁻¹ ^ 5 / m) + (a - 1) / π * (|C₃| * δ ^ (2 * a - 2)) := by
        gcongr <;> exact le_abs_self _
    _ ≤ (|C₁| + |C₂| + (a - 1) / π * |C₃|) * (δ ^ (2 * a - 2) + δ⁻¹ ^ 5 / m) := by
        nlinarith [abs_nonneg C₁, abs_nonneg C₂, abs_nonneg C₃, mul_nonneg ha (abs_nonneg C₃)]

/-- `upper_bound.md`, Lemma 5.2 for `1 < a < 2`:
`0 ≤ m · 2E(1)v(1)V_m ≤ C (m^{2-2a} + (1 + log m)/m)`. -/
theorem endpointTerm_bounds {a : ℝ} (ha₁ : 1 < a) (ha₂ : a < 2) :
    ∃ C : ℝ, ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      0 ≤ m * (2 * lobattoE a m 1 * lobattoV a m 1 * jacobiV a m) ∧
      m * (2 * lobattoE a m 1 * lobattoV a m 1 * jacobiV a m) ≤
        C * ((m : ℝ) ^ (2 - 2 * a) + (1 + log m) / m) := by
  obtain ⟨cP, CP, hcP, hP⟩ := jacobi_eval_one_asymp (a := a) (by linarith)
  obtain ⟨CV, hCV, mV, hV⟩ := mul_jacobiV_le ha₁ ha₂
  refine ⟨3 * CV / (2 * cP ^ 2), max mV 1, fun m hm => ?_⟩
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast le_of_max_le_right hm
  have hm1' : 1 ≤ m := by exact_mod_cast hm1
  have hm0 : (0 : ℝ) < m := by linarith
  obtain ⟨hv, -, hE, -⟩ := lobatto_endpoint_data (a := a) (by linarith) m
  set E := lobattoE a m 1
  set v := lobattoV a m 1
  set V := jacobiV a m
  set P1 := (jacobi a m).eval 1
  set Y := (m : ℝ) ^ a with hY
  have hYpos : 0 < Y := rpow_pos_of_pos hm0 _
  have hP1 := hP m hm1'
  have hP1pos : 0 < P1 := lt_of_lt_of_le (mul_pos hcP hYpos) hP1.1
  -- `0 ≤ E ≤ 3m²`, `0 ≤ v ≤ 1/(4 c² m^{2a})`, `0 ≤ V`
  have hE0 : 0 ≤ E := by
    rw [hE]
    have : 0 ≤ (m : ℝ) * (m + 2 * a + 1) / (a + 1) :=
      div_nonneg (mul_nonneg hm0.le (by linarith)) (by linarith)
    linarith
  have hE3 : E ≤ 3 * (m : ℝ) ^ 2 := by
    rw [hE, ← sub_nonneg]
    have h : 3 * (m : ℝ) ^ 2 - (1 + m * (m + 2 * a + 1) / (a + 1)) =
        ((a + 1) * (m ^ 2 - 1) + (2 * a + 1) * (m * (m - 1))) / (a + 1) := by
      field_simp
      ring
    rw [h]
    exact div_nonneg (add_nonneg (mul_nonneg (by linarith) (by nlinarith))
      (mul_nonneg (by linarith) (mul_nonneg hm0.le (by linarith)))) (by linarith)
  have hv0 : 0 ≤ v := by rw [hv]; positivity
  have hvle : v ≤ (4 * cP ^ 2 * Y ^ 2)⁻¹ := by
    rw [hv]
    refine inv_anti₀ (by positivity) ?_
    have : (cP * Y) ^ 2 ≤ P1 ^ 2 := pow_le_pow_left₀ (by positivity) hP1.1 2
    nlinarith
  have hV0 : 0 ≤ V := intervalIntegral.integral_nonneg (by norm_num) fun x hx =>
    mul_nonneg (by nlinarith [hx.1, hx.2]) (sq_nonneg _)
  have hVle := hV m (le_of_max_le_left hm)
  refine ⟨by positivity, ?_⟩
  -- the powers of `m`
  have hp₁ : (m : ℝ) ^ (2 * a - 3) = Y ^ 2 / m ^ 3 := by
    rw [hY, ← rpow_natCast, ← rpow_mul hm0.le, ← rpow_natCast, ← rpow_sub hm0]
    push_cast
    ring_nf
  have hp₂ : (m : ℝ) ^ (2 - 2 * a) = m ^ 2 / Y ^ 2 := by
    rw [hY, ← rpow_natCast ((m : ℝ) ^ a) 2, ← rpow_mul hm0.le, ← rpow_natCast (m : ℝ) 2,
      ← rpow_sub hm0]
    push_cast
    ring_nf
  have hL : 0 ≤ 1 + log (m : ℝ) := by linarith [log_nonneg hm1]
  calc (m : ℝ) * (2 * E * v * V) = 2 * E * v * (m * V) := by ring
    _ ≤ 2 * (3 * (m : ℝ) ^ 2) * (4 * cP ^ 2 * Y ^ 2)⁻¹ *
        (CV * (1 + (m : ℝ) ^ (2 * a - 3) * (1 + log m))) := by
        gcongr
    _ = 3 * CV / (2 * cP ^ 2) * ((m : ℝ) ^ (2 - 2 * a) + (1 + log m) / m) := by
        rw [hp₁, hp₂]
        field_simp
        ring

/-- `upper_bound.md`, Theorem 1 for `1 < a < 3/2`, §5.1: `m D_m → (a - 1)/π · Λ_{2-a}`, from (2.1),
Proposition 5.1 and Lemma 5.2 with `δ = m^{-1/6}`. -/
theorem tendsto_mul_jacobiDefect {a : ℝ} (ha₁ : 1 < a) (ha₂ : a < 3 / 2) :
    Tendsto (fun m : ℕ => (m : ℝ) * jacobiDefect a m) atTop
      (𝓝 ((a - 1) / π * lambdaK (2 - a))) := by
  obtain ⟨K, C, hK, m₀, hI⟩ := abs_mul_interiorSum_sub_le ha₁ ha₂
  obtain ⟨Ce, me, hE⟩ := endpointTerm_bounds ha₁ (by linarith)
  have hpi := pi_pos
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  -- the choice `δ = m^{-1/6}`
  set δ : ℕ → ℝ := fun m => (m : ℝ) ^ (-(1 / 6 : ℝ))
  have hδ0 : Tendsto δ atTop (𝓝 0) := (tendsto_rpow_neg_atTop (by norm_num)).comp hnat
  have hlarge : ∀ᶠ m : ℕ in atTop, K ≤ (m : ℝ) ^ (5 / 6 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 6)).comp hnat).eventually_ge_atTop K
  -- the bound tends to `0`
  set b : ℕ → ℝ := fun m => Ce * ((m : ℝ) ^ (2 - 2 * a) + (1 + log m) / m) +
    C * ((m : ℝ) ^ (-((2 * a - 2) / 6)) + (m : ℝ) ^ (-(1 / 6 : ℝ)))
  have hb : Tendsto b atTop (𝓝 0) := by
    have h₁ : Tendsto (fun m : ℕ => (m : ℝ) ^ (2 - 2 * a)) atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < 2 * a - 2)).comp hnat
      rw [show -(2 * a - 2) = 2 - 2 * a by ring] at this
      exact this
    have h₂ : Tendsto (fun m : ℕ => (1 + log m) / (m : ℝ)) atTop (𝓝 0) := by
      have hl := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hnat
      have hi := tendsto_inv_atTop_zero.comp hnat
      simpa [add_div, Function.comp_def] using hi.add hl
    have h₃ : Tendsto (fun m : ℕ => (m : ℝ) ^ (-((2 * a - 2) / 6))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith)).comp hnat
    simpa using ((h₁.add h₂).const_mul Ce).add ((h₃.add hδ0).const_mul C)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
  filter_upwards [hlarge, hδ0.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < π / 4)),
    eventually_ge_atTop (max (max m₀ me) 1)] with m hmK hmδ hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast le_of_max_le_right hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hN : (m : ℝ) ≤ liouvilleN a m := by rw [liouvilleN]; linarith
  -- `K/N ≤ δ_m`
  have hKδ : K / liouvilleN a m ≤ δ m := by
    have h56 : (m : ℝ) ^ (5 / 6 : ℝ) / m = δ m := by
      show _ = (m : ℝ) ^ (-(1 / 6 : ℝ))
      rw [← rpow_sub_one hm0.ne']
      norm_num
    rw [← h56]
    calc K / liouvilleN a m ≤ K / m := div_le_div_of_nonneg_left (by linarith) hm0 hN
      _ ≤ (m : ℝ) ^ (5 / 6 : ℝ) / m := div_le_div_of_nonneg_right hmK hm0.le
  have hint := hI m (le_of_max_le_left (le_of_max_le_left hm)) (δ m) hKδ hmδ
  obtain ⟨hE0, hE1⟩ := hE m (le_of_max_le_right (le_of_max_le_left hm))
  -- rewrite the powers of `δ_m`
  have hp₁ : δ m ^ (2 * a - 2) = (m : ℝ) ^ (-((2 * a - 2) / 6)) := by
    rw [← rpow_mul hm0.le]
    ring_nf
  have hp₂ : (δ m)⁻¹ ^ 5 / m = (m : ℝ) ^ (-(1 / 6 : ℝ)) := by
    rw [← rpow_neg hm0.le, ← rpow_natCast, ← rpow_mul hm0.le, ← rpow_sub_one hm0.ne']
    norm_num
  rw [hp₁, hp₂] at hint
  rw [Real.norm_eq_abs, jacobiDefect_eq (by linarith), mul_add]
  calc |(m : ℝ) * (2 * lobattoE a m 1 * lobattoV a m 1 * jacobiV a m) +
        m * ∑ t ∈ jacobiZeros a m, interiorTerm a m t - (a - 1) / π * lambdaK (2 - a)|
      ≤ |(m : ℝ) * (2 * lobattoE a m 1 * lobattoV a m 1 * jacobiV a m)| +
        |m * ∑ t ∈ jacobiZeros a m, interiorTerm a m t - (a - 1) / π * lambdaK (2 - a)| := by
        rw [add_sub_assoc]
        exact abs_add_le _ _
    _ ≤ b m := by
        rw [abs_of_nonneg hE0]
        exact add_le_add hE1 hint

/-- `upper_bound.md`, Theorem 1 at `a = 5/4` with Theorem 2: `n (2 - I_n(5/4)) → c*` for
`n = m + 2`. -/
theorem tendsto_mul_jacobiDefect_five_fourths :
    Tendsto (fun m : ℕ => ((m : ℝ) + 2) * jacobiDefect (5 / 4) m) atTop
      (𝓝 (Gamma (1 / 4) ^ 4 / (16 * π ^ 2))) := by
  have h₁ := tendsto_mul_jacobiDefect (a := 5 / 4) (by norm_num) (by norm_num)
  rw [lambdaK_two_sub_eq_jacobiConstant (by norm_num) (by norm_num),
    jacobiConstant_five_fourths] at h₁
  -- `2 D_m = 2 (m D_m) / m → 0`
  have h₂ : Tendsto (fun m : ℕ => 2 * ((m : ℝ) * jacobiDefect (5 / 4) m) / m) atTop (𝓝 0) :=
    (h₁.const_mul 2).div_atTop tendsto_natCast_atTop_atTop
  refine (by simpa using h₁.add h₂ :
    Tendsto (fun m : ℕ => (m : ℝ) * jacobiDefect (5 / 4) m +
      2 * ((m : ℝ) * jacobiDefect (5 / 4) m) / m) atTop _).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm' : (m : ℝ) ≠ 0 := by positivity
  field_simp

/-- `upper_bound.md`, Corollary 3, in the form of `minI_upper_bound`: for every `ε > 0`,
eventually `minI n ≤ 2 - (c* - ε)/n`. -/
theorem minI_upper_bound' :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      minI n ≤ 2 - (Gamma (1 / 4) ^ 4 / (16 * π ^ 2) - ε) / n := by
  intro ε hε
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 tendsto_mul_jacobiDefect_five_fourths ε hε
  refine ⟨M + 2, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hm := hM m (by omega)
  rw [Real.dist_eq, abs_lt] at hm
  have hI := minI_le (lobattoNodes_mem_nodeSets (a := 5 / 4) (by norm_num) m)
  have hpos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have hD : (Gamma (1 / 4) ^ 4 / (16 * π ^ 2) - ε) / ((m : ℝ) + 2) ≤ jacobiDefect (5 / 4) m := by
    rw [div_le_iff₀ hpos]
    linarith
  unfold jacobiDefect at hD
  push_cast
  linarith

end Erdos1131
