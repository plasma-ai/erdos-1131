module

public import Erdos1131.Jacobi.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Size bounds for symmetric Jacobi polynomials (upper bound, §1)

Two elementary bounds for `P = P_m^{(a,a)}` (`upper_bound.md`, Lemmas 1.2 and 1.3):

* `P(1) ≍ m^a` and `m h_m ≍ 1`, where `h_m = ∫ u^a P²` is `jacobiNorm a m`;
* `|P| ≤ P(1)` on `[-1, 1]` for `a ≥ -1/2`, from the monotonicity of `P² + u P'² / eigenvalue`.

The second bound at `a = 0` gives `|P_j| ≤ 1` for the Legendre polynomials of the lower bound.
-/

@[expose] public section

open Filter Polynomial Real Set

open scoped Topology

namespace Erdos1131

private theorem jacobiBounds_eval_one_pos {a : ℝ} (ha : -1 < a) (m : ℕ) :
    0 < (jacobi a m).eval 1 := by
  rw [jacobi_eval_one_gamma a m ha]
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  exact div_pos (Gamma_pos_of_pos (by linarith))
    (mul_pos (Gamma_pos_of_pos (by linarith)) (Gamma_pos_of_pos (by positivity)))

private theorem jacobiBounds_gamma_add_nat_succ (b : ℝ) (hb : 0 < b) (m : ℕ) :
    Gamma ((m : ℝ) + b + 1) = Gamma b * ∏ j ∈ Finset.range (m + 1), (b + j) := by
  induction m with
  | zero => simp [Gamma_add_one hb.ne', mul_comm]
  | succ m ih =>
      rw [Finset.prod_range_succ, ← mul_assoc, ← ih, Nat.cast_succ,
        show (m : ℝ) + 1 + b + 1 = (m + b + 1) + 1 by ring,
        Gamma_add_one (by positivity : (m : ℝ) + b + 1 ≠ 0)]
      ring

private noncomputable def jacobiBounds_gammaRatio (b : ℝ) (m : ℕ) : ℝ :=
  Gamma ((m : ℝ) + b + 1) / (Gamma (m + 1) * (m : ℝ) ^ b)

private theorem jacobiBounds_tendsto_cast_div_add (b : ℝ) :
    Tendsto (fun m : ℕ => (m : ℝ) / (m + b)) atTop (𝓝 1) := by
  have hinv := (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
  have hsum : Tendsto (fun m : ℕ => 1 + b * (m : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hinv.const_mul b)
  have hlim := hsum.inv₀ one_ne_zero
  rw [inv_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  rw [← div_eq_mul_inv, ← div_self hm', ← add_div, inv_div]

/-- Euler's limit formula supplies the Gamma ratio for positive shifts. -/
private theorem jacobiBounds_tendsto_gammaRatio_pos (b : ℝ) (hb : 0 < b) :
    Tendsto (jacobiBounds_gammaRatio b) atTop (𝓝 1) := by
  have hΓ := (Gamma_pos_of_pos hb).ne'
  have h := (tendsto_const_nhds (x := Gamma b)).div (GammaSeq_tendsto_Gamma b) hΓ
  rw [div_self hΓ] at h
  refine h.congr fun m => ?_
  change Gamma b / GammaSeq b m = jacobiBounds_gammaRatio b m
  rw [GammaSeq, jacobiBounds_gammaRatio, jacobiBounds_gamma_add_nat_succ b hb m,
    Gamma_nat_eq_factorial, div_div_eq_mul_div, mul_comm ((m : ℝ) ^ b)]

/-- Two Gamma recurrences extend the ratio limit to the shifts needed for the norm. -/
private theorem jacobiBounds_tendsto_gammaRatio (b : ℝ) (hb : -2 < b) :
    Tendsto (jacobiBounds_gammaRatio b) atTop (𝓝 1) := by
  have h := ((jacobiBounds_tendsto_gammaRatio_pos (b + 2) (by linarith)).mul
    (jacobiBounds_tendsto_cast_div_add (b + 1))).mul (jacobiBounds_tendsto_cast_div_add (b + 2))
  simp only [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h₁ : 0 < (m : ℝ) + b + 1 := by linarith
  have h₂ : 0 < (m : ℝ) + b + 2 := by linarith
  have hrec : Gamma ((m : ℝ) + (b + 2) + 1) =
      ((m : ℝ) + b + 2) * ((m + b + 1) * Gamma (m + b + 1)) := by
    rw [show (m : ℝ) + (b + 2) + 1 = ((m + b + 1) + 1) + 1 by ring,
      Gamma_add_one (by linarith : (m : ℝ) + b + 1 + 1 ≠ 0), Gamma_add_one h₁.ne']
    ring
  simp only [jacobiBounds_gammaRatio, hrec, rpow_add (by linarith : (0 : ℝ) < m), rpow_two]
  rw [show (m : ℝ) + (b + 1) = m + b + 1 by ring,
    show (m : ℝ) + (b + 2) = m + b + 2 by ring]
  field_simp [h₁.ne', h₂.ne', (rpow_pos_of_pos (by linarith : (0 : ℝ) < m) b).ne',
    (Gamma_pos_of_pos (by linarith : (0 : ℝ) < m + 1)).ne', (by linarith : (m : ℝ) ≠ 0)]

/-- A positive sequence with a positive limit has uniform positive lower and upper bounds. -/
private theorem jacobiBounds_pos_bounds {f : ℕ → ℝ} {L : ℝ} (h : Tendsto f atTop (𝓝 L))
    (hL : 0 < L) (hpos : ∀ m : ℕ, 1 ≤ m → 0 < f m) :
    ∃ c C : ℝ, 0 < c ∧ ∀ m : ℕ, 1 ≤ m → c ≤ f m ∧ f m ≤ C := by
  have hband : ∀ᶠ m in atTop, L / 2 ≤ f m ∧ f m ≤ L + 1 :=
    (h.eventually_const_le (by linarith)).and (h.eventually_le_const (by linarith))
  obtain ⟨N, hN⟩ := hband.exists_forall_of_atTop
  classical
  let values := insert (L / 2) (insert (L + 1) ((Finset.Ico 1 N).image f))
  have hv : values.Nonempty := Finset.insert_nonempty _ _
  refine ⟨values.min' hv, values.max' hv, ?_, ?_⟩
  · refine (Finset.lt_min'_iff values hv).2 fun v hmem => ?_
    simp only [values, Finset.mem_insert, Finset.mem_image, Finset.mem_Ico] at hmem
    rcases hmem with rfl | rfl | ⟨m, hm, rfl⟩
    · linarith
    · linarith
    · exact hpos m hm.1
  · intro m hm
    by_cases hmN : N ≤ m
    · have hmin := values.min'_le (L / 2) (by simp [values])
      have hmax := values.le_max' (L + 1) (by simp [values])
      exact ⟨hmin.trans (hN m hmN).1, (hN m hmN).2.trans hmax⟩
    · have hmem : f m ∈ values := by
        apply Finset.mem_insert_of_mem
        apply Finset.mem_insert_of_mem
        exact Finset.mem_image_of_mem f (Finset.mem_Ico.mpr ⟨hm, lt_of_not_ge hmN⟩)
      exact ⟨values.min'_le _ hmem, values.le_max' _ hmem⟩

/-- `upper_bound.md`, Lemma 1.2 (first part): for `a > -1` there are `0 < c ≤ C` with
`c m^a ≤ P_m^{(a,a)}(1) ≤ C m^a` for all `m ≥ 1`. -/
theorem jacobi_eval_one_asymp {a : ℝ} (ha : -1 < a) :
    ∃ c C : ℝ, 0 < c ∧ ∀ m : ℕ, 1 ≤ m →
      c * (m : ℝ) ^ a ≤ (jacobi a m).eval 1 ∧ (jacobi a m).eval 1 ≤ C * (m : ℝ) ^ a := by
  let f : ℕ → ℝ := fun m => (jacobi a m).eval 1 / (m : ℝ) ^ a
  have hΓ : 0 < Gamma (a + 1) := Gamma_pos_of_pos (by linarith)
  have hlim : Tendsto f atTop (𝓝 (1 / Gamma (a + 1))) := by
    refine ((jacobiBounds_tendsto_gammaRatio a (by linarith)).div_const _).congr fun m => ?_
    simp only [f, jacobiBounds_gammaRatio, jacobi_eval_one_gamma a m ha, div_div]
    ac_rfl
  have hm' (m : ℕ) (hm : 1 ≤ m) : 0 < (m : ℝ) ^ a :=
    rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < m)) a
  obtain ⟨c, C, hc, h⟩ := jacobiBounds_pos_bounds hlim (one_div_pos.mpr hΓ)
    (fun m hm => div_pos (jacobiBounds_eval_one_pos ha m) (hm' m hm))
  refine ⟨c, C, hc, fun m hm => ?_⟩
  exact ⟨(le_div_iff₀ (hm' m hm)).mp (h m hm).1, (div_le_iff₀ (hm' m hm)).mp (h m hm).2⟩

/-- `upper_bound.md`, Lemma 1.2 (second part): for `a > -1` there are `0 < c ≤ C` with
`c ≤ m h_m ≤ C` for all `m ≥ 1`, where `h_m = ∫ u^a P²`. -/
theorem jacobiNorm_asymp {a : ℝ} (ha : -1 < a) :
    ∃ c C : ℝ, 0 < c ∧ ∀ m : ℕ, 1 ≤ m →
      c ≤ m * jacobiNorm a m ∧ m * jacobiNorm a m ≤ C := by
  have hm' (m : ℕ) (hm : 1 ≤ m) : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hnorm (m : ℕ) (hm : 1 ≤ m) :=
    jacobiNorm_eq_gamma a m ha (by linarith [hm' m hm])
  have hhalf : Tendsto (fun m : ℕ => (m : ℝ) / (2 * m + 2 * a + 1)) atTop (𝓝 (1 / 2)) := by
    refine ((jacobiBounds_tendsto_cast_div_add (a + 1 / 2)).div_const 2).congr fun m => ?_
    rw [div_div, show ((m : ℝ) + (a + 1 / 2)) * 2 = 2 * m + 2 * a + 1 by ring]
  have hratio : Tendsto (fun m => jacobiBounds_gammaRatio a m ^ (2 : ℕ) /
      jacobiBounds_gammaRatio (2 * a) m) atTop (𝓝 1) := by
    have h := ((jacobiBounds_tendsto_gammaRatio a (by linarith)).pow 2).div
      (jacobiBounds_tendsto_gammaRatio (2 * a) (by linarith)) one_ne_zero
    simpa only [Pi.div_def, one_pow, div_one] using h
  have hlim : Tendsto (fun m : ℕ => (m : ℝ) * jacobiNorm a m) atTop
      (𝓝 ((1 / 2) * (2 : ℝ) ^ (2 * a + 1))) := by
    have h := hhalf.mul (hratio.const_mul ((2 : ℝ) ^ (2 * a + 1)))
    simp only [mul_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    have hpos := hm' m hm
    have hm₀ : (0 : ℝ) < m := by linarith
    rw [hnorm m hm, jacobiBounds_gammaRatio, jacobiBounds_gammaRatio,
      two_mul a, rpow_add hm₀]
    field_simp [(rpow_pos_of_pos hm₀ a).ne',
      (Gamma_pos_of_pos (by linarith : 0 < (m : ℝ) + 1)).ne',
      (Gamma_pos_of_pos (by linarith : 0 < (m : ℝ) + (a + a) + 1)).ne',
      (by linarith : 2 * (m : ℝ) + (a + a) + 1 ≠ 0)]
  refine jacobiBounds_pos_bounds hlim (by positivity) fun m hm => ?_
  have hpos := hm' m hm
  rw [hnorm m hm]
  exact mul_pos (by linarith) (div_pos
    (mul_pos (by positivity) (pow_pos (Gamma_pos_of_pos (by linarith)) 2))
    (mul_pos (mul_pos (by linarith) (Gamma_pos_of_pos (by linarith)))
      (Gamma_pos_of_pos (by linarith))))

/-- `upper_bound.md`, Lemma 1.3 (Szegő, Theorem 7.32.1): for `a ≥ -1/2`,
`|P_m^{(a,a)}(x)| ≤ P_m^{(a,a)}(1)` on `[-1, 1]`. -/
theorem abs_jacobi_eval_le {a : ℝ} (ha : -1 / 2 ≤ a) (m : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(jacobi a m).eval x| ≤ (jacobi a m).eval 1 := by
  by_cases hm : m = 0
  · simp [hm]
  let p := jacobi a m
  let eigenvalue : ℝ := m * (m + 2 * a + 1)
  have hm' : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have heigenvalue : 0 < eigenvalue := mul_pos hm' (by linarith)
  let E : ℝ → ℝ := fun t => p.eval t ^ 2 + (1 - t ^ 2) * p.derivative.eval t ^ 2 / eigenvalue
  have hE (t : ℝ) : HasDerivAt E ((4 * a + 2) * t * p.derivative.eval t ^ 2 / eigenvalue) t := by
    have hode : (1 - t ^ 2) * p.derivative.derivative.eval t -
        2 * (a + 1) * t * p.derivative.eval t + eigenvalue * p.eval t = 0 := by
      have h := congrArg (fun q : ℝ[X] => q.eval t) (jacobi_differential_eq a m)
      simpa only [eval_add, eval_sub, eval_mul, eval_pow, eval_one, eval_C, eval_X,
        eval_zero, p, eigenvalue] using h
    have h := (p.hasDerivAt t).pow 2 |>.add
      ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).pow 2)).mul
        ((p.derivative.hasDerivAt t).pow 2)).div_const eigenvalue)
    convert h using 1
    · rfl
    · simp only [Pi.sub_apply, Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSubDiff, pow_one]
      field_simp [heigenvalue.ne']
      have hscaled := congrArg (fun z : ℝ => -2 * p.derivative.eval t * z) hode
      linear_combination hscaled
  have hmono : MonotoneOn E (Icc (0 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact (continuous_iff_continuousAt.mpr fun t => (hE t).continuousAt).continuousOn
    · intro t _
      exact (hE t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hE t).deriv]
      have ht' : 0 ≤ t := (interior_subset ht).1
      exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) ht') (sq_nonneg _)) heigenvalue.le
  have hbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : |p.eval t| ≤ p.eval 1 := by
    apply abs_le_of_sq_le_sq
    · calc
        p.eval t ^ 2 ≤ E t := by
          have hnonneg : 0 ≤ 1 - t ^ 2 := by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
          exact le_add_of_nonneg_right
            (div_nonneg (mul_nonneg hnonneg (sq_nonneg _)) heigenvalue.le)
        _ ≤ E 1 := hmono ht (by simp) ht.2
        _ = p.eval 1 ^ 2 := by simp [E]
    · exact (jacobiBounds_eval_one_pos (by linarith) m).le
  rcases le_total 0 x with hx' | hx'
  · exact hbound x ⟨hx', hx.2⟩
  · have h := hbound (-x) ⟨neg_nonneg.mpr hx', neg_le.mpr (by simpa using hx.1)⟩
    simpa only [p, jacobi_eval_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using h

end Erdos1131
