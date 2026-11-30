module

public import Erdos1131.Upper.Nodes
public import Erdos1131.Upper.JacobiBounds
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The Liouville normal form of the Jacobi equation (upper bound, §3)

Fix `1/2 < a < 2`, put `N = m + a + 1/2`, `c_a = a² - 1/4` and `ε_a = 1 - c_a/4`, and

    y(θ) = √m sin^{a+1/2} θ · P(cos θ),   Q(θ) = N² - c_a / sin² θ,   P = P_m^{(a,a)}.

Then `y'' + Q y = 0` on `(0, π)` (`upper_bound.md`, Lemma 3.1). Sturm comparison with
`sin(N(θ - α))` separates the zeros `θ_j = arccos t_j` by more than `π/N` (Lemma 3.2). The
Prüfer amplitude `R² = y² + y'²/Q` is monotone on each half of `J = [π/N, π - π/N]` and
`κ_m = R(π/2)²` controls it (Lemma 3.3(a)); a Prüfer phase `ψ` with `y = R cos ψ` has
`ψ' ≈ N` (Lemma 3.3(b, c)). From these: the node derivatives and weights (Lemma 3.4), an
oscillatory integral bound (Lemma 3.5), `κ_m ≍ 1` and `y² ≤ C` (Lemma 3.6), the angular density
`y² ≈ κ_m/2` in the weak sense (Lemma 3.7), and Riemann sums over the nodes (Lemma 3.8).

No initial data at `θ = π/2` and no Darboux, Hilb or Mehler–Heine asymptotics are used.
-/

@[expose] public section

open Finset Polynomial Real Set

namespace Erdos1131

/-- `N = m + a + 1/2`. -/
noncomputable def liouvilleN (a : ℝ) (m : ℕ) : ℝ :=
  m + a + 1 / 2

/-- `c_a = a² - 1/4`. -/
noncomputable def liouvilleC (a : ℝ) : ℝ :=
  a ^ 2 - 1 / 4

/-- `ε_a = 1 - c_a / 4`. -/
noncomputable def liouvilleEps (a : ℝ) : ℝ :=
  1 - liouvilleC a / 4

/-- The Liouville normal form `y(θ) = √m sin^{a+1/2} θ · P_m^{(a,a)}(cos θ)`. -/
noncomputable def liouvilleY (a : ℝ) (m : ℕ) (θ : ℝ) : ℝ :=
  √(m : ℝ) * sin θ ^ (a + 1 / 2) * (jacobi a m).eval (cos θ)

/-- The potential `Q(θ) = N² - c_a / sin² θ`. -/
noncomputable def liouvilleQ (a : ℝ) (m : ℕ) (θ : ℝ) : ℝ :=
  liouvilleN a m ^ 2 - liouvilleC a / sin θ ^ 2

/-- The squared Prüfer amplitude `R² = y² + y'² / Q`. -/
noncomputable def prueferR2 (a : ℝ) (m : ℕ) (θ : ℝ) : ℝ :=
  liouvilleY a m θ ^ 2 + deriv (liouvilleY a m) θ ^ 2 / liouvilleQ a m θ

/-- The normalization `κ_m = R(π/2)²`. -/
noncomputable def prueferKappa (a : ℝ) (m : ℕ) : ℝ :=
  prueferR2 a m (π / 2)

/-- The distance `θ̂ = min(θ, π - θ)` of an angle to the endpoints of `[0, π]`. -/
noncomputable def angleDist (θ : ℝ) : ℝ :=
  min θ (π - θ)

/-! ### Lemma 3.1: the normal form -/

private theorem liouville_sin_bounds {θ : ℝ} (hθ : θ ∈ Icc 0 π) :
    2 / π * angleDist θ ≤ sin θ ∧ sin θ ≤ angleDist θ := by
  by_cases h : θ ≤ π / 2
  · rw [angleDist, min_eq_left (by linarith)]
    exact ⟨Real.mul_le_sin hθ.1 h, Real.sin_le hθ.1⟩
  · rw [angleDist, min_eq_right (by linarith), ← Real.sin_pi_sub θ]
    exact ⟨Real.mul_le_sin (sub_nonneg.mpr hθ.2) (by linarith),
      Real.sin_le (sub_nonneg.mpr hθ.2)⟩

private theorem liouvilleY_contDiffAt (a : ℝ) (m : ℕ) {θ : ℝ} {n : WithTop ℕ∞}
    (hθ : θ ∈ Ioo 0 π) : ContDiffAt ℝ n (liouvilleY a m) θ := by
  have hp : ContDiff ℝ n (fun x : ℝ => (jacobi a m).eval x) := by
    simpa only [Polynomial.aeval_def, Polynomial.eval₂_at_apply, Algebra.algebraMap_self,
      Polynomial.eval₂_id]
      using (jacobi a m).contDiff_aeval (𝕜 := ℝ) n
  exact (contDiffAt_const.mul
    (Real.contDiff_sin.contDiffAt.rpow_const_of_ne
      (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne')).mul
    (hp.contDiffAt.comp θ Real.contDiff_cos.contDiffAt)

private theorem liouvilleY_hasDerivAt_of (a : ℝ) (m : ℕ) {θ : ℝ}
    (hs : sin θ ≠ 0 ∨ 1 ≤ a + 1 / 2) :
    HasDerivAt (liouvilleY a m)
      (√(m : ℝ) * ((a + 1 / 2) * sin θ ^ (a + 1 / 2 - 1) * cos θ *
        (jacobi a m).eval (cos θ) - sin θ ^ (a + 1 / 2) * sin θ *
          (jacobi a m).derivative.eval (cos θ))) θ := by
  have hp := (jacobi a m).hasDerivAt (cos θ) |>.comp θ (Real.hasDerivAt_cos θ)
  have hd := ((Real.hasDerivAt_sin θ).rpow_const (p := a + 1 / 2) hs).mul hp
  convert hd.const_mul (√(m : ℝ)) using 1
  · funext x
    simp only [liouvilleY, Pi.mul_apply, Function.comp_apply]
    ring
  · simp only [Function.comp_apply]
    ring

private theorem liouvilleY_hasDerivAt (a : ℝ) (m : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    HasDerivAt (liouvilleY a m)
      (√(m : ℝ) * ((a + 1 / 2) * sin θ ^ (a + 1 / 2 - 1) * cos θ *
        (jacobi a m).eval (cos θ) - sin θ ^ (a + 1 / 2) * sin θ *
          (jacobi a m).derivative.eval (cos θ))) θ :=
  liouvilleY_hasDerivAt_of a m (Or.inl (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne')

private theorem liouvilleY_continuous {a : ℝ} (ha : 1 / 2 < a) (m : ℕ) :
    Continuous (liouvilleY a m) :=
  (continuous_const.mul
    ((Real.continuous_rpow_const (by linarith : 0 ≤ a + 1 / 2)).comp Real.continuous_sin)).mul
      ((jacobi a m).continuous.comp Real.continuous_cos)

private theorem liouvilleY_deriv_continuous {a : ℝ} (ha : 1 / 2 < a) (m : ℕ) :
    Continuous (deriv (liouvilleY a m)) := by
  have h₁ :=
    (Real.continuous_rpow_const (by linarith : 0 ≤ a + 1 / 2 - 1)).comp Real.continuous_sin
  have h₂ :=
    (Real.continuous_rpow_const (by linarith : 0 ≤ a + 1 / 2)).comp Real.continuous_sin
  have hd (x : ℝ) := (liouvilleY_hasDerivAt_of a m (θ := x)
    (Or.inr (by linarith : 1 ≤ a + 1 / 2))).deriv
  simp_rw [show deriv (liouvilleY a m) = _ from funext hd]
  exact continuous_const.mul
    (((continuous_const.mul h₁).mul Real.continuous_cos |>.mul
      ((jacobi a m).continuous.comp Real.continuous_cos)).sub
      ((h₂.mul Real.continuous_sin).mul
        ((jacobi a m).derivative.continuous.comp Real.continuous_cos)))

/-- `upper_bound.md`, Lemma 3.1 (equation): `y` is smooth on `(0, π)` and `y'' + Q y = 0`. -/
theorem liouville_ode (a : ℝ) (m : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    ContDiffAt ℝ 2 (liouvilleY a m) θ ∧
      HasDerivAt (deriv (liouvilleY a m)) (-(liouvilleQ a m θ * liouvilleY a m θ)) θ := by
  refine ⟨liouvilleY_contDiffAt a m hθ, ?_⟩
  let b := a + 1 / 2
  let p := jacobi a m
  have hs := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have hs₁ := (Real.hasDerivAt_sin θ).rpow_const (p := b) (Or.inl hs)
  have hs₂ := (Real.hasDerivAt_sin θ).rpow_const (p := b - 1) (Or.inl hs)
  have hp₁ := (p.hasDerivAt (cos θ)).comp θ (Real.hasDerivAt_cos θ)
  have hp₂ := (p.derivative.hasDerivAt (cos θ)).comp θ (Real.hasDerivAt_cos θ)
  have hd := ((((hs₂.const_mul b).mul (Real.hasDerivAt_cos θ)).mul hp₁).sub
    ((hs₁.mul (Real.hasDerivAt_sin θ)).mul hp₂)).const_mul (√(m : ℝ))
  refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with x hx
    exact (liouvilleY_hasDerivAt a m hx).deriv
  · have heq := congrArg (Polynomial.eval (cos θ)) (jacobi_differential_eq a m)
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_one, eval_X, eval_C, eval_zero]
      at heq
    change _ = -(liouvilleQ a m θ * liouvilleY a m θ)
    unfold liouvilleQ
    rw [show liouvilleN a m = (m : ℝ) + b by unfold liouvilleN b; ring,
      show liouvilleC a = b * (b - 1) by unfold liouvilleC b; ring]
    change _ = -((((m : ℝ) + b) ^ 2 -
      b * (b - 1) / sin θ ^ 2) * (√(m : ℝ) * sin θ ^ b * p.eval (cos θ)))
    simp only [Function.comp_apply, Pi.mul_apply]
    rw [Real.rpow_sub_one hs (b - 1), Real.rpow_sub_one hs b]
    field_simp [hs]
    dsimp [b, p]
    linear_combination
      (√(m : ℝ) * sin θ ^ (a + 1 / 2) * sin θ ^ 2) * heq +
      (√(m : ℝ) * sin θ ^ (a + 1 / 2) *
        ((a + 1 / 2) * (a - 1 / 2) * (jacobi a m).eval (cos θ) +
          sin θ ^ 2 * (jacobi a m).derivative.derivative.eval (cos θ))) *
        Real.sin_sq_add_cos_sq θ

private theorem liouville_mem_jacobiZeros {a : ℝ} (ha : -1 < a) {m : ℕ} {t : ℝ} :
    t ∈ jacobiZeros a m ↔ (jacobi a m).eval t = 0 := by
  classical
  rw [jacobiZeros, Multiset.mem_toFinset, Polynomial.mem_roots (jacobi_ne_zero a m ha)]
  rfl

private theorem liouville_root_spec {a : ℝ} (ha : -1 < a) {m : ℕ} {t : ℝ}
    (ht : t ∈ jacobiZeros a m) :
    t ∈ Ioo (-1 : ℝ) 1 ∧ 1 ≤ m ∧ (jacobi a m).eval t = 0 := by
  have hr := Multiset.mem_toFinset.mp ht
  have h := jacobi_roots a m ha
  refine ⟨h.2.2 t hr, ?_, (liouville_mem_jacobiZeros ha).mp ht⟩
  rw [← h.2.1]
  exact Multiset.card_pos.mpr (fun he => by simp [he] at hr)

private theorem liouville_root_angle {a : ℝ} (ha : -1 < a) {m : ℕ} {t : ℝ}
    (ht : t ∈ jacobiZeros a m) : arccos t ∈ Ioo 0 π :=
  let h := (liouville_root_spec ha ht).1
  ⟨Real.arccos_pos.mpr h.2, Real.arccos_lt_pi.mpr h.1⟩

private theorem liouville_cos_arccos {a : ℝ} (ha : -1 < a) {m : ℕ} {t : ℝ}
    (ht : t ∈ jacobiZeros a m) : cos (arccos t) = t :=
  let h := (liouville_root_spec ha ht).1
  Real.cos_arccos h.1.le h.2.le

/-- `upper_bound.md`, Lemma 3.1 (parity and zeros): `y(π - θ) = (-1)^m y(θ)`, and on `(0, π)`
the zeros of `y` are the angles `arccos t` of the zeros `t` of `P`. -/
theorem liouvilleY_parity_zeros {a : ℝ} (ha : -1 < a) {m : ℕ} (hm : 1 ≤ m) {θ : ℝ}
    (hθ : θ ∈ Ioo 0 π) :
    liouvilleY a m (π - θ) = (-1) ^ m * liouvilleY a m θ ∧
      (liouvilleY a m θ = 0 ↔ cos θ ∈ jacobiZeros a m) := by
  constructor
  · unfold liouvilleY
    rw [Real.sin_pi_sub, Real.cos_pi_sub, jacobi_eval_neg]
    ring
  · have hs := Real.rpow_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2) (a + 1 / 2)
    have hsqrt : 0 < √(m : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hm)
    rw [liouville_mem_jacobiZeros ha, liouvilleY,
      mul_eq_zero_iff_left (mul_pos hsqrt hs).ne']

private theorem deriv_liouvilleY_ne_zero_of_zero {a : ℝ} (ha : -1 < a) {m : ℕ}
    (hm : 1 ≤ m) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) (hz : liouvilleY a m θ = 0) :
    deriv (liouvilleY a m) θ ≠ 0 := by
  classical
  have ht := (liouvilleY_parity_zeros ha hm hθ).2.mp hz
  have hp := (liouville_root_spec ha ht).2.2
  have hd : (jacobi a m).derivative.eval (cos θ) ≠ 0 := by
    intro h
    have hmul := (Polynomial.one_lt_rootMultiplicity_iff_isRoot
      (jacobi_ne_zero a m ha)).2 ⟨hp, h⟩
    have hcount := Multiset.nodup_iff_count_le_one.mp (jacobi_roots a m ha).1 (cos θ)
    rw [Polynomial.count_roots] at hcount
    exact (not_lt_of_ge hcount) hmul
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hsqrt : 0 < √(m : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hm)
  rw [(liouvilleY_hasDerivAt a m hθ).deriv, hp, mul_zero, zero_sub]
  exact mul_ne_zero hsqrt.ne'
    (neg_ne_zero.mpr (mul_ne_zero
      (mul_ne_zero (Real.rpow_pos_of_pos hs _).ne' hs.ne') hd))

/-- `upper_bound.md`, Lemma 3.1 (behavior at `0`): `y = O(θ^{a+1/2})`, `y' = O(θ^{a-1/2})` as
`θ ↓ 0`, and `y > 0` near `0`. -/
theorem liouvilleY_near_zero {a : ℝ} (ha : 1 / 2 < a) {m : ℕ} (hm : 1 ≤ m) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ θ ∈ Ioc 0 δ,
      0 < liouvilleY a m θ ∧ |liouvilleY a m θ| ≤ C * θ ^ (a + 1 / 2) ∧
        |deriv (liouvilleY a m) θ| ≤ C * θ ^ (a - 1 / 2) := by
  let p := jacobi a m
  obtain ⟨c, C, hc, hC⟩ := jacobi_eval_one_asymp (a := a) (by linarith)
  have hp : 0 < p.eval 1 :=
    (mul_pos hc (Real.rpow_pos_of_pos (by exact_mod_cast hm) _)).trans_le (hC m hm).1
  have hcont : Continuous (fun x : ℝ => p.eval (cos x)) :=
    p.continuous.comp Real.continuous_cos
  have he : ∀ᶠ x : ℝ in nhds 0, 0 < p.eval (cos x) := by
    apply hcont.continuousAt.eventually_const_lt
    simpa using hp
  obtain ⟨d, hd, hpos⟩ := Metric.eventually_nhds_iff.mp he
  obtain ⟨A, hA⟩ := isCompact_Icc.bddAbove_image
    (p.continuous.abs.continuousOn (s := Icc (-1 : ℝ) 1))
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image
    (p.derivative.continuous.abs.continuousOn (s := Icc (-1 : ℝ) 1))
  let D := max (max A B) 0
  have hD : 0 ≤ D := le_max_right _ _
  have hA' (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) : |p.eval x| ≤ D :=
    (hA ⟨x, hx, rfl⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hB' (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) : |p.derivative.eval x| ≤ D :=
    (hB ⟨x, hx, rfl⟩).trans ((le_max_right _ _).trans (le_max_left _ _))
  let b := a + 1 / 2
  have hb : 1 < b := by dsimp [b]; linarith
  refine ⟨√(m : ℝ) * ((b + 1) * D), min (d / 2) (π / 2),
    lt_min (by positivity) Real.pi_div_two_pos, ?_⟩
  intro θ hθ
  have hθ' : θ ∈ Ioo 0 π := ⟨hθ.1,
    (hθ.2.trans (min_le_right _ _)).trans_lt (by linarith [Real.pi_pos])⟩
  have hpc : 0 < p.eval (cos θ) := hpos (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hθ.1]
    exact (hθ.2.trans (min_le_left _ _)).trans_lt (by linarith))
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ'.1 hθ'.2
  have hM : 0 ≤ √(m : ℝ) := Real.sqrt_nonneg _
  have hMp : 0 < √(m : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hm)
  have hDb : D ≤ (b + 1) * D := by nlinarith
  have hcos : cos θ ∈ Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have hs₁ := Real.rpow_le_rpow hs.le (Real.sin_le hθ.1.le) (show 0 ≤ b by linarith)
  have hs₂ := Real.rpow_le_rpow hs.le (Real.sin_le hθ.1.le) (show 0 ≤ b - 1 by linarith)
  have heq : sin θ ^ b = sin θ ^ (b - 1) * sin θ := by
    rw [← Real.rpow_add_one hs.ne', sub_add_cancel]
  refine ⟨mul_pos (mul_pos hMp (Real.rpow_pos_of_pos hs b)) hpc, ?_, ?_⟩
  · change |√(m : ℝ) * sin θ ^ b * p.eval (cos θ)| ≤ _
    rw [abs_mul, abs_mul, abs_of_nonneg hM, abs_of_pos (Real.rpow_pos_of_pos hs _)]
    calc
      _ ≤ √(m : ℝ) * θ ^ b * ((b + 1) * D) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hs₁ hM) ((hA' _ hcos).trans hDb)
          (abs_nonneg _) (mul_nonneg hM (Real.rpow_nonneg hθ.1.le _))
      _ = _ := by change _ = √(m : ℝ) * ((b + 1) * D) * θ ^ b; ring
  · rw [(liouvilleY_hasDerivAt a m hθ').deriv]
    change |√(m : ℝ) * (b * sin θ ^ (b - 1) * cos θ * p.eval (cos θ) -
      sin θ ^ b * sin θ * p.derivative.eval (cos θ))| ≤
        √(m : ℝ) * ((b + 1) * D) * θ ^ (a - 1 / 2)
    rw [show a - 1 / 2 = b - 1 by dsimp [b]; ring, heq, abs_mul, abs_of_nonneg hM,
      mul_assoc (√(m : ℝ)) ((b + 1) * D)]
    apply mul_le_mul_of_nonneg_left _ hM
    refine (abs_sub _ _).trans ?_
    simp only [abs_mul, abs_of_pos (show 0 < b by linarith),
      abs_of_pos (Real.rpow_pos_of_pos hs (b - 1)), abs_of_pos hs]
    calc
      _ ≤ b * θ ^ (b - 1) * 1 * D + θ ^ (b - 1) * 1 * 1 * D := by
        gcongr
        all_goals
          first
          | exact hA' _ hcos
          | exact hB' _ hcos
          | exact Real.abs_cos_le_one θ
          | exact Real.sin_le_one θ
          | exact Real.rpow_nonneg hθ.1.le _
          | have : 0 ≤ θ ^ (b - 1) := Real.rpow_nonneg hθ.1.le _
            have : 0 ≤ b := by linarith
            positivity
      _ = _ := by ring

/-! ### Lemma 3.2: spacing of the zeros -/

private theorem liouville_zero_angles {a : ℝ} (ha : -1 < a) {m : ℕ} (hm : 1 ≤ m)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    θ ∈ (jacobiZeros a m).image arccos ↔ liouvilleY a m θ = 0 := by
  classical
  rw [(liouvilleY_parity_zeros ha hm hθ).2, Finset.mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rwa [liouville_cos_arccos ha ht]
  · intro ht
    exact ⟨cos θ, ht, Real.arccos_cos hθ.1.le hθ.2.le⟩

private theorem liouville_gap_consecutive {a : ℝ} (ha : 1 / 2 < a) {m : ℕ}
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α < β) (hβ : β < π)
    (hyα : liouvilleY a m α = 0) (hyβ : liouvilleY a m β = 0)
    (hnz : ∀ θ ∈ Ioo α β, liouvilleY a m θ ≠ 0) :
    π / liouvilleN a m < β - α := by
  let y := liouvilleY a m
  let N := liouvilleN a m
  have hN : 0 < N := by dsimp [N, liouvilleN]; positivity
  by_contra! hgap
  obtain ⟨u, hu⟩ := Set.nonempty_Ioo.mpr hαβ
  let f := fun x => y u * y x
  let z := fun x : ℝ => sin (N * (x - α))
  let W := fun x => deriv f x * z x - f x * deriv z x
  have hf' (x : ℝ) : HasDerivAt f (y u * deriv y x) x := by
    have hh := liouvilleY_hasDerivAt_of a m (θ := x) (Or.inr (by linarith : 1 ≤ a + 1 / 2))
    exact hh.differentiableAt.hasDerivAt.const_mul (y u)
  have hfeq (x : ℝ) : deriv f x = y u * deriv y x := (hf' x).deriv
  have hfcont : Continuous f := continuous_const.mul (liouvilleY_continuous ha m)
  have hdfcont : Continuous (deriv f) := by
    rw [show deriv f = _ from funext hfeq]
    exact continuous_const.mul (liouvilleY_deriv_continuous ha m)
  have hfp (x : ℝ) (hx : x ∈ Ioo α β) : 0 < f x := by
    have hfu : 0 < f u := mul_self_pos.mpr (hnz u hu)
    by_contra! hfx
    have hconn : OrdConnected (f '' Ioo α β) :=
      (isPreconnected_Ioo.image f hfcont.continuousOn).ordConnected
    obtain ⟨v, hv, hz⟩ := hconn.out (mem_image_of_mem f hx) (mem_image_of_mem f hu)
      (show 0 ∈ Icc (f x) (f u) from ⟨hfx, hfu.le⟩)
    exact (mul_ne_zero (hnz u hu) (hnz v hv)) hz
  have hfa : f α = 0 := by simp [f, y, hyα]
  have hfb : f β = 0 := by simp [f, y, hyβ]
  have hdfb : deriv f β ≤ 0 := by
    have hd := (hasDerivAt_iff_tendsto_slope_left_right.mp
      (hf' β).differentiableAt.hasDerivAt).1
    apply le_of_tendsto hd
    have hh : ∀ᶠ x in nhdsWithin β (Ioo α β), x ∈ Ioo α β := self_mem_nhdsWithin
    rw [nhdsWithin_Ioo_eq_nhdsLT hαβ] at hh
    filter_upwards [hh] with x hx
    rw [slope, vsub_eq_sub, smul_eq_mul, hfb, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr (sub_nonpos.mpr hx.2.le))
      (hfp x hx).le
  have hzbase (x : ℝ) : HasDerivAt (fun x : ℝ => N * (x - α)) N x := by
    simpa using ((hasDerivAt_id x).sub_const α).const_mul N
  have hz' (x : ℝ) : HasDerivAt z (cos (N * (x - α)) * N) x := (hzbase x).sin
  have hzeq (x : ℝ) : deriv z x = cos (N * (x - α)) * N := (hz' x).deriv
  have hdzcont : Continuous (deriv z) := by
    rw [show deriv z = _ from funext hzeq]
    exact (Real.continuous_cos.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).mul_const N
  have hWcont : Continuous W := (hdfcont.mul
    (continuous_iff_continuousAt.mpr fun x => (hz' x).continuousAt)).sub (hfcont.mul hdzcont)
  have hza : z α = 0 := by simp [z]
  have hzb : 0 ≤ z β := Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg hN.le (sub_nonneg.mpr hαβ.le))
    (by rw [mul_comm]; exact (le_div_iff₀ hN).mp hgap)
  have hWmono : StrictMonoOn W (Icc α β) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hWcont.continuousOn
    rw [interior_Icc]
    intro x hx
    have hx' : x ∈ Ioo 0 π := ⟨hα.trans_lt hx.1, hx.2.trans hβ⟩
    have hf'' : HasDerivAt (deriv f) (-(liouvilleQ a m x * f x)) x := by
      have hh := ((liouville_ode a m hx').2.const_mul (y u))
      refine (hh.congr_of_eventuallyEq (Filter.Eventually.of_forall hfeq)).congr_deriv ?_
      change y u * -(liouvilleQ a m x * y x) = -(liouvilleQ a m x * (y u * y x))
      ring
    have hz'' : HasDerivAt (deriv z) (-(N ^ 2 * z x)) x := by
      refine (((hzbase x).cos.mul_const N).congr_of_eventuallyEq
        (Filter.Eventually.of_forall hzeq)).congr_deriv ?_
      unfold z
      ring
    have hw := ((hf''.mul (hz' x)).sub ((hf' x).mul hz'')).deriv
    change deriv W x = _ at hw
    rw [hw, ← hfeq, ← hzeq]
    have heq : -(liouvilleQ a m x * f x) * z x + deriv f x * deriv z x -
        (deriv f x * deriv z x + f x * -(N ^ 2 * z x)) =
        liouvilleC a / sin x ^ 2 * f x * z x := by
      simp only [liouvilleQ, N]
      ring
    rw [heq]
    have hc : 0 < liouvilleC a := by unfold liouvilleC; nlinarith
    have hs := Real.sin_pos_of_pos_of_lt_pi hx'.1 hx'.2
    have hzpos : 0 < z x := Real.sin_pos_of_pos_of_lt_pi
      (mul_pos hN (sub_pos.mpr hx.1))
      ((mul_lt_mul_of_pos_left (sub_lt_sub_right hx.2 _) hN).trans_le
        (by rw [mul_comm]; exact (le_div_iff₀ hN).mp hgap))
    exact mul_pos (mul_pos (div_pos hc (pow_pos hs _)) (hfp x hx)) hzpos
  have hWlt := hWmono ⟨le_rfl, hαβ.le⟩ ⟨hαβ.le, le_rfl⟩ hαβ
  have hWa : W α = 0 := by simp [W, hfa, hza]
  have hWb : W β ≤ 0 := by
    simpa [W, hfb] using mul_nonpos_of_nonpos_of_nonneg hdfb hzb
  exact (not_lt_of_ge hWb) (hWa ▸ hWlt)

private theorem liouville_gap {a : ℝ} (ha : 1 / 2 < a) {m : ℕ} (hm : 1 ≤ m)
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α < β) (hβ : β < π)
    (hyα : liouvilleY a m α = 0) (hyβ : liouvilleY a m β = 0) :
    π / liouvilleN a m < β - α := by
  classical
  have ha' : -1 < a := by linarith
  let A := ((jacobiZeros a m).image arccos).filter (α < ·)
  have hbA : β ∈ A := Finset.mem_filter.mpr
    ⟨(liouville_zero_angles ha' hm ⟨hα.trans_lt hαβ, hβ⟩).mpr hyβ, hαβ⟩
  have hA : A.Nonempty := ⟨β, hbA⟩
  let b := A.min' hA
  have hAb := Finset.mem_filter.mp (A.min'_mem hA)
  have hab : α < b := hAb.2
  have hbb : b ≤ β := A.min'_le _ hbA
  have hb' : b < π := hbb.trans_lt hβ
  have hyb := (liouville_zero_angles ha' hm ⟨hα.trans_lt hab, hb'⟩).mp hAb.1
  have hnz (x : ℝ) (hx : x ∈ Ioo α b) : liouvilleY a m x ≠ 0 := by
    intro h
    have hxA : x ∈ A := Finset.mem_filter.mpr
      ⟨(liouville_zero_angles ha' hm ⟨hα.trans_lt hx.1, hx.2.trans hb'⟩).mpr h, hx.1⟩
    exact (not_lt_of_ge (A.min'_le _ hxA)) hx.2
  exact (liouville_gap_consecutive ha hα hab hb' hyα hyb hnz).trans_le
    (sub_le_sub_right hbb _)

/-- `upper_bound.md`, Lemma 3.2 (endpoints): every zero angle `θ = arccos t` satisfies
`π/N < θ < π - π/N`, by Sturm comparison with `sin(Nθ)`. -/
theorem arccos_mem_of_mem_jacobiZeros {a : ℝ} (ha : 1 / 2 < a) {m : ℕ} {t : ℝ}
    (ht : t ∈ jacobiZeros a m) :
    π / liouvilleN a m < arccos t ∧ arccos t < π - π / liouvilleN a m := by
  have ha' : -1 < a := by linarith
  have hm := (liouville_root_spec ha' ht).2.1
  have hθ := liouville_root_angle ha' ht
  have hz : liouvilleY a m (arccos t) = 0 :=
    (liouvilleY_parity_zeros ha' hm hθ).2.mpr (by rwa [liouville_cos_arccos ha' ht])
  have hy : liouvilleY a m 0 = 0 := by
    unfold liouvilleY
    rw [Real.sin_zero, Real.zero_rpow (show a + 1 / 2 ≠ 0 by linarith), mul_zero, zero_mul]
  have hfirst := liouville_gap ha hm le_rfl hθ.1 hθ.2 hy hz
  have hlast := liouville_gap ha hm le_rfl (sub_pos.mpr hθ.2) (by linarith [hθ.1]) hy
    (by rw [(liouvilleY_parity_zeros ha' hm hθ).1, hz, mul_zero])
  exact ⟨by simpa using hfirst, by linarith⟩

/-- `upper_bound.md`, Lemma 3.2 (gaps): distinct zero angles differ by more than `π/N`. -/
theorem lt_abs_arccos_sub {a : ℝ} (ha : 1 / 2 < a) {m : ℕ} {t t' : ℝ}
    (ht : t ∈ jacobiZeros a m) (ht' : t' ∈ jacobiZeros a m) (htt' : t ≠ t') :
    π / liouvilleN a m < |arccos t - arccos t'| := by
  have ha' : -1 < a := by linarith
  have hm := (liouville_root_spec ha' ht).2.1
  have hθ := liouville_root_angle ha' ht
  have hθ' := liouville_root_angle ha' ht'
  have hz : liouvilleY a m (arccos t) = 0 :=
    (liouvilleY_parity_zeros ha' hm hθ).2.mpr (by rwa [liouville_cos_arccos ha' ht])
  have hz' : liouvilleY a m (arccos t') = 0 :=
    (liouvilleY_parity_zeros ha' hm hθ').2.mpr (by rwa [liouville_cos_arccos ha' ht'])
  have hne : arccos t ≠ arccos t' := by
    intro h
    apply htt'
    rw [← liouville_cos_arccos ha' ht, ← liouville_cos_arccos ha' ht', h]
  rcases lt_or_gt_of_ne hne with h | h
  · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr h)]
    exact liouville_gap ha hm hθ.1.le h hθ'.2 hz hz'
  · rw [abs_of_pos (sub_pos.mpr h)]
    exact liouville_gap ha hm hθ'.1.le h hθ.2 hz' hz

private theorem liouville_card_of_separation {d : ℝ} (A : Finset ℝ)
    (hmin : ∀ x ∈ A, d < x)
    (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → d < |x - y|)
    {s : ℝ} (hs : 0 < s) (hmax : ∀ x ∈ A, x < s) :
    (A.card : ℝ) * d < s := by
  classical
  induction A using Finset.strongInductionOn generalizing s
  next A ih =>
    by_cases hA : A.Nonempty
    · let z := A.max' hA
      have hz : z ∈ A := A.max'_mem hA
      have hzd : 0 < z - d := sub_pos.mpr (hmin z hz)
      have h := ih (A.erase z) (Finset.erase_ssubset hz)
        (fun x hx => hmin x (Finset.mem_of_mem_erase hx))
        (fun x hx y hy => hsep x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
        hzd (fun x hx => by
          have hxa := Finset.mem_of_mem_erase hx
          have hxz := Finset.ne_of_mem_erase hx
          have hle := A.le_max' x hxa
          have hdist := hsep z hz x hxa hxz.symm
          rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hdist
          linarith)
      have hcard : ((A.erase z).card : ℝ) + 1 = A.card := by
        exact_mod_cast Finset.card_erase_add_one hz
      rw [← hcard, add_mul, one_mul]
      linarith [hmax z hz]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hA, Finset.card_empty, Nat.cast_zero, zero_mul]
      exact hs

/-- `upper_bound.md`, (3.1): fewer than `2Ns/π` zero angles lie within `s` of an endpoint. -/
theorem card_angleDist_lt {a : ℝ} (ha : 1 / 2 < a) (m : ℕ) {s : ℝ} (hs : 0 < s) :
    (((jacobiZeros a m).filter fun t => angleDist (arccos t) < s).card : ℝ) <
      2 * liouvilleN a m * s / π := by
  classical
  let A := jacobiZeros a m
  let N := liouvilleN a m
  let d := π / N
  have hN : 0 < N := by dsimp [N, liouvilleN]; positivity
  have hd : 0 < d := div_pos Real.pi_pos hN
  have hinj : Set.InjOn arccos ↑A := by
    intro x hx y hy h
    rw [← liouville_cos_arccos (by linarith : -1 < a) hx,
      ← liouville_cos_arccos (by linarith : -1 < a) hy, h]
  have hcard (f : ℝ → ℝ) (hf : Set.InjOn f ↑A)
      (hmin : ∀ t ∈ A, d < f t)
      (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → d < |f x - f y|) :
      ((A.filter fun t => f t < s).card : ℝ) * d < s := by
    let B := A.filter fun t => f t < s
    have hc : (B.image f).card = B.card :=
      Finset.card_image_of_injOn (hf.mono (fun _ hx => (Finset.mem_filter.mp hx).1))
    rw [← show (B.image f).card = _ from hc]
    refine liouville_card_of_separation (B.image f) ?_ ?_ hs ?_
    · intro x hx
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
      exact hmin t (Finset.mem_filter.mp ht).1
    · intro x hx y hy hxy
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
      exact hsep t (Finset.mem_filter.mp ht).1 u (Finset.mem_filter.mp hu).1
        (fun h => hxy (congrArg f h))
    · intro x hx
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp ht).2
  have hl := hcard arccos hinj (fun t ht => (arccos_mem_of_mem_jacobiZeros ha ht).1)
    (fun _ hx _ hy hxy => lt_abs_arccos_sub ha hx hy hxy)
  have hr := hcard (fun t => π - arccos t)
    (fun _ hx _ hy h => hinj hx hy (by linarith))
    (fun t ht => by linarith [(arccos_mem_of_mem_jacobiZeros ha ht).2])
    (fun x hx y hy hxy => by
      rw [show π - arccos x - (π - arccos y) = arccos y - arccos x by ring, abs_sub_comm]
      exact lt_abs_arccos_sub ha hx hy hxy)
  have hu : (A.filter fun t => angleDist (arccos t) < s) =
      (A.filter fun t => arccos t < s) ∪ (A.filter fun t => π - arccos t < s) := by
    ext t
    simp [angleDist, min_lt_iff, and_or_left]
  change ((A.filter fun t => angleDist (arccos t) < s).card : ℝ) < _
  rw [hu]
  have hle := Finset.card_union_le (A.filter fun t => arccos t < s)
    (A.filter fun t => π - arccos t < s)
  apply (lt_div_iff₀ Real.pi_pos).mpr
  have hle' : (((A.filter fun t => arccos t < s) ∪
      (A.filter fun t => π - arccos t < s)).card : ℝ) ≤
      ((A.filter fun t => arccos t < s).card : ℝ) +
        ((A.filter fun t => π - arccos t < s).card : ℝ) := by exact_mod_cast hle
  have hc := mul_le_mul_of_nonneg_right hle' hd.le
  have hlt : (((A.filter fun t => arccos t < s) ∪
      (A.filter fun t => π - arccos t < s)).card : ℝ) * d < 2 * s := by
    linarith
  have hh := mul_lt_mul_of_pos_right hlt hN
  dsimp [d] at hh
  rw [mul_assoc, div_mul_cancel₀ _ hN.ne'] at hh
  exact hh.trans_eq (by change 2 * s * N = 2 * N * s; ring)

/-! ### Lemma 3.3: Prüfer amplitude and phase -/

private theorem liouvilleN_two_lt {a : ℝ} (ha : 1 / 2 < a) {m : ℕ} (hm : 1 ≤ m) :
    2 < liouvilleN a m := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  unfold liouvilleN
  linarith

private theorem liouvilleC_pos {a : ℝ} (ha : 1 / 2 < a) : 0 < liouvilleC a := by
  unfold liouvilleC
  nlinarith [mul_pos (sub_pos.mpr ha) (show 0 < a + 1 / 2 by linarith)]

private theorem liouvilleEps_pos {a : ℝ} (ha₁ : 1 / 2 < a) (ha₂ : a < 2) :
    0 < liouvilleEps a := by
  unfold liouvilleEps liouvilleC
  nlinarith [mul_pos (sub_pos.mpr ha₂) (show 0 < 2 + a by linarith)]

private theorem liouville_center_mem {a : ℝ} (ha : 1 / 2 < a) {m : ℕ} (hm : 1 ≤ m) :
    π / 2 ∈ Icc (π / liouvilleN a m) (π - π / liouvilleN a m) := by
  have h := div_le_div_of_nonneg_left pi_pos.le (by norm_num : (0 : ℝ) < 2)
    (liouvilleN_two_lt ha hm).le
  exact ⟨h, by linarith⟩

private theorem liouvilleQ_bounds {a : ℝ} (ha₁ : 1 / 2 < a) (ha₂ : a < 2) {m : ℕ}
    (hm : 1 ≤ m) {θ : ℝ} (hθ : θ ∈ Icc (π / liouvilleN a m) (π - π / liouvilleN a m)) :
    0 < liouvilleN a m ∧ θ ∈ Ioo 0 π ∧ π / liouvilleN a m ≤ angleDist θ ∧
      0 < liouvilleEps a ∧ liouvilleEps a * liouvilleN a m ^ 2 ≤ liouvilleQ a m θ ∧
      liouvilleQ a m θ ≤ liouvilleN a m ^ 2 := by
  have hN : 0 < liouvilleN a m := (by norm_num : (0 : ℝ) < 2).trans (liouvilleN_two_lt ha₁ hm)
  have hπN : 0 < π / liouvilleN a m := div_pos pi_pos hN
  have hθ' : θ ∈ Ioo 0 π :=
    ⟨hπN.trans_le hθ.1, hθ.2.trans_lt (sub_lt_self _ hπN)⟩
  have hd : π / liouvilleN a m ≤ angleDist θ := le_min hθ.1 (by linarith [hθ.2])
  have hε := liouvilleEps_pos ha₁ ha₂
  have hsin : 2 / liouvilleN a m ≤ sin θ := by
    calc
      2 / liouvilleN a m = 2 / π * (π / liouvilleN a m) := by field_simp
      _ ≤ 2 / π * angleDist θ := mul_le_mul_of_nonneg_left hd (by positivity)
      _ ≤ sin θ := (liouville_sin_bounds (Ioo_subset_Icc_self hθ')).1
  have hc := liouvilleC_pos ha₁
  have hs := pow_le_pow_left₀ (show 0 ≤ 2 / liouvilleN a m by positivity) hsin 2
  have hsin' : liouvilleC a / sin θ ^ 2 ≤ liouvilleC a / (2 / liouvilleN a m) ^ 2 :=
    div_le_div_of_nonneg_left hc.le (by positivity) hs
  have heq : liouvilleC a / (2 / liouvilleN a m) ^ 2 =
      liouvilleC a * liouvilleN a m ^ 2 / 4 := by
    field_simp
    norm_num
  rw [heq] at hsin'
  refine ⟨hN, hθ', hd, hε, ?_, ?_⟩
  · unfold liouvilleQ liouvilleEps
    linarith
  · unfold liouvilleQ
    exact sub_le_self _ (div_nonneg hc.le (sq_nonneg _))

private theorem liouvilleQ_hasDerivAt (a : ℝ) (m : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    HasDerivAt (liouvilleQ a m) (2 * liouvilleC a * cos θ / sin θ ^ 3) θ := by
  have hs := (sin_pos_of_mem_Ioo hθ).ne'
  have h : HasDerivAt (liouvilleQ a m) _ θ := (hasDerivAt_const θ (liouvilleN a m ^ 2)).sub
    ((hasDerivAt_const θ (liouvilleC a)).div ((Real.hasDerivAt_sin θ).pow 2) (pow_ne_zero 2 hs))
  refine h.congr_deriv ?_
  norm_num
  field_simp

private theorem liouvilleQ_hasDerivAt_deriv (a : ℝ) (m : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    HasDerivAt (deriv (liouvilleQ a m))
      (-2 * liouvilleC a * (sin θ ^ 2 + 3 * cos θ ^ 2) / sin θ ^ 4) θ := by
  have hs := (sin_pos_of_mem_Ioo hθ).ne'
  have h : HasDerivAt (fun x => 2 * liouvilleC a * cos x / sin x ^ 3) _ θ :=
    ((Real.hasDerivAt_cos θ).const_mul (2 * liouvilleC a)).div
      ((Real.hasDerivAt_sin θ).pow 3) (pow_ne_zero 3 hs)
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [isOpen_Ioo.mem_nhds hθ] with x hx
    exact (liouvilleQ_hasDerivAt a m hx).deriv
  · norm_num
    field_simp
    ring

private theorem prueferR2_hasDerivAt {a : ℝ} {m : ℕ} {θ : ℝ}
    (hθ : θ ∈ Ioo 0 π) (hQ : 0 < liouvilleQ a m θ) :
    HasDerivAt (prueferR2 a m)
      (-(deriv (liouvilleQ a m) θ * (deriv (liouvilleY a m) θ) ^ 2 / liouvilleQ a m θ ^ 2)) θ := by
  obtain ⟨hy, hy'⟩ := liouville_ode a m hθ
  have hy₁ := (hy.differentiableAt (by norm_num)).hasDerivAt
  have h : HasDerivAt (prueferR2 a m) _ θ := (hy₁.pow 2).add ((hy'.pow 2).div
    (liouvilleQ_hasDerivAt a m hθ) hQ.ne')
  rw [(liouvilleQ_hasDerivAt a m hθ).deriv]
  refine h.congr_deriv ?_
  norm_num
  field_simp
  ring

private theorem liouvilleQ_mul_prueferR2_hasDerivAt {a : ℝ} {m : ℕ} {θ : ℝ}
    (hθ : θ ∈ Ioo 0 π) (hQ : 0 < liouvilleQ a m θ) :
    HasDerivAt (fun x => liouvilleQ a m x * prueferR2 a m x)
      (deriv (liouvilleQ a m) θ * liouvilleY a m θ ^ 2) θ := by
  have hq := liouvilleQ_hasDerivAt a m hθ
  have h := hq.mul (prueferR2_hasDerivAt hθ hQ)
  rw [← hq.deriv] at h
  refine h.congr_deriv ?_
  unfold prueferR2
  field_simp
  ring

private theorem prueferR2_energy_bounds {a : ℝ} (ha₁ : 1 / 2 < a) (ha₂ : a < 2) {m : ℕ}
    (hm : 1 ≤ m) {θ : ℝ} (hθ : θ ∈ Icc (π / liouvilleN a m) (π - π / liouvilleN a m)) :
    prueferKappa a m ≤ prueferR2 a m θ ∧
      liouvilleQ a m θ * prueferR2 a m θ ≤ liouvilleQ a m (π / 2) * prueferKappa a m := by
  let J := Icc (π / liouvilleN a m) (π - π / liouvilleN a m)
  have hcenter : π / 2 ∈ J := liouville_center_mem ha₁ hm
  have hQ (x : ℝ) (hx : x ∈ J) : x ∈ Ioo 0 π ∧ 0 < liouvilleQ a m x := by
    obtain ⟨hN, hx', _, hε, hlo, _⟩ := liouvilleQ_bounds ha₁ ha₂ hm hx
    exact ⟨hx', (mul_pos hε (sq_pos_of_pos hN)).trans_le hlo⟩
  have hR (x : ℝ) (hx : x ∈ J) := prueferR2_hasDerivAt (hQ x hx).1 (hQ x hx).2
  have hE (x : ℝ) (hx : x ∈ J) := liouvilleQ_mul_prueferR2_hasDerivAt (hQ x hx).1 (hQ x hx).2
  have hQsign (x : ℝ) (hx : x ∈ J) :
      (x ≤ π / 2 → 0 ≤ deriv (liouvilleQ a m) x) ∧
      (π / 2 ≤ x → deriv (liouvilleQ a m) x ≤ 0) := by
    rw [(liouvilleQ_hasDerivAt a m (hQ x hx).1).deriv]
    have hc := liouvilleC_pos ha₁
    have hs := sin_pos_of_mem_Ioo (hQ x hx).1
    constructor
    · intro h
      have hc' : 0 ≤ cos x := cos_nonneg_of_mem_Icc ⟨by linarith [(hQ x hx).1.1, pi_pos], h⟩
      positivity
    · intro h
      have hc' : cos x ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le h (by
        linarith [(hQ x hx).1.2, pi_pos])
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hc')
        (by positivity)
  by_cases h : θ ≤ π / 2
  · have hs : Icc θ (π / 2) ⊆ J := Icc_subset_Icc hθ.1 hcenter.2
    have hRmono : AntitoneOn (prueferR2 a m) (Icc θ (π / 2)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      · exact fun x hx => (hR x (hs hx)).continuousAt.continuousWithinAt
      · exact fun x hx => (hR x (hs (interior_subset hx))).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' := interior_subset hx
        rw [(hR x (hs hx')).deriv]
        exact neg_nonpos.mpr (div_nonneg
          (mul_nonneg ((hQsign x (hs hx')).1 hx'.2) (sq_nonneg _)) (sq_nonneg _))
    have hEmono : MonotoneOn (fun x => liouvilleQ a m x * prueferR2 a m x) (Icc θ (π / 2)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact fun x hx => (hE x (hs hx)).continuousAt.continuousWithinAt
      · exact fun x hx => (hE x (hs (interior_subset hx))).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' := interior_subset hx
        rw [(hE x (hs hx')).deriv]
        exact mul_nonneg ((hQsign x (hs hx')).1 hx'.2) (sq_nonneg _)
    exact ⟨hRmono ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h, hEmono ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h⟩
  · have h' : π / 2 ≤ θ := le_of_not_ge h
    have hs : Icc (π / 2) θ ⊆ J := Icc_subset_Icc hcenter.1 hθ.2
    have hRmono : MonotoneOn (prueferR2 a m) (Icc (π / 2) θ) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact fun x hx => (hR x (hs hx)).continuousAt.continuousWithinAt
      · exact fun x hx => (hR x (hs (interior_subset hx))).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' := interior_subset hx
        rw [(hR x (hs hx')).deriv]
        exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg ((hQsign x (hs hx')).2 hx'.1) (sq_nonneg _))
            (sq_nonneg _))
    have hEmono : AntitoneOn (fun x => liouvilleQ a m x * prueferR2 a m x) (Icc (π / 2) θ) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      · exact fun x hx => (hE x (hs hx)).continuousAt.continuousWithinAt
      · exact fun x hx => (hE x (hs (interior_subset hx))).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' := interior_subset hx
        rw [(hE x (hs hx')).deriv]
        exact mul_nonpos_of_nonpos_of_nonneg ((hQsign x (hs hx')).2 hx'.1) (sq_nonneg _)
    exact ⟨hRmono ⟨le_rfl, h'⟩ ⟨h', le_rfl⟩ h', hEmono ⟨le_rfl, h'⟩ ⟨h', le_rfl⟩ h'⟩

private theorem liouvilleQ_deficit_le {a : ℝ} (ha : 1 / 2 < a) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    liouvilleC a / sin θ ^ 2 ≤ liouvilleC a * π ^ 2 / 4 / angleDist θ ^ 2 := by
  have hs := (liouville_sin_bounds (Ioo_subset_Icc_self hθ)).1
  have hd : 0 < angleDist θ := lt_min hθ.1 (sub_pos.mpr hθ.2)
  have hp : 0 < 2 / π * angleDist θ := by positivity
  calc
    _ ≤ liouvilleC a / (2 / π * angleDist θ) ^ 2 :=
      div_le_div_of_nonneg_left (liouvilleC_pos ha).le (by positivity)
        (pow_le_pow_left₀ hp.le hs 2)
    _ = _ := by
      field_simp
      norm_num

private theorem prueferKappa_nonneg {a : ℝ} (ha₁ : 1 / 2 < a) (ha₂ : a < 2) {m : ℕ}
    (hm : 1 ≤ m) : 0 ≤ prueferKappa a m := by
  obtain ⟨hN, _, _, hε, hlo, _⟩ := liouvilleQ_bounds ha₁ ha₂ hm (liouville_center_mem ha₁ hm)
  have hQ := (mul_pos hε (sq_pos_of_pos hN)).trans_le hlo
  unfold prueferKappa prueferR2
  positivity

/-- `upper_bound.md`, Lemma 3.3(a): on `J = [π/N, π - π/N]`,
`κ_m ≤ R² ≤ κ_m min(1/ε_a, 1 + C₃ (Nθ̂)^{-2})` with `C₃ = c_a π² / (4 ε_a)`. -/
theorem prueferR2_bounds {a : ℝ} (ha₁ : 1 / 2 < a) (ha₂ : a < 2) {m : ℕ} (hm : 1 ≤ m) {θ : ℝ}
    (hθ : θ ∈ Icc (π / liouvilleN a m) (π - π / liouvilleN a m)) :
    prueferKappa a m ≤ prueferR2 a m θ ∧
      prueferR2 a m θ ≤ prueferKappa a m * min (liouvilleEps a)⁻¹
        (1 + liouvilleC a * π ^ 2 / (4 * liouvilleEps a) /
          (liouvilleN a m * angleDist θ) ^ 2) := by
  have hc := liouvilleC_pos ha₁
  obtain ⟨hN, hθ', _, hε, hlo, _⟩ := liouvilleQ_bounds ha₁ ha₂ hm hθ
  have hQ := (mul_pos hε (sq_pos_of_pos hN)).trans_le hlo
  have hκ := prueferKappa_nonneg ha₁ ha₂ hm
  obtain ⟨hRlo, hRhi⟩ := prueferR2_energy_bounds ha₁ ha₂ hm hθ
  have hr : prueferR2 a m θ ≤ prueferKappa a m * (liouvilleQ a m (π / 2) / liouvilleQ a m θ) := by
    rw [← mul_div_assoc, le_div_iff₀ hQ]
    simpa [mul_comm] using hRhi
  refine ⟨hRlo, hr.trans (mul_le_mul_of_nonneg_left (le_min ?_ ?_) hκ)⟩
  · calc
      _ ≤ liouvilleN a m ^ 2 / liouvilleQ a m θ := by
        apply div_le_div_of_nonneg_right _ hQ.le
        unfold liouvilleQ
        exact sub_le_self _ (div_nonneg (liouvilleC_pos ha₁).le (sq_nonneg _))
      _ ≤ liouvilleN a m ^ 2 / (liouvilleEps a * liouvilleN a m ^ 2) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hlo
      _ = _ := by field_simp
  · have hd : 0 < angleDist θ := lt_min hθ'.1 (sub_pos.mpr hθ'.2)
    have hq : liouvilleQ a m (π / 2) ≤ liouvilleQ a m θ + liouvilleC a / sin θ ^ 2 := by
      unfold liouvilleQ
      simp only [sin_pi_div_two, one_pow, div_one]
      linarith [(liouvilleC_pos ha₁).le]
    calc
      _ ≤ (liouvilleQ a m θ + liouvilleC a / sin θ ^ 2) / liouvilleQ a m θ :=
        div_le_div_of_nonneg_right hq hQ.le
      _ = 1 + (liouvilleC a / sin θ ^ 2) / liouvilleQ a m θ := by
        rw [add_div, div_self hQ.ne']
      _ ≤ 1 + (liouvilleC a * π ^ 2 / 4 / angleDist θ ^ 2) /
          (liouvilleEps a * liouvilleN a m ^ 2) := by
        apply add_le_add_right
        refine (div_le_div_of_nonneg_right (liouvilleQ_deficit_le ha₁ hθ') hQ.le).trans ?_
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hlo
      _ = _ := by field_simp

/-- Integrating the angular velocity gives a smooth angle on an interval. -/
private theorem exists_phase_of_hasDerivAt {s : Set ℝ} (hs : IsOpen s) (hconv : Convex ℝ s)
    {b : ℝ} (hb : b ∈ s) {u v ω : ℝ → ℝ}
    (hω : ContDiffOn ℝ 1 ω s) (hunit : u b ^ 2 + v b ^ 2 = 1)
    (hu : ∀ x ∈ s, HasDerivAt u (-(ω x * v x)) x)
    (hv : ∀ x ∈ s, HasDerivAt v (ω x * u x) x) :
    ∃ ψ : ℝ → ℝ, (∀ x ∈ s, HasDerivAt ψ (ω x) x ∧ ContDiffAt ℝ 2 ψ x) ∧
      ∀ x ∈ s, u x = cos (ψ x) ∧ v x = sin (ψ x) := by
  let z : ℂ := ⟨u b, v b⟩
  let ψ (x : ℝ) := z.arg + ∫ t in b..x, ω t
  have hz : ‖z‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, show z.re ^ 2 + z.im ^ 2 = 1 from hunit, sqrt_one]
  have hψ (x : ℝ) (hx : x ∈ s) : HasDerivAt ψ (ω x) x := by
    have hi : IntervalIntegrable ω MeasureTheory.volume b x :=
      (hω.continuousOn.mono (hconv.ordConnected.uIcc_subset hb hx)).intervalIntegrable
    exact (intervalIntegral.integral_hasDerivAt_right hi
      (hω.continuousOn.stronglyMeasurableAtFilter hs x hx)
      (hω.continuousOn.continuousAt (hs.mem_nhds hx))).const_add z.arg
  have hsmooth : ContDiffOn ℝ 2 ψ s := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen hs]
    refine ⟨fun x hx => (hψ x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact hω.congr (fun x hx => (hψ x hx).deriv)
  refine ⟨ψ, fun x hx => ⟨hψ x hx, hsmooth.contDiffAt (hs.mem_nhds hx)⟩, ?_⟩
  let d (x : ℝ) := (u x - cos (ψ x)) ^ 2 + (v x - sin (ψ x)) ^ 2
  have hd (x : ℝ) (hx : x ∈ s) : HasDerivAt d 0 x := by
    have h : HasDerivAt d _ x := (((hu x hx).sub ((hψ x hx).cos)).pow 2).add
      (((hv x hx).sub ((hψ x hx).sin)).pow 2)
    refine h.congr_deriv ?_
    norm_num
    ring
  have hdb : d b = 0 := by
    have hc : cos z.arg = u b := by simpa [hz] using Complex.norm_mul_cos_arg z
    have hs' : sin z.arg = v b := by simpa [hz] using Complex.norm_mul_sin_arg z
    simp [d, ψ, hc, hs']
  intro x hx
  have he := hs.is_const_of_deriv_eq_zero hconv.isPreconnected
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).deriv) hx hb
  have hdx : d x = 0 := he.trans hdb
  change (u x - cos (ψ x)) ^ 2 + (v x - sin (ψ x)) ^ 2 = 0 at hdx
  constructor
  · have h : (u x - cos (ψ x)) ^ 2 = 0 := by nlinarith [sq_nonneg (v x - sin (ψ x))]
    exact sub_eq_zero.mp (by simpa using h)
  · have h : (v x - sin (ψ x)) ^ 2 = 0 := by nlinarith [sq_nonneg (u x - cos (ψ x))]
    exact sub_eq_zero.mp (by simpa using h)

private theorem liouvilleQ_pos_iff {a : ℝ} (ha : 1 / 2 < a) {m : ℕ} (hm : 1 ≤ m) {θ : ℝ}
    (hθ : θ ∈ Ioo 0 π) :
    0 < liouvilleQ a m θ ↔ √(liouvilleC a) / liouvilleN a m < sin θ := by
  have hN : 0 < liouvilleN a m := (by norm_num : (0 : ℝ) < 2).trans (liouvilleN_two_lt ha hm)
  have hc := liouvilleC_pos ha
  have hs := sin_pos_of_mem_Ioo hθ
  rw [liouvilleQ, sub_pos, div_lt_iff₀ (sq_pos_of_pos hs),
    div_lt_iff₀ hN, ← sq_sqrt hc.le, ← mul_pow, sq_lt_sq,
    abs_of_nonneg (sqrt_nonneg _), abs_of_pos (mul_pos hN hs)]
  rw [sq_sqrt hc.le, mul_comm]

private theorem prueferR2_pos {a : ℝ} (ha : 1 / 2 < a) {m : ℕ} (hm : 1 ≤ m) {θ : ℝ}
    (hθ : θ ∈ Ioo 0 π) (hQ : 0 < liouvilleQ a m θ) : 0 < prueferR2 a m θ := by
  by_cases hy : liouvilleY a m θ = 0
  · have hd := deriv_liouvilleY_ne_zero_of_zero (by linarith : -1 < a) hm hθ hy
    unfold prueferR2
    positivity
  · have hp : 0 < liouvilleY a m θ ^ 2 := sq_pos_of_ne_zero hy
    unfold prueferR2
    positivity

/-- The normalized pair rotates at the Prüfer angular velocity. -/
private theorem pruefer_normalized_hasDerivAt {a : ℝ} (ha : 1 / 2 < a) {m : ℕ} (hm : 1 ≤ m)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 π) (hQ : 0 < liouvilleQ a m θ) :
    let y := liouvilleY a m
    let Q := liouvilleQ a m
    let R := fun x => √(prueferR2 a m x)
    let u := fun x => y x / R x
    let v := fun x => -deriv y x / (√(Q x) * R x)
    let ω := fun x => √(Q x) - deriv Q x / (2 * Q x) * u x * v x
    u θ ^ 2 + v θ ^ 2 = 1 ∧
      HasDerivAt u (-(ω θ * v θ)) θ ∧ HasDerivAt v (ω θ * u θ) θ := by
  dsimp only
  set y := liouvilleY a m
  set Q := liouvilleQ a m
  set A := prueferR2 a m
  set R := fun x => √(A x)
  set S := fun x => √(Q x)
  have hA : 0 < A θ := prueferR2_pos ha hm hθ hQ
  have hR : 0 < R θ := sqrt_pos.2 hA
  have hS : 0 < S θ := sqrt_pos.2 hQ
  have hRsq : R θ ^ 2 = A θ := sq_sqrt hA.le
  have hSsq : S θ ^ 2 = Q θ := sq_sqrt hQ.le
  have hAeq : A θ = y θ ^ 2 + deriv y θ ^ 2 / Q θ := rfl
  obtain ⟨hy, hy'⟩ := liouville_ode a m hθ
  change HasDerivAt (deriv y) (-(Q θ * y θ)) θ at hy'
  have hy₁ : HasDerivAt y (deriv y θ) θ :=
    (hy.differentiableAt (by norm_num)).hasDerivAt
  have hdA : HasDerivAt A (-(deriv Q θ * deriv y θ ^ 2 / Q θ ^ 2)) θ :=
    prueferR2_hasDerivAt hθ hQ
  have hdR : HasDerivAt R (-(deriv Q θ * deriv y θ ^ 2 / Q θ ^ 2) / (2 * R θ)) θ :=
    hdA.sqrt hA.ne'
  have hdS : HasDerivAt S (deriv Q θ / (2 * S θ)) θ := by
    rw [(liouvilleQ_hasDerivAt a m hθ).deriv]
    exact (liouvilleQ_hasDerivAt a m hθ).sqrt hQ.ne'
  constructor
  · change (y θ / R θ) ^ 2 + (-deriv y θ / (S θ * R θ)) ^ 2 = 1
    rw [div_pow, div_pow, mul_pow, neg_pow, hRsq, hSsq, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_mul]
    have hsum : y θ ^ 2 * Q θ + deriv y θ ^ 2 = A θ * Q θ := by
      rw [hAeq, add_mul, div_mul_cancel₀ _ hQ.ne']
    rw [hAeq]
    field_simp
    rw [hsum, div_self (mul_ne_zero hA.ne' hQ.ne')]
  constructor
  · refine (hy₁.div hdR hR.ne').congr_deriv ?_
    change _ = -( (S θ - deriv Q θ / (2 * Q θ) * (y θ / R θ) *
      (-deriv y θ / (S θ * R θ))) * (-deriv y θ / (S θ * R θ)))
    rw [← hSsq]
    field_simp
  · refine (hy'.neg.div (hdS.mul hdR) (mul_ne_zero hS.ne' hR.ne')).congr_deriv ?_
    change _ = (S θ - deriv Q θ / (2 * Q θ) * (y θ / R θ) *
      (-deriv y θ / (S θ * R θ))) * (y θ / R θ)
    simp only [Pi.neg_apply, Pi.mul_apply]
    have hunit : R θ ^ 2 * S θ ^ 2 = y θ ^ 2 * S θ ^ 2 + deriv y θ ^ 2 := by
      rw [hRsq, hAeq, ← hSsq]
      field_simp
    rw [← hSsq]
    field_simp
    linear_combination deriv y θ * deriv Q θ * hunit

/-- The Prüfer angle and its differential equation on the positive-potential interval. -/
private theorem exists_prueferPhase_deriv {a : ℝ} (ha₁ : 1 / 2 < a) (ha₂ : a < 2) {m : ℕ}
    (hm : 1 ≤ m) :
    let Q := liouvilleQ a m
    let y := liouvilleY a m
    let S := {θ ∈ Ioo (0 : ℝ) π | √(liouvilleC a) / liouvilleN a m < sin θ}
    ∃ ψ : ℝ → ℝ, ∀ θ ∈ S,
      ContDiffAt ℝ 2 ψ θ ∧
      y θ = √(prueferR2 a m θ) * cos (ψ θ) ∧
      deriv y θ = -(√(Q θ) * √(prueferR2 a m θ) * sin (ψ θ)) ∧
      HasDerivAt ψ (√(Q θ) - deriv Q θ / (4 * Q θ) * sin (2 * ψ θ)) θ := by
  dsimp only
  let N := liouvilleN a m
  let Q := liouvilleQ a m
  let y := liouvilleY a m
  let A := prueferR2 a m
  let R (x : ℝ) := √(A x)
  let u (x : ℝ) := y x / R x
  let v (x : ℝ) := -deriv y x / (√(Q x) * R x)
  let ω (x : ℝ) := √(Q x) - deriv Q x / (2 * Q x) * u x * v x
  let S := {θ ∈ Ioo (0 : ℝ) π | √(liouvilleC a) / N < sin θ}
  have hSopen : IsOpen S := isOpen_Ioo.inter (isOpen_lt continuous_const continuous_sin)
  have hSconv : Convex ℝ S := by
    have h := StrictConcaveOn.convex_gt strictConcaveOn_sin_Icc (√(liouvilleC a) / N)
    convert (convex_Ioo (0 : ℝ) π).inter h using 1
    ext x
    constructor
    · intro hx
      exact ⟨hx.1, Ioo_subset_Icc_self hx.1, hx.2⟩
    · intro hx
      exact ⟨hx.1, hx.2.2⟩
  have hb : π / 2 ∈ S := by
    obtain ⟨hN, hθ, _, hε, hQlo, _⟩ :=
      liouvilleQ_bounds ha₁ ha₂ hm (liouville_center_mem ha₁ hm)
    exact ⟨hθ, (liouvilleQ_pos_iff ha₁ hm hθ).mp ((mul_pos hε (sq_pos_of_pos hN)).trans_le hQlo)⟩
  have hQ (x : ℝ) (hx : x ∈ S) : 0 < Q x := (liouvilleQ_pos_iff ha₁ hm hx.1).mpr hx.2
  have hnorm (x : ℝ) (hx : x ∈ S) :
      u x ^ 2 + v x ^ 2 = 1 ∧
        HasDerivAt u (-(ω x * v x)) x ∧ HasDerivAt v (ω x * u x) x :=
    pruefer_normalized_hasDerivAt ha₁ hm hx.1 (hQ x hx)
  have hderivQ (x : ℝ) (hx : x ∈ S) : ContDiffAt ℝ 1 (deriv Q) x := by
    apply ContDiffAt.congr_of_eventuallyEq (f := fun t => 2 * liouvilleC a * cos t / sin t ^ 3)
    · exact (contDiffAt_const.mul Real.contDiff_cos.contDiffAt).div
        (Real.contDiff_sin.contDiffAt.pow 3) (pow_ne_zero _ (sin_pos_of_mem_Ioo hx.1).ne')
    · filter_upwards [isOpen_Ioo.mem_nhds hx.1] with t ht
      exact (liouvilleQ_hasDerivAt a m ht).deriv
  have hcontQ (x : ℝ) (hx : x ∈ S) : ContDiffAt ℝ 1 Q x :=
    contDiffAt_const.sub (contDiffAt_const.div (Real.contDiff_sin.contDiffAt.pow 2)
      (pow_ne_zero _ (sin_pos_of_mem_Ioo hx.1).ne'))
  have hω : ContDiffOn ℝ 1 ω S := by
    intro x hx
    have hy : ContDiffAt ℝ 2 y x := liouvilleY_contDiffAt a m hx.1
    have hy' : ContDiffAt ℝ 1 (deriv y) x := hy.derivWithin (by norm_num)
    have hA : ContDiffAt ℝ 1 A x := (hy.of_le (by norm_num)).pow 2 |>.add
      ((hy'.pow 2).div (hcontQ x hx) (hQ x hx).ne')
    have hRpos := prueferR2_pos ha₁ hm hx.1 (hQ x hx)
    have hR := hA.sqrt hRpos.ne'
    have hRootQ := (hcontQ x hx).sqrt (hQ x hx).ne'
    have hu : ContDiffAt ℝ 1 u x := (hy.of_le (by norm_num)).div hR (sqrt_ne_zero'.2 hRpos)
    have hv : ContDiffAt ℝ 1 v x := hy'.neg.div (hRootQ.mul hR)
      (mul_ne_zero (sqrt_ne_zero'.2 (hQ x hx)) (sqrt_ne_zero'.2 hRpos))
    have hQ2 : ContDiffAt ℝ 1 (fun t => 2 * Q t) x := contDiffAt_const.mul (hcontQ x hx)
    exact (hRootQ.sub ((((hderivQ x hx).div hQ2
      (mul_ne_zero two_ne_zero (hQ x hx).ne')).mul hu).mul hv)).contDiffWithinAt
  obtain ⟨ψ, hψ, htrig⟩ := exists_phase_of_hasDerivAt hSopen hSconv hb hω (hnorm _ hb).1
    (fun x hx => (hnorm x hx).2.1) (fun x hx => (hnorm x hx).2.2)
  refine ⟨ψ, fun θ hθ => ⟨(hψ θ hθ).2, ?_, ?_, ?_⟩⟩
  · have hR : 0 < R θ := sqrt_pos.2 (prueferR2_pos ha₁ hm hθ.1 (hQ θ hθ))
    have he : y θ / R θ = cos (ψ θ) := (htrig θ hθ).1
    simpa [mul_comm] using (div_eq_iff hR.ne').mp he
  · have hR : 0 < R θ := sqrt_pos.2 (prueferR2_pos ha₁ hm hθ.1 (hQ θ hθ))
    have hq : 0 < √(Q θ) * R θ := mul_pos (sqrt_pos.2 (hQ θ hθ)) hR
    have he : -deriv y θ / (√(Q θ) * R θ) = sin (ψ θ) := (htrig θ hθ).2
    have he' := (div_eq_iff hq.ne').mp he
    linarith
  · refine (hψ θ hθ).1.congr_deriv ?_
    change √(Q θ) - deriv Q θ / (2 * Q θ) * u θ * v θ = _
    rw [(htrig θ hθ).1, (htrig θ hθ).2, sin_two_mul]
    ring

private theorem liouvilleQ_deriv_abs_le {a : ℝ} (ha : 1 / 2 < a) (m : ℕ) {θ : ℝ}
    (hθ : θ ∈ Ioo 0 π) :
    |deriv (liouvilleQ a m) θ| ≤ liouvilleC a * π ^ 3 / 4 / angleDist θ ^ 3 := by
  have hc := liouvilleC_pos ha
  have hs := sin_pos_of_mem_Ioo hθ
  have hd : 0 < angleDist θ := lt_min hθ.1 (sub_pos.mpr hθ.2)
  have hlo := (liouville_sin_bounds (Ioo_subset_Icc_self hθ)).1
  rw [(liouvilleQ_hasDerivAt a m hθ).deriv, abs_div, abs_mul,
    abs_of_pos (by positivity : 0 < 2 * liouvilleC a), abs_of_pos (pow_pos hs 3)]
  calc
    _ ≤ (2 * liouvilleC a) / sin θ ^ 3 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (abs_cos_le_one θ)
        (by positivity : 0 ≤ 2 * liouvilleC a)
    _ ≤ (2 * liouvilleC a) / (2 / π * angleDist θ) ^ 3 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) hlo 3)
    _ = _ := by
      field_simp
      ring

private theorem liouvilleQ_deriv_two_abs_le {a : ℝ} (ha : 1 / 2 < a) (m : ℕ) {θ : ℝ}
    (hθ : θ ∈ Ioo 0 π) :
    |deriv (deriv (liouvilleQ a m)) θ| ≤ liouvilleC a * π ^ 4 / 2 / angleDist θ ^ 4 := by
  have hc := liouvilleC_pos ha
  have hs := sin_pos_of_mem_Ioo hθ
  have hd : 0 < angleDist θ := lt_min hθ.1 (sub_pos.mpr hθ.2)
  have hlo := (liouville_sin_bounds (Ioo_subset_Icc_self hθ)).1
  rw [(liouvilleQ_hasDerivAt_deriv a m hθ).deriv, abs_div, abs_mul, abs_mul, abs_neg,
    abs_of_pos (pow_pos hs 4), abs_of_nonneg hc.le,
    abs_of_nonneg (by positivity : 0 ≤ sin θ ^ 2 + 3 * cos θ ^ 2)]
  norm_num only [Nat.ofNat_pos, abs_of_pos]
  calc
    _ ≤ (8 * liouvilleC a) / sin θ ^ 4 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have h : sin θ ^ 2 + 3 * cos θ ^ 2 ≤ 4 := by
        linarith [sin_sq_le_one θ, cos_sq_le_one θ]
      nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * liouvilleC a by positivity)]
    _ ≤ (8 * liouvilleC a) / (2 / π * angleDist θ) ^ 4 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) hlo 4)
    _ = _ := by
      field_simp
      ring

private theorem pruefer_phase_hasDerivAt_deriv {a : ℝ} {m : ℕ} {θ : ℝ} {ψ : ℝ → ℝ}
    (hθ : θ ∈ Ioo 0 π) (hQ : 0 < liouvilleQ a m θ)
    (hψ : ∀ᶠ x in nhds θ, HasDerivAt ψ
      (√(liouvilleQ a m x) - deriv (liouvilleQ a m) x / (4 * liouvilleQ a m x) * sin (2 * ψ x)) x) :
    let Q := liouvilleQ a m
    HasDerivAt (deriv ψ)
      (deriv Q θ / (2 * √(Q θ)) -
        (deriv (deriv Q) θ / (4 * Q θ) - deriv Q θ ^ 2 / (4 * Q θ ^ 2)) * sin (2 * ψ θ) -
        deriv Q θ / (2 * Q θ) * deriv ψ θ * cos (2 * ψ θ)) θ := by
  dsimp only
  set Q := liouvilleQ a m
  have hq : HasDerivAt Q (deriv Q θ) θ :=
    (liouvilleQ_hasDerivAt a m hθ).congr_deriv (liouvilleQ_hasDerivAt a m hθ).deriv.symm
  have hq' : HasDerivAt (deriv Q) (deriv (deriv Q) θ) θ :=
    (liouvilleQ_hasDerivAt_deriv a m hθ).congr_deriv (liouvilleQ_hasDerivAt_deriv a m hθ).deriv.symm
  have h : HasDerivAt (fun x => √(Q x) - deriv Q x / (4 * Q x) * sin (2 * ψ x)) _ θ :=
    (hq.sqrt hQ.ne').sub (((hq'.div (hq.const_mul 4) (mul_ne_zero (by norm_num) hQ.ne')).mul
      ((hψ.self_of_nhds.differentiableAt.hasDerivAt.const_mul 2).sin)))
  refine (h.congr_of_eventuallyEq (hψ.mono fun x hx => hx.deriv)).congr_deriv ?_
  change deriv Q θ / (2 * √(Q θ)) -
      ((deriv (deriv Q) θ * (4 * Q θ) - deriv Q θ * (4 * deriv Q θ)) / (4 * Q θ) ^ 2 *
        sin (2 * ψ θ) + (deriv Q θ / (4 * Q θ)) * (cos (2 * ψ θ) * (2 * deriv ψ θ))) = _
  field_simp
  ring

/-- `upper_bound.md`, Lemma 3.3(b, c): a Prüfer phase `ψ` with `y = R cos ψ`,
`y' = -√Q R sin ψ` on `J`, `|ψ' - N| ≤ C₄ N⁻¹ θ̂⁻²` on `J`, and on `J_K = [K/N, π - K/N]`
`N/2 ≤ ψ' ≤ 2N` and `|ψ''| ≤ C₅ N⁻¹ θ̂⁻³`. No value of `ψ` is asserted. -/
theorem exists_prueferPhase {a : ℝ} (ha₁ : 1 / 2 < a) (ha₂ : a < 2) :
    ∃ K C₄ C₅ : ℝ, π ≤ K ∧ ∀ m : ℕ, 1 ≤ m → ∃ ψ : ℝ → ℝ,
      ∀ θ ∈ Icc (π / liouvilleN a m) (π - π / liouvilleN a m),
        ContDiffAt ℝ 2 ψ θ ∧
        liouvilleY a m θ = √(prueferR2 a m θ) * cos (ψ θ) ∧
        deriv (liouvilleY a m) θ = -(√(liouvilleQ a m θ) * √(prueferR2 a m θ) * sin (ψ θ)) ∧
        |deriv ψ θ - liouvilleN a m| ≤ C₄ / (liouvilleN a m * angleDist θ ^ 2) ∧
        (K / liouvilleN a m ≤ angleDist θ →
          liouvilleN a m / 2 ≤ deriv ψ θ ∧ deriv ψ θ ≤ 2 * liouvilleN a m ∧
            |deriv (deriv ψ) θ| ≤ C₅ / (liouvilleN a m * angleDist θ ^ 3)) := by
  let A := liouvilleC a * π ^ 3 / 4
  let B := liouvilleC a * π ^ 4 / 2
  let D := liouvilleC a * π ^ 2 / 4
  let ε := liouvilleEps a
  let C₄ := D + A / (4 * ε)
  let C₅ := A / (2 * √ε) + (B / (4 * ε) + A ^ 2 / (4 * ε ^ 2)) + A / ε
  let K := π + √(4 * C₄)
  have hc := liouvilleC_pos ha₁
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hKπ : π ≤ K := le_add_of_nonneg_right (sqrt_nonneg _)
  refine ⟨K, C₄, C₅, hKπ, fun m hm => ?_⟩
  obtain ⟨ψ, hψ⟩ := exists_prueferPhase_deriv ha₁ ha₂ hm
  refine ⟨ψ, fun θ hθ => ?_⟩
  let N := liouvilleN a m
  let Q := liouvilleQ a m
  let d := angleDist θ
  let S := {x ∈ Ioo (0 : ℝ) π | √(liouvilleC a) / N < sin x}
  have hSopen : IsOpen S := isOpen_Ioo.inter (isOpen_lt continuous_const continuous_sin)
  obtain ⟨hN, hθ', hπd, hε', hlo, hhi⟩ := liouvilleQ_bounds ha₁ ha₂ hm hθ
  change 0 < ε at hε'
  change 0 < N at hN
  change π / N ≤ d at hπd
  change ε * N ^ 2 ≤ Q θ at hlo
  change Q θ ≤ N ^ 2 at hhi
  have hQ : 0 < Q θ := (mul_pos hε' (sq_pos_of_pos hN)).trans_le hlo
  have hd : 0 < d := (div_pos pi_pos hN).trans_le hπd
  have ht : 1 ≤ N * d := by
    have h := (div_le_iff₀ hN).mp hπd
    linarith [Real.two_le_pi]
  have hθS : θ ∈ S := ⟨hθ', (liouvilleQ_pos_iff ha₁ hm hθ').mp hQ⟩
  obtain ⟨hsmooth, hy, hy', hω⟩ := hψ θ hθS
  change HasDerivAt ψ (√(Q θ) - deriv Q θ / (4 * Q θ) * sin (2 * ψ θ)) θ at hω
  have hRootQ : √(Q θ) ≤ N := by simpa [sqrt_sq hN.le] using sqrt_le_sqrt hhi
  have hRootQlo : √ε * N ≤ √(Q θ) := by
    simpa [sqrt_mul hε'.le, sqrt_sq hN.le] using sqrt_le_sqrt hlo
  have h₁ : |deriv Q θ| ≤ A / d ^ 3 := liouvilleQ_deriv_abs_le ha₁ m hθ'
  have h₂ : |deriv (deriv Q) θ| ≤ B / d ^ 4 := liouvilleQ_deriv_two_abs_le ha₁ m hθ'
  have hδ : |√(Q θ) - N| ≤ D / (N * d ^ 2) := by
    have he : (N - √(Q θ)) * (N + √(Q θ)) = liouvilleC a / sin θ ^ 2 := by
      calc
        _ = N ^ 2 - √(Q θ) ^ 2 := by ring
        _ = _ := by rw [sq_sqrt hQ.le]; simp [N, Q, liouvilleQ]
    rw [← eq_div_iff (show N + √(Q θ) ≠ 0 by positivity)] at he
    rw [abs_of_nonpos (sub_nonpos.mpr hRootQ), neg_sub, he]
    calc
      _ ≤ (D / d ^ 2) / (N + √(Q θ)) :=
        div_le_div_of_nonneg_right (liouvilleQ_deficit_le ha₁ hθ') (by positivity)
      _ ≤ (D / d ^ 2) / N :=
        div_le_div_of_nonneg_left (by positivity) hN (le_add_of_nonneg_right (sqrt_nonneg _))
      _ = _ := by ring
  have hqratio : |deriv Q θ / (4 * Q θ)| ≤ (A / (4 * ε)) / (N ^ 2 * d ^ 3) := by
    rw [abs_div, abs_of_pos (show 0 < 4 * Q θ by positivity)]
    calc
      _ ≤ (A / d ^ 3) / (4 * Q θ) := div_le_div_of_nonneg_right h₁ (by positivity)
      _ ≤ (A / d ^ 3) / (4 * (ε * N ^ 2)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hlo (by norm_num))
      _ = _ := by ring
  have hqratio' : |deriv Q θ / (4 * Q θ)| ≤ (A / (4 * ε)) / (N * d ^ 2) := by
    refine hqratio.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
    have h := mul_le_mul_of_nonneg_right ht (show 0 ≤ N * d ^ 2 by positivity)
    nlinarith only [h]
  have hspeed : |deriv ψ θ - N| ≤ C₄ / (N * d ^ 2) := by
    rw [hω.deriv]
    calc
      _ = |(√(Q θ) - N) - deriv Q θ / (4 * Q θ) * sin (2 * ψ θ)| := by
        congr 1
        ring
      _ ≤ |√(Q θ) - N| + |deriv Q θ / (4 * Q θ)| := by
        refine (abs_sub _ _).trans (add_le_add_right ?_ _)
        rw [abs_mul]
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (abs_sin_le_one _) (abs_nonneg _)
      _ ≤ D / (N * d ^ 2) + (A / (4 * ε)) / (N * d ^ 2) := add_le_add hδ hqratio'
      _ = _ := by simp [C₄, add_div]
  refine ⟨hsmooth, hy, hy', hspeed, ?_⟩
  intro hK
  have hC₄ : 0 ≤ C₄ := by dsimp [C₄]; positivity
  have hsub : 4 * C₄ ≤ (N * d) ^ 2 := by
    calc
      _ = √(4 * C₄) ^ 2 := (sq_sqrt (by positivity)).symm
      _ ≤ (N * d) ^ 2 := by
        apply pow_le_pow_left₀ (sqrt_nonneg _)
        have hk : K ≤ N * d := by
          change K / N ≤ d at hK
          simpa only [mul_comm d N] using (div_le_iff₀ hN).mp hK
        exact (le_add_of_nonneg_left pi_pos.le : √(4 * C₄) ≤ K).trans hk
  have hspeed' : |deriv ψ θ - N| ≤ N / 4 := hspeed.trans (by
    rw [div_le_iff₀ (show 0 < N * d ^ 2 by positivity)]
    nlinarith only [hsub])
  have hψlow : N / 2 ≤ deriv ψ θ := by linarith [(abs_le.mp hspeed').1]
  have hψhigh : deriv ψ θ ≤ 2 * N := by linarith [(abs_le.mp hspeed').2]
  refine ⟨hψlow, hψhigh, ?_⟩
  have hψ₂ := pruefer_phase_hasDerivAt_deriv hθ' hQ
    (by filter_upwards [hSopen.mem_nhds hθS] with x hx using (hψ x hx).2.2.2)
  change HasDerivAt (deriv ψ)
      (deriv Q θ / (2 * √(Q θ)) -
        (deriv (deriv Q) θ / (4 * Q θ) - deriv Q θ ^ 2 / (4 * Q θ ^ 2)) * sin (2 * ψ θ) -
        deriv Q θ / (2 * Q θ) * deriv ψ θ * cos (2 * ψ θ)) θ at hψ₂
  have hTerm₁ : |deriv Q θ / (2 * √(Q θ))| ≤ (A / (2 * √ε)) / (N * d ^ 3) := by
    rw [abs_div, abs_of_pos (show 0 < 2 * √(Q θ) by positivity)]
    calc
      _ ≤ (A / d ^ 3) / (2 * √(Q θ)) := div_le_div_of_nonneg_right h₁ (by positivity)
      _ ≤ (A / d ^ 3) / (2 * (√ε * N)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hRootQlo (by norm_num))
      _ = _ := by ring
  have ht₃ : 1 ≤ (N * d) ^ 3 := by
    simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) ht 3
  have hQa : |deriv (deriv Q) θ / (4 * Q θ)| ≤ (B / (4 * ε)) / (N * d ^ 3) := by
    rw [abs_div, abs_of_pos (show 0 < 4 * Q θ by positivity)]
    calc
      _ ≤ (B / d ^ 4) / (4 * Q θ) := div_le_div_of_nonneg_right h₂ (by positivity)
      _ ≤ (B / d ^ 4) / (4 * (ε * N ^ 2)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hlo (by norm_num))
      _ = (B / (4 * ε)) / ((N * d) * (N * d ^ 3)) := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (le_mul_of_one_le_left (by positivity) ht)
  have hQb : |deriv Q θ ^ 2 / (4 * Q θ ^ 2)| ≤ (A ^ 2 / (4 * ε ^ 2)) / (N * d ^ 3) := by
    rw [abs_of_nonneg (by positivity)]
    have hq2 := pow_le_pow_left₀ (show 0 ≤ ε * N ^ 2 by positivity) hlo 2
    have hQ1 : deriv Q θ ^ 2 ≤ (A / d ^ 3) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h₁ 2
    calc
      _ ≤ (A / d ^ 3) ^ 2 / (4 * Q θ ^ 2) := div_le_div_of_nonneg_right hQ1 (by positivity)
      _ ≤ (A / d ^ 3) ^ 2 / (4 * (ε * N ^ 2) ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hq2 (by norm_num))
      _ = (A ^ 2 / (4 * ε ^ 2)) / ((N * d) ^ 3 * (N * d ^ 3)) := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (le_mul_of_one_le_left (by positivity) ht₃)
  have hTerm₂ :
      |(deriv (deriv Q) θ / (4 * Q θ) - deriv Q θ ^ 2 / (4 * Q θ ^ 2)) * sin (2 * ψ θ)| ≤
        (B / (4 * ε) + A ^ 2 / (4 * ε ^ 2)) / (N * d ^ 3) := by
    rw [abs_mul, add_div]
    refine (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans ?_
    exact (abs_sub _ _).trans (add_le_add hQa hQb)
  have hψpos : 0 ≤ deriv ψ θ := (by positivity : 0 ≤ N / 2).trans hψlow
  have hTerm₃ : |deriv Q θ / (2 * Q θ) * deriv ψ θ * cos (2 * ψ θ)| ≤
      (A / ε) / (N * d ^ 3) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hψpos]
    have he : deriv Q θ / (2 * Q θ) = 2 * (deriv Q θ / (4 * Q θ)) := by
      field_simp
      ring
    rw [he, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      _ ≤ 2 * |deriv Q θ / (4 * Q θ)| * deriv ψ θ :=
        mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)
      _ ≤ 2 * ((A / (4 * ε)) / (N ^ 2 * d ^ 3)) * (2 * N) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hqratio (by norm_num)) hψhigh hψpos (by positivity)
      _ = _ := by
        field_simp
        ring
  rw [hψ₂.deriv]
  calc
    _ ≤ |deriv Q θ / (2 * √(Q θ))| +
        |(deriv (deriv Q) θ / (4 * Q θ) - deriv Q θ ^ 2 / (4 * Q θ ^ 2)) * sin (2 * ψ θ)| +
        |deriv Q θ / (2 * Q θ) * deriv ψ θ * cos (2 * ψ θ)| :=
      (abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)
    _ ≤ _ := by
      simpa only [C₅, add_div] using add_le_add (add_le_add hTerm₁ hTerm₂) hTerm₃

/-! ### Lemma 3.4: node derivatives and weights -/

/-- `upper_bound.md`, Lemma 3.4, (3.4): at every zero angle `θ`,
`y'(θ)² = N² κ_m (1 + ρ)` with `-min(1 - ε_a, C₆ (Nθ̂)^{-2}) ≤ ρ ≤ 0`, `C₆ = c_a π² / 4`. -/
theorem deriv_liouvilleY_sq_bounds {a : ℝ} (ha₁ : 1 / 2 < a) (ha₂ : a < 2) {m : ℕ}
    (hm : 1 ≤ m) {t : ℝ} (ht : t ∈ jacobiZeros a m) :
    liouvilleN a m ^ 2 * prueferKappa a m *
        (1 - min (1 - liouvilleEps a)
          (liouvilleC a * π ^ 2 / 4 / (liouvilleN a m * angleDist (arccos t)) ^ 2)) ≤
        deriv (liouvilleY a m) (arccos t) ^ 2 ∧
      deriv (liouvilleY a m) (arccos t) ^ 2 ≤ liouvilleN a m ^ 2 * prueferKappa a m := by
  let θ := arccos t
  obtain ⟨hlo, hhi⟩ := arccos_mem_of_mem_jacobiZeros ha₁ ht
  have hθ : θ ∈ Icc (π / liouvilleN a m) (π - π / liouvilleN a m) := ⟨hlo.le, hhi.le⟩
  obtain ⟨hN, hθ', _, hε, hQlo, _⟩ := liouvilleQ_bounds ha₁ ha₂ hm hθ
  have hQ := (mul_pos hε (sq_pos_of_pos hN)).trans_le hQlo
  have ha : -1 < a := by linarith
  have hz : liouvilleY a m θ = 0 := by
    apply (liouvilleY_parity_zeros ha hm hθ').2.mpr
    simpa only [θ, liouville_cos_arccos ha ht] using ht
  have hE : liouvilleQ a m θ * prueferR2 a m θ = deriv (liouvilleY a m) θ ^ 2 := by
    simp [prueferR2, hz, mul_div_cancel₀ _ hQ.ne']
  obtain ⟨hRlo, hRhi⟩ := prueferR2_energy_bounds ha₁ ha₂ hm hθ
  have hκ := prueferKappa_nonneg ha₁ ha₂ hm
  have hQc : liouvilleQ a m (π / 2) ≤ liouvilleN a m ^ 2 := by
    unfold liouvilleQ
    exact sub_le_self _ (div_nonneg (liouvilleC_pos ha₁).le (sq_nonneg _))
  constructor
  · have hDef := liouvilleQ_deficit_le ha₁ hθ'
    have hQmin :
        liouvilleN a m ^ 2 *
          (1 - min (1 - liouvilleEps a)
            (liouvilleC a * π ^ 2 / 4 / (liouvilleN a m * angleDist θ) ^ 2)) ≤
          liouvilleQ a m θ := by
      rcases le_total (1 - liouvilleEps a)
        (liouvilleC a * π ^ 2 / 4 / (liouvilleN a m * angleDist θ) ^ 2) with h | h
      · rw [min_eq_left h]
        simpa [mul_comm] using hQlo
      · rw [min_eq_right h]
        have hd : 0 < angleDist θ := lt_min hθ'.1 (sub_pos.mpr hθ'.2)
        have heq : liouvilleN a m ^ 2 *
            (liouvilleC a * π ^ 2 / 4 / (liouvilleN a m * angleDist θ) ^ 2) =
            liouvilleC a * π ^ 2 / 4 / angleDist θ ^ 2 := by field_simp
        rw [mul_sub, mul_one, heq]
        exact sub_le_sub_left hDef _
    calc
      _ = (liouvilleN a m ^ 2 *
          (1 - min (1 - liouvilleEps a)
            (liouvilleC a * π ^ 2 / 4 / (liouvilleN a m * angleDist θ) ^ 2))) *
              prueferKappa a m := by ring
      _ ≤ liouvilleQ a m θ * prueferKappa a m := mul_le_mul_of_nonneg_right hQmin hκ
      _ ≤ liouvilleQ a m θ * prueferR2 a m θ := mul_le_mul_of_nonneg_left hRlo hQ.le
      _ = _ := hE
  · exact hE.ge.trans (hRhi.trans (mul_le_mul_of_nonneg_right hQc hκ))

/-- `upper_bound.md`, Lemma 3.4, (3.5): at a zero `t = cos θ`,
`v(t) = m sin^{2a-1} θ / y'(θ)²`. -/
theorem lobattoV_eq_deriv_liouvilleY {a : ℝ} (ha : -1 < a) {m : ℕ} {t : ℝ}
    (ht : t ∈ jacobiZeros a m) :
    lobattoV a m t = m * sin (arccos t) ^ (2 * a - 1) / deriv (liouvilleY a m) (arccos t) ^ 2 := by
  let θ := arccos t
  let D := (jacobi a m).derivative.eval t
  have hθ : θ ∈ Ioo 0 π := liouville_root_angle ha ht
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hc : cos θ = t := liouville_cos_arccos ha ht
  have hroot := liouville_root_spec ha ht
  have hm : 0 < (m : ℝ) := by exact_mod_cast hroot.2.1
  have hd : deriv (liouvilleY a m) θ =
      -(√(m : ℝ) * (sin θ ^ (a + 1 / 2) * sin θ * D)) := by
    rw [(liouvilleY_hasDerivAt a m hθ).deriv, hc, hroot.2.2]
    simp only [mul_zero, zero_sub, mul_neg, D]
  have hw : (lobattoPoly a m).derivative.eval t = sin θ ^ 2 * D := by
    unfold lobattoPoly
    rw [Polynomial.derivative_mul]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, hroot.2.2, mul_zero, zero_add,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X]
    change (1 - t ^ 2) * D = sin θ ^ 2 * D
    congr 1
    rw [← hc]
    linarith [Real.sin_sq_add_cos_sq θ]
  change ((lobattoPoly a m).derivative.eval t ^ 2)⁻¹ =
    (m : ℝ) * sin θ ^ (2 * a - 1) / deriv (liouvilleY a m) θ ^ 2
  rw [hw, hd, neg_sq]
  simp only [mul_pow, Real.sq_sqrt hm.le]
  rw [← Real.rpow_mul_natCast hs.le]
  have hpow : sin θ ^ ((a + 1 / 2) * (2 : ℕ)) =
      sin θ ^ (2 * a - 1) * sin θ ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hs]
    congr 1
    norm_num
    ring
  rw [hpow]
  have hD : D ≠ 0 := by
    have hne := deriv_liouvilleY_ne_zero_of_zero ha hroot.2.1 hθ
      ((liouvilleY_parity_zeros ha hroot.2.1 hθ).2.mpr (by rwa [hc]))
    intro h
    exact hne (by simp [hd, h])
  field_simp [hm.ne', hD, hs.ne', (Real.rpow_pos_of_pos hs (2 * a - 1)).ne']


/-! ### Lemmas 3.5–3.8: oscillation, normalization, angular density, Riemann sums -/

private theorem liouville_integral_inv_cube_le {r α β : ℝ}
    (hr : 0 < r) (hab : α ≤ β) (ha : r ≤ α) (hb : β ≤ π - r) :
    (∫ θ in α..β, (θ ^ 3)⁻¹ + ((π - θ) ^ 3)⁻¹) ≤ (r ^ 2)⁻¹ := by
  let F : ℝ → ℝ := fun θ => (((π - θ) ^ 2)⁻¹ - (θ ^ 2)⁻¹) / 2
  have hpos (θ : ℝ) (hθ : θ ∈ Icc α β) : 0 < θ ∧ 0 < π - θ := by
    constructor <;> linarith [hθ.1, hθ.2]
  have hcont : ContinuousOn (fun θ : ℝ => (θ ^ 3)⁻¹ + ((π - θ) ^ 3)⁻¹) (Icc α β) := by
    refine ((continuous_id.pow 3).continuousOn.inv₀ ?_).add
      (((continuous_const.sub continuous_id).pow 3).continuousOn.inv₀ ?_)
    · exact fun θ hθ => pow_ne_zero _ (hpos θ hθ).1.ne'
    · exact fun θ hθ => pow_ne_zero _ (hpos θ hθ).2.ne'
  have hF (θ : ℝ) (hθ : θ ∈ uIcc α β) :
      HasDerivAt F ((θ ^ 3)⁻¹ + ((π - θ) ^ 3)⁻¹) θ := by
    rw [uIcc_of_le hab] at hθ
    obtain ⟨hp, hq⟩ := hpos θ hθ
    have hleft := (((hasDerivAt_const θ π).sub (hasDerivAt_id' θ)).pow 2).inv
      (pow_ne_zero 2 hq.ne')
    have hright := ((hasDerivAt_id' θ).pow 2).inv (pow_ne_zero 2 hp.ne')
    convert (hleft.sub hright).div_const 2 using 1
    simp only [Pi.sub_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSubDiff,
      pow_one, zero_sub, mul_one]
    field_simp [hp.ne', hq.ne']
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable_of_Icc hab)]
  have hα : (α ^ 2)⁻¹ ≤ (r ^ 2)⁻¹ :=
    (inv_le_inv₀ (pow_pos (hr.trans_le ha) 2) (pow_pos hr 2)).2 (by gcongr)
  have hβ : ((π - β) ^ 2)⁻¹ ≤ (r ^ 2)⁻¹ :=
    (inv_le_inv₀ (pow_pos (by linarith) 2) (pow_pos hr 2)).2 (by gcongr; linarith)
  dsimp only [F]
  linarith [inv_nonneg.mpr (sq_nonneg β), inv_nonneg.mpr (sq_nonneg (π - α))]

/-- `upper_bound.md`, Lemma 3.5, stated for any phase with the bounds of Lemma 3.3(c): if
`[α, β] ⊆ [K/N, π - K/N]`, `ψ' ≥ N/2` and `|ψ''| ≤ C₅ N⁻¹ θ̂⁻³` there, then
`|∫_α^β g cos 2ψ| ≤ (C/N)(sup |g| + ∫ |g'|)` for `C¹` functions `g`, with `C` depending only on
`K` and `C₅`. -/
theorem abs_integral_mul_cos_two_mul_le {K C₅ : ℝ} (hK : π ≤ K) (hC₅ : 0 ≤ C₅) :
    ∃ C : ℝ, ∀ (N α β M : ℝ) (ψ g : ℝ → ℝ), 1 ≤ N → α ≤ β → K / N ≤ α → β ≤ π - K / N →
      (∀ θ ∈ Icc α β, ContDiffAt ℝ 2 ψ θ ∧ N / 2 ≤ deriv ψ θ ∧
        |deriv (deriv ψ) θ| ≤ C₅ / (N * angleDist θ ^ 3)) →
      ContDiffOn ℝ 1 g (Icc α β) → (∀ θ ∈ Icc α β, |g θ| ≤ M) →
      |∫ θ in α..β, g θ * cos (2 * ψ θ)| ≤ C / N * (M + ∫ θ in α..β, |deriv g θ|) := by
  refine ⟨2 + 2 * C₅ / K ^ 2, ?_⟩
  intro N α β M ψ g hN hab ha hb hψ hg hbound
  have hN' : 0 < N := by linarith
  have hK' := pi_pos.trans_le hK
  have hM := (abs_nonneg (g α)).trans (hbound α ⟨le_rfl, hab⟩)
  by_cases hab' : α = β
  · subst β
    simpa using mul_nonneg (by positivity : 0 ≤ (2 + 2 * C₅ / K ^ 2) / N) hM
  have hablt : α < β := lt_of_le_of_ne hab hab'
  let d : ℝ → ℝ := fun θ => 2 * deriv ψ θ
  let d' : ℝ → ℝ := fun θ => 2 * deriv (deriv ψ) θ
  let g' := derivWithin g (Icc α β)
  let A : ℝ → ℝ := fun θ => g θ * (d θ)⁻¹
  let A' : ℝ → ℝ := fun θ => g' θ * (d θ)⁻¹ - g θ * d' θ / (d θ) ^ 2
  let B : ℝ → ℝ := fun θ => sin (2 * ψ θ)
  let B' : ℝ → ℝ := fun θ => cos (2 * ψ θ) * d θ
  let T : ℝ → ℝ := fun θ => (θ ^ 3)⁻¹ + ((π - θ) ^ 3)⁻¹
  have hd (θ : ℝ) (hθ : θ ∈ Icc α β) : N ≤ d θ := by
    have := (hψ θ hθ).2.1
    dsimp only [d]
    linarith
  have hdp (θ : ℝ) (hθ : θ ∈ Icc α β) : 0 < d θ := hN'.trans_le (hd θ hθ)
  have hpsic (θ : ℝ) (hθ : θ ∈ Icc α β) : ContDiffAt ℝ 1 (deriv ψ) θ :=
    (hψ θ hθ).1.derivWithin (by norm_num)
  have hdc : ContinuousOn d (Icc α β) := by
    intro θ hθ
    exact ((hpsic θ hθ).continuousAt.const_mul 2).continuousWithinAt
  have hd'c : ContinuousOn d' (Icc α β) := by
    intro θ hθ
    have h : ContDiffAt ℝ 0 (deriv (deriv ψ)) θ := (hpsic θ hθ).derivWithin (by norm_num)
    exact (h.continuousAt.const_mul 2).continuousWithinAt
  have hBd (θ : ℝ) (hθ : θ ∈ Icc α β) : HasDerivAt B (B' θ) θ :=
    (((hψ θ hθ).1.differentiableAt (by norm_num)).hasDerivAt.const_mul 2).sin
  have hψc : ContinuousOn ψ (Icc α β) :=
    fun θ hθ => (hψ θ hθ).1.continuousAt.continuousWithinAt
  have hB'c : ContinuousOn B' (Icc α β) :=
    (Real.continuous_cos.comp_continuousOn (hψc.const_mul 2)).mul hdc
  have hg'c : ContinuousOn g' (Icc α β) := hg.continuousOn_derivWithin
    (uniqueDiffOn_Icc hablt) le_rfl
  have hdinvc : ContinuousOn (fun θ => (d θ)⁻¹) (Icc α β) :=
    hdc.inv₀ fun θ hθ => (hdp θ hθ).ne'
  have hAd (θ : ℝ) (hθ : θ ∈ Icc α β) : HasDerivWithinAt A (A' θ) (Icc α β) θ := by
    have hu := ((hg.differentiableOn one_ne_zero) θ hθ).hasDerivWithinAt
    have hv := ((hpsic θ hθ).differentiableAt one_ne_zero).hasDerivAt.const_mul 2
    have hi := (hv.inv (hdp θ hθ).ne').hasDerivWithinAt (s := Icc α β)
    convert hu.mul hi using 1
    simp only [A', g', d, d', Pi.inv_apply, neg_div, mul_neg, sub_eq_add_neg,
      mul_div_assoc]
  have hA'c : ContinuousOn A' (Icc α β) :=
    (hg'c.mul hdinvc).sub ((hg.continuousOn.mul hd'c).div (hdc.pow 2)
      fun θ hθ => pow_ne_zero _ (hdp θ hθ).ne')
  have hBc : ContinuousOn B (Icc α β) := fun θ hθ => (hBd θ hθ).continuousAt.continuousWithinAt
  -- Since `B' = 2ψ' cos (2ψ)`, the factor `d⁻¹` cancels in the original integral.
  have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (by simpa only [uIcc_of_le hab] using hAd)
    (fun θ hθ => (hBd θ (by rwa [uIcc_of_le hab] at hθ)).hasDerivWithinAt)
    (hA'c.intervalIntegrable_of_Icc hab) (hB'c.intervalIntegrable_of_Icc hab)
  have hcancel : (∫ θ in α..β, g θ * cos (2 * ψ θ)) = ∫ θ in α..β, A θ * B' θ := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab]
    intro θ hθ
    dsimp only [A, B']
    field_simp [(hdp θ hθ).ne']
  have hboundary (θ : ℝ) (hθ : θ ∈ Icc α β) : |A θ * B θ| ≤ M / N := by
    have hinv : (d θ)⁻¹ ≤ N⁻¹ := (inv_le_inv₀ (hdp θ hθ) hN').2 (hd θ hθ)
    calc
      |A θ * B θ| = |g θ| * (d θ)⁻¹ * |sin (2 * ψ θ)| := by
        simp only [A, B, abs_mul, abs_of_nonneg (inv_nonneg.mpr (hdp θ hθ).le)]
      _ ≤ M * N⁻¹ * 1 := by
        have hgθ := hbound θ hθ
        have hs := abs_sin_le_one (2 * ψ θ)
        have hinvNonneg := inv_nonneg.mpr (hdp θ hθ).le
        gcongr
      _ = M / N := by rw [mul_one, div_eq_mul_inv]
  have hangle (θ : ℝ) (hθ : θ ∈ Icc α β) : K / N ≤ angleDist θ := by
    exact le_min (ha.trans hθ.1) (by linarith [hθ.2])
  have hpos (θ : ℝ) (hθ : θ ∈ Icc α β) : 0 < θ ∧ 0 < π - θ := by
    have hr := (div_pos hK' hN').trans_le (hangle θ hθ)
    exact ⟨hr.trans_le (min_le_left _ _), hr.trans_le (min_le_right _ _)⟩
  have hTc : ContinuousOn T (Icc α β) := by
    refine ((continuous_id.pow 3).continuousOn.inv₀ ?_).add
      (((continuous_const.sub continuous_id).pow 3).continuousOn.inv₀ ?_)
    · exact fun θ hθ => pow_ne_zero _ (hpos θ hθ).1.ne'
    · exact fun θ hθ => pow_ne_zero _ (hpos θ hθ).2.ne'
  -- The two inverse cubes majorize the inverse cube of the endpoint distance.
  have hT (θ : ℝ) (hθ : θ ∈ Icc α β) : (angleDist θ ^ 3)⁻¹ ≤ T θ := by
    obtain ⟨h₁, h₂⟩ := hpos θ hθ
    rcases le_total θ (π - θ) with hh | hh
    · rw [angleDist, min_eq_left hh]
      exact le_add_of_nonneg_right (inv_nonneg.mpr (pow_nonneg h₂.le 3))
    · rw [angleDist, min_eq_right hh]
      exact le_add_of_nonneg_left (inv_nonneg.mpr (pow_nonneg h₁.le 3))
  have hdd (θ : ℝ) (hθ : θ ∈ Icc α β) : |d' θ| ≤ (2 * C₅ / N) * T θ := by
    calc
      |d' θ| = 2 * |deriv (deriv ψ) θ| := by simp [d', abs_mul]
      _ ≤ 2 * (C₅ / (N * angleDist θ ^ 3)) := by gcongr; exact (hψ θ hθ).2.2
      _ = (2 * C₅ / N) * (angleDist θ ^ 3)⁻¹ := by
        simp only [div_eq_mul_inv, mul_inv]
        ring
      _ ≤ (2 * C₅ / N) * T θ := mul_le_mul_of_nonneg_left (hT θ hθ) (by positivity)
  have habs_sub (x y : ℝ) : |x - y| ≤ |x| + |y| := by simpa using (abs_sub_le x 0 y)
  have hinterior (θ : ℝ) (hθ : θ ∈ Icc α β) :
      |A' θ * B θ| ≤ 1 / N * |g' θ| + (2 * C₅ * M / N ^ 3) * T θ := by
    have hinv : (d θ)⁻¹ ≤ N⁻¹ := (inv_le_inv₀ (hdp θ hθ) hN').2 (hd θ hθ)
    have hfirst : |g' θ * (d θ)⁻¹| ≤ 1 / N * |g' θ| := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (hdp θ hθ).le), one_div, mul_comm (N⁻¹)]
      exact mul_le_mul_of_nonneg_left hinv (abs_nonneg _)
    have hlast : |g θ * d' θ / (d θ) ^ 2| ≤ (2 * C₅ * M / N ^ 3) * T θ := by
      rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg (d θ))]
      calc
        |g θ| * |d' θ| / (d θ) ^ 2 ≤ (M * ((2 * C₅ / N) * T θ)) / (d θ) ^ 2 := by
          gcongr
          · exact hbound θ hθ
          · exact hdd θ hθ
        _ ≤ (M * ((2 * C₅ / N) * T θ)) / N ^ 2 := by
          have hTnon : 0 ≤ T θ := by
            dsimp only [T]
            exact add_nonneg (inv_nonneg.mpr (pow_nonneg (hpos θ hθ).1.le 3))
              (inv_nonneg.mpr (pow_nonneg (hpos θ hθ).2.le 3))
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr; exact hd θ hθ)
        _ = _ := by field_simp [hN'.ne']
    calc
      |A' θ * B θ| = |A' θ| * |sin (2 * ψ θ)| := abs_mul _ _
      _ ≤ |A' θ| := mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
      _ ≤ |g' θ * (d θ)⁻¹| + |g θ * d' θ / (d θ) ^ 2| := habs_sub _ _
      _ ≤ _ := add_le_add hfirst hlast
  have hmajorC := (hg'c.abs.const_mul (1 / N)).add (hTc.const_mul (2 * C₅ * M / N ^ 3))
  have hmajor : (∫ θ in α..β, |A' θ * B θ|) ≤
      ∫ θ in α..β, 1 / N * |g' θ| + (2 * C₅ * M / N ^ 3) * T θ := by
    apply intervalIntegral.integral_mono_on hab
    · exact (continuous_abs.comp_continuousOn (hA'c.mul hBc)).intervalIntegrable_of_Icc hab
    · exact hmajorC.intervalIntegrable_of_Icc hab
    · exact hinterior
  rw [intervalIntegral.integral_add
    ((hg'c.abs.const_mul (1 / N)).intervalIntegrable_of_Icc hab)
    ((hTc.const_mul (2 * C₅ * M / N ^ 3)).intervalIntegrable_of_Icc hab),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmajor
  have hg'Eq : (∫ θ in α..β, |g' θ|) = ∫ θ in α..β, |deriv g θ| := by
    apply intervalIntegral.integral_congr_Ioo_of_le hab
    intro θ hθ
    change |derivWithin g (Icc α β) θ| = |deriv g θ|
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hθ.1 hθ.2)]
  rw [hg'Eq] at hmajor
  have hTInt : (∫ θ in α..β, T θ) ≤ ((K / N) ^ 2)⁻¹ :=
    liouville_integral_inv_cube_le (div_pos hK' hN') hab ha hb
  have hscale : (2 * C₅ * M / N ^ 3) * ((K / N) ^ 2)⁻¹ = (2 * C₅ / K ^ 2) * (M / N) := by
    field_simp [hN'.ne', hK'.ne']
  have hj : 0 ≤ ∫ θ in α..β, |deriv g θ| :=
    intervalIntegral.integral_nonneg_of_forall hab fun θ => abs_nonneg _
  have hconstant : 1 / N ≤ (2 + 2 * C₅ / K ^ 2) / N :=
    div_le_div_of_nonneg_right (by linarith [show 0 ≤ 2 * C₅ / K ^ 2 by positivity]) hN'.le
  rw [hcancel, hIBP]
  have hbnd := (habs_sub (A β * B β) (A α * B α)).trans
    (add_le_add (hboundary β ⟨hab, le_rfl⟩) (hboundary α ⟨le_rfl, hab⟩))
  have hweighted := mul_le_mul_of_nonneg_left hTInt (show 0 ≤ 2 * C₅ * M / N ^ 3 by positivity)
  have hrest := (intervalIntegral.abs_integral_le_integral_abs (f := fun θ => A' θ * B θ) hab).trans
    (hmajor.trans (add_le_add_right hweighted _))
  rw [hscale] at hrest
  have htotal := (habs_sub _ _).trans (add_le_add hbnd hrest)
  calc
    _ ≤ (M / N + M / N) + (1 / N * (∫ θ in α..β, |deriv g θ|) + (2 * C₅ / K ^ 2) * (M / N)) :=
      htotal
    _ = (2 + 2 * C₅ / K ^ 2) / N * M + 1 / N * (∫ θ in α..β, |deriv g θ|) := by ring
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add_right (mul_le_mul_of_nonneg_right hconstant hj) _

/-- `upper_bound.md`, (3.7): `y(θ)² ≤ C m^{2a+1} θ̂^{2a+1}` for all `m ≥ 1`, from `|P| ≤ P(1)`
and `P(1) ≤ C m^a`. -/
theorem liouvilleY_sq_le_near_endpoints {a : ℝ} (ha₁ : 1 / 2 < a) (ha₂ : a < 2) :
    ∃ C : ℝ, ∀ m : ℕ, 1 ≤ m → ∀ θ ∈ Icc 0 π,
      liouvilleY a m θ ^ 2 ≤ C * (m : ℝ) ^ (2 * a + 1) * angleDist θ ^ (2 * a + 1) := by
  have ha : a ∈ Set.Ioo (1 / 2) 2 := ⟨ha₁, ha₂⟩
  obtain ⟨c, C, hc, hC⟩ := jacobi_eval_one_asymp (a := a) (by linarith [ha.1])
  refine ⟨C ^ 2, fun m hm θ hθ => ?_⟩
  have hm' : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
  have hcos : cos θ ∈ Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have hp := (abs_jacobi_eval_le (by linarith : -1 / 2 ≤ a) m hcos).trans (hC m hm).2
  have hp' : (jacobi a m).eval (cos θ) ^ 2 ≤ (C * (m : ℝ) ^ a) ^ 2 :=
    sq_le_sq.mpr (hp.trans (le_abs_self _))
  rw [liouvilleY, mul_pow, mul_pow, Real.sq_sqrt hm',
    ← Real.rpow_mul_natCast hs]
  have heq : (a + 1 / 2) * (2 : ℕ) = 2 * a + 1 := by push_cast; ring
  rw [heq]
  have hsin := Real.rpow_le_rpow hs (liouville_sin_bounds hθ).2 (by linarith : 0 ≤ 2 * a + 1)
  calc
    _ ≤ (m : ℝ) * angleDist θ ^ (2 * a + 1) * (C * (m : ℝ) ^ a) ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsin hm') hp' (sq_nonneg _)
        (mul_nonneg hm' (Real.rpow_nonneg (hs.trans (liouville_sin_bounds hθ).2) _))
    _ = _ := by
      have hmpos : 0 < (m : ℝ) := by exact_mod_cast hm
      rw [mul_pow, ← Real.rpow_mul_natCast hm', show 2 * a + 1 = a * (2 : ℕ) + 1 by
        push_cast; ring, Real.rpow_add_one hmpos.ne']
      ring

private theorem integral_liouvilleY_sq {a : ℝ} (ha : 1 / 2 < a) (m : ℕ) :
    (∫ θ in (0 : ℝ)..π, liouvilleY a m θ ^ 2) = (m : ℝ) * jacobiNorm a m := by
  let g : ℝ → ℝ := fun t => (1 - t ^ 2) ^ a * (jacobi a m).eval t ^ 2
  have hg : Continuous g :=
    (((Real.continuous_rpow_const (by linarith : 0 ≤ a)).comp (by fun_prop :
      Continuous fun t : ℝ => 1 - t ^ 2))).mul ((jacobi a m).continuous.pow 2)
  have h := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := π) (f := cos)
    (f' := fun θ => -sin θ) (g := g) (fun θ _ => hasDerivAt_cos θ)
    (continuous_sin.neg.continuousOn) hg
  have hcos : (∫ θ in (0 : ℝ)..π, g (cos θ) * sin θ) = jacobiNorm a m := by
    simp only [cos_zero, cos_pi, Function.comp_apply, mul_neg, intervalIntegral.integral_neg] at h
    rw [intervalIntegral.integral_symm (a := -1) (b := 1)] at h
    exact neg_injective h
  rw [← hcos, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro θ hθ
  rw [uIcc_of_le pi_pos.le] at hθ
  have hs := sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
  change liouvilleY a m θ ^ 2 = (m : ℝ) * (g (cos θ) * sin θ)
  rw [liouvilleY, mul_pow, mul_pow, sq_sqrt (Nat.cast_nonneg _), ← rpow_mul_natCast hs,
    show (a + 1 / 2) * (2 : ℕ) = 2 * a + 1 by push_cast; ring,
    rpow_add_one' hs (by linarith)]
  have hpow : sin θ ^ (2 * a) = (sin θ ^ 2) ^ a := by
    simpa only [Nat.cast_ofNat] using (rpow_natCast_mul hs 2 a)
  have hsin : sin θ ^ 2 = 1 - cos θ ^ 2 := by linarith [sin_sq_add_cos_sq θ]
  dsimp [g]
  rw [hpow, hsin]
  ring

private theorem liouvilleY_sq_le_prueferR2 {a : ℝ} (ha₁ : 1 / 2 < a) (ha₂ : a < 2)
    {m : ℕ} (hm : 1 ≤ m) {θ : ℝ}
    (hθ : θ ∈ Icc (π / liouvilleN a m) (π - π / liouvilleN a m)) :
    liouvilleY a m θ ^ 2 ≤ prueferR2 a m θ := by
  obtain ⟨_, _, _, hE, hQ, _⟩ := liouvilleQ_bounds ha₁ ha₂ hm hθ
  have hQ₀ : 0 ≤ liouvilleQ a m θ := (mul_nonneg hE.le (sq_nonneg _)).trans hQ
  exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hQ₀)

private theorem pruefer_y_sq_le {a : ℝ} (ha₁ : 1 / 2 < a) (ha₂ : a < 2) {m : ℕ} (hm : 1 ≤ m)
    (hκ : 0 ≤ prueferKappa a m) {θ : ℝ}
    (hθ : θ ∈ Icc (π / liouvilleN a m) (π - π / liouvilleN a m)) :
    liouvilleY a m θ ^ 2 ≤ prueferKappa a m * (liouvilleEps a)⁻¹ := by
  calc
    _ ≤ prueferR2 a m θ := liouvilleY_sq_le_prueferR2 ha₁ ha₂ hm hθ
    _ ≤ _ := (prueferR2_bounds ha₁ ha₂ hm hθ).2.trans
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hκ)

/-- `upper_bound.md`, Lemma 3.6: for `m` large, `c ≤ κ_m ≤ C` and `sup_{[0, π]} y² ≤ C`. -/
theorem prueferKappa_bounds {a : ℝ} (ha₁ : 1 / 2 < a) (ha₂ : a < 2) :
    ∃ c C : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      c ≤ prueferKappa a m ∧ prueferKappa a m ≤ C ∧ ∀ θ ∈ Icc 0 π, liouvilleY a m θ ^ 2 ≤ C := by
  obtain ⟨c₀, C₀, hc₀, hmass⟩ := jacobiNorm_asymp (a := a) (by linarith)
  obtain ⟨A, hA⟩ := liouvilleY_sq_le_near_endpoints ha₁ ha₂
  obtain ⟨K, _, C₅, hK, hphase⟩ := exists_prueferPhase ha₁ ha₂
  obtain ⟨D, hosc⟩ := abs_integral_mul_cos_two_mul_le hK (le_max_right C₅ 0)
  let L := max A 0 * π ^ (2 * a + 1)
  let U := 8 * C₀ / π
  let eps := liouvilleEps a
  let threshold := max 1 (max (4 * K / π) (max (4 * D / π) (4 * π * L / c₀)))
  obtain ⟨m₀, hm₀⟩ := exists_nat_ge threshold
  have heps : 0 < eps := liouvilleEps_pos ha₁ ha₂
  refine ⟨c₀ * eps / (2 * π), max L (max U (U * eps⁻¹)), by positivity, m₀, ?_⟩
  intro m hm
  let N := liouvilleN a m
  let d := π / N
  let κ := prueferKappa a m
  let Y : ℝ → ℝ := fun θ => liouvilleY a m θ ^ 2
  let α : ℝ := π / 4
  let β : ℝ := π - α
  have hmle : threshold ≤ (m : ℝ) := hm₀.trans (Nat.cast_le.mpr hm)
  have hm₁ : 1 ≤ m := by exact_mod_cast (le_max_left _ _).trans hmle
  have hmN : (m : ℝ) ≤ N := by dsimp [N, liouvilleN]; linarith
  have hthreshold : threshold ≤ N := hmle.trans hmN
  simp only [threshold, max_le_iff] at hthreshold
  obtain ⟨hN₁, hNbulk, hNosc, hNedge⟩ := hthreshold
  have hN : 0 < N := by linarith
  have hd : 0 < d := div_pos pi_pos hN
  have hαβ : α ≤ β := by dsimp [α, β]; linarith [pi_pos]
  have hKα : K / N ≤ α := by
    have hmul := (div_le_iff₀ pi_pos).mp hNbulk
    exact (div_le_iff₀ hN).mpr (by dsimp [α]; nlinarith)
  have hdα : d ≤ α := (div_le_div_of_nonneg_right hK hN.le).trans hKα
  have hdd : d ≤ π - d := by dsimp [α] at hdα; linarith [pi_pos]
  have hβπ : β ≤ π := sub_le_self _ (by dsimp [α]; positivity)
  have hα₀ : 0 ≤ α := by dsimp [α]; positivity
  have hκ : 0 ≤ κ := by
    have hθ : π / 2 ∈ Icc d (π - d) := by
      constructor <;> dsimp [α] at hdα <;> linarith [pi_pos]
    exact (sq_nonneg _).trans (liouvilleY_sq_le_prueferR2 ha₁ ha₂ hm₁ hθ)
  have hY : Continuous Y := (liouvilleY_continuous ha₁ m).pow 2
  have hmassy : c₀ ≤ (∫ θ in (0 : ℝ)..π, Y θ) ∧ (∫ θ in (0 : ℝ)..π, Y θ) ≤ C₀ := by
    change c₀ ≤ (∫ θ in (0 : ℝ)..π, liouvilleY a m θ ^ 2) ∧
      (∫ θ in (0 : ℝ)..π, liouvilleY a m θ ^ 2) ≤ C₀
    rw [integral_liouvilleY_sq ha₁]
    exact hmass m hm₁
  have hbulk : ∀ θ ∈ Icc d (π - d), Y θ ≤ κ * eps⁻¹ :=
    fun θ hθ => pruefer_y_sq_le ha₁ ha₂ hm₁ hκ hθ
  have hedge : ∀ θ ∈ Icc 0 π, angleDist θ ≤ d → Y θ ≤ L := by
    intro θ hθ hθd
    have hθ₀ : 0 ≤ angleDist θ := le_min hθ.1 (sub_nonneg.mpr hθ.2)
    have hm₀' : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
    have hscale : (m : ℝ) * angleDist θ ≤ π := calc
      _ ≤ N * d := mul_le_mul hmN hθd hθ₀ hN.le
      _ = π := by dsimp [d]; field_simp
    calc
      _ ≤ A * (m : ℝ) ^ (2 * a + 1) * angleDist θ ^ (2 * a + 1) := hA m hm₁ θ hθ
      _ = A * ((m : ℝ) * angleDist θ) ^ (2 * a + 1) := by
        rw [Real.mul_rpow hm₀' hθ₀]
        ring
      _ ≤ _ := mul_le_mul (le_max_left _ _)
        (Real.rpow_le_rpow (mul_nonneg hm₀' hθ₀) hscale (by linarith))
        (Real.rpow_nonneg (mul_nonneg hm₀' hθ₀) _) (le_max_right _ _)
  -- The endpoint mass is at most `2dL`, and the bulk is bounded by its Prüfer amplitude.
  have htail : 2 * d * L ≤ c₀ / 2 := by
    have hmul := (div_le_iff₀ hc₀).mp hNedge
    rw [show 2 * d * L = (2 * π * L) / N by dsimp [d]; ring]
    exact (div_le_iff₀ hN).mpr (by linarith)
  have hwhole : (∫ θ in (0 : ℝ)..π, Y θ) ≤ π * (κ * eps⁻¹) + 2 * d * L := by
    have hleft := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hd.le
      (hY.intervalIntegrable 0 d) (intervalIntegrable_const (c := L)) (fun θ (hθ : θ ∈ Icc 0 d) =>
        hedge θ ⟨hθ.1, hθ.2.trans (by linarith [hdd, hd])⟩ ((min_le_left _ _).trans hθ.2))
    have hright := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
      (sub_le_self π hd.le) (hY.intervalIntegrable (π - d) π) (intervalIntegrable_const (c := L))
      (fun θ (hθ : θ ∈ Icc (π - d) π) =>
        hedge θ ⟨by linarith [hθ.1, hdd, hd], hθ.2⟩
          ((min_le_right _ _).trans (by linarith [hθ.1])))
    have hmiddle := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hdd
      (hY.intervalIntegrable d (π - d)) (intervalIntegrable_const (c := κ * eps⁻¹)) hbulk
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hleft hright hmiddle
    rw [← intervalIntegral.integral_add_adjacent_intervals (hY.intervalIntegrable 0 (π - d))
      (hY.intervalIntegrable (π - d) π),
      ← intervalIntegral.integral_add_adjacent_intervals (hY.intervalIntegrable 0 d)
        (hY.intervalIntegrable d (π - d))]
    have hb : (π - d - d) * (κ * eps⁻¹) ≤ π * (κ * eps⁻¹) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hκ (inv_nonneg.mpr heps.le))
    linarith
  have hlower : c₀ * eps / (2 * π) ≤ κ := by
    have h' : c₀ / 2 ≤ π * (κ * eps⁻¹) := by linarith [hmassy.1, hwhole, htail]
    have h'' := mul_le_mul_of_nonneg_right h' heps.le
    rw [mul_assoc π, mul_assoc κ, inv_mul_cancel₀ heps.ne', mul_one] at h''
    exact (div_le_iff₀ (by positivity : 0 < 2 * π)).mpr (by linarith)
  -- On the central interval the oscillatory part of `cos² ψ` contributes at most `π/4`.
  obtain ⟨ψ, hψ⟩ := hphase m hm₁
  have hJ : Icc α β ⊆ Icc d (π - d) := Icc_subset_Icc hdα (sub_le_sub_left hdα _)
  have hjet : ∀ θ ∈ Icc α β, ContDiffAt ℝ 2 ψ θ ∧ N / 2 ≤ deriv ψ θ ∧
      |deriv (deriv ψ) θ| ≤ max C₅ 0 / (N * angleDist θ ^ 3) := by
    intro θ hθ
    have hθd : α ≤ angleDist θ := le_min hθ.1 (by linarith [hθ.2])
    have hp := hψ θ (hJ hθ)
    have hj := hp.2.2.2.2 (hKα.trans hθd)
    refine ⟨hp.1, hj.1, hj.2.2.trans ?_⟩
    exact div_le_div_of_nonneg_right (le_max_left _ _)
      (mul_nonneg hN.le (pow_nonneg ((show 0 ≤ α from hα₀).trans hθd) _))
  have hcos := hosc N α β 1 ψ (fun _ => 1) hN₁ hαβ hKα (sub_le_sub_left hKα _) hjet
    contDiffOn_const (fun _ _ => by norm_num)
  simp only [one_mul, deriv_const', abs_zero, intervalIntegral.integral_zero, add_zero,
    mul_one] at hcos
  have himax : |∫ θ in α..β, cos (2 * ψ θ)| ≤ π / 4 := by
    have hmul := (div_le_iff₀ pi_pos).mp hNosc
    exact hcos.trans ((div_le_iff₀ hN).mpr (by nlinarith))
  have hcψ : ContinuousOn ψ (Icc α β) :=
    fun θ hθ => (hjet θ hθ).1.continuousAt.continuousWithinAt
  have hcosCont : ContinuousOn (fun θ => cos (2 * ψ θ)) (Icc α β) :=
    continuous_cos.comp_continuousOn (continuousOn_const.mul hcψ)
  have hcosSqCont : ContinuousOn (fun θ => cos (ψ θ) ^ 2) (Icc α β) :=
    (continuous_cos.comp_continuousOn hcψ).pow 2
  have hcosSqMass : π / 8 ≤ ∫ θ in α..β, cos (ψ θ) ^ 2 := by
    have heq : (∫ θ in α..β, cos (ψ θ) ^ 2) = ∫ θ in α..β, (1 + cos (2 * ψ θ)) / 2 := by
      apply intervalIntegral.integral_congr
      intro θ _
      change cos (ψ θ) ^ 2 = (1 + cos (2 * ψ θ)) / 2
      rw [Real.cos_two_mul]
      ring
    rw [heq, intervalIntegral.integral_div, intervalIntegral.integral_add intervalIntegrable_const
      (hcosCont.intervalIntegrable_of_Icc hαβ), intervalIntegral.integral_const,
      smul_eq_mul, mul_one]
    have hi := neg_le_of_abs_le himax
    dsimp [α, β]
    linarith
  have hcosSqWeighted : κ * (∫ θ in α..β, cos (ψ θ) ^ 2) ≤ ∫ θ in α..β, Y θ := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hαβ
      ((continuousOn_const.mul hcosSqCont).intervalIntegrable_of_Icc hαβ)
        (hY.intervalIntegrable α β)
    intro θ hθ
    have hR := (sq_nonneg _).trans (liouvilleY_sq_le_prueferR2 ha₁ ha₂ hm₁ (hJ hθ))
    have heq : Y θ = prueferR2 a m θ * cos (ψ θ) ^ 2 := by
      dsimp [Y]
      rw [(hψ θ (hJ hθ)).2.1, mul_pow, sq_sqrt hR]
    rw [heq]
    exact mul_le_mul_of_nonneg_right (prueferR2_bounds ha₁ ha₂ hm₁ (hJ hθ)).1 (sq_nonneg _)
  have hcentral : (∫ θ in α..β, Y θ) ≤ ∫ θ in (0 : ℝ)..π, Y θ :=
    intervalIntegral.integral_mono_interval hα₀ hαβ hβπ
      (Filter.Eventually.of_forall (fun θ => sq_nonneg (liouvilleY a m θ)))
        (hY.intervalIntegrable 0 π)
  have hupper : κ ≤ U := by
    have h := ((mul_le_mul_of_nonneg_left hcosSqMass hκ).trans hcosSqWeighted).trans
      (hcentral.trans hmassy.2)
    dsimp [U]
    apply (le_div_iff₀ pi_pos).mpr
    linarith
  refine ⟨hlower, hupper.trans ((le_max_left _ _).trans (le_max_right _ _)), ?_⟩
  intro θ hθ
  by_cases hj : θ ∈ Icc d (π - d)
  · have h := mul_le_mul_of_nonneg_right hupper (inv_nonneg.mpr heps.le)
    exact (hbulk θ hj).trans (h.trans ((le_max_right _ _).trans (le_max_right _ _)))
  · have hθd : angleDist θ ≤ d := by
      by_contra! he
      exact hj ⟨(he.trans_le (min_le_left _ _)).le,
        (by linarith [he.trans_le (min_le_right θ (π - θ))])⟩
    exact (hedge θ hθ hθd).trans (le_max_left _ _)

open intervalIntegral in
/-- The integral on a bulk interval is controlled by the small amplitude error
and the boundary values of the Liouville energy identity. -/
private theorem liouville_bulk_primitive_bound {a : ℝ} (ha₁ : 1 / 2 < a) (ha₂ : a < 2)
    {m : ℕ} (hm : 1 ≤ m) {B : ℝ} (hB : 0 ≤ B) (hκB : prueferKappa a m ≤ B)
    {u v : ℝ} (huv : u ≤ v) (hu : π / liouvilleN a m ≤ u)
    (hv : v ≤ π - π / liouvilleN a m) :
    |∫ x in u..v, liouvilleY a m x ^ 2 - prueferKappa a m / 2| ≤
      (B * liouvilleC a * π ^ 2 / (4 * liouvilleEps a) +
        B / liouvilleEps a * liouvilleC a + B / liouvilleEps a) / liouvilleN a m := by
  let N := liouvilleN a m
  let c := liouvilleC a
  let eps := liouvilleEps a
  let y := liouvilleY a m
  let κ := prueferKappa a m
  let Q := liouvilleQ a m
  let R := prueferR2 a m
  let A := B / eps
  let D := B * c * π ^ 2 / (4 * eps) + A * c
  let J := Icc u v
  have hc : 0 < c := liouvilleC_pos ha₁
  have he : 0 < eps := liouvilleEps_pos ha₁ ha₂
  have hN : 0 < N := (by norm_num : (0 : ℝ) < 2).trans (liouvilleN_two_lt ha₁ hm)
  have hA : 0 ≤ A := div_nonneg hB he.le
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hk : 0 ≤ κ := prueferKappa_nonneg ha₁ ha₂ hm
  have hJ {x : ℝ} (hx : x ∈ J) :
      x ∈ Icc (π / N) (π - π / N) := ⟨hu.trans hx.1, hx.2.trans hv⟩
  have hQ {x : ℝ} (hx : x ∈ J) : x ∈ Ioo 0 π ∧ 0 < Q x ∧ Q x ≤ N ^ 2 := by
    obtain ⟨_, hi, _, _, hlo, hhi⟩ := liouvilleQ_bounds ha₁ ha₂ hm (hJ hx)
    exact ⟨hi, (mul_pos he (sq_pos_of_pos hN)).trans_le hlo, hhi⟩
  have hsin {x : ℝ} (hx : x ∈ J) : 0 < sin x := sin_pos_of_mem_Ioo (hQ hx).1
  have hsinmid {x : ℝ} (hx : x ∈ J) : 2 / N ≤ sin x := by
    have hd : π / N ≤ angleDist x := le_min (hJ hx).1 (by linarith [(hJ hx).2])
    calc
      2 / N = 2 / π * (π / N) := by field_simp
      _ ≤ 2 / π * angleDist x := mul_le_mul_of_nonneg_left hd (by positivity)
      _ ≤ sin x := (liouville_sin_bounds (Ioo_subset_Icc_self (hQ hx).1)).1
  have hR (x : ℝ) (hx : x ∈ J) : κ ≤ R x ∧ R x ≤ A := by
    have h := prueferR2_bounds ha₁ ha₂ hm (hJ hx)
    refine ⟨h.1, h.2.trans ((mul_le_mul_of_nonneg_left (min_le_left _ _) hk).trans ?_)⟩
    dsimp [A]
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hκB (by positivity)
  let T := fun x => y x * deriv y x / (2 * N ^ 2)
  let T' := fun x => (deriv y x ^ 2 - Q x * y x ^ 2) / (2 * N ^ 2)
  let f := fun x => y x ^ 2 - κ / 2
  let g := fun x => f x + T' x
  have hT (x : ℝ) (hx : x ∈ J) : HasDerivAt T (T' x) x := by
    have h := ((liouvilleY_hasDerivAt a m (hQ hx).1).differentiableAt.hasDerivAt.mul
      (liouville_ode a m (hQ hx).1).2).div_const (2 * N ^ 2)
    refine h.congr_deriv ?_
    dsimp [T', y, Q]
    ring
  have hTbd (x : ℝ) (hx : x ∈ J) : |T x| ≤ A / (2 * N) := by
    have hq := (hQ hx).2
    have hE : y x ^ 2 + (deriv y x / N) ^ 2 ≤ A := by
      rw [div_pow]
      calc
        _ ≤ y x ^ 2 + deriv y x ^ 2 / Q x :=
          add_le_add le_rfl (div_le_div_of_nonneg_left (sq_nonneg _) hq.1 hq.2)
        _ ≤ A := (hR x hx).2
    have hmul : |y x| * |deriv y x / N| ≤ A := by
      have hs := sq_nonneg (|y x| - |deriv y x / N|)
      have hy := sq_abs (y x)
      have hd := sq_abs (deriv y x / N)
      nlinarith only [hs, hy, hd, hE, abs_nonneg (y x), abs_nonneg (deriv y x / N)]
    unfold T
    rw [abs_div, abs_mul, abs_of_pos (show 0 < 2 * N ^ 2 by positivity)]
    calc
      _ = (|y x| * |deriv y x / N|) / (2 * N) := by
        rw [abs_div, abs_of_pos hN]
        field_simp
      _ ≤ _ := div_le_div_of_nonneg_right hmul (by positivity)
  have hgbd (x : ℝ) (hx : x ∈ J) : |g x| ≤ D / N ^ 2 * (sin x ^ 2)⁻¹ := by
    have hs := hsin hx
    have hq := (hQ hx).2.1
    have hconst : 0 ≤ c / (N ^ 2 * sin x ^ 2) := by positivity
    have hRbd := prueferR2_bounds ha₁ ha₂ hm (hJ hx)
    have hRdiff : R x - κ ≤ B * c * π ^ 2 / (4 * eps) / (N ^ 2 * sin x ^ 2) := by
      have h := hRbd.2.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hk)
      have hn := mul_pos hN hs
      have hden : (N * sin x) ^ 2 ≤ (N * angleDist x) ^ 2 :=
        pow_le_pow_left₀ hn.le
          (mul_le_mul_of_nonneg_left (liouville_sin_bounds (Ioo_subset_Icc_self
            (hQ hx).1)).2 hN.le) _
      calc
        _ ≤ κ * (c * π ^ 2 / (4 * eps) / (N * angleDist x) ^ 2) := by
          change R x ≤ κ * (1 + c * π ^ 2 / (4 * eps) / (N * angleDist x) ^ 2) at h
          linarith only [h]
        _ ≤ B * (c * π ^ 2 / (4 * eps) / (N * sin x) ^ 2) :=
          mul_le_mul hκB (div_le_div_of_nonneg_left (by positivity) (pow_pos hn _) hden)
            (by positivity) hB
        _ = _ := by rw [mul_pow]; ring
    have hdiff : |y x ^ 2 - deriv y x ^ 2 / Q x| ≤ A := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (div_nonneg (sq_nonneg _) hq.le)]
      exact (hR x hx).2
    have heq : g x = (R x - κ) / 2 +
        c / (N ^ 2 * sin x ^ 2) * (y x ^ 2 - deriv y x ^ 2 / Q x) / 2 := by
      have hcoef : c / (N ^ 2 * sin x ^ 2) = (N ^ 2 - Q x) / N ^ 2 := by
        rw [show Q x = N ^ 2 - c / sin x ^ 2 from rfl, sub_sub_cancel, div_div, mul_comm]
      unfold g f T'
      rw [hcoef, show R x = y x ^ 2 + deriv y x ^ 2 / Q x from rfl]
      field_simp [hq.ne', hN.ne']
      ring
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_of_nonneg (sub_nonneg.mpr (hR x hx).1), abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_div, abs_mul, abs_of_nonneg hconst, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      _ ≤ (B * c * π ^ 2 / (4 * eps) / (N ^ 2 * sin x ^ 2)) / 2 +
          (c / (N ^ 2 * sin x ^ 2) * A) / 2 :=
        add_le_add (div_le_div_of_nonneg_right hRdiff (by norm_num))
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff hconst) (by norm_num))
      _ = D / N ^ 2 * (sin x ^ 2)⁻¹ / 2 := by dsimp [D]; ring
      _ ≤ _ := by
        have hh : 0 ≤ D / N ^ 2 * (sin x ^ 2)⁻¹ := by positivity
        linarith only [hh]
  let cotNeg := fun x => -cos x / sin x
  have hcot (x : ℝ) (hx : x ∈ J) : HasDerivAt cotNeg (sin x ^ 2)⁻¹ x := by
    have hs := hsin hx
    refine (((Real.hasDerivAt_cos x).neg).div (Real.hasDerivAt_sin x) hs.ne').congr_deriv ?_
    simp only [Pi.neg_apply, neg_neg]
    field_simp [hs.ne']
    nlinarith only [Real.sin_sq_add_cos_sq x]
  have hcotB (x : ℝ) (hx : x ∈ J) : |cotNeg x| ≤ N / 2 := by
    unfold cotNeg
    rw [abs_div, abs_neg, abs_of_pos (hsin hx)]
    calc
      _ ≤ 1 / sin x := div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (hsin hx).le
      _ ≤ 1 / (2 / N) := div_le_div_of_nonneg_left zero_le_one (by positivity) (hsinmid hx)
      _ = _ := by field_simp
  have hcontQ : ContinuousOn Q J := fun x hx =>
    (liouvilleQ_hasDerivAt a m (hQ hx).1).continuousAt.continuousWithinAt
  have hyc := liouvilleY_continuous ha₁ m
  have hydc := liouvilleY_deriv_continuous ha₁ m
  have hf : Continuous f := (hyc.pow 2).sub continuous_const
  have hT' : ContinuousOn T' J :=
    ((hydc.continuousOn.pow 2).sub (hcontQ.mul (hyc.continuousOn.pow 2))).div_const _
  have hcsc : ContinuousOn (fun x => (sin x ^ 2)⁻¹) J :=
    (Real.continuous_sin.continuousOn.pow 2).inv₀ fun x hx => pow_ne_zero _ (hsin hx).ne'
  have huJ : u ∈ J := ⟨le_rfl, huv⟩
  have hvJ : v ∈ J := ⟨huv, le_rfl⟩
  have hcscInt := hcsc.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) huv
  have hcscEq : (∫ x in u..v, (sin x ^ 2)⁻¹) = cotNeg v - cotNeg u := by
    apply integral_eq_sub_of_hasDerivAt _ hcscInt
    simpa only [uIcc_of_le huv] using hcot
  have hcscB : (∫ x in u..v, (sin x ^ 2)⁻¹) ≤ N := by
    rw [hcscEq]
    have hl : -cotNeg u ≤ |cotNeg u| := by simpa only [abs_neg] using le_abs_self (-cotNeg u)
    linarith only [le_abs_self (cotNeg v), hl, hcotB u huJ, hcotB v hvJ]
  have hg : |∫ x in u..v, g x| ≤ D / N := by
    apply (abs_integral_le_integral_abs huv).trans
    have hh := integral_mono_on huv ((hf.continuousOn.add hT').abs.intervalIntegrable_of_Icc huv)
      (hcscInt.const_mul (D / N ^ 2)) hgbd
    rw [integral_const_mul] at hh
    calc
      _ ≤ D / N ^ 2 * (∫ x in u..v, (sin x ^ 2)⁻¹) := hh
      _ ≤ D / N ^ 2 * N := mul_le_mul_of_nonneg_left hcscB (by positivity)
      _ = _ := by field_simp
  have hEq : (∫ x in u..v, f x) = (∫ x in u..v, g x) - (T v - T u) := by
    have hTint : (∫ x in u..v, T' x) = T v - T u := by
      apply integral_eq_sub_of_hasDerivAt _ (hT'.intervalIntegrable_of_Icc huv)
      simpa only [uIcc_of_le huv] using hT
    rw [← hTint]
    have hAdd : (∫ x in u..v, g x) = (∫ x in u..v, f x) + ∫ x in u..v, T' x :=
      integral_add (hf.intervalIntegrable _ _) (hT'.intervalIntegrable_of_Icc huv)
    linarith only [hAdd]
  change |∫ x in u..v, f x| ≤ (D + A) / N
  rw [hEq, add_div]
  refine (abs_sub _ _).trans (add_le_add hg ((abs_sub _ _).trans ?_))
  have hsum := add_le_add (hTbd v hvJ) (hTbd u huJ)
  convert hsum using 1
  field_simp
  ring

open intervalIntegral in
/-- `upper_bound.md`, Lemma 3.7 (angular density), for `C¹` test functions: for `m` large,
`|∫_0^π F (y² - κ_m/2)| ≤ (C/m)(sup |F| + ∫_0^π |F'|)`. -/
theorem abs_integral_mul_liouvilleY_sq_sub_le {a : ℝ} (ha₁ : 1 / 2 < a) (ha₂ : a < 2) :
    ∃ C : ℝ, ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ (F : ℝ → ℝ) (M : ℝ),
      ContDiffOn ℝ 1 F (Icc 0 π) → (∀ φ ∈ Icc 0 π, |F φ| ≤ M) →
      |∫ φ in (0 : ℝ)..π, F φ * (liouvilleY a m φ ^ 2 - prueferKappa a m / 2)| ≤
        C / m * (M + ∫ φ in (0 : ℝ)..π, |deriv F φ|) := by
  obtain ⟨b, B, hb, m₀, hB⟩ := prueferKappa_bounds ha₁ ha₂
  let eps := liouvilleEps a
  let c := liouvilleC a
  let D := B * c * π ^ 2 / (4 * eps) + B / eps * c + B / eps
  let C := 4 * B * π + D
  refine ⟨C, max m₀ 1, ?_⟩
  intro m hm F M hF hM
  have hm₀ := (le_max_left m₀ 1).trans hm
  have hm' : 1 ≤ m := (le_max_right m₀ 1).trans hm
  have hmR : 1 ≤ (m : ℝ) := by exact_mod_cast hm'
  obtain ⟨hκ, hκB, hyB⟩ := hB m hm₀
  have hκ₀ : 0 ≤ prueferKappa a m := hb.le.trans hκ
  have hB₀ : 0 ≤ B := hκ₀.trans hκB
  let N := liouvilleN a m
  have hNm : (m : ℝ) ≤ N := by dsimp [N, liouvilleN]; linarith
  have hN : 2 < N := by dsimp [N, liouvilleN]; linarith
  have hNl : 0 < N := by linarith
  let l := π / N
  let r := π - l
  have hl : 0 ≤ l := div_nonneg Real.pi_pos.le hNl.le
  have hlmid : l ≤ π / 2 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hN.le
  have hlr : l ≤ r := by dsimp [r]; linarith
  have hr : r ≤ π := by dsimp [r]; linarith
  let f := fun x => liouvilleY a m x ^ 2 - prueferKappa a m / 2
  let G := fun x => ∫ t in (0 : ℝ)..x, f t
  have hf : Continuous f := ((liouvilleY_continuous ha₁ m).pow 2).sub continuous_const
  have hG (x : ℝ) : HasDerivAt G (f x) x :=
    integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hGcont : Continuous G := (differentiable_integral_of_continuous hf).continuous
  have hzero : G 0 = 0 := integral_same
  have hfB (x : ℝ) (hx : x ∈ Icc 0 π) : |f x| ≤ 2 * B := by
    unfold f
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (by positivity : 0 ≤ prueferKappa a m / 2)]
    linarith [hyB x hx]
  have hedge {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ π) (hsmall : v - u ≤ l) :
      |∫ x in u..v, f x| ≤ 2 * B * l := by
    have h := norm_integral_le_of_norm_le_const (a := u) (b := v) (f := f) (C := 2 * B)
      (by rw [uIoc_of_le huv]; intro x hx
          simpa only [Real.norm_eq_abs] using hfB x ⟨hu.trans hx.1.le, hx.2.trans hv⟩)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr huv)] at h
    exact h.trans (mul_le_mul_of_nonneg_left hsmall (by positivity))
  have hD (v : ℝ) (hv₁ : l ≤ v) (hv₂ : v ≤ r) :
      |∫ x in l..v, f x| ≤ D / N :=
    liouville_bulk_primitive_bound ha₁ ha₂ hm' hB₀ hκB hv₁ le_rfl hv₂
  have hD₀ : 0 ≤ D := by
    have hh := (abs_nonneg _).trans (hD l le_rfl hlr)
    simpa only [zero_mul] using (le_div_iff₀ hNl).mp hh
  have hGmid (x : ℝ) (hx₁ : l ≤ x) (hx₂ : x ≤ r) : |G x| ≤ 2 * B * l + D / N := by
    have he := integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hf.intervalIntegrable 0 l)
      (hf.intervalIntegrable l x)
    change |∫ t in (0 : ℝ)..x, f t| ≤ _
    rw [← he]
    exact (abs_add_le _ _).trans (add_le_add
      (hedge le_rfl hl (hlr.trans hr) (by simp)) (hD x hx₁ hx₂))
  have hGbd (x : ℝ) (hx : x ∈ Icc 0 π) : |G x| ≤ C / N := by
    have heq : 2 * B * l + D / N + 2 * B * l = C / N := by
      dsimp [l, C]
      ring
    rw [← heq]
    rcases le_or_gt x l with hxl | hxl
    · unfold G
      have h := hedge (u := 0) le_rfl hx.1 hx.2 (by simpa using hxl)
      linarith [div_nonneg hD₀ hNl.le, mul_nonneg (mul_nonneg zero_le_two hB₀) hl]
    · rcases le_or_gt x r with hxr | hxr
      · exact (hGmid x hxl.le hxr).trans (le_add_of_nonneg_right (by positivity))
      · have he := integral_add_adjacent_intervals (μ := MeasureTheory.volume)
          (hf.intervalIntegrable 0 r)
          (hf.intervalIntegrable r x)
        change |∫ t in (0 : ℝ)..x, f t| ≤ _
        rw [← he]
        exact (abs_add_le _ _).trans (add_le_add (hGmid r hlr le_rfl)
          (hedge (hl.trans hlr) hxr.le hx.2 (by dsimp [r]; linarith [hx.2])))
  have hF1 : ContinuousOn (derivWithin F (Icc 0 π)) (Icc 0 π) :=
    hF.continuousOn_derivWithin (uniqueDiffOn_Icc Real.pi_pos) le_rfl
  have hder (x : ℝ) (hx : x ∈ Ioo 0 π) : derivWithin F (Icc 0 π) x = deriv F x :=
    derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)
  have hi₁ := hF1.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) Real.pi_pos.le
  have hi₂ := hF1.abs.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) Real.pi_pos.le
  have hi : IntervalIntegrable (fun x => |deriv F x|) MeasureTheory.volume 0 π := by
    apply (intervalIntegrable_congr_uIoo (g := fun x => |deriv F x|) _).mp hi₂
    rw [uIoo_of_le Real.pi_pos.le]
    intro x hx
    change |derivWithin F (Icc 0 π) x| = |deriv F x|
    rw [hder x hx]
  have hIBP : (∫ x in (0 : ℝ)..π, F x * f x) =
      F π * G π - F 0 * G 0 - ∫ x in (0 : ℝ)..π, derivWithin F (Icc 0 π) x * G x := by
    apply integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    · simpa only [uIcc_of_le Real.pi_pos.le] using hF.continuousOn
    · exact hGcont.continuousOn
    · rw [min_eq_left Real.pi_pos.le, max_eq_right Real.pi_pos.le]
      intro x hx
      have hd := (hF.differentiableOn (by norm_num) x (Ioo_subset_Icc_self hx)).hasDerivWithinAt
      exact hd.hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    · exact fun x _ => hG x
    · exact hi₁
    · exact hf.intervalIntegrable _ _
  have hI : |∫ x in (0 : ℝ)..π, derivWithin F (Icc 0 π) x * G x| ≤
      C / N * (∫ x in (0 : ℝ)..π, |deriv F x|) := by
    apply (abs_integral_le_integral_abs Real.pi_pos.le).trans
    rw [← integral_const_mul]
    refine integral_mono_on_of_le_Ioo Real.pi_pos.le
      ((hF1.mul hGcont.continuousOn).abs.intervalIntegrable_of_Icc Real.pi_pos.le)
      (hi.const_mul _) fun x hx => ?_
    rw [abs_mul, hder x hx, mul_comm (C / N)]
    exact mul_le_mul_of_nonneg_left (hGbd x (Ioo_subset_Icc_self hx)) (abs_nonneg _)
  change |∫ x in (0 : ℝ)..π, F x * f x| ≤ _
  rw [hIBP, hzero, mul_zero, sub_zero]
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨le_rfl, Real.pi_pos.le⟩)
  have hC₀ : 0 ≤ C := by dsimp [C]; positivity
  have hterm : |F π * G π| ≤ C / N * M := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul (hGbd π ⟨Real.pi_pos.le, le_rfl⟩) (hM π ⟨Real.pi_pos.le, le_rfl⟩)
      (abs_nonneg _) (by positivity)
  calc
    _ ≤ C / N * M + C / N * (∫ x in (0 : ℝ)..π, |deriv F x|) :=
      (abs_sub _ _).trans (add_le_add hterm hI)
    _ = C / N * (M + ∫ x in (0 : ℝ)..π, |deriv F x|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hC₀ (by linarith) hNm)
      (add_nonneg hM₀ (integral_nonneg Real.pi_pos.le fun _ _ => abs_nonneg _))

private theorem mem_liouville_bulk {δ θ : ℝ} (hδ : 0 < δ)
    (hθ : θ ∈ Icc δ (π - δ)) : θ ∈ Ioo 0 π :=
  ⟨hδ.trans_le hθ.1, hθ.2.trans_lt (sub_lt_self _ hδ)⟩

private theorem exists_bulk_phase {a : ℝ} (ha₁ : 1 / 2 < a) (ha₂ : a < 2) :
    ∃ K A : ℝ, π ≤ K ∧ 0 ≤ A ∧ ∀ m : ℕ, 1 ≤ m → ∀ δ : ℝ, K / liouvilleN a m ≤ δ →
      ∃ ψ : ℝ → ℝ, ∀ θ ∈ Icc δ (π - δ),
        ContDiffAt ℝ 2 ψ θ ∧ (liouvilleY a m θ = 0 ↔ cos (ψ θ) = 0) ∧
          liouvilleN a m / 2 ≤ deriv ψ θ ∧
            |deriv ψ θ - liouvilleN a m| ≤ A / (liouvilleN a m * δ ^ 2) := by
  obtain ⟨K, C₄, C₅, hK, hphase⟩ := exists_prueferPhase ha₁ ha₂
  refine ⟨K, max C₄ 0, hK, le_max_right _ _, ?_⟩
  intro m hm δ hδ
  have hN : 0 < liouvilleN a m := by unfold liouvilleN; positivity
  have hπδ : π / liouvilleN a m ≤ δ := (div_le_div_of_nonneg_right hK hN.le).trans hδ
  have hδ₀ : 0 < δ := (div_pos pi_pos hN).trans_le hπδ
  obtain ⟨ψ, hψ⟩ := hphase m hm
  refine ⟨ψ, fun θ hθ => ?_⟩
  have hJ : θ ∈ Icc (π / liouvilleN a m) (π - π / liouvilleN a m) :=
    ⟨hπδ.trans hθ.1, hθ.2.trans (sub_le_sub_left hπδ _)⟩
  have hd : δ ≤ angleDist θ := le_min hθ.1 (by linarith [hθ.2])
  obtain ⟨hs, hy, hy', hb, hp⟩ := hψ θ hJ
  have hR : √(prueferR2 a m θ) ≠ 0 := by
    intro h
    have hy₀ : liouvilleY a m θ = 0 := by simp [hy, h]
    exact deriv_liouvilleY_ne_zero_of_zero (by linarith) hm (mem_liouville_bulk hδ₀ hθ) hy₀
      (by simp [hy', h])
  refine ⟨hs, ?_, (hp (hδ.trans hd)).1, hb.trans ?_⟩
  · simp only [hy, mul_eq_zero, hR, false_or]
  · calc
      _ ≤ max C₄ 0 / (liouvilleN a m * angleDist θ ^ 2) := by
        exact div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ _ := by gcongr

private theorem bulk_phase_mvt {N A δ α β : ℝ} {ψ : ℝ → ℝ}
    (hα : δ ≤ α) (hβ : β ≤ π - δ) (hαβ : α < β)
    (hψ : ∀ θ ∈ Icc δ (π - δ),
      ContDiffAt ℝ 2 ψ θ ∧ N / 2 ≤ deriv ψ θ ∧ |deriv ψ θ - N| ≤ A) :
    ∃ d : ℝ, ψ β - ψ α = d * (β - α) ∧ N / 2 ≤ d ∧ |d - N| ≤ A := by
  have hsub : Icc α β ⊆ Icc δ (π - δ) := Icc_subset_Icc hα hβ
  obtain ⟨θ, hθ, hd⟩ := exists_deriv_eq_slope ψ hαβ
    (fun θ hθ => (hψ θ (hsub hθ)).1.continuousAt.continuousWithinAt)
    (fun θ hθ =>
      ((hψ θ (hsub (Ioo_subset_Icc_self hθ))).1.differentiableAt
        (by norm_num)).differentiableWithinAt)
  exact ⟨deriv ψ θ, ((eq_div_iff (sub_ne_zero.mpr hαβ.ne')).mp hd).symm,
    (hψ θ (hsub (Ioo_subset_Icc_self hθ))).2⟩

/-- `upper_bound.md`, Lemma 3.8(a): consecutive zero angles in `[δ, π - δ]` differ from `π/N`
by at most `(π/N) 2 C₄ (Nδ)^{-2}`. Stated for any two zero angles with no zero angle strictly
between them. -/
theorem abs_arccos_gap_sub_le {a : ℝ} (ha₁ : 1 / 2 < a) (ha₂ : a < 2) :
    ∃ K C : ℝ, π ≤ K ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ δ : ℝ,
      K / liouvilleN a m ≤ δ → δ ≤ π / 4 → ∀ t ∈ jacobiZeros a m, ∀ t' ∈ jacobiZeros a m,
      δ ≤ arccos t → arccos t < arccos t' → arccos t' ≤ π - δ →
      (∀ s ∈ jacobiZeros a m, ¬ (arccos t < arccos s ∧ arccos s < arccos t')) →
      |arccos t' - arccos t - π / liouvilleN a m| ≤
        π / liouvilleN a m * (C / (liouvilleN a m * δ) ^ 2) := by
  obtain ⟨K, A, hK, hA, hphase⟩ := exists_bulk_phase ha₁ ha₂
  refine ⟨K, 2 * A, hK, 1, ?_⟩
  intro m hm δ hδ _ t ht t' ht' htδ htt' ht'δ hconsec
  let N := liouvilleN a m
  have hN : 0 < N := by dsimp [N, liouvilleN]; positivity
  have hδ₀ : 0 < δ := (div_pos (pi_pos.trans_le hK) hN).trans_le hδ
  have ha : -1 < a := by linarith
  obtain ⟨ψ, hψ⟩ := hphase m hm δ hδ
  have hθ : arccos t ∈ Icc δ (π - δ) := ⟨htδ, htt'.le.trans ht'δ⟩
  have hθ' : arccos t' ∈ Icc δ (π - δ) := ⟨htδ.trans htt'.le, ht'δ⟩
  have hy : ∀ u ∈ jacobiZeros a m, arccos u ∈ Icc δ (π - δ) →
      liouvilleY a m (arccos u) = 0 := fun u hu hu' =>
    (liouville_zero_angles ha hm (mem_liouville_bulk hδ₀ hu')).mp
      (Finset.mem_image.mpr ⟨u, hu, rfl⟩)
  obtain ⟨k, hk⟩ := cos_eq_zero_iff.mp ((hψ _ hθ).2.1.mp (hy t ht hθ))
  obtain ⟨l, hl⟩ := cos_eq_zero_iff.mp ((hψ _ hθ').2.1.mp (hy t' ht' hθ'))
  obtain ⟨d, hdiff, hd, he⟩ := bulk_phase_mvt htδ ht'δ htt'
    (fun θ hθ => ⟨(hψ θ hθ).1, (hψ θ hθ).2.2⟩)
  have hd₀ : 0 < d := (half_pos hN).trans_le hd
  have hψlt : ψ (arccos t) < ψ (arccos t') :=
    sub_pos.mp (hdiff ▸ mul_pos hd₀ (sub_pos.mpr htt'))
  have hkl : k < l := by
    by_contra! h
    have h' : (l : ℝ) ≤ k := by exact_mod_cast h
    rw [hk, hl] at hψlt
    nlinarith [mul_nonneg pi_pos.le (sub_nonneg.mpr h')]
  -- An intermediate cosine zero would give another Jacobi zero angle.
  have hlk : l = k + 1 := by
    by_contra h
    have hstep : (k + 1 : ℤ) < l := by omega
    let v : ℝ := (2 * ((k : ℝ) + 1) + 1) * π / 2
    have hvl : ψ (arccos t) < v := by
      dsimp [v]
      rw [hk]
      nlinarith [pi_pos]
    have hvr : v < ψ (arccos t') := by
      have hc : (k : ℝ) + 1 < l := by exact_mod_cast hstep
      dsimp [v]
      rw [hl]
      nlinarith [mul_pos pi_pos (sub_pos.mpr hc)]
    have hsub : Icc (arccos t) (arccos t') ⊆ Icc δ (π - δ) := Icc_subset_Icc htδ ht'δ
    obtain ⟨w, hw, hwv⟩ := intermediate_value_Icc htt'.le
      (fun θ hθ => (hψ θ (hsub hθ)).1.continuousAt.continuousWithinAt) ⟨hvl.le, hvr.le⟩
    have hw' : w ∈ Ioo (arccos t) (arccos t') :=
      ⟨lt_of_le_of_ne hw.1 (by rintro rfl; exact hvl.ne hwv),
        lt_of_le_of_ne hw.2 (by rintro rfl; exact hvr.ne hwv.symm)⟩
    have hcos : cos (ψ w) = 0 := cos_eq_zero_iff.mpr ⟨k + 1, by simpa [v, Int.cast_add] using hwv⟩
    obtain ⟨s, hs, hsθ⟩ := Finset.mem_image.mp
      ((liouville_zero_angles ha hm (mem_liouville_bulk hδ₀ (hsub hw))).mpr
        ((hψ w (hsub hw)).2.1.mpr hcos))
    exact hconsec s hs (hsθ ▸ hw')
  have hπ : ψ (arccos t') - ψ (arccos t) = π := by rw [hl, hk, hlk, Int.cast_add]; push_cast; ring
  have hg : arccos t' - arccos t ≤ 2 * π / N := by
    rw [le_div_iff₀ hN]
    have h := mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr htt'.le)
    rw [hπ] at hdiff
    linarith
  have hcalculate : N * (arccos t' - arccos t - π / N) =
      (N - d) * (arccos t' - arccos t) := by
    rw [hπ] at hdiff
    have hratio : N * (π / N) = π := by field_simp
    rw [mul_sub, hratio]
    linear_combination -hdiff
  have hbound : N * |arccos t' - arccos t - π / N| ≤
      (A / (N * δ ^ 2)) * (2 * π / N) := by
    rw [← abs_of_pos hN, ← abs_mul]
    rw [abs_of_pos hN, hcalculate, abs_mul, abs_sub_comm N d, abs_of_pos (sub_pos.mpr htt')]
    exact mul_le_mul he hg (sub_nonneg.mpr htt'.le) (by positivity)
  calc
    _ ≤ (A / (N * δ ^ 2) * (2 * π / N)) / N := by
      rw [le_div_iff₀ hN, mul_comm]
      exact hbound
    _ = π / N * (2 * A / (N * δ) ^ 2) := by
      field_simp [hN.ne', hδ₀.ne']

/-- `upper_bound.md`, Lemma 3.8(b): every subinterval of `[δ, π - δ]` of length `2π/N` contains a
zero angle. -/
theorem exists_arccos_mem_Icc {a : ℝ} (ha₁ : 1 / 2 < a) (ha₂ : a < 2) :
    ∃ K : ℝ, π ≤ K ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ δ : ℝ,
      K / liouvilleN a m ≤ δ → δ ≤ π / 4 → ∀ α : ℝ, δ ≤ α →
      α + 2 * π / liouvilleN a m ≤ π - δ →
      ∃ t ∈ jacobiZeros a m, arccos t ∈ Icc α (α + 2 * π / liouvilleN a m) := by
  obtain ⟨K, A, hK, _, hphase⟩ := exists_bulk_phase ha₁ ha₂
  refine ⟨K, hK, 1, ?_⟩
  intro m hm δ hδ _ α hα hβ
  let N := liouvilleN a m
  have hN : 0 < N := by dsimp [N, liouvilleN]; positivity
  have hδ₀ : 0 < δ := (div_pos (pi_pos.trans_le hK) hN).trans_le hδ
  let β := α + 2 * π / N
  change β ≤ π - δ at hβ
  have hαβ : α < β := lt_add_of_pos_right _ (by positivity)
  obtain ⟨ψ, hψ⟩ := hphase m hm δ hδ
  obtain ⟨d, hdiff, hd, _⟩ := bulk_phase_mvt hα hβ hαβ
    (fun θ hθ => ⟨(hψ θ hθ).1, (hψ θ hθ).2.2⟩)
  have hπ : ψ α + π ≤ ψ β := by
    have h := mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hαβ.le)
    have he : N / 2 * (β - α) = π := by dsimp [β]; field_simp; ring
    linarith
  let v := (ψ α - π / 2) / π
  let k := ⌈v⌉
  let w := (2 * (k : ℝ) + 1) * π / 2
  have h₁ := (div_le_iff₀ pi_pos).mp (Int.le_ceil v)
  have h₂ : (k : ℝ) * π < (v + 1) * π := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one v) pi_pos
  have hv : v * π = ψ α - π / 2 := div_mul_cancel₀ _ pi_ne_zero
  have hw : w ∈ Icc (ψ α) (ψ β) := by
    constructor
    · change ψ α ≤ (2 * (k : ℝ) + 1) * π / 2
      change ψ α - π / 2 ≤ (k : ℝ) * π at h₁
      linarith
    · change (2 * (k : ℝ) + 1) * π / 2 ≤ ψ β
      linarith
  have hsub : Icc α β ⊆ Icc δ (π - δ) := Icc_subset_Icc hα hβ
  obtain ⟨θ, hθ, hθw⟩ := intermediate_value_Icc hαβ.le
    (fun θ hθ => (hψ θ (hsub hθ)).1.continuousAt.continuousWithinAt) hw
  have hcos : cos (ψ θ) = 0 := cos_eq_zero_iff.mpr ⟨k, hθw⟩
  obtain ⟨t, ht, htθ⟩ := Finset.mem_image.mp
    ((liouville_zero_angles (by linarith) hm (mem_liouville_bulk hδ₀ (hsub hθ))).mpr
      ((hψ θ (hsub hθ)).2.1.mpr hcos))
  exact ⟨t, ht, htθ ▸ hθ⟩

private theorem abs_intervalIntegral_le_of_abs_le {f : ℝ → ℝ} {x y M : ℝ} (hxy : x ≤ y)
    (h : ∀ z ∈ Icc x y, |f z| ≤ M) : |∫ z in x..y, f z| ≤ M * (y - x) := by
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxy)] using
    intervalIntegral.norm_integral_le_of_norm_le_const (f := f) (C := M) (a := x) (b := y)
      (fun z hz => h z (Ioc_subset_Icc_self ((uIoc_of_le hxy) ▸ hz)))

private theorem riemannSum_prefix {T : Finset ℝ} {α β d E M₀ M₁ : ℝ} {Ψ : ℝ → ℝ}
    (hT : ∀ x ∈ T, x ∈ Icc α β) (hleft : ∃ x ∈ T, x - α ≤ 2 * d)
    (hgap : ∀ x ∈ T, ∀ y ∈ T, x < y → (∀ z ∈ T, z ∉ Ioo x y) →
      y - x ≤ 2 * d ∧ |y - x - d| ≤ E)
    (hΨ : ContDiffOn ℝ 1 Ψ (Icc α β))
    (hbound : ∀ x ∈ Icc α β, |Ψ x| ≤ M₀ ∧ |deriv Ψ x| ≤ M₁) :
    ∀ (S : Finset ℝ) (y : ℝ), y ∈ T → (∀ x, x ∈ S ↔ x ∈ T ∧ x < y) →
      |d * ∑ x ∈ S, Ψ x - ∫ z in α..y, Ψ z| ≤
        S.card * E * M₀ + M₁ * (2 * d) * (y - α) + 2 * d * M₀ := by
  classical
  obtain ⟨l, hl, hld⟩ := hleft
  have hαβ := (hT l hl).1.trans (hT l hl).2
  have hM₀ := (abs_nonneg _).trans (hbound α ⟨le_rfl, hαβ⟩).1
  have hM₁ := (abs_nonneg _).trans (hbound α ⟨le_rfl, hαβ⟩).2
  have hd : 0 ≤ 2 * d := (sub_nonneg.mpr (hT l hl).1).trans hld
  have hcont := hΨ.continuousOn
  have hdiff := hΨ.differentiableOn (by norm_num)
  have hint : ∀ x y, α ≤ x → x ≤ y → y ≤ β → IntervalIntegrable Ψ MeasureTheory.volume x y :=
    fun _ _ hx hxy hy => (hcont.mono (Icc_subset_Icc hx hy)).intervalIntegrable_of_Icc hxy
  -- Compare the weighted sample first with the rectangle of width `y - x`.
  have hsample : ∀ x y, α ≤ x → x ≤ y → y ≤ β → y - x ≤ 2 * d → |y - x - d| ≤ E →
      |d * Ψ x - ∫ z in x..y, Ψ z| ≤ E * M₀ + M₁ * (2 * d) * (y - x) := by
    intro x y hx hxy hy hwidth hweight
    have hb : x ∈ Icc α β := ⟨hx, hxy.trans hy⟩
    have hosc : ∀ z ∈ Icc x y, |Ψ x - Ψ z| ≤ M₁ * (2 * d) := by
      intro z hz
      rcases hz.1.eq_or_lt with rfl | hxz
      · simp only [sub_self, abs_zero]
        exact mul_nonneg hM₁ hd
      have hsub : Icc x z ⊆ Icc α β := Icc_subset_Icc hx (hz.2.trans hy)
      obtain ⟨w, hw, havg⟩ := exists_deriv_eq_slope Ψ hxz (hcont.mono hsub)
        (hdiff.mono (Ioo_subset_Icc_self.trans hsub))
      have hprod := (eq_div_iff (sub_ne_zero.mpr hxz.ne')).mp havg
      rw [abs_sub_comm, ← hprod, abs_mul, abs_of_pos (sub_pos.mpr hxz)]
      exact mul_le_mul ((hbound w (hsub (Ioo_subset_Icc_self hw))).2)
        ((sub_le_sub_right hz.2 x).trans hwidth) (sub_nonneg.mpr hxz.le) hM₁
    have hlocal : |(y - x) * Ψ x - ∫ z in x..y, Ψ z| ≤ M₁ * (2 * d) * (y - x) := by
      have hi := abs_intervalIntegral_le_of_abs_le hxy hosc
      rwa [intervalIntegral.integral_sub intervalIntegrable_const (hint x y hx hxy hy),
        intervalIntegral.integral_const, smul_eq_mul] at hi
    calc
      _ = |(d - (y - x)) * Ψ x + ((y - x) * Ψ x - ∫ z in x..y, Ψ z)| := by
        congr 1
        ring
      _ ≤ |(d - (y - x)) * Ψ x| + |(y - x) * Ψ x - ∫ z in x..y, Ψ z| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul, abs_sub_comm d]
        exact add_le_add (mul_le_mul hweight (hbound x hb).1 (abs_nonneg _)
          ((abs_nonneg _).trans hweight))
          hlocal
  -- Split at the predecessor of the terminal node.
  intro S
  induction S using Finset.induction_on_max with
  | empty =>
    intro y hy hS
    have hy₀ : α ≤ y := (hT y hy).1
    have hyl : y ≤ l := by
      by_contra! h
      exact Finset.notMem_empty l ((hS l).2 ⟨hl, h⟩)
    have hi := abs_intervalIntegral_le_of_abs_le hy₀
      (fun z hz => (hbound z (Icc_subset_Icc le_rfl (hT y hy).2 hz)).1)
    simp only [Finset.sum_empty, mul_zero, zero_sub, abs_neg, Finset.card_empty, Nat.cast_zero,
      zero_mul, zero_add]
    calc
      _ ≤ M₀ * (y - α) := hi
      _ ≤ 2 * d * M₀ := by
        rw [mul_comm (2 * d)]
        exact mul_le_mul_of_nonneg_left (by linarith) hM₀
      _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (mul_nonneg hM₁ hd) (sub_nonneg.mpr hy₀))
  | insert x S hxmax ih =>
    intro y hy hS
    have hxS : x ∉ S := fun h => (lt_irrefl x) (hxmax x h)
    obtain ⟨hx, hxy⟩ := (hS x).1 (Finset.mem_insert_self x S)
    have hpreceding : ∀ z, z ∈ S ↔ z ∈ T ∧ z < x := by
      intro z
      constructor
      · intro hz
        exact ⟨((hS z).1 (Finset.mem_insert_of_mem hz)).1, hxmax z hz⟩
      · rintro ⟨hz, hzx⟩
        exact (Finset.mem_insert.mp ((hS z).2 ⟨hz, hzx.trans hxy⟩)).resolve_left hzx.ne
    have hbetween : ∀ z ∈ T, z ∉ Ioo x y := by
      intro z hz hzy
      rcases Finset.mem_insert.mp ((hS z).2 ⟨hz, hzy.2⟩) with heq | hs
      · exact hzy.1.ne heq.symm
      · exact (hxmax z hs).not_ge hzy.1.le
    obtain ⟨hwidth, hweight⟩ := hgap x hx y hy hxy hbetween
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint α x le_rfl (hT x hx).1 (hT x hx).2) (hint x y (hT x hx).1 hxy.le (hT y hy).2)
    rw [Finset.sum_insert hxS, ← hsplit]
    calc
      _ = |(d * ∑ z ∈ S, Ψ z - ∫ z in α..x, Ψ z) +
          (d * Ψ x - ∫ z in x..y, Ψ z)| := by
        congr 1
        ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ (S.card * E * M₀ + M₁ * (2 * d) * (x - α) + 2 * d * M₀) +
          (E * M₀ + M₁ * (2 * d) * (y - x)) :=
        add_le_add (ih x hx hpreceding) (hsample x y (hT x hx).1 hxy.le (hT y hy).2 hwidth hweight)
      _ = _ := by rw [Finset.card_insert_of_notMem hxS, Nat.cast_add, Nat.cast_one]; ring

/-- `upper_bound.md`, Lemma 3.8(c): the Riemann sum over the zero angles in `[δ, π - δ]`,
`|(π/N) ∑ Ψ(θ_j) - ∫_δ^{π-δ} Ψ| ≤ C(M₀((Nδ)^{-2} + N⁻¹) + M₁ N⁻¹)` for `C¹` functions `Ψ`
with `|Ψ| ≤ M₀` and `|Ψ'| ≤ M₁`. -/
theorem abs_riemannSum_sub_integral_le {a : ℝ} (ha₁ : 1 / 2 < a) (ha₂ : a < 2) :
    ∃ K C : ℝ, π ≤ K ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ (δ M₀ M₁ : ℝ) (Ψ : ℝ → ℝ),
      K / liouvilleN a m ≤ δ → δ ≤ π / 4 → ContDiffOn ℝ 1 Ψ (Icc δ (π - δ)) →
      (∀ θ ∈ Icc δ (π - δ), |Ψ θ| ≤ M₀ ∧ |deriv Ψ θ| ≤ M₁) →
      |π / liouvilleN a m * ∑ t ∈ (jacobiZeros a m).filter (fun t => arccos t ∈ Icc δ (π - δ)),
          Ψ (arccos t) - ∫ θ in δ..(π - δ), Ψ θ| ≤
        C * (M₀ * ((liouvilleN a m * δ)⁻¹ ^ 2 + (liouvilleN a m)⁻¹) +
          M₁ * (liouvilleN a m)⁻¹) := by
  classical
  obtain ⟨K₁, A, hK₁, m₁, hspacing⟩ := abs_arccos_gap_sub_le ha₁ ha₂
  obtain ⟨K₂, hK₂, m₂, hcoverage⟩ := exists_arccos_mem_Icc ha₁ ha₂
  let B := max A 0
  let C := π * (B + 5 + 2 * π)
  refine ⟨max K₁ K₂, C, hK₁.trans (le_max_left _ _), max m₁ m₂, ?_⟩
  intro m hm δ M₀ M₁ Ψ hδ hδmax hΨ hbound
  let N := liouvilleN a m
  let d := π / N
  let β := π - δ
  let E := d * (B / (N * δ) ^ 2)
  have hN : 0 < N := by dsimp [N, liouvilleN]; positivity
  have hd : 0 < d := div_pos pi_pos hN
  have hδ₁ : K₁ / N ≤ δ := (div_le_div_of_nonneg_right (le_max_left _ _) hN.le).trans hδ
  have hδ₂ : K₂ / N ≤ δ := (div_le_div_of_nonneg_right (le_max_right _ _) hN.le).trans hδ
  have hdδ : d ≤ δ := (div_le_div_of_nonneg_right hK₁ hN.le).trans hδ₁
  have hδβ : δ + 2 * d ≤ β := by dsimp [β]; linarith
  have hM₀ := (abs_nonneg _).trans (hbound δ ⟨le_rfl, by linarith⟩).1
  have hM₁ := (abs_nonneg _).trans (hbound δ ⟨le_rfl, by linarith⟩).2
  have hB : 0 ≤ B := le_max_right _ _
  have hE : 0 ≤ E := by positivity
  let Z := (jacobiZeros a m).filter (fun t => arccos t ∈ Icc δ β)
  let T := Z.image arccos
  have hT : ∀ x ∈ T, x ∈ Icc δ β := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp ht).2
  have hgrid : ∀ x, δ ≤ x → x + 2 * d ≤ β → ∃ z ∈ T, z ∈ Icc x (x + 2 * d) := by
    intro x hx hy
    have he : 2 * π / N = 2 * d := mul_div_assoc _ _ _
    obtain ⟨t, ht, ht'⟩ := hcoverage m ((le_max_right _ _).trans hm) δ hδ₂ hδmax x hx (he ▸ hy)
    rw [he] at ht'
    exact ⟨arccos t, Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr
      ⟨ht, Icc_subset_Icc hx hy ht'⟩, rfl⟩, ht'⟩
  have hgap : ∀ x ∈ T, ∀ y ∈ T, x < y → (∀ z ∈ T, z ∉ Ioo x y) →
      y - x ≤ 2 * d ∧ |y - x - d| ≤ E := by
    intro x hx y hy hxy hsep
    constructor
    · by_contra! h
      let v := (x + y - 2 * d) / 2
      have hxv : x < v := by dsimp [v]; linarith
      have hvy : v + 2 * d < y := by dsimp [v]; linarith
      obtain ⟨z, hz, hz'⟩ := hgrid v ((hT x hx).1.trans hxv.le) (hvy.le.trans (hT y hy).2)
      exact hsep z hz ⟨hxv.trans_le hz'.1, hz'.2.trans_lt hvy⟩
    · have hxδ := (hT x hx).1
      have hyβ := (hT y hy).2
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨t', ht', rfl⟩ := Finset.mem_image.mp hy
      refine (hspacing m ((le_max_left _ _).trans hm) δ hδ₁ hδmax
        t (Finset.mem_filter.mp ht).1 t' (Finset.mem_filter.mp ht').1 hxδ hxy hyβ ?_).trans ?_
      · intro s hs hs'
        apply hsep (arccos s) _ hs'
        exact Finset.mem_image.mpr
          ⟨s, Finset.mem_filter.mpr ⟨hs, ⟨hxδ.trans hs'.1.le, hs'.2.le.trans hyβ⟩⟩, rfl⟩
      · exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (le_max_left _ _)
          (sq_nonneg _)) hd.le
  -- Coverage bounds both endpoint intervals and guarantees a last node.
  obtain ⟨l, hl, hl'⟩ := hgrid δ le_rfl hδβ
  obtain ⟨r, hr, hr'⟩ := hgrid (β - 2 * d) (by linarith) (by linarith)
  let b := T.max' ⟨l, hl⟩
  have hb : b ∈ T := Finset.max'_mem _ _
  let S := T.erase b
  have hS : ∀ z, z ∈ S ↔ z ∈ T ∧ z < b := fun z => by
    rw [Finset.mem_erase]
    exact ⟨fun ⟨hne, hz⟩ => ⟨hz, lt_of_le_of_ne (Finset.le_max' _ _ hz) hne⟩,
      fun ⟨hz, hlt⟩ => ⟨hlt.ne, hz⟩⟩
  have hprefix := riemannSum_prefix hT ⟨l, hl, by linarith [hl'.2]⟩ hgap hΨ hbound S b hb hS
  have hright : |∫ z in b..β, Ψ z| ≤ 2 * d * M₀ := by
    have hi := abs_intervalIntegral_le_of_abs_le (hT b hb).2
      (fun z hz => (hbound z (Icc_subset_Icc (hT b hb).1 le_rfl hz)).1)
    rw [mul_comm (2 * d)]
    exact hi.trans (mul_le_mul_of_nonneg_left (by linarith [hr'.1, Finset.le_max' T r hr]) hM₀)
  have hlast : |d * Ψ b| ≤ d * M₀ := by
    rw [abs_mul, abs_of_pos hd]
    exact mul_le_mul_of_nonneg_left (hbound b (hT b hb)).1 hd.le
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    ((hΨ.continuousOn.mono (Icc_subset_Icc le_rfl (hT b hb).2)).intervalIntegrable_of_Icc
      (hT b hb).1)
    ((hΨ.continuousOn.mono (Icc_subset_Icc (hT b hb).1 le_rfl)).intervalIntegrable_of_Icc
      (hT b hb).2)
  have hcast : (S.card : ℝ) ≤ N := by
    have hs : S.card ≤ m := calc
      _ ≤ T.card := Finset.card_le_card (Finset.erase_subset _ _)
      _ ≤ Z.card := Finset.card_image_le
      _ ≤ (jacobiZeros a m).card := Finset.card_filter_le _ _
      _ = m := by
        obtain ⟨hnd, hc, _⟩ := jacobi_roots a m (by linarith)
        rw [jacobiZeros, Multiset.toFinset_card_of_nodup hnd, hc]
    exact (Nat.cast_le.mpr hs).trans (by dsimp [N, liouvilleN]; linarith)
  have hangle : Set.InjOn arccos (↑Z : Set ℝ) := by
    apply arccos_injOn.mono
    intro t ht
    exact Ioo_subset_Icc_self ((liouville_root_spec (by linarith) (Finset.mem_filter.mp ht).1).1)
  have hsum : ∑ t ∈ Z, Ψ (arccos t) = ∑ z ∈ T, Ψ z := (Finset.sum_image hangle).symm
  change |d * ∑ t ∈ Z, Ψ (arccos t) - ∫ z in δ..β, Ψ z| ≤
    C * (M₀ * ((N * δ)⁻¹ ^ 2 + N⁻¹) + M₁ * N⁻¹)
  rw [hsum, ← Finset.insert_erase hb, Finset.sum_insert (Finset.notMem_erase _ _), ← hsplit]
  change |d * (Ψ b + ∑ z ∈ S, Ψ z) - ((∫ z in δ..b, Ψ z) + ∫ z in b..β, Ψ z)| ≤ _
  calc
    _ = |(d * ∑ z ∈ S, Ψ z - ∫ z in δ..b, Ψ z) + d * Ψ b - ∫ z in b..β, Ψ z| := by
      congr 1
      ring
    _ ≤ (|d * ∑ z ∈ S, Ψ z - ∫ z in δ..b, Ψ z| + |d * Ψ b|) + |∫ z in b..β, Ψ z| :=
      (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (S.card * E * M₀ + M₁ * (2 * d) * (b - δ) + 2 * d * M₀) + d * M₀ + 2 * d * M₀ :=
      add_le_add (add_le_add hprefix hlast) hright
    _ ≤ (N * E * M₀ + M₁ * (2 * d) * π + 2 * d * M₀) + d * M₀ + 2 * d * M₀ := by
      gcongr
      linarith [(hT b hb).2, hdδ, hd]
    _ = (π * B) * (M₀ * (N * δ)⁻¹ ^ 2) + (5 * π) * (M₀ * N⁻¹) +
        (2 * π ^ 2) * (M₁ * N⁻¹) := by
      have hNd : N * d = π := by dsimp [d]; field_simp
      dsimp [E]
      rw [← mul_assoc N, hNd, div_eq_mul_inv, ← inv_pow]
      rw [show d = π * N⁻¹ from div_eq_mul_inv _ _]
      ring
    _ ≤ C * (M₀ * (N * δ)⁻¹ ^ 2) + C * (M₀ * N⁻¹) + C * (M₁ * N⁻¹) := by
      have hC₁ : π * B ≤ C := mul_le_mul_of_nonneg_left (by linarith [pi_pos]) pi_pos.le
      have hC₂ : 5 * π ≤ C := by
        rw [mul_comm 5]
        exact mul_le_mul_of_nonneg_left (by linarith [pi_pos]) pi_pos.le
      have hC₃ : 2 * π ^ 2 ≤ C := by
        rw [show 2 * π ^ 2 = π * (2 * π) by ring]
        exact mul_le_mul_of_nonneg_left (by linarith) pi_pos.le
      gcongr
    _ = _ := by ring

end Erdos1131
