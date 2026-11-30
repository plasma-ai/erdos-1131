module

public import Erdos1131.Basic
public import Erdos1131.HermiteFejer
public import Erdos1131.Jacobi.Quadrature

/-!
# The Jacobi–Lobatto node set and the exact identity for `2 - I` (upper bound, §2)

For a parameter `a` and `m ≥ 1`, the Jacobi–Lobatto node set `T_n(a)`, `n = m + 2`, consists of
`±1` and the `m` zeros `t_j` of `P = P_m^{(a,a)}`. Its node polynomial is a multiple of
`w = (1 - X²) P`. Write `E(t) = w''(t)/w'(t)`, `v(t) = 1/w'(t)²`,

    H_r(t) = ∫_{-1}^{1} u(x)^r P(x)² / (t - x) dx,   V_m = ∫_{-1}^{1} u(x) P(x)² dx,

with `u(x) = 1 - x²`, and `D_m = 2 - I_n(a)`. Fejér's identity and the Jacobi differential equation
give (`upper_bound.md`, Lemma 2.2, (2.1))

    D_m = 2 E(1) v(1) V_m + 2(a - 1) ∑_j t_j v(t_j) / u(t_j) · H_2(t_j),

and orthogonality removes the apparent pole of `H_2` at the nodes (Lemma 2.5):
`H_2(t_j) = ∫ u^a P² L_{2-a}(t_j, ·)` with the divided difference `L_k(t, x)`.
-/

@[expose] public section

open Finset Polynomial Real

namespace Erdos1131

/-- The Jacobi–Lobatto nodes `±1, t_1, …, t_m` of `P_m^{(a,a)}`, listed in increasing order. The
`else` branch is never used for `a > -1`, where the node set has `m + 2` elements. -/
noncomputable def lobattoNodes (a : ℝ) (m : ℕ) : Fin (m + 2) → ℝ := fun k =>
  if h : (jacobiLobattoNodes a m).card = m + 2 then
    (jacobiLobattoNodes a m).orderEmbOfFin h k
  else 0

/-- The polynomial `w = (1 - X²) P_m^{(a,a)}`, a constant multiple of the node polynomial of the
Jacobi–Lobatto nodes. -/
noncomputable def lobattoPoly (a : ℝ) (m : ℕ) : ℝ[X] :=
  (1 - X ^ 2) * jacobi a m

/-- `E(t) = w''(t) / w'(t)` for `w = (1 - X²) P_m^{(a,a)}`. -/
noncomputable def lobattoE (a : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  (lobattoPoly a m).derivative.derivative.eval t / (lobattoPoly a m).derivative.eval t

/-- `v(t) = 1 / w'(t)²` for `w = (1 - X²) P_m^{(a,a)}`. -/
noncomputable def lobattoV (a : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  ((lobattoPoly a m).derivative.eval t ^ 2)⁻¹

/-- `H_r(t) = ∫_{-1}^{1} u(x)^r P(x)² / (t - x) dx` with `P = P_m^{(a,a)}`. At a zero of `P` and at
`t = ±1` the integrand is a polynomial off the point `x = t`. -/
noncomputable def jacobiCauchy (a : ℝ) (m r : ℕ) (t : ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ r * (jacobi a m).eval x ^ 2 / (t - x)

/-- `V_m = ∫_{-1}^{1} u(x) P(x)² dx` with `P = P_m^{(a,a)}`. -/
noncomputable def jacobiV (a : ℝ) (m : ℕ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) * (jacobi a m).eval x ^ 2

/-- The defect `D_m = 2 - I_n(a)` of the Jacobi–Lobatto nodes, `n = m + 2`. -/
noncomputable def jacobiDefect (a : ℝ) (m : ℕ) : ℝ :=
  2 - lagrangeIntegral (lobattoNodes a m)

/-- The zeros `t_1, …, t_m` of `P_m^{(a,a)}`, as a finite set. -/
noncomputable def jacobiZeros (a : ℝ) (m : ℕ) : Finset ℝ :=
  (jacobi a m).roots.toFinset

/-- The divided difference `L_k(t, x) = (u(x)^k - u(t)^k) / (t - x)`, `u(y) = 1 - y²`, with its
removable value `-d/dt u(t)^k` at `x = t`. -/
noncomputable def divDiff (k t x : ℝ) : ℝ :=
  -dslope (fun y : ℝ => (1 - y ^ 2) ^ k) t x

/-- The term `σ(t) = 2(a - 1) t v(t) / u(t) · H_2(t)` of the interior node `t` in (2.1). -/
noncomputable def interiorTerm (a : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  2 * (a - 1) * t * lobattoV a m t / (1 - t ^ 2) * jacobiCauchy a m 2 t

/-! ### Helper facts about `P` and `w` -/

/-- For `a > -1`, `lobattoNodes a m` is the sorted enumeration of the Jacobi–Lobatto nodes. -/
private theorem lobattoNodes_eq {a : ℝ} (ha : -1 < a) (m : ℕ) :
    lobattoNodes a m =
      fun k => (jacobiLobattoNodes a m).orderEmbOfFin (card_jacobiLobattoNodes a m ha) k := by
  funext k
  rw [lobattoNodes, dite_eq_left (card_jacobiLobattoNodes a m ha)]

/-- `w'(x) = u(x) P'(x) - 2 x P(x)`. -/
private theorem eval_derivative_lobattoPoly (a : ℝ) (m : ℕ) (x : ℝ) :
    (lobattoPoly a m).derivative.eval x =
      (1 - x ^ 2) * (jacobi a m).derivative.eval x - 2 * x * (jacobi a m).eval x := by
  simp [lobattoPoly, derivative_mul]
  ring

/-- `w''(x) = u(x) P''(x) - 4 x P'(x) - 2 P(x)`. -/
private theorem eval_derivative_derivative_lobattoPoly (a : ℝ) (m : ℕ) (x : ℝ) :
    (lobattoPoly a m).derivative.derivative.eval x =
      (1 - x ^ 2) * (jacobi a m).derivative.derivative.eval x -
        4 * x * (jacobi a m).derivative.eval x - 2 * (jacobi a m).eval x := by
  simp [lobattoPoly, derivative_mul]
  ring

/-- The Jacobi differential equation `u P'' - 2(a + 1) x P' + λ P = 0`, evaluated at `x`. -/
private theorem jacobi_differential_eq_eval (a : ℝ) (m : ℕ) (x : ℝ) :
    (1 - x ^ 2) * (jacobi a m).derivative.derivative.eval x -
        2 * (a + 1) * x * (jacobi a m).derivative.eval x +
      m * (m + 2 * a + 1) * (jacobi a m).eval x = 0 := by
  have h := congrArg (eval x) (jacobi_differential_eq a m)
  simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow, eval_one, eval_zero] at h
  linear_combination h

/-- `P(-x)² = P(x)²`. -/
private theorem jacobi_eval_neg_sq (a : ℝ) (m : ℕ) (x : ℝ) :
    (jacobi a m).eval (-x) ^ 2 = (jacobi a m).eval x ^ 2 := by
  rw [jacobi_eval_neg, mul_pow, ← pow_mul, mul_comm m, pow_mul, neg_one_sq, one_pow, one_mul]

/-- `∫ x u(x) P(x)² = 0`, since the integrand is odd. -/
private theorem integral_mul_jacobi_sq_odd (a : ℝ) (m : ℕ) :
    (∫ x in (-1 : ℝ)..1, x * (1 - x ^ 2) * (jacobi a m).eval x ^ 2) = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
    (fun x => x * (1 - x ^ 2) * (jacobi a m).eval x ^ 2)
  simp only [neg_neg, jacobi_eval_neg_sq, neg_mul, neg_sq, intervalIntegral.integral_neg] at h
  linarith

/-- An interior node is a simple zero: `P'(t) ≠ 0`. -/
private theorem jacobi_derivative_eval_ne_zero {a : ℝ} (ha : -1 < a) {m : ℕ} {t : ℝ}
    (ht : t ∈ jacobiZeros a m) : (jacobi a m).derivative.eval t ≠ 0 := by
  intro h0
  have hP := jacobi_ne_zero a m ha
  have hroot : (jacobi a m).IsRoot t := (mem_roots hP).1 (Multiset.mem_toFinset.1 ht)
  have h1 := (one_lt_rootMultiplicity_iff_isRoot hP).2 ⟨hroot, h0⟩
  have h2 := Multiset.nodup_iff_count_le_one.1 (jacobi_roots a m ha).1 t
  rw [count_roots] at h2
  omega

/-! ### The node set -/

/-- For `a > -1`, the Jacobi–Lobatto nodes form a node set of size `m + 2`. -/
theorem lobattoNodes_mem_nodeSets {a : ℝ} (ha : -1 < a) (m : ℕ) :
    lobattoNodes a m ∈ nodeSets (m + 2) := by
  rw [lobattoNodes_eq ha]
  refine ⟨fun i j h => ((jacobiLobattoNodes a m).orderEmbOfFin _).injective h, fun k => ?_⟩
  dsimp only
  rcases (mem_jacobiLobattoNodes a m _).1 (Finset.orderEmbOfFin_mem _ _ k) with h | h | h
  · rw [h]
    norm_num
  · rw [h]
    norm_num
  · exact Set.Ioo_subset_Icc_self ((jacobi_roots a m ha).2.2 _ h)

/-- For `a > -1`, the values of `lobattoNodes a m` are exactly the Jacobi–Lobatto nodes. -/
theorem range_lobattoNodes {a : ℝ} (ha : -1 < a) (m : ℕ) :
    Set.range (lobattoNodes a m) = ↑(jacobiLobattoNodes a m) := by
  rw [lobattoNodes_eq ha]
  exact Finset.range_orderEmbOfFin _ _

/-! ### Fejér's identity at the Jacobi–Lobatto nodes -/

/-- `w = -k_m · ∏_{t ∈ T} (X - t)`: the polynomial `w` is a nonzero constant multiple of the node
polynomial of the Jacobi–Lobatto nodes. -/
private theorem lobattoPoly_eq_C_mul_nodal {a : ℝ} (ha : -1 < a) (m : ℕ) :
    ∃ c : ℝ, c ≠ 0 ∧
      lobattoPoly a m = C c * Lagrange.nodal Finset.univ (lobattoNodes a m) := by
  set P := jacobi a m
  have hP : P ≠ 0 := jacobi_ne_zero a m ha
  obtain ⟨hnd, hc, hr⟩ := jacobi_roots a m ha
  refine ⟨-P.leadingCoeff, neg_ne_zero.2 (leadingCoeff_ne_zero.2 hP), ?_⟩
  -- the node polynomial is `(X + 1) (X - 1) ∏_j (X - t_j)`
  have himage : Finset.univ.image (lobattoNodes a m) = jacobiLobattoNodes a m :=
    Finset.coe_injective (by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, range_lobattoNodes ha])
  have hs1 : (1 : ℝ) ∉ P.roots.toFinset := fun h => (hr 1 (Multiset.mem_toFinset.1 h)).2.false
  have hsm1 : (-1 : ℝ) ∉ insert (1 : ℝ) P.roots.toFinset := by
    intro h
    rcases Finset.mem_insert.1 h with h | h
    · norm_num at h
    · exact (hr (-1) (Multiset.mem_toFinset.1 h)).1.false
  have hnodal : Lagrange.nodal Finset.univ (lobattoNodes a m) =
      (X - C (-1)) * ((X - C 1) * (P.roots.map fun r => X - C r).prod) := by
    rw [Lagrange.nodal, ← Finset.prod_image (f := fun t => X - C t) fun i _ j _ h =>
        (lobattoNodes_mem_nodeSets ha m).1 h, himage]
    change ∏ t ∈ insert (-1 : ℝ) (insert 1 P.roots.toFinset), (X - C t) = _
    rw [Finset.prod_insert hsm1, Finset.prod_insert hs1, Finset.prod_eq_multiset_prod,
      Multiset.toFinset_val, Multiset.dedup_eq_self.2 hnd]
  have hPprod := C_leadingCoeff_mul_prod_multiset_X_sub_C (hc.trans (natDegree_jacobi a m ha).symm)
  rw [hnodal, lobattoPoly, ← hPprod]
  simp only [map_neg, map_one]
  ring

/-- Fejér's identity (`upper_bound.md`, Lemma 2.1) at the Jacobi–Lobatto nodes, written with
`w = (1 - X²) P`: `D_m = ∑_{t ∈ T} E(t) v(t) ∫ w(x)² / (t - x) dx`. The node polynomial is
`-w / k_m`, and `E`, `v · w²` do not depend on that constant. -/
theorem jacobiDefect_eq_sum {a : ℝ} (ha : -1 < a) (m : ℕ) :
    jacobiDefect a m = ∑ t ∈ jacobiLobattoNodes a m, lobattoE a m t * lobattoV a m t *
      ∫ x in (-1 : ℝ)..1, (lobattoPoly a m).eval x ^ 2 / (t - x) := by
  set x := lobattoNodes a m
  have hx : Function.Injective x := (lobattoNodes_mem_nodeSets ha m).1
  obtain ⟨c, hc, hw⟩ := lobattoPoly_eq_C_mul_nodal ha m
  have himage : Finset.univ.image x = jacobiLobattoNodes a m :=
    Finset.coe_injective (by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, range_lobattoNodes ha])
  rw [jacobiDefect, two_sub_lagrangeIntegral (by omega) hx, ← himage,
    Finset.sum_image fun i _ j _ h => hx h]
  refine Finset.sum_congr rfl fun k _ => ?_
  -- `N = (X - x_k) g` and `l_k = g / g(x_k)`, with `g` the node polynomial of the other nodes
  set g := Lagrange.nodal (Finset.univ.erase k) x
  have hN : Lagrange.nodal Finset.univ x = (X - C (x k)) * g :=
    Lagrange.nodal_eq_mul_nodal_erase (Finset.mem_univ k)
  have hl : Lagrange.basis Finset.univ x k = C (g.eval (x k))⁻¹ * g := by
    rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div (Finset.mem_univ k),
      ← Lagrange.nodal_erase_eq_nodal_div (Finset.mem_univ k),
      Lagrange.nodalWeight_eq_eval_nodal_erase_inv]
  have hg : g.eval (x k) ≠ 0 :=
    Lagrange.eval_nodal_not_at_node fun j hj => hx.ne (Finset.mem_erase.1 hj).1.symm
  have hE : fejerE x k = lobattoE a m (x k) := by
    rw [fejerE, lobattoE, hw]
    simp only [derivative_C_mul, eval_mul, eval_C]
    rw [mul_div_mul_left _ _ hc]
  have hM : fejerMoment x k = lobattoV a m (x k) *
      ∫ y in (-1 : ℝ)..1, (lobattoPoly a m).eval y ^ 2 / (x k - y) := by
    rw [fejerMoment, ← intervalIntegral.integral_const_mul]
    congr 1
    funext y
    rw [lobattoV, hw, hl, hN]
    simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, eval_mul, eval_add,
      eval_sub, eval_X, eval_C, eval_zero, sub_self, sub_zero, zero_mul, one_mul, add_zero]
    by_cases hy : y = x k
    · rw [hy]
      simp
    · have hy' : x k - y ≠ 0 := sub_ne_zero.2 (Ne.symm hy)
      field_simp
      ring
  rw [hE, hM, mul_assoc]

/-- Node data at an interior node (`upper_bound.md`, Lemma 2.2(1)): at a zero `t` of `P`,
`w'(t) = u(t) P'(t)` and `E(t) = 2(a - 1) t / u(t)`. -/
theorem lobattoPoly_derivative_at_zero {a : ℝ} (ha : -1 < a) {m : ℕ} {t : ℝ}
    (ht : t ∈ jacobiZeros a m) :
    (lobattoPoly a m).derivative.eval t = (1 - t ^ 2) * (jacobi a m).derivative.eval t ∧
      lobattoE a m t = 2 * (a - 1) * t / (1 - t ^ 2) := by
  have hP := jacobi_ne_zero a m ha
  have hroot : (jacobi a m).eval t = 0 := (mem_roots hP).1 (Multiset.mem_toFinset.1 ht)
  have htI := (jacobi_roots a m ha).2.2 t (Multiset.mem_toFinset.1 ht)
  have hu : 1 - t ^ 2 ≠ 0 := by nlinarith [htI.1, htI.2]
  have hd := jacobi_derivative_eval_ne_zero ha ht
  have hode := jacobi_differential_eq_eval a m t
  rw [hroot] at hode
  have hw1 :
      (lobattoPoly a m).derivative.eval t = (1 - t ^ 2) * (jacobi a m).derivative.eval t := by
    rw [eval_derivative_lobattoPoly, hroot]
    ring
  refine ⟨hw1, ?_⟩
  rw [lobattoE, hw1, eval_derivative_derivative_lobattoPoly, hroot,
    div_eq_div_iff (mul_ne_zero hu hd) hu]
  linear_combination (1 - t ^ 2) * hode

/-- Node data at the endpoints (`upper_bound.md`, Lemma 2.2(2)): `v(±1) = 1 / (4 P(1)²)`,
`E(±1) = ±(1 + λ/(a + 1))` with `λ = m(m + 2a + 1)`, and
`∫ w² / (±1 - x) = ±V_m`. -/
theorem lobatto_endpoint_data {a : ℝ} (ha : -1 < a) (m : ℕ) :
    lobattoV a m 1 = (4 * (jacobi a m).eval 1 ^ 2)⁻¹ ∧
      lobattoV a m (-1) = (4 * (jacobi a m).eval 1 ^ 2)⁻¹ ∧
      lobattoE a m 1 = 1 + m * (m + 2 * a + 1) / (a + 1) ∧
      lobattoE a m (-1) = -(1 + m * (m + 2 * a + 1) / (a + 1)) ∧
      (∫ x in (-1 : ℝ)..1, (lobattoPoly a m).eval x ^ 2 / (1 - x)) = jacobiV a m ∧
      (∫ x in (-1 : ℝ)..1, (lobattoPoly a m).eval x ^ 2 / (-1 - x)) = -jacobiV a m := by
  have hP := jacobi_ne_zero a m ha
  -- `P(±1) ≠ 0`, since the zeros of `P` lie in `(-1, 1)`
  have hne (y : ℝ) (hy : y ∉ Set.Ioo (-1 : ℝ) 1) : (jacobi a m).eval y ≠ 0 := fun h =>
    hy ((jacobi_roots a m ha).2.2 y ((mem_roots hP).2 h))
  have h1 := hne 1 (by simp)
  have hm1 := hne (-1) (by simp)
  have ha1 : a + 1 ≠ 0 := by linarith
  have hode1 := jacobi_differential_eq_eval a m 1
  have hodem1 := jacobi_differential_eq_eval a m (-1)
  -- the integrals, from `w² / (±1 - x) = ±(u P² ± x u P²)`
  have hint (f : ℝ → ℝ) (ε : ℝ) (hf : ∀ x, f x = (1 - x ^ 2) * (jacobi a m).eval x ^ 2 +
      ε * (x * (1 - x ^ 2) * (jacobi a m).eval x ^ 2)) :
      (∫ x in (-1 : ℝ)..1, f x) = jacobiV a m := by
    rw [intervalIntegral.integral_congr fun x _ => hf x, intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      integral_mul_jacobi_sq_odd, mul_zero, add_zero, jacobiV]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [lobattoV, eval_derivative_lobattoPoly]
    congr 1
    ring
  · rw [lobattoV, eval_derivative_lobattoPoly, ← jacobi_eval_neg_sq a m 1]
    congr 1
    ring
  · rw [lobattoE, eval_derivative_lobattoPoly, eval_derivative_derivative_lobattoPoly]
    field_simp
    linear_combination 2 * hode1
  · rw [lobattoE, eval_derivative_lobattoPoly, eval_derivative_derivative_lobattoPoly]
    field_simp
    linear_combination 2 * hodem1
  · refine hint _ 1 fun x => ?_
    simp only [lobattoPoly, eval_mul, eval_sub, eval_one, eval_pow, eval_X]
    by_cases hx : x = 1
    · rw [hx]
      norm_num
    · have hx' : 1 - x ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
      field_simp
      ring
  · rw [← neg_neg (∫ x in (-1 : ℝ)..1, _), ← intervalIntegral.integral_neg]
    congr 1
    refine hint _ (-1) fun x => ?_
    simp only [lobattoPoly, eval_mul, eval_sub, eval_one, eval_pow, eval_X]
    by_cases hx : x = -1
    · rw [hx]
      norm_num
    · have hx' : -1 - x ≠ 0 := by
        intro h
        exact hx (by linarith)
      field_simp
      ring

/-- The exact formula (2.1) of `upper_bound.md`, Lemma 2.2:
`D_m = 2 E(1) v(1) V_m + ∑_j 2(a - 1) t_j v(t_j) / u(t_j) · H_2(t_j)`. -/
theorem jacobiDefect_eq {a : ℝ} (ha : -1 < a) (m : ℕ) :
    jacobiDefect a m = 2 * lobattoE a m 1 * lobattoV a m 1 * jacobiV a m +
      ∑ t ∈ jacobiZeros a m, interiorTerm a m t := by
  obtain ⟨-, hr⟩ := (jacobi_roots a m ha).2
  obtain ⟨hv1, hvm1, hE1, hEm1, hI1, hIm1⟩ := lobatto_endpoint_data ha m
  have hs1 : (1 : ℝ) ∉ jacobiZeros a m := fun h => (hr 1 (Multiset.mem_toFinset.1 h)).2.false
  have hsm1 : (-1 : ℝ) ∉ insert (1 : ℝ) (jacobiZeros a m) := by
    intro h
    rcases Finset.mem_insert.1 h with h | h
    · norm_num at h
    · exact (hr (-1) (Multiset.mem_toFinset.1 h)).1.false
  have hint : ∀ t ∈ jacobiZeros a m, lobattoE a m t * lobattoV a m t *
      (∫ x in (-1 : ℝ)..1, (lobattoPoly a m).eval x ^ 2 / (t - x)) = interiorTerm a m t := by
    intro t ht
    rw [(lobattoPoly_derivative_at_zero ha ht).2, interiorTerm, jacobiCauchy]
    simp only [lobattoPoly, eval_mul, eval_sub, eval_one, eval_pow, eval_X, mul_pow]
    ring
  rw [jacobiDefect_eq_sum ha]
  change ∑ t ∈ insert (-1 : ℝ) (insert 1 (jacobiZeros a m)), _ = _
  rw [Finset.sum_insert hsm1, Finset.sum_insert hs1, Finset.sum_congr rfl hint, hIm1, hI1, hvm1,
    hEm1, ← hv1, ← hE1]
  ring

/-- Removal of the apparent pole at the nodes (`upper_bound.md`, Lemma 2.5, `r = 2`): at a zero
`t` of `P`, `H_2(t) = ∫_{-1}^{1} u(x)^a P(x)² L_{2-a}(t, x) dx`, by orthogonality of `P` against
the polynomial `P(x)/(t - x)`. -/
theorem jacobiCauchy_two_eq {a : ℝ} (ha : -1 < a) (_ha₂ : a < 2) {m : ℕ} {t : ℝ}
    (ht : t ∈ jacobiZeros a m) :
    jacobiCauchy a m 2 t =
      ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ a * (jacobi a m).eval x ^ 2 * divDiff (2 - a) t x := by
  set P := jacobi a m
  have hP : P ≠ 0 := jacobi_ne_zero a m ha
  have hroot : P.IsRoot t := (mem_roots hP).1 (Multiset.mem_toFinset.1 ht)
  -- `P = (X - t) q`, with `q` of degree `m - 1`
  set q := P /ₘ (X - C t)
  have hPq : (X - C t) * q = P := mul_divByMonic_eq_iff_isRoot.2 hroot
  have hq0 : q ≠ 0 := by
    rintro h
    rw [h, mul_zero] at hPq
    exact hP hPq.symm
  have hdeg : (X - C t).natDegree + q.natDegree = m := by
    rw [← natDegree_mul (X_sub_C_ne_zero t) hq0, hPq, natDegree_jacobi a m ha]
  rw [natDegree_X_sub_C] at hdeg
  have hqdeg : q.degree < m := by
    rw [degree_eq_natDegree hq0]
    exact_mod_cast (by omega : q.natDegree < m)
  -- `P(x)² / (t - x) = -P(x) q(x)`, including at `x = t`
  have hsq (x : ℝ) : P.eval x ^ 2 / (t - x) = -(P.eval x * q.eval x) := by
    have hPx : P.eval x = (x - t) * q.eval x := by
      rw [← hPq]
      simp
    by_cases hx : x = t
    · rw [hx, hroot.eq_zero]
      simp
    · have hx' : t - x ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
      rw [hPx]
      field_simp
      ring
  have hcongr : Set.EqOn
      (fun x => (1 - x ^ 2) ^ a * P.eval x ^ 2 * divDiff (2 - a) t x)
      (fun x => -((1 - x ^ 2) ^ 2 * (P.eval x * q.eval x)) +
        (1 - t ^ 2) ^ (2 - a) * ((1 - x ^ 2) ^ a * P.eval x * q.eval x))
      (Set.Ioo (-1) 1) := by
    intro x hx
    dsimp only
    have hu : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    by_cases hxt : x = t
    · rw [hxt, hroot.eq_zero]
      simp
    · have hpow : (1 - x ^ 2) ^ a * (1 - x ^ 2) ^ (2 - a) = (1 - x ^ 2) ^ 2 := by
        rw [← Real.rpow_add hu, add_sub_cancel, Real.rpow_two]
      simp only [divDiff, dslope_of_ne _ hxt, slope_def_field]
      rw [← div_neg, neg_sub, ← hpow]
      calc _ = ((1 - x ^ 2) ^ a * (1 - x ^ 2) ^ (2 - a) - (1 - t ^ 2) ^ (2 - a) * (1 - x ^ 2) ^ a) *
            (P.eval x ^ 2 / (t - x)) := by ring
        _ = _ := by
          rw [hsq x]
          ring
  rw [intervalIntegral.integral_congr_Ioo_of_le (by norm_num) hcongr,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      ((jacobiWeight_mul_eval_intervalIntegrable a ha P q).const_mul _),
    intervalIntegral.integral_const_mul, jacobi_orthogonal a ha m q hqdeg, mul_zero, add_zero,
    jacobiCauchy]
  congr 1
  funext x
  rw [mul_div_assoc, hsq x]
  ring

end Erdos1131
