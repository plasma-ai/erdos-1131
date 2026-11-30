module

public import Erdos1131.Jacobi.Basic
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Gauss–Lobatto quadrature for symmetric Jacobi polynomials

The endpoints and the zeros of the Jacobi polynomial of degree `m` give
an interpolatory rule of degree at least `2m + 1` for the weight with
exponent `a - 1`.
-/

@[expose] public section

open scoped BigOperators
open MeasureTheory Polynomial Set

set_option autoImplicit false

namespace Erdos1131

/-- The two endpoints and the real roots of the symmetric Jacobi polynomial with index `m`. -/
noncomputable def jacobiLobattoNodes (a : ℝ) (m : ℕ) : Finset ℝ := by
  classical
  exact insert (-1) (insert 1 (jacobi a m).roots.toFinset)

/-- A Gauss–Lobatto node is an endpoint or a real root of the Jacobi polynomial. -/
theorem mem_jacobiLobattoNodes (a : ℝ) (m : ℕ) (t : ℝ) :
    t ∈ jacobiLobattoNodes a m ↔ t = -1 ∨ t = 1 ∨ t ∈ (jacobi a m).roots := by
  classical
  simp only [jacobiLobattoNodes, Finset.mem_insert, Multiset.mem_toFinset]

/-- For `a > -1`, the degree-`m` Jacobi polynomial gives `m + 2` Lobatto nodes. -/
theorem card_jacobiLobattoNodes (a : ℝ) (m : ℕ) (ha : -1 < a) :
    (jacobiLobattoNodes a m).card = m + 2 := by
  classical
  obtain ⟨hnd, hc, hr⟩ := jacobi_roots a m ha
  have hs1 : 1 ∉ (jacobi a m).roots.toFinset := by
    intro h
    exact (hr 1 (Multiset.mem_toFinset.1 h)).2.false
  have hsm1 : -1 ∉ insert (1 : ℝ) (jacobi a m).roots.toFinset := by
    intro h
    rcases Finset.mem_insert.1 h with h | h
    · norm_num at h
    · exact (hr (-1) (Multiset.mem_toFinset.1 h)).1.false
  change (insert (-1 : ℝ) (insert 1 (jacobi a m).roots.toFinset)).card = _
  rw [Finset.card_insert_of_notMem hsm1, Finset.card_insert_of_notMem hs1,
    Multiset.toFinset_card_of_nodup hnd, hc]

/-- The Gauss–Lobatto weight, given by integrating the Lagrange basis polynomial. -/
noncomputable def jacobiLobattoWeight (a : ℝ) (m : ℕ) (t : ℝ) : ℝ := by
  classical
  exact ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ (a - 1) *
    (Lagrange.basis (jacobiLobattoNodes a m) id t).eval x

/-- Gauss–Lobatto quadrature integrates every polynomial of degree at most `2m + 1`
exactly against the weight `(1 - x²)^(a - 1)` for `a > 0`. -/
theorem jacobi_lobatto_exact (a : ℝ) (m : ℕ) (ha : 0 < a)
    (p : ℝ[X]) (hp : p.natDegree ≤ 2 * m + 1) :
    (∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ (a - 1) * p.eval x) =
      ∑ t ∈ jacobiLobattoNodes a m, jacobiLobattoWeight a m t * p.eval t := by
  classical
  have ha' : -1 < a := by linarith
  let P := jacobi a m
  have hP : P ≠ 0 := jacobi_ne_zero a m ha'
  let s := jacobiLobattoNodes a m
  let W := (1 - (X : ℝ[X]) ^ 2) * P
  let q := p / W
  let r := p % W
  let w : ℝ → ℝ := fun x => (1 - x ^ 2) ^ (a - 1)
  change (∫ x in (-1 : ℝ)..1, w x * p.eval x) = ∑ t ∈ s, jacobiLobattoWeight a m t * p.eval t
  have hdW₁ : (1 - (X : ℝ[X]) ^ 2).natDegree = 2 := by
    rw [natDegree_sub_eq_right_of_natDegree_lt, natDegree_X_pow]
    simp
  have hW₁ : (1 - (X : ℝ[X]) ^ 2) ≠ 0 := ne_zero_of_natDegree_gt (hdW₁ ▸ Nat.zero_lt_two)
  have hW : W ≠ 0 := mul_ne_zero hW₁ hP
  have hdW : W.natDegree = 2 + m := by
    rw [natDegree_mul hW₁ hP, hdW₁, natDegree_jacobi a m ha']
  have hsc : s.card = W.natDegree := by
    rw [card_jacobiLobattoNodes a m ha', hdW, Nat.add_comm]
  have hsW : W.degree = (s.card : WithBot ℕ) := by rw [degree_eq_natDegree hW, hsc]
  have hpdiv : W * q + r = p := EuclideanDomain.div_add_mod p W
  have hev (t : ℝ) (ht : t ∈ s) : W.eval t = 0 := by
    rcases (mem_jacobiLobattoNodes a m t).1 ht with rfl | rfl | ht
    · norm_num [W]
    · norm_num [W]
    · simp [W, IsRoot.def.1 ((mem_roots hP).1 ht)]
  have hr : r = Lagrange.interpolate s id p.eval := by
    apply Lagrange.eq_interpolate_of_eval_eq _ (injOn_id _)
    · exact (degree_mod_lt p hW).trans_eq hsW
    · intro t ht
      simpa [eval_add, eval_mul, hev t ht] using congrArg (eval t) hpdiv
  have hzero : (∫ x in (-1 : ℝ)..1, w x * (W * q).eval x) = 0 := by
    by_cases hq : q = 0
    · simp [hq]
    have hdeg : W.degree ≤ p.degree := le_of_not_gt fun h =>
      hq ((Polynomial.div_eq_zero_iff hW).2 h)
    have heq : W.degree + q.degree = p.degree := degree_add_div hW hdeg
    have hqdeg : q.degree < (m : WithBot ℕ) := by
      have hp0 : p ≠ 0 := by
        intro h
        rw [h, degree_zero, degree_eq_natDegree hW] at hdeg
        exact (not_le_of_gt (WithBot.bot_lt_coe _)) hdeg
      rw [degree_eq_natDegree hW, degree_eq_natDegree hq, degree_eq_natDegree hp0] at heq
      norm_cast at heq
      rw [hdW] at heq
      rw [degree_eq_natDegree hq]
      norm_cast
      omega
    rw [← jacobi_orthogonal a ha' m q hqdeg]
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro x hx
    have hx₀ : 0 < 1 - x ^ 2 := by
      have h := mul_pos (by linarith [hx.1] : 0 < 1 + x) (sub_pos.2 hx.2)
      nlinarith
    calc
      w x * (W * q).eval x = (((1 - x ^ 2) ^ (a - 1) * (1 - x ^ 2)) * P.eval x) * q.eval x := by
        simp only [w, W, eval_mul, eval_sub, eval_one, eval_pow, eval_X]
        ring
      _ = (1 - x ^ 2) ^ a * P.eval x * q.eval x := by
        rw [← Real.rpow_add_one hx₀.ne', sub_add_cancel]
  have hi (f : ℝ[X]) : IntervalIntegrable (fun x => w x * f.eval x) volume (-1 : ℝ) 1 := by
    simpa only [eval_one, mul_one] using
      jacobiWeight_mul_eval_intervalIntegrable (a - 1) (by linarith) f 1
  calc
    (∫ x in (-1 : ℝ)..1, w x * p.eval x) =
        ∫ x in (-1 : ℝ)..1, w x * (W * q).eval x + w x * r.eval x := by
      congr 1
      ext x
      rw [← mul_add, ← eval_add, hpdiv]
    _ = ∫ x in (-1 : ℝ)..1, w x * r.eval x := by
      rw [intervalIntegral.integral_add (hi (W * q)) (hi r), hzero, zero_add]
    _ = ∑ t ∈ s, jacobiLobattoWeight a m t * p.eval t := by
      rw [hr, Lagrange.interpolate_apply]
      simp only [eval_finsetSum, eval_mul, eval_C, Finset.mul_sum]
      have hI (t : ℝ) (_ : t ∈ s) :
          IntervalIntegrable (fun x => w x * (p.eval t * (Lagrange.basis s id t).eval x))
            volume (-1 : ℝ) 1 := by
        simpa only [eval_mul, eval_C] using hi (C (p.eval t) * Lagrange.basis s id t)
      rw [intervalIntegral.integral_finsetSum hI]
      apply Finset.sum_congr rfl
      intro t _
      simp_rw [mul_left_comm (w _), intervalIntegral.integral_const_mul, mul_comm (p.eval t)]
      rfl

open Finset in
/-- A quadrature rule for the symmetric Jacobi weight has positive coefficients when it includes
both endpoints and is exact through twice the number of interior nodes plus one. -/
private theorem jacobi_lobatto_positive_of_exact (a : ℝ) (m : ℕ) (ha : 0 < a)
    (s : Finset ℝ) (w : ℝ → ℝ) (hleft : -1 ∈ s) (hright : 1 ∈ s)
    (hs : ∀ x ∈ s, x ∈ Icc (-1 : ℝ) 1) (hcard : s.card = m + 2)
    (hexact : ∀ p : ℝ[X], p.natDegree ≤ 2 * m + 1 →
      (∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ (a - 1) * p.eval x) =
        ∑ i ∈ s, w i * p.eval i)
    (t : ℝ) (ht : t ∈ s) : 0 < w t := by
  classical
  have haux (r : Finset ℝ) (b : ℝ[X]) (htr : t ∉ r)
      (hdeg : b.natDegree + 2 * r.card ≤ 2 * m + 1)
      (hb : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ b.eval x)
      (hb' : ∀ x ∈ Ioo (-1 : ℝ) 1, 0 < b.eval x)
      (hbt : 0 < b.eval t)
      (hcover : ∀ x ∈ s, x ≠ t → x ∈ r ∨ b.eval x = 0) : 0 < w t := by
    let p := b * Lagrange.nodal r id ^ 2
    let f : ℝ → ℝ := fun x => (1 - x ^ 2) ^ (a - 1) * p.eval x
    have hpdeg : p.natDegree ≤ 2 * m + 1 := by
      refine natDegree_mul_le.trans ((Nat.add_le_add_left natDegree_pow_le _).trans ?_)
      simpa only [Lagrange.natDegree_nodal] using hdeg
    have heval (x : ℝ) : p.eval x = b.eval x * (Lagrange.nodal r id).eval x ^ 2 := by
      simp only [p, eval_mul, eval_pow]
    have hnode (x : ℝ) (hx : x ∉ r) : (Lagrange.nodal r id).eval x ≠ 0 :=
      Lagrange.eval_nodal_not_at_node fun i hi => by
        intro h
        exact hx (h ▸ hi)
    have hpnon (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) : 0 ≤ f x := by
      have hplus : 0 ≤ 1 + x := by linarith [hx.1]
      have hbase : 0 ≤ 1 - x ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) hplus]
      exact mul_nonneg (Real.rpow_nonneg hbase _) (by
        rw [heval]
        exact mul_nonneg (hb x hx) (sq_nonneg _))
    have hpos (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1 \ (r : Set ℝ)) : 0 < f x := by
      have hplus : 0 < 1 + x := by linarith [hx.1.1]
      have hbase : 0 < 1 - x ^ 2 := by
        nlinarith [mul_pos (sub_pos.mpr hx.1.2) hplus]
      exact mul_pos (Real.rpow_pos_of_pos hbase _) (by
        rw [heval]
        exact mul_pos (hb' x hx.1) (sq_pos_of_ne_zero (hnode x hx.2)))
    have hfint : IntervalIntegrable f volume (-1) 1 := by
      simpa [f] using jacobiWeight_mul_eval_intervalIntegrable (a - 1) (by linarith) p 1
    have hab : (-1 : ℝ) < 1 := by norm_num
    have hfn : 0 ≤ᵐ[volume.restrict (uIoc (-1 : ℝ) 1)] f := by
      rw [Filter.EventuallyLE, uIoc_of_le hab.le, ae_restrict_iff' measurableSet_Ioc]
      exact Filter.Eventually.of_forall fun x hx => hpnon x (Ioc_subset_Icc_self hx)
    have hsubset : Ioo (-1 : ℝ) 1 \ (r : Set ℝ) ⊆ Function.support f ∩ Ioc (-1 : ℝ) 1 := by
      intro x hx
      exact ⟨(hpos x hx).ne', Ioo_subset_Ioc_self hx.1⟩
    have hfpos : 0 < ∫ x in (-1 : ℝ)..1, f x := by
      rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hfn hfint]
      refine ⟨hab, ?_⟩
      have hvol : 0 < volume (Ioo (-1 : ℝ) 1 \ (r : Set ℝ)) := by
        rw [measure_sdiff_null (r.finite_toSet.measure_zero volume)]
        exact (Measure.measure_Ioo_pos volume).mpr hab
      exact hvol.trans_le (measure_mono hsubset)
    have hsum := hexact p hpdeg
    change (∫ x in (-1 : ℝ)..1, f x) = ∑ i ∈ s, w i * p.eval i at hsum
    rw [Finset.sum_eq_single_of_mem t ht] at hsum
    · rw [hsum] at hfpos
      have htpos : 0 < p.eval t := by
        rw [heval]
        exact mul_pos hbt (sq_pos_of_ne_zero (hnode t htr))
      exact pos_of_mul_pos_left hfpos htpos.le
    · intro x hx hxt
      rcases hcover x hx hxt with hx | hx
      · have hn := Lagrange.eval_nodal_at_node (v := id) hx
        change (Lagrange.nodal r id).eval x = 0 at hn
        simp [heval, hn]
      · simp [heval, hx]
  let r := (s.erase (-1)).erase 1
  have hright' : (1 : ℝ) ∈ s.erase (-1) := mem_erase.mpr ⟨by norm_num, hright⟩
  have hr : r.card = m := by
    simp [r, card_erase_of_mem hright', card_erase_of_mem hleft, hcard]
  by_cases ht₁ : t = 1
  · subst t
    apply haux r (X + C 1)
    · simp [r]
    · rw [hr, natDegree_X_add_C]
      omega
    · intro x hx
      simpa only [eval_add, eval_X, eval_C] using (show 0 ≤ x + 1 by linarith [hx.1])
    · intro x hx
      simpa only [eval_add, eval_X, eval_C] using (show 0 < x + 1 by linarith [hx.1])
    · norm_num
    · intro x hx hxt
      by_cases hx₁ : x = -1
      · right
        norm_num [hx₁]
      · left
        simp [r, hxt, hx₁, hx]
  by_cases ht₀ : t = -1
  · subst t
    apply haux r (C 1 - X)
    · simp [r]
    · have hb : ((C 1 - X : ℝ[X])).natDegree ≤ 1 := by
        simpa only [natDegree_C, natDegree_X, zero_max] using
          (natDegree_sub_le (C 1 : ℝ[X]) X)
      rw [hr]
      omega
    · intro x hx
      simpa only [eval_sub, eval_X, eval_C] using sub_nonneg.mpr hx.2
    · intro x hx
      simpa only [eval_sub, eval_X, eval_C] using sub_pos.mpr hx.2
    · norm_num
    · intro x hx hxt
      by_cases hx₁ : x = 1
      · right
        simp [hx₁]
      · left
        simp [r, hxt, hx₁, hx]
  · have htmem : t ∈ r := by simp [r, ht₀, ht₁, ht]
    have htI : t ∈ Ioo (-1 : ℝ) 1 :=
      ⟨lt_of_le_of_ne (hs t ht).1 (Ne.symm ht₀), lt_of_le_of_ne (hs t ht).2 ht₁⟩
    have hm : 0 < m := hr ▸ card_pos.mpr ⟨t, htmem⟩
    have hb' (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) :
        0 < ((1 - X ^ 2 : ℝ[X])).eval x := by
      simp only [eval_sub, eval_one, eval_pow, eval_X]
      nlinarith [mul_pos (sub_pos.mpr hx.2) (show 0 < 1 + x by linarith [hx.1])]
    refine haux (r.erase t) (1 - X ^ 2) (notMem_erase _ _) ?_ ?_ hb' (hb' t htI) ?_
    · have hb : ((1 - X ^ 2 : ℝ[X])).natDegree ≤ 2 := by
        have h := natDegree_sub_le (1 : ℝ[X]) (X ^ 2)
        rw [natDegree_one, zero_max] at h
        exact h.trans (natDegree_pow_le_of_le 2 natDegree_X_le)
      rw [card_erase_of_mem htmem, hr]
      omega
    · intro x hx
      simp only [eval_sub, eval_one, eval_pow, eval_X]
      nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (show 0 ≤ 1 + x by linarith [hx.1])]
    · intro x hx hxt
      by_cases hx₀ : x = -1
      · right
        norm_num [hx₀]
      by_cases hx₁ : x = 1
      · right
        simp [hx₁]
      · left
        simp [r, hxt, hx₀, hx₁, hx]

/-- Every Gauss–Lobatto weight is strictly positive for `a > 0`. -/
theorem jacobi_lobatto_weight_pos (a : ℝ) (m : ℕ) (ha : 0 < a)
    (t : ℝ) (ht : t ∈ jacobiLobattoNodes a m) : 0 < jacobiLobattoWeight a m t := by
  have ha' : -1 < a := by linarith
  refine jacobi_lobatto_positive_of_exact a m ha (jacobiLobattoNodes a m) (jacobiLobattoWeight a m)
    ((mem_jacobiLobattoNodes a m (-1)).2 (Or.inl rfl))
    ((mem_jacobiLobattoNodes a m 1).2 (Or.inr (Or.inl rfl))) ?_
    (card_jacobiLobattoNodes a m ha') (jacobi_lobatto_exact a m ha) t ht
  intro x hx
  rcases (mem_jacobiLobattoNodes a m x).1 hx with rfl | rfl | hx
  · norm_num
  · norm_num
  · exact Ioo_subset_Icc_self ((jacobi_roots a m ha').2.2 x hx)

end Erdos1131
