module

public import Proofs.PolynomialRings.SchemeSettingSearchProcedure

@[expose] public section

noncomputable section

namespace Arithmetic2.V.SchemeSetting

open MvPolynomial

namespace SearchProcedure

private lemma polynomial_rings_eq_lem_862 {R : Type} [CommRing R] (x : ℕ → R) (m : Bool × List ℕ) (p : SearchProcedure) :
    val x (m :: p) = (if m.1 then -1 else 1) * (m.2.map x).prod + val x p := by
  simp [val]

private lemma matrix_linear_eq_lem_12576 {R : Type} [CommRing R] (x : ℕ → R) (p q : SearchProcedure) :
    val x (p ++ q) = val x p + val x q := by
  simp [val]

private lemma artin_galois_mem_lem_6 {R : Type} [CommRing R] (x : ℕ → R) (q : SearchProcedure) :
    val x (q.map fun m => (!m.1, m.2)) = -val x q := by
  induction q with
  | nil => simp [val]
  | cons m q ih =>
    rw [List.map_cons, polynomial_rings_eq_lem_862, polynomial_rings_eq_lem_862, ih]
    cases m.1 <;> simp <;> ring

private lemma artin_galois_mem_lem_14 {R : Type} [CommRing R] (x : ℕ → R) (p q : SearchProcedure) :
    val x (p.core_arithmetic_prop_lem_12 q) = val x p - val x q := by
  rw [core_arithmetic_prop_lem_12, matrix_linear_eq_lem_12576, artin_galois_mem_lem_6, sub_eq_add_neg]

private lemma polynomial_rings_eq_lem_246 {R : Type} [CommRing R] (x : ℕ → R) (m : Bool × List ℕ)
    (q : SearchProcedure) :
    val x (q.map fun m' => (xor m.1 m'.1, m.2 ++ m'.2)) =
      (if m.1 then -1 else 1) * (m.2.map x).prod * val x q := by
  induction q with
  | nil => simp [val]
  | cons m' q ih =>
    rw [List.map_cons, polynomial_rings_eq_lem_862, polynomial_rings_eq_lem_862, ih, List.map_append, List.prod_append]
    cases m.1 <;> cases m'.1 <;> simp <;> ring

private lemma artin_galois_mem_lem_24 {R : Type} [CommRing R] (x : ℕ → R) (p q : SearchProcedure) :
    val x (p.mul q) = val x p * val x q := by
  induction p with
  | nil => simp [mul, val]
  | cons m p ih =>
    have h : mul (m :: p) q = (q.map fun m' => (xor m.1 m'.1, m.2 ++ m'.2)) ++ mul p q := by
      simp [mul]
    rw [h, matrix_linear_eq_lem_12576, polynomial_rings_eq_lem_246, ih, polynomial_rings_eq_lem_862]
    ring

private lemma mvpoly_poly_eq_lem_1990 {R : Type} [CommRing R] (x : ℕ → R) (p : SearchProcedure) :
    val x p = aeval x (val (X : ℕ → MvPolynomial ℕ ℤ) p) := by
  induction p with
  | nil => simp [val]
  | cons m p ih =>
    rw [polynomial_rings_eq_lem_862, polynomial_rings_eq_lem_862, ih, map_add, map_mul, map_list_prod, List.map_map]
    congr 2
    · cases m.1 <;> simp
    · simp [Function.comp_def]

private lemma mvpoly_poly_deriv_eq_lem_54 (l : ℕ) (t : List ℕ) :
    pderiv l (t.map (X : ℕ → MvPolynomial ℕ ℤ)).prod =
      (t.count l : MvPolynomial ℕ ℤ) * ((t.erase l).map X).prod := by
  induction t with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.prod_cons, Derivation.leibniz, ih, smul_eq_mul, smul_eq_mul]
    by_cases h : a = l
    · subst h
      rw [List.count_cons_self, List.erase_cons_head, pderiv_X_self]
      by_cases hm : a ∈ t
      · have he : X a * ((t.erase a).map (X : ℕ → MvPolynomial ℕ ℤ)).prod =
            (t.map (X : ℕ → MvPolynomial ℕ ℤ)).prod := by
          rw [((List.perm_cons_erase hm).map X).prod_eq, List.map_cons, List.prod_cons]
        push_cast
        linear_combination (t.count a : MvPolynomial ℕ ℤ) * he
      · rw [List.count_eq_zero.2 hm]
        simp
    · rw [List.count_cons_of_ne h, List.erase_cons_tail (by simpa using h), pderiv_X_of_ne h,
        List.map_cons, List.prod_cons]
      ring


private lemma mvpoly_poly_deriv_eq_lem_174 (l : ℕ) (p : SearchProcedure) :
    val (X : ℕ → MvPolynomial ℕ ℤ) (p.tendsto_exists_lem l) = pderiv l (val X p) := by
  induction p with
  | nil => simp [tendsto_exists_lem, val]
  | cons m p ih =>
    have h : tendsto_exists_lem l (m :: p) = List.replicate (m.2.count l) (m.1, m.2.erase l) ++ tendsto_exists_lem l p := by
      simp [tendsto_exists_lem]
    rw [h, matrix_linear_eq_lem_12576, ih, polynomial_rings_eq_lem_862, map_add]
    congr 1
    simp only [val, List.map_replicate, List.sum_replicate, nsmul_eq_mul]
    cases m.1 <;> simp [mvpoly_poly_deriv_eq_lem_54]

private lemma mvpoly_poly_eq_lem_86 (l : List ℕ) :
    (l.map (X : ℕ → MvPolynomial ℕ ℤ)).prod =
      monomial (Multiset.toFinsupp (l : Multiset ℕ)) 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ih, ← Multiset.cons_coe, ← Multiset.singleton_add,
      Multiset.toFinsupp_add, Multiset.toFinsupp_singleton, X, monomial_mul_monomial, one_mul]

private lemma mvpoly_poly_coeff_eq_lem_50 (s : ℕ →₀ ℕ) (p : SearchProcedure) :
    (val (X : ℕ → MvPolynomial ℕ ℤ) p).coeff s =
      (p.countP fun m => !m.1 && decide (Multiset.toFinsupp (m.2 : Multiset ℕ) = s) : ℤ) -
        (p.countP fun m => m.1 && decide (Multiset.toFinsupp (m.2 : Multiset ℕ) = s) : ℤ) := by
  induction p with
  | nil => simp [val]
  | cons m p ih =>
    rw [polynomial_rings_eq_lem_862, mvpoly_poly_eq_lem_86, List.countP_cons, List.countP_cons]
    by_cases hs : Multiset.toFinsupp (m.2 : Multiset ℕ) = s
    · cases m.1 <;> simp [hs, ih] <;> ring
    · cases m.1 <;> simp [hs, ih]

private lemma polynomial_rings_eq_lem_7066 (a b : List ℕ) :
    a.isPerm b =
      decide (Multiset.toFinsupp (a : Multiset ℕ) = Multiset.toFinsupp (b : Multiset ℕ)) := by
  rw [Bool.eq_iff_iff, List.isPerm_iff, decide_eq_true_iff, EmbeddingLike.apply_eq_iff_eq,
    Multiset.coe_eq_coe]

private lemma mvpoly_poly_iff_lem_180 (p : SearchProcedure) :
    p.polynomialRingsDef_22 = true ↔ val (X : ℕ → MvPolynomial ℕ ℤ) p = 0 := by
  simp only [polynomialRingsDef_22, List.all_eq_true, beq_iff_eq, polynomial_rings_eq_lem_7066]
  constructor
  · intro H
    refine MvPolynomial.ext _ _ fun s => ?_
    suffices h : (p.countP fun m => !m.1 && decide (Multiset.toFinsupp (m.2 : Multiset ℕ) = s)) =
        p.countP fun m => m.1 && decide (Multiset.toFinsupp (m.2 : Multiset ℕ) = s) by
      rw [mvpoly_poly_coeff_eq_lem_50, h, sub_self]
      simp
    by_cases hs : ∃ m ∈ p, Multiset.toFinsupp (m.2 : Multiset ℕ) = s
    · obtain ⟨m, hm, rfl⟩ := hs
      exact (H m hm).symm
    · push Not at hs
      rw [List.countP_eq_zero.2, List.countP_eq_zero.2]
      · intro a ha
        simp [hs a ha]
      · intro a ha
        simp [hs a ha]
  · intro H m _
    have h := mvpoly_poly_coeff_eq_lem_50 (Multiset.toFinsupp (m.2 : Multiset ℕ)) p
    rw [H] at h
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h
    omega

private lemma matrix_linear_eq_lem_8476 {α : Type} (g : α → SearchProcedure) (l : List α) :
    val (X : ℕ → MvPolynomial ℕ ℤ) (l.flatMap g) = (l.map fun a => val X (g a)).sum := by
  induction l with
  | nil => simp [val]
  | cons a l ih => rw [List.flatMap_cons, matrix_linear_eq_lem_12576, ih, List.map_cons, List.sum_cons]

private lemma core_arithmetic_iff_lem_4 (f : MvPolynomial ℕ ℤ) :
    ∃ r : SearchProcedure, val X r = f ∧ r.length = ∑ m ∈ f.support, (f.coeff m).natAbs ∧
      ∀ m ∈ r, (m.2 : Multiset ℕ).toFinsupp ∈ f.support := by
  refine ⟨f.support.toList.flatMap fun s =>
    List.replicate (f.coeff s).natAbs (decide (f.coeff s < 0), (Finsupp.toMultiset s).toList),
    ?_, ?_, ?_⟩
  · rw [matrix_linear_eq_lem_8476, Finset.sum_map_toList]
    conv_rhs => rw [← support_sum_monomial_coeff f]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [val, List.map_replicate, List.sum_replicate, nsmul_eq_mul, mvpoly_poly_eq_lem_86,
      Multiset.coe_toList]
    have hc : ((f.coeff s).natAbs : ℤ) * (if f.coeff s < 0 then -1 else 1) = f.coeff s := by
      split_ifs <;> omega
    conv_rhs => rw [← hc, ← mul_one (_ * _), ← C_mul_monomial]
    by_cases h : f.coeff s < 0 <;> simp [h]
  · simp [List.length_flatMap, Finset.sum_map_toList]
  · intro m hm
    simp only [List.mem_flatMap, Finset.mem_toList, List.mem_replicate] at hm
    obtain ⟨s, hs, _, rfl⟩ := hm
    simpa using hs

end SearchProcedure

theorem polynomial_rings_eq_lem_4126 : IsMvpolyPolyDerivIffPred := by
  intro p q
  exact ⟨SearchProcedure.matrix_linear_eq_lem_12576 X p q, SearchProcedure.artin_galois_mem_lem_14 X p q, SearchProcedure.artin_galois_mem_lem_24 X p q,
    fun l => SearchProcedure.mvpoly_poly_deriv_eq_lem_174 l p, SearchProcedure.mvpoly_poly_iff_lem_180 p, fun R _ x => SearchProcedure.mvpoly_poly_eq_lem_1990 x p,
    SearchProcedure.core_arithmetic_iff_lem_4⟩

end Arithmetic2.V.SchemeSetting
