module

public import Proofs.MvPolynomial.MvpolyComputableFinset5

@[expose] public section

noncomputable section

namespace aux_sym_5167.V.aux_sym_956

open MvPolynomial

namespace AuxNs44

private lemma prod_eq_of_list_lem_2 {R : Type} [CommRing R] (x : ℕ → R) (m : Bool × List ℕ) (p : AuxNs44) :
    val x (m :: p) = (if m.1 then -1 else 1) * (m.2.map x).prod + val x p := by
  simp [val]

private lemma aux_eq_lem_14841 {R : Type} [CommRing R] (x : ℕ → R) (p q : AuxNs44) :
    val x (p ++ q) = val x p + val x q := by
  simp [val]

private lemma aux_eq_lem_77 {R : Type} [CommRing R] (x : ℕ → R) (q : AuxNs44) :
    val x (q.map fun m => (!m.1, m.2)) = -val x q := by
  induction q with
  | nil => simp [val]
  | cons m q ih =>
    rw [List.map_cons, prod_eq_of_list_lem_2, prod_eq_of_list_lem_2, ih]
    cases m.1 <;> simp <;> ring

private lemma aux_lem_432 {R : Type} [CommRing R] (x : ℕ → R) (p q : AuxNs44) :
    val x (p.aux_sym_60 q) = val x p - val x q := by
  rw [aux_sym_60, aux_eq_lem_14841, aux_eq_lem_77, sub_eq_add_neg]

private lemma prod_of_list_lem_2 {R : Type} [CommRing R] (x : ℕ → R) (m : Bool × List ℕ)
    (q : AuxNs44) :
    val x (q.map fun m' => (xor m.1 m'.1, m.2 ++ m'.2)) =
      (if m.1 then -1 else 1) * (m.2.map x).prod * val x q := by
  induction q with
  | nil => simp [val]
  | cons m' q ih =>
    rw [List.map_cons, prod_eq_of_list_lem_2, prod_eq_of_list_lem_2, ih, List.map_append, List.prod_append]
    cases m.1 <;> cases m'.1 <;> simp <;> ring

private lemma aux_lem_585 {R : Type} [CommRing R] (x : ℕ → R) (p q : AuxNs44) :
    val x (p.mul q) = val x p * val x q := by
  induction p with
  | nil => simp [mul, val]
  | cons m p ih =>
    have h : mul (m :: p) q = (q.map fun m' => (xor m.1 m'.1, m.2 ++ m'.2)) ++ mul p q := by
      simp [mul]
    rw [h, aux_eq_lem_14841, prod_of_list_lem_2, ih, prod_eq_of_list_lem_2]
    ring

private lemma aeval_eq_lem_120 {R : Type} [CommRing R] (x : ℕ → R) (p : AuxNs44) :
    val x p = aeval x (val (X : ℕ → MvPolynomial ℕ ℤ) p) := by
  induction p with
  | nil => simp [val]
  | cons m p ih =>
    rw [prod_eq_of_list_lem_2, prod_eq_of_list_lem_2, ih, map_add, map_mul, map_list_prod, List.map_map]
    congr 2
    · cases m.1 <;> simp
    · simp [Function.comp_def]

private lemma mvpoly_prod_of_list_lem (l : ℕ) (t : List ℕ) :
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


private lemma mvpoly_eq_lem_141 (l : ℕ) (p : AuxNs44) :
    val (X : ℕ → MvPolynomial ℕ ℤ) (p.aux_decl_81 l) = pderiv l (val X p) := by
  induction p with
  | nil => simp [aux_decl_81, val]
  | cons m p ih =>
    have h : aux_decl_81 l (m :: p) = List.replicate (m.2.count l) (m.1, m.2.erase l) ++ aux_decl_81 l p := by
      simp [aux_decl_81]
    rw [h, aux_eq_lem_14841, ih, prod_eq_of_list_lem_2, map_add]
    congr 1
    simp only [val, List.map_replicate, List.sum_replicate, nsmul_eq_mul]
    cases m.1 <;> simp [mvpoly_prod_of_list_lem]

private lemma mvpoly_prod_lem (l : List ℕ) :
    (l.map (X : ℕ → MvPolynomial ℕ ℤ)).prod =
      monomial (Multiset.toFinsupp (l : Multiset ℕ)) 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ih, ← Multiset.cons_coe, ← Multiset.singleton_add,
      Multiset.toFinsupp_add, Multiset.toFinsupp_singleton, X, monomial_mul_monomial, one_mul]

private lemma mvpoly_coeff_eq_lem_20 (s : ℕ →₀ ℕ) (p : AuxNs44) :
    (val (X : ℕ → MvPolynomial ℕ ℤ) p).coeff s =
      (p.countP fun m => !m.1 && decide (Multiset.toFinsupp (m.2 : Multiset ℕ) = s) : ℤ) -
        (p.countP fun m => m.1 && decide (Multiset.toFinsupp (m.2 : Multiset ℕ) = s) : ℤ) := by
  induction p with
  | nil => simp [val]
  | cons m p ih =>
    rw [prod_eq_of_list_lem_2, mvpoly_prod_lem, List.countP_cons, List.countP_cons]
    by_cases hs : Multiset.toFinsupp (m.2 : Multiset ℕ) = s
    · cases m.1 <;> simp [hs, ih] <;> ring
    · cases m.1 <;> simp [hs, ih]

private lemma multiset_eq_of_list_lem (a b : List ℕ) :
    a.isPerm b =
      decide (Multiset.toFinsupp (a : Multiset ℕ) = Multiset.toFinsupp (b : Multiset ℕ)) := by
  rw [Bool.eq_iff_iff, List.isPerm_iff, decide_eq_true_iff, EmbeddingLike.apply_eq_iff_eq,
    Multiset.coe_eq_coe]

private lemma aux_iff_lem_2060 (p : AuxNs44) :
    p.auxDef_130 = true ↔ val (X : ℕ → MvPolynomial ℕ ℤ) p = 0 := by
  simp only [auxDef_130, List.all_eq_true, beq_iff_eq, multiset_eq_of_list_lem]
  constructor
  · intro H
    refine MvPolynomial.ext _ _ fun s => ?_
    suffices h : (p.countP fun m => !m.1 && decide (Multiset.toFinsupp (m.2 : Multiset ℕ) = s)) =
        p.countP fun m => m.1 && decide (Multiset.toFinsupp (m.2 : Multiset ℕ) = s) by
      rw [mvpoly_coeff_eq_lem_20, h, sub_self]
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
    have h := mvpoly_coeff_eq_lem_20 (Multiset.toFinsupp (m.2 : Multiset ℕ)) p
    rw [H] at h
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h
    omega

private lemma sum_eq_of_list_lem_13 {α : Type} (g : α → AuxNs44) (l : List α) :
    val (X : ℕ → MvPolynomial ℕ ℤ) (l.flatMap g) = (l.map fun a => val X (g a)).sum := by
  induction l with
  | nil => simp [val]
  | cons a l ih => rw [List.flatMap_cons, aux_eq_lem_14841, ih, List.map_cons, List.sum_cons]

private lemma aux_lem_172 (f : MvPolynomial ℕ ℤ) :
    ∃ r : AuxNs44, val X r = f ∧ r.length = ∑ m ∈ f.support, (f.coeff m).natAbs ∧
      ∀ m ∈ r, (m.2 : Multiset ℕ).toFinsupp ∈ f.support := by
  refine ⟨f.support.toList.flatMap fun s =>
    List.replicate (f.coeff s).natAbs (decide (f.coeff s < 0), (Finsupp.toMultiset s).toList),
    ?_, ?_, ?_⟩
  · rw [sum_eq_of_list_lem_13, Finset.sum_map_toList]
    conv_rhs => rw [← support_sum_monomial_coeff f]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [val, List.map_replicate, List.sum_replicate, nsmul_eq_mul, mvpoly_prod_lem,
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

end AuxNs44

theorem aux_lem_18667 : mvpolyCoeffMultisetDef := by
  intro p q
  exact ⟨AuxNs44.aux_eq_lem_14841 X p q, AuxNs44.aux_lem_432 X p q, AuxNs44.aux_lem_585 X p q,
    fun l => AuxNs44.mvpoly_eq_lem_141 l p, AuxNs44.aux_iff_lem_2060 p, fun R _ x => AuxNs44.aeval_eq_lem_120 x p,
    AuxNs44.aux_lem_172⟩

end aux_sym_5167.V.aux_sym_956
