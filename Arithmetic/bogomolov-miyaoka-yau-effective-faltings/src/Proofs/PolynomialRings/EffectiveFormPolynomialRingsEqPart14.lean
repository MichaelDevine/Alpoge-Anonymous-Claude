import Proofs.ArtinGalois.EffectiveFormArtinGaloisExists
noncomputable section
namespace Arithmetic2.EffectiveForm
namespace PolynomialRingsNs700
open V.SchemeSetting SearchHeights Encodable

theorem polynomial_rings_eq_lem_6916 {R : Type} (a : R) (x : ℕ → R) : computable_eq_lem_6 a x 0 = a := rfl
theorem polynomial_rings_eq_zero_lem_100 {R : Type} (a : R) (x : ℕ → R) (k : ℕ) : computable_eq_lem_6 a x (k + 1) = x k := rfl

theorem polynomial_rings_eq_lem_862 {R : Type} [CommRing R] (y : ℕ → R) (m : Bool × List ℕ) (p : SearchProcedure) :
    SearchProcedure.val y (m :: p) = (if m.1 then -1 else 1) * (m.2.map y).prod + SearchProcedure.val y p := by
  simp only [SearchProcedure.val, List.map_cons, List.sum_cons]

theorem artin_galois_eq_lem_8756 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (y : ℕ → R) (p : SearchProcedure) :
    f (SearchProcedure.val y p) = SearchProcedure.val (f ∘ y) p := by
  induction p with
  | nil => simp [SearchProcedure.val]
  | cons m p ih =>
    rw [polynomial_rings_eq_lem_862, polynomial_rings_eq_lem_862, map_add, ih, map_mul, map_list_prod, List.map_map]
    congr 2
    split_ifs <;> simp

theorem nat_deg_le_of_poly_lem (p : SearchProcedure) (y : ℕ → Polynomial ℂ) (hy : ∀ i, (y i).natDegree ≤ 1) (B : ℕ)
    (hB : ∀ m ∈ p, m.2.length ≤ B) : (SearchProcedure.val y p).natDegree ≤ B := by
  induction p with
  | nil => simp [SearchProcedure.val]
  | cons m p ih =>
    rw [polynomial_rings_eq_lem_862]
    refine (Polynomial.natDegree_add_le _ _).trans
      (max_le ?_ (ih fun m' hm' => hB m' (List.mem_cons_of_mem _ hm')))
    refine Polynomial.natDegree_mul_le.trans ?_
    have h1 : ((if m.1 then -1 else 1 : Polynomial ℂ)).natDegree = 0 := by split_ifs <;> simp
    rw [h1, zero_add]
    refine (Polynomial.natDegree_list_prod_le _).trans ?_
    have := List.sum_le_length_nsmul ((m.2.map y).map Polynomial.natDegree) 1 (by
      simp only [List.mem_map]
      rintro _ ⟨_, ⟨i, _, rfl⟩, rfl⟩
      exact hy i)
    simp only [List.length_map, smul_eq_mul, mul_one] at this
    exact this.trans (hB m List.mem_cons_self)

theorem ncard_abs_eq_zero_lem_16 (S : IsTendstoCoeffNormIffPred) (p : SearchProcedure) (x : ℕ → ℂ) (h : ∃ t, p.val (computable_eq_lem_6 t x) ≠ 0) :
    {t | p.val (computable_eq_lem_6 t x) = 0}.Finite ∧ {t | p.val (computable_eq_lem_6 t x) = 0}.ncard ≤ encode p := by
  let P : Polynomial ℂ := SearchProcedure.val (computable_eq_lem_6 Polynomial.X fun k => Polynomial.C (x k)) p
  have heval : ∀ t, P.eval t = SearchProcedure.val (computable_eq_lem_6 t x) p := by
    intro t
    have := artin_galois_eq_lem_8756 (Polynomial.evalRingHom t) (computable_eq_lem_6 Polynomial.X fun k => Polynomial.C (x k)) p
    rw [Polynomial.coe_evalRingHom] at this
    rw [this]
    congr 1
    funext i
    cases i <;> simp [polynomial_rings_eq_lem_6916, polynomial_rings_eq_zero_lem_100]
  have hP : P ≠ 0 := by
    rintro hP
    obtain ⟨t, ht⟩ := h
    exact ht (by rw [← heval, hP, Polynomial.eval_zero])
  have IsPolyCoeffNatDegLePred6 : P.natDegree ≤ encode p := nat_deg_le_of_poly_lem p _ (fun i => by
      cases i
      · exact Polynomial.natDegree_X_le
      · simp [polynomial_rings_eq_zero_lem_100]) _ fun m hm => ((S.code p).2 m hm).1
  have hsub : {t | SearchProcedure.val (computable_eq_lem_6 t x) p = 0} ⊆ ↑P.roots.toFinset := fun t ht => by
    simp only [Set.mem_ofPred_eq] at ht
    simp [Polynomial.mem_roots hP, heval, ht]
  refine ⟨(Finset.finite_toSet _).subset hsub, (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_⟩
  rw [Set.ncard_coe_finset]
  exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans IsPolyCoeffNatDegLePred6)

theorem combinatorics_graph_iff_lem_130 (S : IsTendstoCoeffNormIffPred) {E : List SearchProcedure} {x x' : ℕ → ℂ} (h : ∀ i < encode E, x i = x' i) :
    IsLinearRecurrenceExistsPred2 E x ↔ IsLinearRecurrenceExistsPred2 E x' :=
  ⟨S.sum_ne_zero_of_abs_lem E x x' h, S.sum_ne_zero_of_abs_lem E x' x fun i hi => (h i hi).symm⟩

theorem PolynomialRingsNs194.mono' {V : Type} {b b' : ℕ} {R : (V → ℂ) → Prop} (h : PolynomialRingsNs194 b R) (hb : b ≤ b') : PolynomialRingsNs194 b' R :=
  let ⟨E, v, hE, hR⟩ := h; ⟨E, v, hE.trans hb, hR⟩

theorem PolynomialRingsNs194.congr' {V : Type} {b : ℕ} {R S : (V → ℂ) → Prop} (h : PolynomialRingsNs194 b R) (e : ∀ y, S y ↔ R y) :
    PolynomialRingsNs194 b S :=
  let ⟨E, v, hE, hR⟩ := h; ⟨E, v, hE, fun y => (e y).trans (hR y)⟩

def polynomialRingsDef_934 : SearchProcedure := [(false, [0]), (true, [1])]

theorem polynomial_rings_eq_lem_2466 {R : Type} [CommRing R] (f : ℕ → R) : SearchProcedure.val f polynomialRingsDef_934 = f 0 - f 1 := by
  simp [SearchProcedure.val, polynomialRingsDef_934]
  ring

theorem polynomial_rings_eq_lem_5092 (S : IsTendstoCoeffNormIffPred) {G : ℕ → ℕ} (IsCoreArithmeticLePred128 : CardMvpolyPolyStruct G) {U : Type} (i j : U) :
    PolynomialRingsNs194 (G (2 * encode polynomialRingsDef_934)) fun z : U → ℂ => z i = z j := by
  let polynomial_rings_eq_lem_2610 : ℕ → Option U := fun n => if n = 0 then some i else if n = 1 then some j else none
  refine PolynomialRingsNs194.congr' (IsCoreArithmeticLePred128.zero U (SearchProcedure.val (fun n => (polynomial_rings_eq_lem_2610 n).elim 0 (MvPolynomial.X : U → MvPolynomial U ℤ)) polynomialRingsDef_934)
    (2 * encode polynomialRingsDef_934) (S.linear_recurrence_exists_of_abs_lem U polynomialRingsDef_934 polynomial_rings_eq_lem_2610)) fun z => ?_
  rw [polynomial_rings_eq_lem_2466]
  simp [polynomial_rings_eq_lem_2610, sub_eq_zero]

end PolynomialRingsNs700
end Arithmetic2.EffectiveForm
