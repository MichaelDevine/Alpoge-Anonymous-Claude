import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix40
noncomputable section
namespace aux_sym_5167.aux_sym_7037
namespace MvpolyPolyNs29
open V.aux_sym_956 AuxNs5782 Encodable

theorem aux_eq_lem_15480 {R : Type} (a : R) (x : ℕ → R) : aux_decl_83 a x 0 = a := rfl
theorem aux_eq_lem_2928 {R : Type} (a : R) (x : ℕ → R) (k : ℕ) : aux_decl_83 a x (k + 1) = x k := rfl

theorem prod_eq_of_list_lem_2 {R : Type} [CommRing R] (y : ℕ → R) (m : Bool × List ℕ) (p : AuxNs44) :
    AuxNs44.val y (m :: p) = (if m.1 then -1 else 1) * (m.2.map y).prod + AuxNs44.val y p := by
  simp only [AuxNs44.val, List.map_cons, List.sum_cons]

theorem aux_eq_lem_13763 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (y : ℕ → R) (p : AuxNs44) :
    f (AuxNs44.val y p) = AuxNs44.val (f ∘ y) p := by
  induction p with
  | nil => simp [AuxNs44.val]
  | cons m p ih =>
    rw [prod_eq_of_list_lem_2, prod_eq_of_list_lem_2, map_add, ih, map_mul, map_list_prod, List.map_map]
    congr 2
    split_ifs <;> simp

theorem poly_le_of_complex_lem (p : AuxNs44) (y : ℕ → Polynomial ℂ) (hy : ∀ i, (y i).natDegree ≤ 1) (B : ℕ)
    (hB : ∀ m ∈ p, m.2.length ≤ B) : (AuxNs44.val y p).natDegree ≤ B := by
  induction p with
  | nil => simp [AuxNs44.val]
  | cons m p ih =>
    rw [prod_eq_of_list_lem_2]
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

theorem eq_zero_of_complex_lem_108 (S : aux_decl_493) (p : AuxNs44) (x : ℕ → ℂ) (h : ∃ t, p.val (aux_decl_83 t x) ≠ 0) :
    {t | p.val (aux_decl_83 t x) = 0}.Finite ∧ {t | p.val (aux_decl_83 t x) = 0}.ncard ≤ encode p := by
  let P : Polynomial ℂ := AuxNs44.val (aux_decl_83 Polynomial.X fun k => Polynomial.C (x k)) p
  have heval : ∀ t, P.eval t = AuxNs44.val (aux_decl_83 t x) p := by
    intro t
    have := aux_eq_lem_13763 (Polynomial.evalRingHom t) (aux_decl_83 Polynomial.X fun k => Polynomial.C (x k)) p
    rw [Polynomial.coe_evalRingHom] at this
    rw [this]
    congr 1
    funext i
    cases i <;> simp [aux_eq_lem_15480, aux_eq_lem_2928]
  have hP : P ≠ 0 := by
    rintro hP
    obtain ⟨t, ht⟩ := h
    exact ht (by rw [← heval, hP, Polynomial.eval_zero])
  have aux_sym_8921 : P.natDegree ≤ encode p := poly_le_of_complex_lem p _ (fun i => by
      cases i
      · exact Polynomial.natDegree_X_le
      · simp [aux_eq_lem_2928]) _ fun m hm => ((S.code p).2 m hm).1
  have hsub : {t | AuxNs44.val (aux_decl_83 t x) p = 0} ⊆ ↑P.roots.toFinset := fun t ht => by
    simp only [Set.mem_ofPred_eq] at ht
    simp [Polynomial.mem_roots hP, heval, ht]
  refine ⟨(Finset.finite_toSet _).subset hsub, (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_⟩
  rw [Set.ncard_coe_finset]
  exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans aux_sym_8921)

theorem iff_of_complex_list_lem_2 (S : aux_decl_493) {E : List AuxNs44} {x x' : ℕ → ℂ} (h : ∀ i < encode E, x i = x' i) :
    auxDef_258 E x ↔ auxDef_258 E x' :=
  ⟨S.aux_sym_3679 E x x' h, S.aux_sym_3679 E x' x fun i hi => (h i hi).symm⟩

theorem AuxNs680.mono' {V : Type} {b b' : ℕ} {R : (V → ℂ) → Prop} (h : AuxNs680 b R) (hb : b ≤ b') : AuxNs680 b' R :=
  let ⟨E, v, hE, hR⟩ := h; ⟨E, v, hE.trans hb, hR⟩

theorem AuxNs680.congr' {V : Type} {b : ℕ} {R S : (V → ℂ) → Prop} (h : AuxNs680 b R) (e : ∀ y, S y ↔ R y) :
    AuxNs680 b S :=
  let ⟨E, v, hE, hR⟩ := h; ⟨E, v, hE, fun y => (e y).trans (hR y)⟩

def auxDef_10454 : AuxNs44 := [(false, [0]), (true, [1])]

theorem aux_eq_lem_5589 {R : Type} [CommRing R] (f : ℕ → R) : AuxNs44.val f auxDef_10454 = f 0 - f 1 := by
  simp [AuxNs44.val, auxDef_10454]
  ring

theorem complex_eq_lem_516 (S : aux_decl_493) {G : ℕ → ℕ} (aux_sym_3033 : MvpolyComplexCardStruct G) {U : Type} (i j : U) :
    AuxNs680 (G (2 * encode auxDef_10454)) fun z : U → ℂ => z i = z j := by
  let aux_sym_4028 : ℕ → Option U := fun n => if n = 0 then some i else if n = 1 then some j else none
  refine AuxNs680.congr' (aux_sym_3033.zero U (AuxNs44.val (fun n => (aux_sym_4028 n).elim 0 (MvPolynomial.X : U → MvPolynomial U ℤ)) auxDef_10454)
    (2 * encode auxDef_10454) (S.aux_sym_5460 U auxDef_10454 aux_sym_4028)) fun z => ?_
  rw [aux_eq_lem_5589]
  simp [aux_sym_4028, sub_eq_zero]

end MvpolyPolyNs29
end aux_sym_5167.aux_sym_7037
