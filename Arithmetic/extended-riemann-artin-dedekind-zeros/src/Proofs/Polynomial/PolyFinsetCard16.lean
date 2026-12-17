module
public import Proofs.Measure.MeasurePolyMatrixMono2
public import Proofs.Polynomial.PolyMatrixFinset9
public import Proofs.Polynomial.PolyMatrixDetEq25
public import Proofs.MvPolynomial.MvpolyPolyMatrix161
public import Proofs.Measure.MeasurePolyMatrixEq22
public import Proofs.Matrix.MatrixSubmoduleEnnrealLe3

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_10033 aux_sym_4249.aux_sym_10033.AuxNs777 aux_sym_4249.aux_sym_10033.AuxNs2650 aux_sym_4249.aux_sym_10033.AuxNs1672

variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {k : ℕ} (D : aux_sym_10033.AuxStruct29 M k)

def polyMultisetProdDef_2 (m : Multiset (Fin k)) : K[X] := (m.map fun v => polyMatrixDef_9 (D.g v) 0).prod

def finsetMultisetDef : Multiset (Fin k) := Finset.univ.val.bind fun v => Multiset.replicate (2 * D.R v) v

def cardMultisetDef (e : ℕ) (m : Multiset (Fin k)) (N : ℕ) : M.Sub (Fin N) :=
  (D.aux_decl_813 e (N + Multiset.card m)).aux_sym_254 (polyMatrixCoeffDef_3 (polyMultisetProdDef_2 D m) N (N + Multiset.card m))

theorem poly_card_le_lem_9 (m : Multiset (Fin k)) : (polyMultisetProdDef_2 D m).natDegree ≤ Multiset.card m := by
  induction m using Multiset.induction_on with
  | empty => simp [polyMultisetProdDef_2]
  | cons v m ih =>
    simp only [polyMultisetProdDef_2, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons] at ih ⊢
    exact (natDegree_mul_le).trans (by have := poly_le_of_matrix_lem_2 (D.g v) 0; omega)

theorem aux_eq_lem_14909 (e : ℕ) : cardMultisetDef D e 0 e = D.aux_decl_973 e := by
  simp only [cardMultisetDef, polyMultisetProdDef_2, Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, Nat.add_zero,
    aux_sym_7607, D.aux_eq_lem_11493]
  exact AuxStruct26.Sub.aux_lem_27450 _

theorem aux_eq_lem_2396 {e : ℕ} (he : e ≤ 2 * D.aux_sym_5734 + 1) : cardMultisetDef D e (finsetMultisetDef D) e = D.aux_sym_10797 e e := by
  have hcard : Multiset.card (finsetMultisetDef D) = 2 * D.aux_sym_5734 := by
    rw [finsetMultisetDef, Multiset.card_bind, aux_sym_10033.AuxStruct29.aux_sym_5734, Finset.mul_sum]
    show (Finset.univ.val.map fun v => Multiset.card (Multiset.replicate (2 * D.R v) v)).sum = ∑ v, 2 * D.R v
    simp only [Multiset.card_replicate]
    rfl
  have aux_sym_8200 : polyMultisetProdDef_2 D (finsetMultisetDef D) = D.aux_sym_6066 := by
    simp [polyMultisetProdDef_2, finsetMultisetDef, Multiset.map_bind, Multiset.prod_bind, aux_sym_10033.AuxStruct29.aux_sym_6066,
      Finset.prod_eq_multiset_prod]
  simp only [cardMultisetDef, aux_sym_8200, aux_sym_10033.AuxStruct29.aux_sym_10797, min_eq_left he]
  rw [hcard]

theorem aux_le_lem_6865 {e e' : ℕ} (he : e ≤ e') (α β : K) :
    (D.aux_decl_813 e e').map (auxDef_4167 α β e') ≤ D.aux_decl_813 e (e' + 1) := by
  rw [AuxStruct26.Sub.iff_of_matrix_lem_2, aux_sym_10033.AuxStruct29.aux_decl_813, aux_sym_10033.AuxStruct29.aux_decl_813]
  refine iSup_le fun i => ?_
  have hi := i.isLt
  rw [← AuxStruct26.Sub.iff_of_matrix_lem_2, AuxStruct26.Sub.aux_eq_lem_195, aux_sym_1805,
    eq_of_poly_lem_68 _ (by rw [natDegree_X_pow]; omega)]
  have hsplit : (C α * X + C β) * X ^ (i : ℕ) = C α * X ^ ((i : ℕ) + 1) + C β * X ^ (i : ℕ) := by ring
  rw [hsplit, eq_of_poly_lem_164, eq_of_poly_lem_55, eq_of_poly_lem_55]
  refine (AuxNs4651.le_of_matrix_lem _ _ _).trans (sup_le ?_ ?_)
  · exact (AuxStruct26.Sub.aux_le_lem_6595 _ _ _).trans
      (le_iSup_of_le (⟨(i : ℕ) + 1, by omega⟩ : Fin (e' + 1 - e + 1)) le_rfl)
  · exact (AuxStruct26.Sub.aux_le_lem_6595 _ _ _).trans
      (le_iSup_of_le (⟨(i : ℕ), by omega⟩ : Fin (e' + 1 - e + 1)) le_rfl)

theorem eq_of_poly_lem_158 (F : K[X]) {N j : ℕ} (hF : F.natDegree ≤ j) (α β : K) :
    polyMatrixCoeffDef_3 F (N + 1) (N + j + 1) * auxDef_4167 α β N = auxDef_4167 α β (N + j) * polyMatrixCoeffDef_3 F N (N + j) := by
  have h1 := natDegree_linear_le (a := α) (b := β)
  rw [aux_sym_1805, aux_sym_1805, eq_of_poly_lem_68 _ (by omega), eq_of_poly_lem_68 _ (by omega), mul_comm F]

theorem eq_of_multiset_lem_12 (e : ℕ) (v : Fin k) (m : Multiset (Fin k)) (N : ℕ) :
    cardMultisetDef D e (v ::ₘ m) N = (cardMultisetDef D e m (N + 1)).aux_sym_254 (auxDef_4167 (D.g v 0 0) (D.g v 0 1) N) := by
  have h1 := natDegree_linear_le (a := D.g v 0 0) (b := D.g v 0 1)
  have aux_sym_8159 : polyMatrixDef_9 (D.g v) 0 * (m.map fun w => polyMatrixDef_9 (D.g w) 0).prod =
      (m.map fun w => polyMatrixDef_9 (D.g w) 0).prod * (C (D.g v 0 0) * X + C (D.g v 0 1)) := by
    rw [mul_comm]; rfl
  simp only [cardMultisetDef, polyMultisetProdDef_2, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
  rw [AuxStruct26.Sub.aux_eq_lem_255, aux_sym_1805, eq_of_poly_lem_68 _ (by omega), aux_sym_8159, Multiset.card_cons,
    show N + (Multiset.card m + 1) = N + 1 + Multiset.card m by omega]

theorem le_of_card_multiset_lem_5 {e N : ℕ} {m : Multiset (Fin k)} (he : e ≤ N + Multiset.card m) (α β : K) :
    (cardMultisetDef D e m N).map (auxDef_4167 α β N) ≤ cardMultisetDef D e m (N + 1) := by
  rw [AuxStruct26.Sub.iff_of_matrix_lem_2, cardMultisetDef, cardMultisetDef, AuxStruct26.Sub.aux_eq_lem_255,
    show N + 1 + Multiset.card m = N + Multiset.card m + 1 by omega,
    eq_of_poly_lem_158 _ (poly_card_le_lem_9 D m), ← AuxStruct26.Sub.aux_eq_lem_255]
  exact AuxStruct26.Sub.aux_lem_427 _ (AuxStruct26.Sub.iff_of_matrix_lem_2.1 (aux_le_lem_6865 D he α β))

theorem le_of_card_multiset_lem_4 {e N : ℕ} {m : Multiset (Fin k)} (he : e ≤ N + Multiset.card m) (v : Fin k) :
    cardMultisetDef D e m N ≤ cardMultisetDef D e (v ::ₘ m) N := by
  rw [eq_of_multiset_lem_12, ← AuxStruct26.Sub.iff_of_matrix_lem_2]
  exact le_of_card_multiset_lem_5 D he _ _

variable [Infinite K]

theorem aux_eq_lem_5086 {α β : K} (h : D.aux_sym_10349 (β, -α)) {e e' : ℕ} (he : e ≤ e') :
    (D.aux_decl_813 e (e' + 1)).aux_sym_254 (auxDef_4167 α β e') = D.aux_decl_813 e e' := by
  have hab : (α, β) ≠ 0 := by
    rintro h0
    have hα : α = 0 := congrArg Prod.fst h0
    have hβ : β = 0 := congrArg Prod.snd h0
    exact h.1 (by simp [hα, hβ])
  have hq : C α * X + C β ≠ 0 := by
    intro h0
    apply hab
    have h1 := congrArg (fun f => f.coeff 1) h0
    have h_step_51736 := congrArg (fun f => f.coeff 0) h0
    simp at h1 h_step_51736
    simp [h1, h_step_51736]
  refine le_antisymm ?_ (AuxStruct26.Sub.iff_of_matrix_lem_2.1 (aux_le_lem_6865 D he α β))
  have hC : (D.aux_decl_813 e (e' + 1)).aux_sym_254 (auxDef_4167 α β e') ≤ D.aux_decl_973 e' := by
    rw [← D.aux_eq_lem_15587 h e']
    exact AuxStruct26.Sub.aux_lem_427 _ (D.aux_le_lem_6530 (by omega))
  have aux_sym_5060 : ((D.aux_decl_813 e (e' + 1)).aux_sym_254 (auxDef_4167 α β e')).map (auxDef_4167 α β e') ≤
      (D.aux_decl_813 e e').map (auxDef_4167 α β e') := by
    rw [← D.aux_eq_lem_422 hab he]
    exact le_inf (AuxStruct26.Sub.le_of_matrix_lem_3 _ _) (AuxStruct26.Sub.aux_lem_91 _ hC)
  have hinj : AuxStruct26.Sub.aux_sym_254 (M := M.toAuxStruct26) (auxDef_4167 α β e') ⊥ = ⊥ := by
    rw [aux_sym_1805]
    exact eq_of_poly_lem_5 hq e' 1 natDegree_linear_le
  calc (D.aux_decl_813 e (e' + 1)).aux_sym_254 (auxDef_4167 α β e')
      ≤ ((D.aux_decl_813 e e').map (auxDef_4167 α β e')).aux_sym_254 (auxDef_4167 α β e') := AuxStruct26.Sub.iff_of_matrix_lem_2.1 aux_sym_5060
    _ = D.aux_decl_813 e e' := by rw [AuxStruct26.Sub.aux_eq_lem_126, hinj, sup_bot_eq]

theorem eq_of_card_multiset_lem {α β : K} (h : D.aux_sym_10349 (β, -α)) {e N : ℕ} {m : Multiset (Fin k)}
    (he : e ≤ N + Multiset.card m) :
    (cardMultisetDef D e m (N + 1)).aux_sym_254 (auxDef_4167 α β N) = cardMultisetDef D e m N := by
  rw [cardMultisetDef, cardMultisetDef, AuxStruct26.Sub.aux_eq_lem_255,
    show N + 1 + Multiset.card m = N + Multiset.card m + 1 by omega,
    eq_of_poly_lem_158 _ (poly_card_le_lem_9 D m), ← AuxStruct26.Sub.aux_eq_lem_255, aux_eq_lem_5086 D h he]

end aux_sym_9833
