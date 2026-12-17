module
public import Proofs.Matrix.MatrixSubmoduleLinearMap54

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace aux_sym_9833.Field
open aux_sym_4249

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

open Classical in
structure AuxNs5775 (T : aux_sym_223) (ω : Module.Basis D ℤ O) (f : ℕ) where
  Q : AuxStruct328.{0} ℤ
  aux_sym_9743 : AuxStruct318.{0} O
  J : ∀ (κ : Type) [Fintype κ], Q.toAuxStruct26.Sub κ ↪o T.Sub (κ × D)
  iso : ∀ (κ : Type) [Fintype κ], aux_sym_9743.toAuxStruct26.Sub κ ≃o Q.toAuxStruct26.Sub κ
  fld_1459 : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (S : T.Sub (κ × D)),
    S ∈ Set.range (J κ) ↔ auxDef_13445 T ω S
  ennreal_nnreal_fld : ∀ {κ : Type} [Fintype κ] (A B : Q.toAuxStruct26.Sub κ), T.rel (J κ A) (J κ B) = (f : ℝ≥0∞) * Q.rel A B
  fld_122 : ∀ {κ : Type} [Fintype κ] (A B : aux_sym_9743.toAuxStruct26.Sub κ), Q.rel (iso κ A) (iso κ B) = aux_sym_9743.rel A B
  aux_sym_6333 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (A : Q.toAuxStruct26.Sub κ),
    J κ' (A.map t) = matrixDef_296 T ω (toAuxStruct4 t) (J κ A)
  matrix_fld_25 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (B : Q.toAuxStruct26.Sub κ'),
    J κ (B.aux_sym_254 t) = matrixDef_54 T ω (toAuxStruct4 t) (J κ' B)
  fld_2359 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (A : Q.toAuxStruct26.Sub κ) (B : Q.toAuxStruct26.Sub κ'),
    J (κ ⊕ κ') (A.aux_sym_6126 B) = ((J κ A).aux_sym_6126 (J κ' B)).map (matrixDef_300 (Equiv.sumProdDistrib κ κ' D).symm)
  matrix_fld_10 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (A : aux_sym_9743.toAuxStruct26.Sub κ),
    J κ' (iso κ' (A.map t)) = matrixDef_296 T ω t (J κ (iso κ A))
  matrix_fld_9 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (B : aux_sym_9743.toAuxStruct26.Sub κ'),
    J κ (iso κ (B.aux_sym_254 t)) = matrixDef_54 T ω t (J κ' (iso κ' B))
  iso_map : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (A : aux_sym_9743.toAuxStruct26.Sub κ),
    iso κ' (A.map (toAuxStruct4 t)) = (iso κ A).map t
  matrix_fld_19 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (B : aux_sym_9743.toAuxStruct26.Sub κ'),
    iso κ (B.aux_sym_254 (toAuxStruct4 t)) = (iso κ' B).aux_sym_254 t
  fld_296 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (A : aux_sym_9743.toAuxStruct26.Sub κ) (B : aux_sym_9743.toAuxStruct26.Sub κ'),
    iso (κ ⊕ κ') (A.aux_sym_6126 B) = (iso κ A).aux_sym_6126 (iso κ' B)

theorem aux_lem_18517 (T : aux_sym_223) (ω : Module.Basis D ℤ O) (f : ℕ) (hf : 0 < f) :
    Nonempty (AuxNs5775 T ω f) := by
  classical
  exact ⟨{
    Q := auxDef_13234 ω T f hf
    aux_sym_9743 := auxDef_5880 ω T f
    J := fun κ _ => OrderEmbedding.ofMapLEIff (linearMapDef_59 ω T κ) (fun _ _ => aux_iff_lem_360 ω T)
    iso := fun κ _ => submoduleDef_95 ω T κ
    fld_1459 := fun S => by
      convert aux_iff_lem_759 ω T S using 1
      exact ⟨fun ⟨A, h⟩ => ⟨A, h⟩, fun ⟨A, h⟩ => ⟨A, h⟩⟩
    ennreal_nnreal_fld := fun A B => aux_eq_lem_4710 ω T hf A B
    fld_122 := fun _ _ => rfl
    aux_sym_6333 := fun t A => eq_of_matrix_lem_756 ω T t A
    matrix_fld_25 := fun t B => eq_of_matrix_lem_647 ω T t B
    fld_2359 := fun A B => aux_lem_13153 ω T A B
    matrix_fld_10 := fun t A => eq_of_matrix_lem_685 ω T t A
    matrix_fld_9 := fun t B => eq_of_matrix_lem_494 ω T t B
    iso_map := fun t A => eq_of_matrix_lem_745 ω T t A
    matrix_fld_19 := fun t B => eq_of_matrix_lem_472 ω T t B
    fld_296 := fun A B => aux_eq_lem_9981 ω T A B }⟩

end aux_sym_9833.Field
