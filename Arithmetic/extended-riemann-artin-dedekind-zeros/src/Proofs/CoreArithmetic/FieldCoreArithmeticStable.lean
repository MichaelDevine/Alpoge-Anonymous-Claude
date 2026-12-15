module
public import Proofs.MatrixLinear.FieldSubmoduleAbsIff

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

open Classical in
structure CoreArithmeticStableNs (T : Closed2) (ω : Module.Basis D ℤ O) (f : ℕ) where
  Q : CoreArithmeticNs3872.{0} ℤ
  val_fld_5954 : CoreArithmeticNs3730.{0} O
  J : ∀ (κ : Type) [Fintype κ], Q.toCoreArithmeticNs170.Sub κ ↪o T.Sub (κ × D)
  iso : ∀ (κ : Type) [Fintype κ], val_fld_5954.toCoreArithmeticNs170.Sub κ ≃o Q.toCoreArithmeticNs170.Sub κ
  prop_fld_1138 : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (S : T.Sub (κ × D)),
    S ∈ Set.range (J κ) ↔ IsMatrixLePred38 T ω S
  prop_fld_1316 : ∀ {κ : Type} [Fintype κ] (A B : Q.toCoreArithmeticNs170.Sub κ), T.rel (J κ A) (J κ B) = (f : ℝ≥0∞) * Q.rel A B
  prop_fld_112 : ∀ {κ : Type} [Fintype κ] (A B : val_fld_5954.toCoreArithmeticNs170.Sub κ), Q.rel (iso κ A) (iso κ B) = val_fld_5954.rel A B
  abs_lt_lem_276 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (A : Q.toCoreArithmeticNs170.Sub κ),
    J κ' (A.map t) = matrixMatrixDef_244 T ω (toCoreArithmeticNs16 t) (J κ A)
  matrix_fld_28 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (B : Q.toCoreArithmeticNs170.Sub κ'),
    J κ (B.tensorLiouvilleDef_10 t) = matrixDef_162 T ω (toCoreArithmeticNs16 t) (J κ' B)
  prop_fld_1868 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (A : Q.toCoreArithmeticNs170.Sub κ) (B : Q.toCoreArithmeticNs170.Sub κ'),
    J (κ ⊕ κ') (A.convex_measure_eq_lem_4092 B) = ((J κ A).convex_measure_eq_lem_4092 (J κ' B)).map (matrixDef_788 (Equiv.sumProdDistrib κ κ' D).symm)
  matrix_fld_8 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (A : val_fld_5954.toCoreArithmeticNs170.Sub κ),
    J κ' (iso κ' (A.map t)) = matrixMatrixDef_244 T ω t (J κ (iso κ A))
  matrix_fld_6 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (B : val_fld_5954.toCoreArithmeticNs170.Sub κ'),
    J κ (iso κ (B.tensorLiouvilleDef_10 t)) = matrixDef_162 T ω t (J κ' (iso κ' B))
  iso_map : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (A : val_fld_5954.toCoreArithmeticNs170.Sub κ),
    iso κ' (A.map (toCoreArithmeticNs16 t)) = (iso κ A).map t
  matrix_fld_22 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (B : val_fld_5954.toCoreArithmeticNs170.Sub κ'),
    iso κ (B.tensorLiouvilleDef_10 (toCoreArithmeticNs16 t)) = (iso κ' B).tensorLiouvilleDef_10 t
  prop_fld_232 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (A : val_fld_5954.toCoreArithmeticNs170.Sub κ) (B : val_fld_5954.toCoreArithmeticNs170.Sub κ'),
    iso (κ ⊕ κ') (A.convex_measure_eq_lem_4092 B) = (iso κ A).convex_measure_eq_lem_4092 (iso κ' B)

theorem convex_measure_ne_zero_lem_112 (T : Closed2) (ω : Module.Basis D ℤ O) (f : ℕ) (hf : 0 < f) :
    Nonempty (CoreArithmeticStableNs T ω f) := by
  classical
  exact ⟨{
    Q := coreArithmeticDef_2730 ω T f hf
    val_fld_5954 := submoduleMatrixDef_8 ω T f
    J := fun κ _ => OrderEmbedding.ofMapLEIff (IsMatrixLinearIffPred54 ω T κ) (fun _ _ => submodule_iff_lem_36 ω T)
    iso := fun κ _ => matrixLinearDef_1010 ω T κ
    prop_fld_1138 := fun S => by
      convert matrix_linear_iff_lem_434 ω T S using 1
      exact ⟨fun ⟨A, h⟩ => ⟨A, h⟩, fun ⟨A, h⟩ => ⟨A, h⟩⟩
    prop_fld_1316 := fun A B => core_arithmetic_eq_lem_7206 ω T hf A B
    prop_fld_112 := fun _ _ => rfl
    abs_lt_lem_276 := fun t A => matrix_linear_eq_of_matrix_lem_1152 ω T t A
    matrix_fld_28 := fun t B => matrix_linear_eq_of_matrix_lem_978 ω T t B
    prop_fld_1868 := fun A B => matrix_linear_eq_lem_5528 ω T A B
    matrix_fld_8 := fun t A => matrix_linear_eq_of_matrix_lem_1050 ω T t A
    matrix_fld_6 := fun t B => matrix_linear_eq_of_matrix_lem_762 ω T t B
    iso_map := fun t A => matrix_linear_eq_of_matrix_lem_1144 ω T t A
    matrix_fld_22 := fun t B => matrix_linear_eq_of_matrix_lem_734 ω T t B
    prop_fld_232 := fun A B => matrix_linear_eq_lem_8480 ω T A B }⟩

end AnalyticZeroFree.Field
