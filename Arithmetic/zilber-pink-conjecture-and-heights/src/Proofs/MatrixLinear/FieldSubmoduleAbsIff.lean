module
public import Proofs.CoreArithmetic.FieldCoreArithmetic624

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

attribute [local instance 2000] Pi.Function.module CoreArithmeticNs170.mod

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] (ω : Module.Basis D ℤ O) (T : Closed2)
  {κ κ' : Type} [Fintype κ] [Fintype κ']

def IsSubmoduleAbsIffPred20 (κ : Type) : Set (Submodule O (κ → MatrixLinearNs44 ω T.W)) :=
  {S | S.restrictScalars ℤ ∈ IsSubmoduleAbsMemPred ω T κ}

theorem matrix_linear_iff_of_submodule_lem_40 {S : Submodule O (κ → MatrixLinearNs44 ω T.W)} :
    S ∈ IsSubmoduleAbsIffPred20 ω T κ ↔
      (S.restrictScalars ℤ).map (prodDef_68 ω T.W κ : (κ → MatrixLinearNs44 ω T.W) →ₗ[ℤ] (κ × D → T.W)) ∈ T.D (κ × D) :=
  ⟨fun h => h.1, fun h => ⟨h, fun a _ hx => S.smul_mem a hx⟩⟩

theorem matrix_linear_prop_lem_2548 : SubmoduleStruct54 O (MatrixLinearNs44 ω T.W) (IsSubmoduleAbsIffPred20 ω T) where
  bot_mem ι _ := by
    change (⊥ : Submodule O (ι → MatrixLinearNs44 ω T.W)).restrictScalars ℤ ∈ IsSubmoduleAbsMemPred ω T ι
    rw [Submodule.restrictScalars_bot]
    exact (matrix_linear_prop_lem_2264 ω T).bot_mem ι
  inf_mem {ι} _ S S' hS hS' := by
    change (S ⊓ S').restrictScalars ℤ ∈ IsSubmoduleAbsMemPred ω T ι
    have e : (S ⊓ S').restrictScalars ℤ = S.restrictScalars ℤ ⊓ S'.restrictScalars ℤ :=
      Submodule.ext fun _ => Iff.rfl
    rw [e]
    exact (matrix_linear_prop_lem_2264 ω T).inf_mem hS hS'
  sup_mem {ι} _ S S' hS hS' := by
    change (S ⊔ S').restrictScalars ℤ ∈ IsSubmoduleAbsMemPred ω T ι
    have e : (S ⊔ S').restrictScalars ℤ = S.restrictScalars ℤ ⊔ S'.restrictScalars ℤ := by
      ext x
      simp only [Submodule.restrictScalars_mem, Submodule.mem_sup]
    rw [e]
    exact (matrix_linear_prop_lem_2264 ω T).sup_mem hS hS'
  map_mem t S hS := by
    rw [matrix_linear_iff_of_submodule_lem_40, matrix_linear_eq_of_submodule_matrix_lem_18]
    exact T.map_mem _ ((matrix_linear_iff_of_submodule_lem_40 ω T).mp hS)
  polynomial_rings_mem_lem_380 t S hS := by
    rw [matrix_linear_iff_of_submodule_lem_40, matrix_linear_eq_of_submodule_matrix_lem_6]
    exact T.polynomial_rings_mem_lem_380 _ ((matrix_linear_iff_of_submodule_lem_40 ω T).mp hS)

def submoduleDef_40 : CoreArithmeticNs170 O := CoreArithmeticNs170.convexMeasureDef_16 (MatrixLinearNs44 ω T.W) (IsSubmoduleAbsIffPred20 ω T) (matrix_linear_prop_lem_2548 ω T)

def submoduleDef_126 (A : (matrixLinearDef_1354 ω T).Sub κ) : Submodule O (κ → MatrixLinearNs44 ω T.W) where
  carrier := ((A.1 : Submodule ℤ (κ → (matrixLinearDef_1354 ω T).W)) : Set (κ → (matrixLinearDef_1354 ω T).W))
  add_mem' hx hy := A.1.add_mem hx hy
  zero_mem' := A.1.zero_mem
  smul_mem' a x hx := A.2.2 a x hx

def matrixLinearDef_1010 (κ : Type) [Fintype κ] : (submoduleDef_40 ω T).Sub κ ≃o (matrixLinearDef_1354 ω T).Sub κ where
  toFun S := ⟨S.1.restrictScalars ℤ, S.2⟩
  invFun A := ⟨submoduleDef_126 ω T A, by
    change (submoduleDef_126 ω T A).restrictScalars ℤ ∈ IsSubmoduleAbsMemPred ω T κ
    have e : (submoduleDef_126 ω T A).restrictScalars ℤ = A.1 := Submodule.ext fun _ => Iff.rfl
    rw [e]
    exact A.2⟩
  left_inv _ := Subtype.ext (Submodule.ext fun _ => Iff.rfl)
  right_inv _ := Subtype.ext (Submodule.ext fun _ => Iff.rfl)
  map_rel_iff' := Iff.rfl

def matrixDef_864 (f : ℕ) {κ : Type} [Fintype κ] (A B : (submoduleDef_40 ω T).Sub κ) : ℝ≥0∞ :=
  coreArithmeticDef_624 ω T f (matrixLinearDef_1010 ω T κ A) (matrixLinearDef_1010 ω T κ B)

theorem matrix_linear_eq_of_matrix_lem_1050 (t : Matrix κ' κ O) (A : (submoduleDef_40 ω T).Sub κ) :
    IsMatrixLinearIffPred54 ω T κ' (matrixLinearDef_1010 ω T κ' (A.map t)) = matrixMatrixDef_244 T ω t (IsMatrixLinearIffPred54 ω T κ (matrixLinearDef_1010 ω T κ A)) :=
  Subtype.ext (matrix_linear_eq_of_submodule_matrix_lem_18 ω T.W t A.1)

theorem matrix_linear_eq_of_matrix_lem_762 (t : Matrix κ' κ O) (B : (submoduleDef_40 ω T).Sub κ') :
    IsMatrixLinearIffPred54 ω T κ (matrixLinearDef_1010 ω T κ (B.tensorLiouvilleDef_10 t)) = matrixDef_162 T ω t (IsMatrixLinearIffPred54 ω T κ' (matrixLinearDef_1010 ω T κ' B)) :=
  Subtype.ext (matrix_linear_eq_of_submodule_matrix_lem_6 ω T.W t B.1)

theorem matrix_linear_prop_lem_1464 (f : ℕ) : ConvexMeasureStruct74 (submoduleDef_40 ω T) (matrixDef_864 ω T f) where
  convex_measure_eq_zero_lem_766 h := (core_arithmetic_prop_lem_682 ω T f).convex_measure_eq_zero_lem_766 ((matrixLinearDef_1010 ω T _).monotone h)
  prop_fld_2318 A B := by
    rw [matrixDef_864, matrixDef_864, map_inf]
    exact (core_arithmetic_prop_lem_682 ω T f).prop_fld_2318 _ _
  rel_add hCB hBA := (core_arithmetic_prop_lem_682 ω T f).rel_add ((matrixLinearDef_1010 ω T _).monotone hCB) ((matrixLinearDef_1010 ω T _).monotone hBA)
  rel_map t A B := by
    rw [matrixDef_864, matrixDef_864, coreArithmeticDef_624, coreArithmeticDef_624, map_sup, submodule_matrix_eq_lem, matrix_linear_eq_of_matrix_lem_1050, matrix_linear_eq_of_matrix_lem_762, matrixMatrixDef_244, matrixDef_162, T.rel_map]

def submoduleMatrixDef_8 (f : ℕ) : CoreArithmeticNs3730 O := CoreArithmeticNs3730.convexMeasureDef_16 (submoduleDef_40 ω T) (matrixDef_864 ω T f) (matrix_linear_prop_lem_1464 ω T f)

theorem matrix_eq_of_submodule_lem_22 (t : Matrix κ' κ ℤ) (S : Submodule O (κ → MatrixLinearNs44 ω T.W)) :
    (S.map (arithmeticAction (MatrixLinearNs44 ω T.W) (toCoreArithmeticNs16 t : Matrix κ' κ O))).restrictScalars ℤ =
      (S.restrictScalars ℤ).map (arithmeticAction (MatrixLinearNs44 ω T.W) t) := by
  ext x
  simp only [Submodule.restrictScalars_mem, Submodule.mem_map, matrix_eq_lem_1092]

theorem matrix_eq_of_submodule_lem_4 (t : Matrix κ' κ ℤ) (S : Submodule O (κ' → MatrixLinearNs44 ω T.W)) :
    (S.comap (arithmeticAction (MatrixLinearNs44 ω T.W) (toCoreArithmeticNs16 t : Matrix κ' κ O))).restrictScalars ℤ =
      (S.restrictScalars ℤ).comap (arithmeticAction (MatrixLinearNs44 ω T.W) t) := by
  ext x
  simp only [Submodule.restrictScalars_mem, Submodule.mem_comap, matrix_eq_lem_1092]

theorem matrix_linear_eq_of_matrix_lem_1144 (t : Matrix κ' κ ℤ) (A : (submoduleDef_40 ω T).Sub κ) :
    matrixLinearDef_1010 ω T κ' (A.map (toCoreArithmeticNs16 t)) = (matrixLinearDef_1010 ω T κ A).map t :=
  Subtype.ext (matrix_eq_of_submodule_lem_22 ω T t A.1)

theorem matrix_linear_eq_of_matrix_lem_734 (t : Matrix κ' κ ℤ) (B : (submoduleDef_40 ω T).Sub κ') :
    matrixLinearDef_1010 ω T κ (B.tensorLiouvilleDef_10 (toCoreArithmeticNs16 t)) = (matrixLinearDef_1010 ω T κ' B).tensorLiouvilleDef_10 t :=
  Subtype.ext (matrix_eq_of_submodule_lem_4 ω T t B.1)

theorem matrix_linear_eq_lem_8480 (A : (submoduleDef_40 ω T).Sub κ) (B : (submoduleDef_40 ω T).Sub κ') :
    matrixLinearDef_1010 ω T (κ ⊕ κ') (A.convex_measure_eq_lem_4092 B) = (matrixLinearDef_1010 ω T κ A).convex_measure_eq_lem_4092 (matrixLinearDef_1010 ω T κ' B) :=
  Subtype.ext (Submodule.ext fun _ => Iff.rfl)

end AnalyticZeroFree.Field
