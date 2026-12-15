module
public import Proofs.MatrixLinear.CombinatoricsGraphNs618Matrix568

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
open Filter Topology
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

namespace MatrixLinearNs1390

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  (b : Module.Basis D ℚ L)

variable {W : Type} [AddCommGroup W] [Module ℚ W]

variable (A : MatrixLinearNs110)

def IsSubmoduleIffPred (κ : Type) : Set (Submodule L (κ → IsMvpolyPolyLogHeightExistsPred22 b A.M.W)) := {S | IsSubmoduleSubmoduleIffPred2 b S ∈ A.M.D (κ × D)}

theorem matrix_linear_prop_lem_1932 : SubmoduleStruct54 L (IsMvpolyPolyLogHeightExistsPred22 b A.M.W) (IsSubmoduleIffPred b A) where
  bot_mem κ _ := by
    show IsSubmoduleSubmoduleIffPred2 b ⊥ ∈ A.M.D (κ × D)
    rw [submodule_eq_lem_308]; exact A.M.bot_mem _
  inf_mem := by
    intro κ _ S T hS hT
    show IsSubmoduleSubmoduleIffPred2 b (S ⊓ T) ∈ A.M.D (κ × D)
    rw [matrix_linear_eq_of_submodule_lem_58]; exact A.M.inf_mem hS hT
  sup_mem := by
    intro κ _ S T hS hT
    show IsSubmoduleSubmoduleIffPred2 b (S ⊔ T) ∈ A.M.D (κ × D)
    rw [matrix_linear_eq_of_submodule_lem_102]; exact A.M.sup_mem hS hT
  map_mem := by
    intro κ κ' _ _ t S hS
    show IsSubmoduleSubmoduleIffPred2 b (S.map (arithmeticAction (IsMvpolyPolyLogHeightExistsPred22 b A.M.W) t)) ∈ A.M.D (κ' × D)
    rw [matrix_linear_eq_of_submodule_matrix_lem_32]; exact A.M.map_mem _ hS
  polynomial_rings_mem_lem_380 := by
    intro κ κ' _ _ t S hS
    show IsSubmoduleSubmoduleIffPred2 b (S.comap (arithmeticAction (IsMvpolyPolyLogHeightExistsPred22 b A.M.W) t)) ∈ A.M.D (κ × D)
    rw [matrix_linear_eq_of_submodule_matrix_lem_28]; exact A.M.polynomial_rings_mem_lem_380 _ hS

def absDef_112 : CoreArithmeticNs170.{0} L := CoreArithmeticNs170.convexMeasureDef_16 (IsMvpolyPolyLogHeightExistsPred22 b A.M.W) (IsSubmoduleIffPred b A) (matrix_linear_prop_lem_1932 b A)

def IsMatrixLinearIffPred {κ : Type} (S : (absDef_112 b A).Sub κ) : A.M.Sub (κ × D) := ⟨IsSubmoduleSubmoduleIffPred2 b S.1, S.2⟩

variable {b A}

theorem inj_iff_lem_6 {κ : Type} [Fintype κ] {S T : (absDef_112 b A).Sub κ} : IsMatrixLinearIffPred b A S ≤ IsMatrixLinearIffPred b A T ↔ S ≤ T :=
  submodule_iff_lem_88 b

theorem inj_eq_lem_472 {κ : Type} [Fintype κ] : Function.Injective (IsMatrixLinearIffPred b A (κ := κ)) := fun _ _ h =>
  le_antisymm (inj_iff_lem_6.1 h.le) (inj_iff_lem_6.1 h.ge)

theorem matrix_linear_eq_lem_2166 {κ : Type} [Fintype κ] (S T : (absDef_112 b A).Sub κ) :
    IsMatrixLinearIffPred b A (S ⊓ T) = IsMatrixLinearIffPred b A S ⊓ IsMatrixLinearIffPred b A T := Subtype.ext (matrix_linear_eq_of_submodule_lem_58 b S.1 T.1)

theorem matrix_linear_eq_lem_3712 {κ : Type} [Fintype κ] (S T : (absDef_112 b A).Sub κ) :
    IsMatrixLinearIffPred b A (S ⊔ T) = IsMatrixLinearIffPred b A S ⊔ IsMatrixLinearIffPred b A T := Subtype.ext (matrix_linear_eq_of_submodule_lem_102 b S.1 T.1)

theorem matrix_linear_eq_lem_13018 {κ : Type} [Fintype κ] : IsMatrixLinearIffPred b A (⊥ : (absDef_112 b A).Sub κ) = ⊥ :=
  Subtype.ext (submodule_eq_lem_308 b)

theorem matrix_eq_lem_832 {κ : Type} [Fintype κ] : IsMatrixLinearIffPred b A (⊤ : (absDef_112 b A).Sub κ) = ⊤ :=
  Subtype.ext (submodule_eq_lem_328 b)

theorem matrix_linear_eq_of_matrix_lem_216 {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : (absDef_112 b A).Sub κ) :
    IsMatrixLinearIffPred b A (S.map t) = (IsMatrixLinearIffPred b A S).map (matrixDef_8 b t) := Subtype.ext (matrix_linear_eq_of_submodule_matrix_lem_32 b t S.1)

theorem matrix_linear_eq_of_matrix_lem_1226 {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : (absDef_112 b A).Sub κ') :
    IsMatrixLinearIffPred b A (S.tensorLiouvilleDef_10 t) = (IsMatrixLinearIffPred b A S).tensorLiouvilleDef_10 (matrixDef_8 b t) := Subtype.ext (matrix_linear_eq_of_submodule_matrix_lem_28 b t S.1)

theorem matrix_le_of_submodule_lem_4 {κ : Type} [Fintype κ] [DecidableEq κ] (a : L) (S : Submodule L (κ → IsMvpolyPolyLogHeightExistsPred22 b W)) :
    S.map (arithmeticAction (IsMvpolyPolyLogHeightExistsPred22 b W) (a • (1 : Matrix κ κ L))) ≤ S := by
  rintro y ⟨x, hx, rfl⟩
  rw [matrix_eq_lem_974]
  exact S.smul_mem a hx

theorem matrix_le_lem_238 {κ : Type} [Fintype κ] [DecidableEq κ] (a : L) (S : (absDef_112 b A).Sub κ) :
    S.map (a • (1 : Matrix κ κ L)) ≤ S :=
  matrix_le_of_submodule_lem_4 a S.1

theorem matrix_linear_prop_lem_678 {κ : Type} [Fintype κ] [DecidableEq κ] (S : (absDef_112 b A).Sub κ) :
    CoreArithmeticNs50 b A (IsMatrixLinearIffPred b A S) := fun a => by
  rw [← matrix_linear_eq_of_matrix_lem_216]
  exact inj_iff_lem_6.2 (matrix_le_lem_238 a S)

theorem submodule_matrix_le_lem_8 {κ : Type} [Fintype κ] [DecidableEq κ] {S : A.M.Sub (κ × D)} (h : CoreArithmeticNs50 b A S) (a : L) :
    (S.1 : Submodule ℚ (κ × D → A.M.W)).map (arithmeticAction A.M.W (matrixDef_8 b (a • (1 : Matrix κ κ L)))) ≤ S.1 :=
  h a

def matrixLinearDef_1198 {κ : Type} [Fintype κ] [DecidableEq κ] (S : A.M.Sub (κ × D)) (h : CoreArithmeticNs50 b A S) :
    (absDef_112 b A).Sub κ :=
  ⟨submoduleSubmoduleMatrixDef b (S.1 : Submodule ℚ (κ × D → A.M.W)) (submodule_matrix_le_lem_8 h),
    (congrArg (· ∈ A.M.D (κ × D)) (matrix_linear_eq_of_submodule_matrix_lem_2 b (S.1 : Submodule ℚ (κ × D → A.M.W)) (submodule_matrix_le_lem_8 h))).mpr
      S.2⟩

theorem matrix_linear_eq_lem_13578 {κ : Type} [Fintype κ] [DecidableEq κ] (S : A.M.Sub (κ × D)) (h : CoreArithmeticNs50 b A S) :
    IsMatrixLinearIffPred b A (matrixLinearDef_1198 S h) = S :=
  Subtype.ext (matrix_linear_eq_of_submodule_matrix_lem_2 b (S.1 : Submodule ℚ (κ × D → A.M.W)) (submodule_matrix_le_lem_8 h))

variable (b A)

end MatrixLinearNs1390

end AnalyticZeroFree.Field
