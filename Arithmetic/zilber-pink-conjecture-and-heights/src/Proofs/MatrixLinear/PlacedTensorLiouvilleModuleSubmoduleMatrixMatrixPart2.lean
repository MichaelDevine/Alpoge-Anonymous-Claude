module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNePart5
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart16

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u
variable {R : Type} [CommRing R] {ι ι' : Type}

open Classical in
def submoduleMatrixMatrixDef_6 (κ : Type) (t : Matrix ι' ι R) : Matrix (ι' × κ) (ι × κ) R :=
  fun p q => if q.2 = p.2 then t p.1 q.1 else 0

section Module
variable {W : Type u} [AddCommGroup W] [Module R W] {κ : Type}

def IsSubmoduleIffPred50 : Submodule R (ι → κ → W) ≃o Submodule R (ι × κ → W) :=
  (Submodule.orderIsoMapComap (LinearEquiv.curry R W ι κ)).symm

theorem matrix_linear_iff_of_submodule_lem_32 {A : Submodule R (ι → κ → W)} {x : ι × κ → W} :
    x ∈ IsSubmoduleIffPred50 A ↔ (fun i k => x (i, k)) ∈ A := Iff.rfl

variable [Fintype ι] [Fintype κ]

theorem matrix_linear_eq_of_matrix_lem_1164 (t : Matrix ι' ι R) (x : ι × κ → W) :
    (fun j k => arithmeticAction W (submoduleMatrixMatrixDef_6 κ t) x (j, k)) = arithmeticAction (κ → W) t fun i k => x (i, k) := by
  funext j k
  classical
  simp [matrix_sum_iff_lem_12, submoduleMatrixMatrixDef_6, Finset.sum_apply, Fintype.sum_prod_type, ite_smul]

theorem matrix_linear_eq_of_submodule_matrix_lem_22 (t : Matrix ι' ι R) (B : Submodule R (ι' → κ → W)) :
    IsSubmoduleIffPred50 (B.comap (arithmeticAction (κ → W) t)) = (IsSubmoduleIffPred50 B).comap (arithmeticAction W (submoduleMatrixMatrixDef_6 κ t)) := by
  ext x
  simp only [matrix_linear_iff_of_submodule_lem_32, Submodule.mem_comap, matrix_linear_eq_of_matrix_lem_1164]

theorem matrix_linear_eq_of_submodule_matrix_lem_30 (t : Matrix ι' ι R) (A : Submodule R (ι → κ → W)) :
    IsSubmoduleIffPred50 (A.map (arithmeticAction (κ → W) t)) = (IsSubmoduleIffPred50 A).map (arithmeticAction W (submoduleMatrixMatrixDef_6 κ t)) := by
  ext x
  simp only [matrix_linear_iff_of_submodule_lem_32, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, hyx⟩
    exact ⟨fun p => y p.1 p.2, hy, funext fun (j, k) =>
      congrFun (congrFun ((matrix_linear_eq_of_matrix_lem_1164 t fun p => y p.1 p.2).trans hyx) j) k⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, hz, (matrix_linear_eq_of_matrix_lem_1164 t z).symm⟩
end Module

namespace CoreArithmeticNs170
variable (M : CoreArithmeticNs170.{u} R) (κ : Type) [Fintype κ]

theorem abs_mem_lem_50 : SubmoduleStruct54 R (κ → M.W) fun ι => {A | IsSubmoduleIffPred50 A ∈ M.D (ι × κ)} where
  bot_mem ι _ := by simpa using M.bot_mem _
  inf_mem hA hB := by simpa using M.inf_mem hA hB
  sup_mem hA hB := by simpa using M.sup_mem hA hB
  map_mem t _ hA := by simpa [matrix_linear_eq_of_submodule_matrix_lem_30] using M.map_mem _ hA
  polynomial_rings_mem_lem_380 t _ hB := by simpa [matrix_linear_eq_of_submodule_matrix_lem_22] using M.polynomial_rings_mem_lem_380 _ hB

def power_2 : CoreArithmeticNs170.{u} R := convexMeasureDef_16 (κ → M.W) (fun ι => {A | IsSubmoduleIffPred50 A ∈ M.D (ι × κ)}) (abs_mem_lem_50 M κ)

variable {M κ} [Fintype ι] [Fintype ι']

def flat : (M.power_2 κ).Sub ι ≃o M.Sub (ι × κ) where
  toFun A := ⟨IsSubmoduleIffPred50 (W := M.W) A.1, A.2⟩
  invFun B := ⟨(IsSubmoduleIffPred50 (W := M.W)).symm B.1, 
    (congrArg (· ∈ M.D _) (IsSubmoduleIffPred50.apply_symm_apply B.1)).mpr B.2⟩
  left_inv A := Subtype.ext (IsSubmoduleIffPred50.symm_apply_apply A.1)
  right_inv B := Subtype.ext (IsSubmoduleIffPred50.apply_symm_apply B.1)
  map_rel_iff' := IsSubmoduleIffPred50.le_iff_le

theorem matrix_linear_iff_lem_1040 {A : (M.power_2 κ).Sub ι} {x : ι × κ → M.W} :
    x ∈ (flat A).1 ↔ (fun i k => x (i, k)) ∈ A.1 := Iff.rfl

theorem matrix_linear_iff_lem_734 {B : M.Sub (ι × κ)} {x : ι → κ → M.W} :
    x ∈ (flat.symm B : (M.power_2 κ).Sub ι).1 ↔ (fun p : ι × κ => x p.1 p.2) ∈ B.1 := by
  simpa using (matrix_linear_iff_lem_1040 (A := flat.symm B) (x := fun p : ι × κ => x p.1 p.2)).symm

theorem matrix_linear_eq_of_matrix_lem_1364 (t : Matrix ι' ι R) (A : (M.power_2 κ).Sub ι) :
    flat (A.map t) = (flat A).map (submoduleMatrixMatrixDef_6 κ t) :=
  Subtype.ext (matrix_linear_eq_of_submodule_matrix_lem_30 t A.1)

theorem matrix_linear_eq_of_matrix_lem_894 (t : Matrix ι' ι R) (B : (M.power_2 κ).Sub ι') :
    flat (B.tensorLiouvilleDef_10 t) = (flat B).tensorLiouvilleDef_10 (submoduleMatrixMatrixDef_6 κ t) :=
  Subtype.ext (matrix_linear_eq_of_submodule_matrix_lem_22 t B.1)

def matrixLinearDef_772 (κ : Type) [Fintype κ] (A : M.Sub ι) : (M.power_2 κ).Sub ι :=
  flat.symm (Sub.coreArithmeticDef_34 fun _ : κ => A)

theorem matrix_linear_iff_lem_786 (A : M.Sub ι) : flat (matrixLinearDef_772 κ A) = Sub.coreArithmeticDef_34 fun _ : κ => A :=
  flat.apply_symm_apply _

theorem matrix_iff_lem_38 {A : M.Sub ι} {x : ι → κ → M.W} :
    x ∈ (matrixLinearDef_772 κ A).1 ↔ ∀ k, (fun i => x i k) ∈ A.1 := by
  rw [matrixLinearDef_772, matrix_linear_iff_lem_734, Sub.matrix_linear_iff_lem_6]

omit [Fintype κ] [Fintype ι'] in
theorem matrix_linear_eq_of_matrix_lem_632 (t : Matrix ι' ι R) (x : ι → κ → M.W) (k : κ) :
    (fun j => arithmeticAction (κ → M.W) t x j k) = arithmeticAction M.W t fun i => x i k := by
  funext j
  simp only [matrix_sum_iff_lem_12, Finset.sum_apply, Pi.smul_apply]

theorem matrix_abs_lt_lem_46 (t : Matrix ι' ι R) (B : M.Sub ι') :
    matrixLinearDef_772 κ (B.tensorLiouvilleDef_10 t) = (matrixLinearDef_772 κ B).tensorLiouvilleDef_10 t := by
  ext x
  exact matrix_iff_lem_38.trans ((Sub.matrix_linear_iff_of_matrix_lem.trans matrix_iff_lem_38).trans (forall_congr' fun k =>
    (congrArg (· ∈ B.1) (matrix_linear_eq_of_matrix_lem_632 t x k)).to_iff.trans Sub.matrix_linear_iff_of_matrix_lem.symm)).symm

theorem matrix_linear_eq_of_matrix_lem_1208 (t : Matrix ι' ι R) (A : M.Sub ι) :
    matrixLinearDef_772 κ (A.map t) = (matrixLinearDef_772 κ A).map t := by
  refine Sub.ext fun x => ⟨fun h => ?_, fun h => ?_⟩
  · choose y hy hyx using fun k => Sub.polynomial_rings_iff_lem_6.mp (matrix_iff_lem_38.mp h k)
    refine Sub.polynomial_rings_iff_lem_6.mpr ⟨fun i k => y k i, matrix_iff_lem_38.mpr hy, ?_⟩
    exact funext fun j => funext fun k =>
      (congrFun (matrix_linear_eq_of_matrix_lem_632 t (fun i k => y k i) k) j).trans (congrFun (hyx k) j)
  · obtain ⟨z, hz, rfl⟩ := Sub.polynomial_rings_iff_lem_6.mp h
    exact matrix_iff_lem_38.mpr fun k =>
      Sub.polynomial_rings_iff_lem_6.mpr ⟨_, matrix_iff_lem_38.mp hz k, (matrix_linear_eq_of_matrix_lem_632 t z k).symm⟩

def matrixLinearDef_104 (M : CoreArithmeticNs170.{u} R) (κ : Type) [Fintype κ] : M.Hom (M.power_2 κ) where
  app _ _ :=
    { toFun := matrixLinearDef_772 κ
      map_sup' A B := flat.injective <| by simp [matrix_linear_iff_lem_786, Sub.submodule_eq_lem_424]
      map_inf' A B := flat.injective <| by simp [matrix_linear_iff_lem_786, Sub.submodule_eq_lem_58]
      map_top' := flat.injective <| by simp [matrix_linear_iff_lem_786]
      map_bot' := flat.injective <| by simp [matrix_linear_iff_lem_786] }
  core_arithmetic_eq_lem_4674 := matrix_linear_eq_of_matrix_lem_1208
  matrix_fld_26 := matrix_abs_lt_lem_46
end CoreArithmeticNs170

namespace ConvexMeasureNs826
variable (M : ConvexMeasureNs826.{u} R) (κ : Type) [Fintype κ]
open CoreArithmeticNs170

theorem matrix_linear_eq_lem_5666 : ConvexMeasureStruct74 (M.toCoreArithmeticNs170.power_2 κ) fun A B => M.rel (flat A) (flat B) where
  convex_measure_eq_zero_lem_766 h := M.convex_measure_eq_zero_lem_766 (flat.monotone h)
  prop_fld_2318 A B := by simpa using M.prop_fld_2318 (flat A) (flat B)
  rel_add hCB hBA := M.rel_add (flat.monotone hCB) (flat.monotone hBA)
  rel_map t A B := by simpa [matrix_linear_eq_of_matrix_lem_1364, matrix_linear_eq_of_matrix_lem_894] using M.rel_map (submoduleMatrixMatrixDef_6 κ t) (flat A) (flat B)

theorem matrix_linear_eq_lem_13834 :
    ConvexMeasureStruct120 (CoreArithmeticNs3730.convexMeasureDef_16 (M.toCoreArithmeticNs170.power_2 κ) (fun A B => M.rel (flat A) (flat B))
      (matrix_linear_eq_lem_5666 M κ)) where
  strict h := flat.le_iff_le.mp (M.strict h)
  complete :=
    { up := fun A hA h => by
        obtain ⟨B, h1, h2⟩ := M.complete.up (fun n => flat (A n)) (flat.monotone.comp hA) h
        rw [← flat.apply_symm_apply B] at h1 h2
        exact ⟨_, h1, h2⟩
      down := fun A hA h => by
        obtain ⟨B, h1, h2⟩ :=
          M.complete.down (fun n => flat (A n)) (flat.monotone.comp_antitone hA) h
        rw [← flat.apply_symm_apply B] at h1 h2
        exact ⟨_, h1, h2⟩ }
  fin := ConvexMeasureNs826.core_arithmetic_ne_of_matrix_lem _ _

def power_2 : ConvexMeasureNs826.{u} R :=
  ConvexMeasureNs826.convexMeasureDef_16 (CoreArithmeticNs3730.convexMeasureDef_16 (M.toCoreArithmeticNs170.power_2 κ) (fun A B => M.rel (flat A) (flat B)) (matrix_linear_eq_lem_5666 M κ))
    (matrix_linear_eq_lem_13834 M κ)

variable {M κ} [Fintype ι]

theorem matrix_linear_eq_lem_1536 (A : (M.toCoreArithmeticNs170.power_2 κ).Sub ι) : matrixLinearDef_900 (M := M.power_2 κ) A = matrixLinearDef_900 (M := M) (flat A) :=
  congrArg (fun B => (M.rel (flat A) B).toReal) flat.map_bot
end ConvexMeasureNs826
end PlacedTensorLiouville
