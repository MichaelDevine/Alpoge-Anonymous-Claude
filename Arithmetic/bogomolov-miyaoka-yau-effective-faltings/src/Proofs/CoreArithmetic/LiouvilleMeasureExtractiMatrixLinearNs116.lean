module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure624
import Proofs.MatrixLinear.MatrixLinearElementsNsElementsMatrixLinearIff

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction

inductive MatrixLinearNs116 {M : ConvexMeasureNs826.{0} ℚ} (B : Set (M.Sub Unit)) : ∀ (ι : Type) [Fintype ι], M.Sub ι → Prop
  | sum {ι κ : Type} [Fintype ι] [Fintype κ] (v : Matrix ι κ ℚ) (U : κ → M.Sub Unit) :
      (∀ k, U k ∈ B ∨ U k = ⊤) → MatrixLinearNs116 B ι (⨆ k, CoreArithmeticNs170.Sub.suppSumDef (fun i => v i k) (U k))
  | ker {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] (v : Matrix κ ι ℚ) (U : ι → M.Sub Unit) :
      (∀ i, U i ∈ B ∨ U i = ⊤) →
      MatrixLinearNs116 B ι ((⨆ i, CoreArithmeticNs170.Sub.suppSumDef (Pi.single i 1) (U i)) ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 v ⊥)

section
variable {M : ConvexMeasureNs826.{0} ℚ} {B : Set (M.Sub Unit)} {J ρ : Type} [Fintype J] [Fintype ρ] {U : J → M.Sub Unit}

private theorem core_arithmetic_eq_of_matrix_lem_720 (t : Matrix ρ (Unit × J) ℚ) (U : J → M.Sub Unit) :
    (CoreArithmeticNs170.Sub.coreArithmeticDef_34 U).map t = (⨆ j, CoreArithmeticNs170.Sub.suppSumDef (fun i => t i ((), j)) (U j) : M.Sub ρ) :=
  (ConvexMeasureNs826.matrix_eq_lem_654 (fun i j => t i ((), j)) U).symm

private theorem core_arithmetic_prop_of_matrix_lem_34 (hU : ∀ j, U j ∈ B ∨ U j = ⊤) (t : Matrix ρ (Unit × J) ℚ) :
    MatrixLinearNs116 B ρ ((CoreArithmeticNs170.Sub.coreArithmeticDef_34 U).map t) :=
  core_arithmetic_eq_of_matrix_lem_720 t U ▸ MatrixLinearNs116.sum (fun i j => t i ((), j)) U hU

private theorem core_arithmetic_prop_of_matrix_lem_140 (hU : ∀ j, U j ∈ B ∨ U j = ⊤) (t : Matrix ρ (Unit × J) ℚ) :
    MatrixLinearNs116 B (Unit × J) (CoreArithmeticNs170.Sub.coreArithmeticDef_34 U ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t ⊥) := by
  classical
  have sum : (⨆ i : Unit × J, CoreArithmeticNs170.Sub.suppSumDef (Pi.single i 1) (U i.2) : M.Sub (Unit × J)) = CoreArithmeticNs170.Sub.coreArithmeticDef_34 U := by
    rw [← CoreArithmeticNs170.Sub.matrix_eq_lem (CoreArithmeticNs170.Sub.coreArithmeticDef_34 U), core_arithmetic_eq_of_matrix_lem_720, iSup_prod, iSup_unique]
    refine iSup_congr fun j => congrArg (CoreArithmeticNs170.Sub.suppSumDef · (U j)) (funext fun i => ?_)
    rw [Matrix.one_apply, Pi.single_apply]
  exact sum ▸ MatrixLinearNs116.ker t (fun i => U i.2) fun i => hU i.2

private theorem core_arithmetic_prop_lem_3800 {ι κ : Type} [Fintype ι] [Fintype κ] {T : M.Sub κ}
    (h : ∀ {ρ : Type} [Fintype ρ] (S : M.Sub ρ), MatrixLinearNs116 B ρ S → MatrixLinearElementsNs.IsMatrixEqPred T S) {S : M.Sub ι} (hS : CoreArithmeticNs170.ConvexMeasureNs104 B ι S) :
    MatrixLinearElementsNs.IsMatrixEqPred T S := by
  obtain ⟨n, m, U, k, p, hU, rfl⟩ := hS.mvpoly_poly_abs_eq_lem
  exact MatrixLinearElementsNs.matrix_linear_prop_of_matrix_lem_208 (fun t => h _ (core_arithmetic_prop_of_matrix_lem_34 hU t)) (fun t => h _ (core_arithmetic_prop_of_matrix_lem_140 hU t)) k p

end

theorem core_arithmetic_prop_lem_424 {M : ConvexMeasureNs826.{0} ℚ} (B B' : Set (M.Sub Unit))
    (h : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ), MatrixLinearNs116 B ι S → MatrixLinearNs116 B' κ T →
      ConvexMeasureNs826.matrixLinearDef_900 (M := M) (S.convexMeasureDef_624 T) = ConvexMeasureNs826.matrixLinearDef_900 S * ConvexMeasureNs826.matrixLinearDef_900 T)
    {ι κ : Type} [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ) (hS : CoreArithmeticNs170.ConvexMeasureNs104 B ι S)
    (hT : CoreArithmeticNs170.ConvexMeasureNs104 B' κ T) : ConvexMeasureNs826.matrixLinearDef_900 (M := M) (S.convexMeasureDef_624 T) = ConvexMeasureNs826.matrixLinearDef_900 S * ConvexMeasureNs826.matrixLinearDef_900 T := by
  have left : ∀ {ρ : Type} [Fintype ρ] (T : M.Sub ρ), MatrixLinearNs116 B' ρ T → MatrixLinearElementsNs.IsMatrixEqPred S T := fun T hT => by
    have : MatrixLinearElementsNs.IsMatrixEqPred T S := core_arithmetic_prop_lem_3800 (fun A hA => h A T hA hT) hS
    rw [MatrixLinearElementsNs.IsMatrixEqPred, MatrixLinearElementsNs.matrix_linear_eq_lem_11374, this, mul_comm]
  rw [MatrixLinearElementsNs.matrix_linear_eq_lem_11374, core_arithmetic_prop_lem_3800 left hT, mul_comm]

end PlacedTensorLiouville.LiouvilleMeasureExtraction
