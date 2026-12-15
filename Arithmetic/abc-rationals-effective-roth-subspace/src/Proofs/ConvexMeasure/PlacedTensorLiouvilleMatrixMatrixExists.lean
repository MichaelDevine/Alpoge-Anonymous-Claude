module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure624
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMatrixMatrix262

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
set_option warn.classDefReducibility false
universe u

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

def IsMatrixMatrixExistsPred18 [DecidableEq ρ] (v : Matrix ρ κ ℤ) : Prop := ∀ j, ∃ i, ∀ j', v j' i = if j' = j then 1 else 0

def IsMatrixCardMatrixLtPred (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (b : ℝ) : ℝ :=
  ConvexMeasureNs826.matrixLinearDef_900 (matrixDef_148 v fun i => (y i).step (b - β i)) - if b < 0 then (Fintype.card ρ : ℝ) else 0
def diff_matrix_det_eq_lem (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) : ℝ := ∫ b, IsMatrixCardMatrixLtPred v y β b

theorem convex_measure_eq_of_matrix_lem_132 (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) : matrixDef_148 v U = CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem (matrixMatrixDef_262 K v) U :=
  (ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_80 (matrixMatrixDef_262 K v) U).symm

def IsAbsLePred54 (d b : ℝ) : ℝ := (ProbabilityTheory.gaussianReal 0 1).real {z | b ≤ d * z}

def convexMeasureDef_148 {A : Type} (y : A → M.F) (p : A × ℝ) : M.Sub Unit := (y p.1).step p.2

end PlacedTensorLiouville
