module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearMatrix

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace ConvexMeasureNs600
open CoreArithmeticNs170 CoreArithmeticNs170.Sub ConvexMeasureNs826
variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]

section MatrixLinearNs1734
variable {M : CoreArithmeticNs170.{u} R} {A B : M.Sub κ} {hBA : B ≤ A}

omit [Fintype ι] in
theorem submodule_iff_lem_28 {S : (CoreArithmeticNs170.cont_measurable_norm_eq_lem A B hBA).Sub ι} (x : ι → A.1) :
    (fun i => Submodule.Quotient.mk (x i)) ∈ S.1 ↔
      (fun p : ι × κ => (x p.1).1 p.2) ∈ (matrixLinearDef_156 S).1 :=
  ⟨fun h => ⟨fun i => (x i).2, h⟩, fun ⟨_, h⟩ => h⟩
omit [Fintype ι] in
theorem core_arithmetic_exists_of_abs_lem (y : ι → (CoreArithmeticNs170.cont_measurable_norm_eq_lem A B hBA).W) :
    ∃ x : ι → A.1, y = fun i => Submodule.Quotient.mk (x i) := by
  choose x hx using fun i => Submodule.Quotient.mk_surjective _ (y i)
  exact ⟨x, funext fun i => (hx i).symm⟩
end MatrixLinearNs1734

variable {M : ConvexMeasureNs826.{u} R} (C : M.ConvexMeasureClassesNs) {f : M.toCoreArithmeticNs170.matrixLinearDef_1282} (hf : ∀ j, (C.c j).matrixLinearDef_58 f ≤ C.c j)
include hf

end ConvexMeasureNs600

end PlacedTensorLiouville
