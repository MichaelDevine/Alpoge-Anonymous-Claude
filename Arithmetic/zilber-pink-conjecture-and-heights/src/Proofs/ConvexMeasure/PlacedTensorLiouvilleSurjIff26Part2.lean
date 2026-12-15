module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleExtPart2
import Proofs.MatrixLinear.MatrixLinearNs138InjExists56Part2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace CoreArithmeticNs170
variable {R : Type} [CommRing R]
theorem surj_iff_lem_26 (M : CoreArithmeticNs170.{u} R) (c : M.IsAbsEqPred2) : ∃ (N : CoreArithmeticNs170.{u} R) (φ : M.Hom N),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.Sub ι), φ.app ι A ≤ φ.app ι B ↔ c.le A B :=
  MatrixLinearNs138.surj_iff_lem_26 M c
end CoreArithmeticNs170

end PlacedTensorLiouville
