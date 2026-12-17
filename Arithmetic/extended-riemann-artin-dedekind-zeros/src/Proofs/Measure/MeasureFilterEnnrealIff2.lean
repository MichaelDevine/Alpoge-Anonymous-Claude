module

public import Proofs.Measure.MeasureMatrixSubmoduleIff2
import Proofs.Matrix.MatrixSubmoduleComapEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace AuxStruct26
variable {R : Type} [CommRing R]
theorem aux_iff_lem_1156 (M : AuxStruct26.{u} R) (c : M.aux_decl_141) : ∃ (N : AuxStruct26.{u} R) (φ : M.Hom N),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.Sub ι), φ.app ι A ≤ φ.app ι B ↔ c.le A B :=
  AuxNs467.aux_iff_lem_1156 M c
end AuxStruct26

end aux_sym_4249
