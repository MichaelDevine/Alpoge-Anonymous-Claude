module

public import Proofs.Measure.MeasureMatrixSubmoduleEq10

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace AuxNs1952
open AuxStruct26 AuxStruct26.Sub aux_sym_3844
variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]

section AuxNs4330
variable {M : AuxStruct26.{u} R} {A B : M.Sub κ} {hBA : B ≤ A}

omit [Fintype ι] in
theorem submodule_iff_lem {S : (AuxStruct26.aux_sym_273 A B hBA).Sub ι} (x : ι → A.1) :
    (fun i => Submodule.Quotient.mk (x i)) ∈ S.1 ↔
      (fun p : ι × κ => (x p.1).1 p.2) ∈ (auxDef_1217 S).1 :=
  ⟨fun h => ⟨fun i => (x i).2, h⟩, fun ⟨_, h⟩ => h⟩
omit [Fintype ι] in
theorem aux_lem_93 (y : ι → (AuxStruct26.aux_sym_273 A B hBA).W) :
    ∃ x : ι → A.1, y = fun i => Submodule.Quotient.mk (x i) := by
  choose x hx using fun i => Submodule.Quotient.mk_surjective _ (y i)
  exact ⟨x, funext fun i => (hx i).symm⟩
end AuxNs4330

variable {M : aux_sym_3844.{u} R} (C : M.AuxNs3039) {f : M.toAuxStruct26.subalgebraDef_25} (hf : ∀ j, (C.c j).linearMapDef_4 f ≤ C.c j)
include hf

end AuxNs1952

end aux_sym_4249
