module
public import Proofs.Measure.MeasureGaloisNumberField332
public import Proofs.Galois.GaloisNumberFieldMatrixLe24
public import Proofs.Polynomial.PolySubmoduleFinsetLe2
public import Proofs.Polynomial.PolyMatrixDetEq23

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 AuxNs355 aux_sym_1256
namespace AuxNs4812
open AuxNs4158
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : AuxStruct6 L} {k : ℕ}

theorem aux_lem_18298 {κ κ' : Type} [Fintype κ] [Fintype κ'] {S : h.W.M.Sub κ} {S' : h.W.M.Sub κ'}
    (hS : h.W.AuxNs457 S) (hS' : h.W.AuxNs457 S') : h.W.AuxNs457 (S.aux_sym_6126 S') := by
  exact AuxStruct26.AuxNs457.aux_sym_6126 hS hS'

theorem aux_lem_5748 {κ : Type} [Fintype κ] {U : κ → h.W.M.Sub Unit} (hU : ∀ j, h.W.AuxNs457 (U j)) :
    h.W.AuxNs457 (aux_sym_10033.aux_sym_3244 U) := by
  exact aux_sym_10033.AuxNs4932.aux_lem_25029 hU

theorem aux_lem_13320 {κ : Type} [Fintype κ] {U : h.W.M.Sub Unit} (hU : h.W.AuxNs457 U) :
    h.W.AuxNs457 (AuxStruct26.Sub.pow κ U) := by
  rw [← aux_sym_10033.AuxNs1519.aux_lem_13448]
  exact aux_sym_10033.AuxNs4932.aux_lem_25029 fun _ => hU

end AuxNs4812
end aux_sym_9833.Field
