module

public import Proofs.ZMod.ZmodFinsetCard32

@[expose] public section

noncomputable section
open scoped BigOperators
namespace aux_sym_9833.Field.AuxNs4668
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field ZmodFinsetNs

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

theorem sum_le_lem_174 {κ : Type} [Fintype κ] (A : κ → aux_sym_1797 → Prop) :
    aux_sym_297 (fun ω => ∃ j, A j ω) ≤ ∑ j, aux_sym_297 (A j) := by
  unfold aux_sym_297
  have e : {ω | ∃ j, A j ω} = ⋃ j, {ω | A j ω} := by
    ext ω
    simp
  rw [e]
  exact MeasureTheory.measureReal_iUnion_fintype_le _

end aux_sym_9833.Field.AuxNs4668
