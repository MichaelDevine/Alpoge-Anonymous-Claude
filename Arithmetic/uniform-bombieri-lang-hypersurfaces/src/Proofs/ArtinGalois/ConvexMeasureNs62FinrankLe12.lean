module
public import Proofs.ArtinGalois.ConvexMeasureNs62FinrankPrimeStruct12

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open Corollaries AbcStatement NumberField Module Matrix
open scoped MatrixGroups Classical

theorem finrank_le_lem_12 {F : Type} [Field F] [CharZero F]
    (E : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F E]
    (S : Subgroup (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) (hS : E.fixingSubgroup ≤ S) :
    ∃ F' : IntermediateField F (AlgebraicClosure F), FiniteDimensional F F' ∧
      finrank F F' ≤ S.index ∧ F'.fixingSubgroup ≤ S := by
  have h_step_hyp_18560 : IsOpen (S : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) :=
    Subgroup.isOpen_mono hS E.fixingSubgroup_isOpen
  have h_eq_hyp_9172 : (IntermediateField.fixedField S).fixingSubgroup = S :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨S, S.isClosed_of_isOpen h_step_hyp_18560⟩
  have hfin : finrank F (IntermediateField.fixedField S) = S.index := by
    rw [IntermediateField.finrank_eq_fixingSubgroup_index, h_eq_hyp_9172]
  have h_ne_zero_hyp_1422 : E.fixingSubgroup.index ≠ 0 := by
    rw [← IntermediateField.finrank_eq_fixingSubgroup_index]
    exact Module.finrank_pos.ne'
  have h_ne_zero_hyp_438 : S.index ≠ 0 := fun h0 =>
    h_ne_zero_hyp_1422 (Nat.eq_zero_of_zero_dvd (h0 ▸ Subgroup.index_dvd_of_le hS))
  have : FiniteDimensional F (IntermediateField.fixedField S) :=
    Module.finite_of_finrank_pos (by rw [hfin]; exact Nat.pos_of_ne_zero h_ne_zero_hyp_438)
  exact ⟨IntermediateField.fixedField S, this, hfin.le, h_eq_hyp_9172.le⟩

end Corollaries.ConvexMeasureNs62
