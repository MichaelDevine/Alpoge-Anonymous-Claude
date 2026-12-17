import Proofs.IntermediateField.IntermediateFieldValuationMvpolyMem7
import Proofs.IntermediateField.IntermediateFieldNumberFieldAlgHom5

noncomputable section

namespace aux_sym_5167.AuxNs4562

open aux_sym_5167.V.aux_sym_956

theorem aux_lem_31990 : auxDef_11861 := by
  intro L K _ _ _ ⟨Y⟩
  have hadj : Algebra.IsAlgebraic (IntermediateField.adjoin L (Set.range Y.x)) K :=
    ⟨fun y => by
      have hy : y ∈ IntermediateField.adjoin L (Set.range Y.x) := by
        rw [Y.intermediate_field_fld_3]; trivial
      exact isAlgebraic_algebraMap (⟨y, hy⟩ : IntermediateField.adjoin L (Set.range Y.x))⟩
  rw [IntermediateField.isAlgebraic_adjoin_iff_top] at hadj
  obtain ⟨t, aux_sym_1270, ht⟩ := exists_isTranscendenceBasis_subset (R := L) (Set.range Y.x)
  have hfin : t.Finite := (Set.finite_range _).subset aux_sym_1270
  haveI := hfin.fintype
  exact ⟨Fintype.card t, _, (isTranscendenceBasis_equiv (Fintype.equivFin t).symm).mpr ht⟩

end aux_sym_5167.AuxNs4562
