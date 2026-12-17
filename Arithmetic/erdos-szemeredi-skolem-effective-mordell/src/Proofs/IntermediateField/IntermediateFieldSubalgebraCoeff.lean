module
public import Proofs.Measure.MeasureIntermediateFieldNumberField

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

private theorem of_intermediate_field_lem_64 {L K : Type} [Field L] [Field K]
    [Algebra L K] (T : Set K) (hT : IntermediateField.adjoin L T = ⊤) :
    IsFractionRing (Algebra.adjoin L T) K :=
  IsFractionRing.of_field _ _ fun z => by
    have hz : z ∈ IntermediateField.adjoin L T := hT ▸ IntermediateField.mem_top
    obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
    exact ⟨⟨r, hr⟩, ⟨s, hs⟩, rfl⟩

theorem aux_lem_33284 : intermediateFieldFinsetCoeffDef := by
  intro L K _ _ _ g S hS x f hx hf
  let T : Set K := (S : Set K) ∪ Set.range x ∪ {f}
  have hT : IntermediateField.adjoin L T = ⊤ := by
    rw [eq_top_iff, ← hS]
    exact IntermediateField.adjoin.mono _ _ _ (Set.subset_union_left.trans Set.subset_union_left)
  have hfin : T.Finite :=
    (S.finite_toSet.union (Set.finite_range x)).union (Set.finite_singleton f)
  have h_step_14262 : ∀ j, x j ∈ Algebra.adjoin L T := fun j =>
    Algebra.subset_adjoin (Or.inl (Or.inr ⟨j, rfl⟩))
  have h_step_48527 : f ∈ Algebra.adjoin L T := Algebra.subset_adjoin (Or.inr rfl)
  exact ⟨{ ring := Algebra.adjoin L T
           fld_143 := Subalgebra.fg_def.2 ⟨T, hfin, rfl⟩
           isFractionRing := of_intermediate_field_lem_64 T hT
           coord := fun j => ⟨x j, h_step_14262 j⟩
           isTranscendenceBasis := hx
           coeff := ⟨f, h_step_48527⟩
           coeff_ne_zero := fun h => hf (congrArg Subtype.val h) }, fun _ => rfl, rfl⟩

end aux_sym_5167.aux_sym_6953
