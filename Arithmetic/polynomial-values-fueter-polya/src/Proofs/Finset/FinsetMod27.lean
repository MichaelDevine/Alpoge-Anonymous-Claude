module
public import Proofs.Measure.MeasureIntegralComplex14

@[expose] public section

namespace aux_sym_5167.AuxNs6785.AuxNs3261

theorem aux_sym_11027 : finsetDef_290 := by
  intro I I' s c h
  unfold aux_sym_3460
  exact Finset.card_le_card
    (Finset.filter_subset_filter _ (Fintype.piFinset_subset _ _ fun _ => h))

end aux_sym_5167.AuxNs6785.AuxNs3261
