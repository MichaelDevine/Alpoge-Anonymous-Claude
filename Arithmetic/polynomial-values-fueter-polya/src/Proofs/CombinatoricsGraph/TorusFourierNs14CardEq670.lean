module
public import Proofs.TorusFourier.TorusFourierNs14CubicVinogradovTorus

@[expose] public section

namespace Arithmetic2.TorusFourierNs28.TorusFourierNs14

theorem card_eq_lem_670 : IsTorusFourierLePred2 := by
  intro I I' s c h
  unfold cardSumDef_4
  exact Finset.card_le_card
    (Finset.filter_subset_filter _ (Fintype.piFinset_subset _ _ fun _ => h))

end Arithmetic2.TorusFourierNs28.TorusFourierNs14
