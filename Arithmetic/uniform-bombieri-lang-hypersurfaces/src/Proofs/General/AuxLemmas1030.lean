import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly116
import Proofs.Valuation.ValuationFinsetCardLe

set_option autoImplicit false
namespace AuxNs2186.AuxNs5661.W

theorem aux_sym_10414 : AuxNs2186.W.finsetCardProdDef := by
  unfold AuxNs2186.W.finsetCardProdDef aux_sym_9017.auxDef_959
  intro k K _ _ _ _ ι κ _ _ z x c c'
  exact ⟨aux_lem_33371 z x, fun h => ⟨aux_lem_25975 h, aux_lem_28790 h, fun μ _ w hw => aux_lem_30897 h hw⟩, finset_card_mem_lem, fun a b ha hb => aux_lem_5889 ha hb⟩

end AuxNs2186.AuxNs5661.W
