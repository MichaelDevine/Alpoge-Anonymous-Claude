import Proofs.NumberField.NumberFieldPolyFinrankLe2
import Proofs.WittVector.WittNumberFieldPolyEqZero
import Proofs.NumberField.NumberFieldPlacePolyLe4

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 NumberField Module Polynomial

theorem aux_lem_9910 : auxDef_3395 := fun prime lift _ _ _ =>
  ⟨fun P s => finrank_card_le_of_ring_hom_lem_3 P s, fun P => finrank_ring_hom_le_lem_5 lift P,
    fun P a s ha hs => norm_card_le_of_ring_hom_lem prime P a s ha hs⟩

end aux_sym_5167.aux_sym_10058
