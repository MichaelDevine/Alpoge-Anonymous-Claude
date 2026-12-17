import Proofs.General.AuxLemmas167
import Proofs.General.AuxNonemptyLemmas
import Proofs.FourPlaquetteInapproximabilityVariant2
import Proofs.General.AuxModule26

namespace aux_sym_5167.G
open aux_sym_4249

theorem aux_sym_1987 : auxDef_520 :=
  let ⟨c⟩ := AuxNs385.four_plaquette_inapproximable.aux_nonempty_lem_60
  AuxNs65.aux_decl_200 c

theorem aux_lem_8463 (hD : zmodPrimeListDef AuxNs4096.auxDef_1670) (hW : auxDef_3267 AuxNs4096.auxDef_1670)
    (hA : auxDef_1698 AuxNs4096.auxDef_1670) (hR : AuxNs2484 AuxNs4096.auxDef_1670) (hB : auxDef_13123 AuxNs4096.auxDef_1670) : auxDef_195 :=
  aux_lem_24996 (fun R _ => aux_nonempty_lem_41 aux_sym_1987 R) hD hW hA hR hB

end aux_sym_5167.G
