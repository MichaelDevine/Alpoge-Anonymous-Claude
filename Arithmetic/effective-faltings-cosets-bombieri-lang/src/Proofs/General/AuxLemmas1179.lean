import Proofs.General.LogCardLe2
import Proofs.MvPolynomial.MvpolyNnrealCardLe
import Proofs.MvPolynomial.MvpolyZmodPrimeLe
import Proofs.General.AuxLeLemmas114
import Proofs.General.LogCard2
import Proofs.General.AuxLemmas997
import Proofs.General.AuxLemmas192
import Proofs.General.AuxLemmas406
import Proofs.Prime.CoprimeLog2

namespace aux_sym_5167.aux_sym_6479

theorem aux_lem_19994 : cardDef_135 AuxStruct12 auxDef_10945 :=
  aux_lem_7571 _ (aux_lem_8603 aux_sym_9444.aux_lem_18834 _ (aux_lem_25762 (AuxNs258.aux_decl_928 AuxNs105.aux_sym_57.aux_lem_23984)))

theorem aux_lem_33442 (aux_sym_6549 : ∀ j, 2 ≤ j → coprimeLogDef_4 j (aux_sym_8016 auxDef_10945 j)) (size : auxDef_11104) (nat : auxDef_8597)
    (h : auxDef_13257) : aux_sym_4157.auxDef_3913 ∧ aux_sym_4157.coprimeLogDef_6 :=
  ⟨aux_lem_2897 aux_sym_6549 (aux_sym_4853 size) nat, fun a b c ha hb hab e hc hl => by
    simpa using aux_lem_16802 aux_sym_6549 (aux_sym_4853 size) h a b c ha hb hab e hc (by simpa using hl)⟩

end aux_sym_5167.aux_sym_6479
