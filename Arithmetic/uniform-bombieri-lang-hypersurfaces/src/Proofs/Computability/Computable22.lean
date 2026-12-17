import Proofs.General.AuxLemmas289
import Proofs.NumberField.NumberFieldIdealPrime
import Proofs.Computability.Computable23
import Proofs.Computability.Computable37

namespace aux_sym_5167.E.AuxNs377
open aux_sym_5167 aux_sym_5167.E aux_sym_5167.aux_sym_349

theorem aux_lem_14788 (hH : coprimeLogDef_3) (hV : idealPrimeDef_4) (hI : idealDef_58) (hN : auxDef_10982) (hQ : auxDef_7632) : auxDef_8597 :=
  fun n A h => hQ hH (hN hV hI) _ A (by positivity) h

theorem of_computable_lem_23 (hD : zmodPrimeCardDef_2 aux_sym_5792.aux_decl_896) (hP : auxDef_7866 aux_decl_982) (h₁ : auxDef_3851) (h₂ : auxDef_4576) (h₃ : AuxNs5223)
    (hO : cardDef_132 aux_sym_10515) (hF : numberFieldFinrankDef_95 F.auxDef_4394) (hA : primeProdDef_3) (hc : auxDef_13699)
    (aux_sym_6866 : auxDef_5471) (xC : auxDef_13310) (cm : Computable AuxNs306.auxDef_1065) (aux_sym_3549 : Computable AuxNs306.auxDef_11609)
    (hH : coprimeLogDef_3) (hV : idealPrimeDef_4) (hI : idealDef_58) (hN : auxDef_10982) (hQ : auxDef_7632) :
    aux_sym_4157.computableDef_123 ∧ aux_sym_4157.computableDef_115 ∧ aux_sym_4157.computableDef_129 :=
  have h := of_computable_lem_49 hD hP h₁ h₂ h₃ hO hF hA hc aux_sym_6866 xC (aux_lem_6262 aux_lem_13508 aux_lem_6421)
    (aux_lem_21739 aux_lem_13508 aux_lem_6421) cm aux_sym_3549 (aux_lem_14788 hH hV hI hN hQ)
  ⟨h.1, h.2, aux_lem_5658 h.1⟩

end aux_sym_5167.E.AuxNs377
