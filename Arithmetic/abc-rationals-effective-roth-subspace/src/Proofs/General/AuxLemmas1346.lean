import Proofs.MvPolynomial.MvpolyPrimeNnreal4
import Proofs.MvPolynomial.MvpolyCardEvalLe
import Proofs.General.Card27
import Proofs.General.AuxLemmas1312
import Proofs.General.ExpLogLe13
import Proofs.General.NnrealCardList
import Proofs.General.LogSqrtLe
import Proofs.General.AuxLemmas1339
import Proofs.General.AuxLemmas1311
import Proofs.Prime.CoprimeLog3

namespace aux_sym_5167.AuxNs6095

variable (aux_sym_7086 : AuxNs5507 logDef_136) (lifts : E.AuxNs6720.logDef_108)
include aux_sym_7086 lifts

theorem aux_lem_19994 : aux_sym_6479.cardDef_135 AuxStruct12 (auxDef_10945 auxDef_3990) :=
  aux_lem_9466 aux_sym_9444.aux_lem_18834 @aux_sym_7086 aux_lem_25762 aux_sym_4781.AuxNs6241.aux_lem_8603 aux_sym_4781.AuxNs1107.aux_lem_7571
    (aux_lem_6336 aux_lem_24531 (aux_lem_7558 @lifts))

theorem aux_lem_2329
    (aux_sym_6549 : ∀ B, aux_sym_6479.cardDef_135 AuxStruct12 B → ∀ j, 2 ≤ j → aux_sym_6479.coprimeLogDef_4 j (aux_sym_6479.aux_sym_8016 B j))
    (size : aux_sym_6479.auxDef_11104) (nat : aux_sym_6479.auxDef_8597) (h : aux_sym_6479.auxDef_13257) :
    aux_sym_4157.AbcInequalityInternal ∧ aux_sym_4157.coprimeLogDef_7 :=
  have above := aux_sym_6549 _ (aux_lem_19994 @aux_sym_7086 @lifts)
  ⟨aux_lem_2897 above (aux_sym_4853 size aux_lem_3504) nat, fun a b c ha hb hab e hc hl => by
    simpa using aux_lem_16802 above (aux_sym_4853 size aux_lem_3504) h a b c ha hb hab e hc (by simpa using hl)⟩

theorem aux_lem_11556 (aux_sym_8097 : auxDef_5251) : aux_sym_4157.auxDef_7679 := fun d t F _ _ hF x h0 h1 =>
  (aux_lem_9218 (AuxNs2379.aux_lem_27589 aux_sym_9444.elim) (aux_lem_19994 @aux_sym_7086 @lifts) d t F hF x h0
    h1).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (aux_sym_8097 d t))
      (zero_le_one.trans (aux_sym_4781.le_of_number_field_lem_89 F))))

end aux_sym_5167.AuxNs6095
