import Proofs.General.AuxLemmas1203
import Proofs.General.AuxLemmas997
import Proofs.General.AuxLemmas1169

namespace aux_sym_5167.AuxNs258
open E aux_sym_9444

theorem aux_lem_3434 (hL : AuxNs6906.logDef_127) (d t : ℕ) :
    aux_sym_4157.aux_sym_6738 d (1 / (t + 1)) (auxDef_4400 auxDef_10945 d t) :=
  aux_lem_9218 aux_lem_18834 hL aux_lem_20913 d t

theorem aux_lem_11725 (hL : AuxNs6906.logDef_127) (n : ℕ) :
    aux_sym_4157.NaturalInequalityAtInternal (1 / (n + 1)) (aux_sym_4157.aux_sym_8097 3 (10 ^ 6 * (n + 2)) : ℕ) :=
  aux_lem_31250 aux_lem_18834 hL aux_lem_20913 n

theorem aux_lem_27123 (hL : AuxNs6906.logDef_127) : aux_sym_4157.auxDef_2432 ∧ aux_sym_4157.auxDef_9993 :=
  ⟨aux_lem_11725 hL, fun d t F _ _ hF x h0 h1 => (aux_lem_3434 hL d t F hF x h0 h1).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((aux_sym_8732 d t).le.trans
      (E.AuxNs6786.aux_lem_28060 2 (Nat.sub_le _ 1)))) (zero_le_one.trans (aux_sym_349.aux_le_lem_4573 F))))⟩

end aux_sym_5167.AuxNs258
