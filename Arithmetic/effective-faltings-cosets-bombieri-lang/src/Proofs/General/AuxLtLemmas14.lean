import Proofs.General.AuxLemmas1163
import Proofs.MvPolynomial.MvpolyNnrealCardLe2
import Proofs.General.Card23
import Proofs.General.AuxLemmas1118
import Proofs.General.AuxLemmas608
import Proofs.General.AuxLeLemmas110
import Proofs.General.AuxLemmas1173

namespace aux_sym_5167.AuxStruct14
open aux_sym_4157

theorem aux_lem_11865 (d t : ℕ) : aux_sym_6738 d (1 / (t + 1)) (auxDef_9218 d t) ∧
    auxDef_9218 d t < aux_sym_8097 3 (10 ^ 5 * 2 ^ d * (t + 2)) :=
  aux_lt_lem_192 aux_sym_10514.AuxNs302.aux_lem_8603 aux_lem_7571 aux_decl_864 (aux_lem_17463 aux_lem_1034) d t

theorem aux_lem_19008 (d t : ℕ) : aux_sym_6738 d (1 / (t + 1)) (aux_sym_8097 3 (10 ^ 5 * 2 ^ d * (t + 2)) : ℕ) :=
  fun F _ _ hF x h0 h1 => ((aux_lem_11865 d t).1 F hF x h0 h1).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (aux_lem_11865 d t).2.le) (zero_le_one.trans (aux_sym_349.aux_le_lem_4573 F))))

theorem aux_lem_16049 (n : ℕ) : NaturalInequalityAtInternal (1 / (n + 1)) (aux_sym_8097 4 (2 * 10 ^ 5 * (n + 2)) : ℕ) :=
  aux_lem_19999 aux_sym_10514.AuxNs302.aux_lem_8603 aux_lem_7571 aux_decl_864 (aux_lem_17463 aux_lem_1034) aux_lem_25896 n

end aux_sym_5167.AuxStruct14
