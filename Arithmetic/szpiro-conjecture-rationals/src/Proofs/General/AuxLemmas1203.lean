import Proofs.General.Card21
import Proofs.General.AuxLemmas1129
import Proofs.MvPolynomial.MvpolyExpLogLe6
import Proofs.General.AuxLemmas468
import Proofs.Prime.PrimeCard
import Proofs.General.LogCardLt
import Proofs.MvPolynomial.MvpolyNnrealCardLe2

namespace aux_sym_5167.AuxNs258
open E aux_sym_9444

section
variable (hS : auxDef_2544 aux_sym_9927) (hL : AuxNs6906.logDef_127)
include hS hL

theorem aux_lem_19994 : AuxStruct14.cardDef_135 AuxStruct12 auxDef_10945 :=
  AuxStruct14.aux_lem_7571 _ (aux_sym_10514.AuxNs3032.aux_lem_24148 aux_sym_10514.AuxNs3032.aux_lem_24371 hS _ (aux_lem_25762 (aux_decl_928 hL)))

variable (hC : auxDef_8966 AuxNs306.aux_decl_149 AuxNs306.auxDef_1065 auxDef_9187)
include hC

theorem aux_lem_9218 (d t : ℕ) : aux_sym_4157.aux_sym_6738 d (1 / (t + 1)) (auxDef_4400 auxDef_10945 d t) :=
  aux_decl_864 hC _ (aux_lem_19994 hS hL) d t

theorem aux_lem_31250 (n : ℕ) : aux_sym_4157.NaturalInequalityAtInternal (1 / (n + 1)) (aux_sym_4157.aux_sym_8097 3 (10 ^ 6 * (n + 2)) : ℕ) := by
  have e : 5 * 10 ^ 5 * 2 ^ 1 * (n + 2) - 1 + 1 = 10 ^ 6 * (n + 2) := by
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by positivity))]
    ring
  have h := aux_lem_25896 n _ _ (aux_sym_8732 1 n) (aux_lem_9218 hS hL hC 1 n)
  rwa [e] at h
end

end aux_sym_5167.AuxNs258
