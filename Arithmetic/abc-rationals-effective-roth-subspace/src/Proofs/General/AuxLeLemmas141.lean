import Proofs.General.AuxDefs50
import Proofs.NumberField.NumberFieldMvpolyPoly117
import Proofs.NumberField.NumberFieldPlaceMvpoly129
import Proofs.NumberField.NumberFieldPlaceMvpoly128
import Proofs.General.AuxLemmas1307
import Proofs.General.AuxDefs51

namespace aux_sym_4781.aux_sym_9190.AuxNs896
open aux_sym_5167 aux_sym_5167.V aux_sym_5167.V.aux_sym_7037

theorem aux_sym_10940 (aux_sym_8186 : auxDef_8382) (a : ℕ) {i j : ℕ} (h : i ≤ j) (b : ℕ) : aux_sym_217 a i b ≤
    aux_sym_217 a j b :=
  ((aux_sym_8186 a).2.2 _ (aux_sym_8186 a).1).1 _ _ b b (Nat.pow_le_pow_right (by norm_num) h) le_rfl

theorem aux_lem_28080 (s : aux_sym_9190.AuxNs4048.AuxStruct37) (span : aux_sym_5760.wittPrimeDef_15)
    (bounded : AuxNs3435) (aux_sym_8186 : auxDef_8382)
    (aux : wittMvpolyPrimeDef_41) (h_step_53515 : AuxNs4966) (tensor : AuxNs4217)
    (point : ∀ a, AuxNs5983 (aux_sym_217 a 4) (numberFieldMvpolyFinsetDef_5 a))
    (formula : ∀ a, AuxNs5983 (aux_sym_217 a 7) (numberFieldPlaceFinrankDef_51 a)) {i : ℕ}
    (hi : 8 ≤ i) (a : ℕ) : mvpolyCardSumDef a (aux_sym_217 a i) :=
  aux_sym_9190.AuxNs4048.aux_lem_3046 s span bounded aux_sym_8186 aux h_step_53515 tensor
      (point a _ (aux_sym_10940 aux_sym_8186 a (by norm_num)))
    (formula a _ fun _ => le_rfl) _ (aux_sym_10940 aux_sym_8186 a hi)

end aux_sym_4781.aux_sym_9190.AuxNs896
