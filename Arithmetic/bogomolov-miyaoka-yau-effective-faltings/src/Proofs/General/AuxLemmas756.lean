import Proofs.NumberField.NumberFieldMvpolyFinrankLe32
import Proofs.WittVector.WittNumberFieldNnreal

namespace aux_sym_5167.Flat
open aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs21

def auxDef_4753 (n a : ℕ) : ℕ → ℕ := auxDef_427 n (auxDef_3501 n) a

def auxDef_7103 : Prop := ∀ n a : ℕ, 0 < n → n ≤ a → numberFieldFinrankLogDef_99 (auxDef_5922 n) n a (auxDef_4753 n a)

theorem aux_lem_21412 (flat : auxDef_5163) (slope : AuxNs1676) : auxDef_7103 := fun _ _ hn hna =>
  aux_sym_10514.AuxNs3032.Over.aux_lem_23967 flat hn hna (aux_lem_11078 slope
    (hna.trans ((Nat.le_self_pow two_ne_zero _).trans (Nat.le_mul_of_pos_left _ (by norm_num)))))

end aux_sym_5167.Flat
