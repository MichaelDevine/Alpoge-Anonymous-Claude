import Proofs.Finset.LogFinsetCard3
import Proofs.General.AuxLemmas1118

namespace aux_sym_5167.AuxNs258
open aux_sym_4157

theorem aux_lem_25896 : auxDef_2375 := by
  intro n A x hA h
  refine AuxStruct14.aux_lem_33332 ?_ (E.AuxNs377.aux_lem_19779 n A h)
  have h₁ : aux_sym_8097 1 x + 1 ≤ aux_sym_8097 1 (x + 1) := E.AuxNs6786.aux_le_lem_8774 1 x 1
  have h₂ : 2 * aux_sym_8097 2 x ≤ aux_sym_8097 2 (x + 1) :=
    calc 2 * aux_sym_8097 2 x = 2 ^ (aux_sym_8097 1 x + 1) := by rw [pow_succ, mul_comm]; rfl
      _ ≤ 2 ^ aux_sym_8097 1 (x + 1) := Nat.pow_le_pow_right two_pos h₁
  have h₃ : 3 ^ A ≤ aux_sym_8097 3 (x + 1) :=
    calc 3 ^ A ≤ 4 ^ A := Nat.pow_le_pow_left (by norm_num) A
      _ = 2 ^ (2 * A) := by rw [pow_mul]; norm_num
      _ ≤ 2 ^ aux_sym_8097 2 (x + 1) := Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_left 2 hA.le).trans h₂)
  exact_mod_cast h₃

end aux_sym_5167.AuxNs258
