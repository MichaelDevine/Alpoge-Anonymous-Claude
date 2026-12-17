import Proofs.Finset.FinsetLe
import Proofs.General.AuxLeLemmas21

namespace aux_sym_5167.AuxNs2305.AuxNs5279
open aux_sym_5167.V.aux_sym_7037

def aux_decl_196 (b : ℕ) : ℕ := (b + 2) ^ (b + 2)

theorem aux_lem_5382 : aux_sym_8606 aux_decl_196 := ⟨fun _ _ h => (Nat.pow_le_pow_left (Nat.add_le_add_right h 2) _).trans
  (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.add_le_add_right h 2)), fun _ => le_rfl⟩

theorem aux_sym_4452 (i b : ℕ) : aux_sym_1727^[i] aux_decl_196 b ≤ _root_.ack (4 + i + 1) (b + 5) :=
  add_comm b 5 ▸ (aux_le_lem_872 (fun b => (Nat.le_add_right _ _).trans (aux_le_lem_1323 b)) i b).trans
    (aux_le_lem_1409 _ 5 b)

end aux_sym_5167.AuxNs2305.AuxNs5279
