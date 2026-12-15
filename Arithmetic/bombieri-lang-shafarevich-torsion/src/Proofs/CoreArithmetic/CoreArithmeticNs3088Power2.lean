import Proofs.CombinatoricsGraph.EffectiveFormAbsLe322
import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

namespace Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs3088
open Arithmetic2.V.EffectiveForm

def power_2 (b : ℕ) : ℕ := (b + 2) ^ (b + 2)

theorem core_arithmetic_le_lem_1160 : CoreArithmeticNs3170 power_2 := ⟨fun _ _ h => (Nat.pow_le_pow_left (Nat.add_le_add_right h 2) _).trans
  (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.add_le_add_right h 2)), fun _ => le_rfl⟩

theorem core_arithmetic_le_lem_2706 (i b : ℕ) : jump^[i] power_2 b ≤ _root_.ack (4 + i + 1) (b + 5) :=
  add_comm b 5 ▸ (abs_le_lem_224 (fun b => (Nat.le_add_right _ _).trans (combinatorics_graph_le_lem_394 b)) i b).trans
    (abs_le_lem_322 _ 5 b)

end Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs3088
