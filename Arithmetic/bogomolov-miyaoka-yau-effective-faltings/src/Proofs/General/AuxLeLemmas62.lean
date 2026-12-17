import Proofs.Finset.FinsetLe

namespace aux_sym_5167.aux_sym_3096.aux_sym_7037
open aux_sym_5167.V.aux_sym_7037

theorem aux_le_lem_7371 (b : ℕ) : aux_sym_1727^[15] (aux_sym_1727^[8] (finsetSumDef_54 E.aux_sym_9577 aux_sym_10515)) b ≤ ack 28 (b + 5) := by
  rw [← Function.iterate_add_apply, Nat.add_comm b]
  exact (aux_le_lem_872 aux_le_lem_1323 23 b).trans (aux_le_lem_1409 27 5 b)

end aux_sym_5167.aux_sym_3096.aux_sym_7037
