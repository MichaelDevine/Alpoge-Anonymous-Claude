import Proofs.CombinatoricsGraph.EffectiveFormAbsLe322

namespace Arithmetic2.CurveReduction.EffectiveForm
open Arithmetic2.V.EffectiveForm

theorem core_arithmetic_le_lem_4764 (b : ℕ) : jump^[15] (jump^[8] (baseBound E.constantZero blockSize)) b ≤ ack 28 (b + 5) := by
  rw [← Function.iterate_add_apply, Nat.add_comm b]
  exact (abs_le_lem_224 combinatorics_graph_le_lem_394 23 b).trans (abs_le_lem_322 27 5 b)

end Arithmetic2.CurveReduction.EffectiveForm
