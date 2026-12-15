import Proofs.CoreArithmetic.CoreArithmeticNs2860LogSumMem
import Proofs.CoreArithmetic.CoreArithmeticNs2860PrimeLe98
import Proofs.ConvexMeasure.CoreArithmeticNs2860SqrtLe210

noncomputable section

namespace ExplicitBounds.CoreArithmeticNs2860

theorem core_arithmetic_eq_lem_17328 : IsCoreArithmeticEqPred1620 :=
  ⟨log_eq_lem_142, core_arithmetic_eq_lem_5800, combinatorics_graph_eq_lem_1374, abs_eq_lem_1056,
    log_lt_lem_2, log_lt_lem_26, combinatorics_graph_eq_lem_1034, core_arithmetic_eq_lem_7512, abs_eq_lem_380,
    core_arithmetic_eq_lem_17180, abs_eq_lem_984, sqrt_eq_lem_6, sqrt_lt_lem_8,
    convex_measure_eq_lem_4144⟩

end ExplicitBounds.CoreArithmeticNs2860
