module

public import Proofs.ConvexMeasure.CoreArithmeticNs134IntegralLe102
public import Proofs.CoreArithmetic.CoreArithmeticNs134CoreArithmeticEqPart5
public import Proofs.CombinatoricsGraph.CoreArithmeticNs134LogPrimeSum
public import Proofs.CoreArithmetic.CoreArithmeticNs134LogLe1010
public import Proofs.CombinatoricsGraph.CoreArithmeticNs134AbsLe1092
public import Proofs.CoreArithmetic.CoreArithmeticNs134ConvexMeasureLe
public import Proofs.CoreArithmetic.CoreArithmeticNs134ConvexMeasureLePart2
public import Proofs.CoreArithmetic.CoreArithmeticNs134LogLe1292
public import Proofs.CoreArithmetic.CoreArithmeticNs134ConvexMeasure674

@[expose] public section

namespace AnalyticZeroFree.CoreArithmeticNs134

theorem core_arithmetic_eq_lem_7038 : ∀ (A : PlacedTensorLiouville.MatrixLinearNs110) (d : PlacedTensorLiouville.ConvexMeasureNs62 A), d.IsLogLePred30 2000 := fun _ d =>
  { nonneg := by norm_num
    coreArithmeticDef_2316 := convex_measure_eq_lem_4596 d convex_measure_le_lem_1240
    box := core_arithmetic_eq_lem_21612 d (by norm_num)
    val_fld_6558 := convex_measure_eq_lem_1618 d (by norm_num)
    val_fld_4722 :=    convex_measure_eq_lem_152 d (by norm_num)
    val_fld_4950 :=    convex_measure_eq_lem_7152 d (by norm_num)
    goodReduction := combinatorics_graph_eq_lem_3686 d (by norm_num)
    node := convex_measure_le_lem_3282 d (by norm_num)
    convex_measure_eq_lem_1400 := convex_measure_le_lem_1526 d (by norm_num)
    val_fld_4254 := convex_measure_prop_of_log_abs_lem_6 d (by norm_num) }

end AnalyticZeroFree.CoreArithmeticNs134
