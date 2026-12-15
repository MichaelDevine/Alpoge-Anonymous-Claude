import Proofs.ConvexMeasure.MilnorWoodArtinGaloisDefs
import Proofs.CoreArithmetic.HyperbolicCoreArithmetic1040
import Proofs.ConvexMeasure.HyperbolicJensenConvexMeasureMem
import Proofs.ComplexAnalytic.HyperbolicAnalyticDiffOn
import Proofs.ConvexMeasure.HyperbolicAbsMem366
import Proofs.ConvexMeasure.HyperbolicIntegrableSuppEq
import Proofs.ConvexMeasure.HyperbolicConvexMeasureEqPart4
import Proofs.ConvexMeasure.HyperbolicConvexMeasureStruct70
import Proofs.ConvexMeasure.HyperbolicConvexMeasureExists

namespace Arithmetic2.MilnorWood
open Hyperbolic

theorem core_arithmetic_eq_lem_13762 : CoreArithmeticStruct526 where
  derivDef_60 := core_arithmetic_eq_lem_3586
  green := convex_measure_eq_lem_1432
  coreArithmeticDef_1122 := complex_analytic_eq_lem_178
  val_fld_6448 := abs_mem_lem_366 core_arithmetic_eq_lem_3586
  integralDef_14 := convex_measure_eq_lem_2376 (abs_mem_lem_366 core_arithmetic_eq_lem_3586)
  basic := convex_measure_eq_lem_830
  weak := integrable_eq_lem_2 core_arithmetic_eq_lem_3586 convex_measure_eq_lem_830
  convexMeasureDef_324 := convex_measure_eq_lem_3704 complex_analytic_eq_lem_178 (convex_measure_eq_lem_2376 (abs_mem_lem_366 core_arithmetic_eq_lem_3586))

end Arithmetic2.MilnorWood
