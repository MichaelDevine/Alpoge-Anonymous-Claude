import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticEqPart18
import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmetic140
import Proofs.PolynomialRings.ProjectiveVarietiesPolynomialRingsEqPart5
import Proofs.MatrixLinear.ProjectiveVarietiesMatrixLinearEqPart3
import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticEqPart11
import Proofs.CoreArithmetic.ProjectiveVarietiesContLogMem
import Proofs.ConvexMeasure.ProjectiveVarietiesLogLe740
import Proofs.ConvexMeasure.ProjectiveVarietiesConvexMeasureEq
import Proofs.CoreArithmetic.ProjectiveVarietiesConvexMeasure1428
import Proofs.ComplexAnalytic.ProjectiveVarietiesMatrixLinearLe
import Proofs.ComplexAnalytic.ProjectiveVarietiesArtinGalois132
import Proofs.PolynomialRings.ProjectiveVarietiesNormExists118
import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmetic3398
import Proofs.CoreArithmetic.TopCoreArithmeticEqPart3

open Arithmetic2.Hyperbolic

namespace ProjectiveVarieties

theorem core_arithmetic_prop_lem_3942 : PolynomialRingsStruct422 where
  resolve := polynomial_rings_eq_lem_866
  val_fld_5226 := matrix_linear_eq_lem_1276
  val_fld_4428 := core_arithmetic_eq_lem_11202
  val_fld_5438 := cont_log_mem_lem
  val_fld_754 := convex_measure_eq_lem_5278
  val_fld_5422 := convex_measure_eq_lem_1494
  IsAbsEqZeroPred18 := core_arithmetic_eq_lem_9048
  val_fld_518 := complex_analytic_eq_lem_462
  val_fld_4298 := complex_analytic_eq_lem_46
  val_fld_5654 := norm_exists_lem_118

theorem core_arithmetic_eq_lem_13022 : IsAbelianHeightsExistsPred226 :=
  have z := SmoothHypersurfaces.core_arithmetic_eq_lem_19960
  have s := core_arithmetic_prop_lem_2590
  have mvpolyPolyIdealDef_138 := s.val_fld_6448 z.val_fld_3118
  have matrix_linear_le_lem_2338 := s.integralDef_14 mvpolyPolyIdealDef_138
  ⟨z, mvpolyPolyIdealDef_138, s.val_fld_4580, s.val_fld_1618 z.val_fld_3118 z.val_fld_860 matrix_linear_le_lem_2338 (s.val_fld_5674 z.val_fld_3118 (s.val_fld_1768 z.val_fld_3118
    (s.val_fld_2626 z.val_fld_3118 s.val_fld_4102) (s.val_fld_94 z.val_fld_860 matrix_linear_le_lem_2338))), s.combinatorics_graph_exists_lem_10 z.val_fld_3118,
    s.pointwise z.val_fld_860 z.IsMvpolyPolyAbsEventuallyPred, s.val_fld_2710 z.val_fld_860 z.IsMvpolyPolyAbsEventuallyPred,
    SmoothHypersurfaces.core_arithmetic_prop_lem_590.val_fld_898 z.IsMvpolyPolyAbsEventuallyPred z.val_fld_860 z.val_fld_6496 z.val_fld_4980 SmoothHypersurfaces.core_arithmetic_prop_lem_2436.val_fld_4424⟩

theorem core_arithmetic_eq_lem_4462 : CoreArithmeticStruct16 :=
  ⟨UniformBounds.Top.core_arithmetic_eq_lem_806, UniformBounds.Top.core_arithmetic_eq_lem_12776, UniformBounds.Top.core_arithmetic_eq_lem_3032, UniformBounds.Top.core_arithmetic_eq_lem_6032, UniformBounds.Top.core_arithmetic_eq_lem_16258, UniformBounds.Top.core_arithmetic_eq_lem_1608,
    UniformBounds.Top.core_arithmetic_eq_lem_5950, UniformBounds.Top.core_arithmetic_eq_lem_456, UniformBounds.Top.core_arithmetic_eq_lem_11218, UniformBounds.Top.core_arithmetic_eq_lem_13786, UniformBounds.Top.core_arithmetic_eq_lem_15004⟩

theorem core_arithmetic_eq_lem_306 : IsMatrixLinearExistsPred146 ∧ IsMvpolyPolyIdealExistsPred182 := polynomial_rings_eq_lem_210 core_arithmetic_eq_lem_15082 core_arithmetic_eq_lem_4462 core_arithmetic_prop_lem_140 core_arithmetic_eq_lem_15176 core_arithmetic_eq_lem_13022 core_arithmetic_prop_lem_3942

theorem core_arithmetic_eq_lem_24148 : IsMvpolyPolyIdealExistsPred182 := core_arithmetic_eq_lem_306.2

end ProjectiveVarieties
