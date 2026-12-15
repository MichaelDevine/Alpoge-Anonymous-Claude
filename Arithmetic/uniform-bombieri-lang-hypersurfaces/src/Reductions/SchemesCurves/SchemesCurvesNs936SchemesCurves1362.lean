import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.CoreArithmetic.SchemesCurvesNs936SchemesCurvesNs706
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart80
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs656
import Reductions.SchemesCurves.SchemesCurvesNs936WittSubspaceNs958
import Reductions.SchemesCurves.SchemesCurvesNs936WittSubspaceNs958Part2
import Reductions.SchemesCurves.SchemesCurvesNs936CardStruct104
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppSchemePart7
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSubset
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart5
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

theorem SchemesCurvesNs672.schemes_curves_prop_lem_1362 : SchemesCurvesNs672.WittSubspaceNs958.{u} where
  val_fld_3338 := scheme_mem_lem
  val_fld_1358 := supp_exists_of_ideal_scheme_lem

theorem schemes_curves_le_lem_466 : SchemesCurvesNs656.{u} :=
  schemes_curves_prop_lem_1538
    (SchemesCurvesNs844.schemes_curves_prop_lem_786
      (SchemesCurvesNs100.schemes_curves_prop_lem_1438
        (SchemesCurvesNs672.schemes_curves_prop_lem_1242
          SchemesCurvesNs672.schemes_curves_prop_lem_1362)))

theorem schemes_curves_le_lem_286
    (hres : SchemesCurvesNs810.{u})
    (n : ℕ) (A B : SchemesCurvesNs54.{u})
    (hspec : SchemesCurvesNs436 (fun d => d ≤ n) A B) :
    SchemesCurvesNs734 (fun d => d ≤ n) ((schemesCurvesDef_550 hres).coreArithmeticDef_2910 A) A :=
  SchemesCurvesNs672.schemes_curves_le_lem_122
    SchemesCurvesNs672.schemes_curves_prop_lem_1362 hres n A B hspec

end SchemesCurvesNs936

end
