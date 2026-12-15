import Proofs.SchemesCurves.SchemeSchemesCurvesEqPart6
import Proofs.SchemesCurves.SchemeSchemesCurvesScheme
import Proofs.SchemesCurves.SchemeMvpolyPolyStruct6
import Proofs.SchemesCurves.SchemeSchemesCurvesEqPart5
import Proofs.SchemesCurves.SchemeSchemesCurvesEqPart2
import Proofs.SchemesCurves.SchemeCoreArithmeticNs2976
import Proofs.WittSubspace.WittSubspaceLawsNs2FinPlaceIdeal

noncomputable section

namespace Arithmetic2.Parshin.Scheme

open Module CoreArithmeticNs3662 IntermediateField NumberField DynamicalSetting SmoothCurve KaehlerDifferential AlgebraicGeometry IsLocalRing
open scoped Classical TensorProduct

theorem scheme_eq_lem_338 (k : SchemesCurvesStruct36) (c : LinearRecurrenceNs64) : WittSubspaceLawsNs2.IsFinPlaceIdealValIffPred2 :=
  schemes_curves_eq_lem_244 k SchemesCurvesNs104 (SchemesCurvesNs404 k)
    (schemes_curves_eq_lem_1530 k SchemesCurvesNs104 (schemes_curves_eq_lem_3322 k SchemesCurvesNs104 (schemes_curves_eq_lem_3270 k) (schemes_curves_eq_lem_2636 k) SchemesCurvesNs626 (SchemesCurvesNs482 k)))
    (schemes_curves_eq_lem_2958 (lin_indep_inj_eq_lem (SchemesCurvesNs380 SchemesCurvesNs104 (SchemesCurvesNs272 k SchemesCurvesNs104)) SchemesCurvesNs328) (SchemesCurvesNs298 SchemesCurvesNs104 SchemesCurvesNs784)
      (core_arithmetic_eq_lem_304 k c).val_fld_4454 (matrix_linear_eq_lem_3980 SchemesCurvesNs104 SchemesCurvesNs784 (galois_eq_lem_8 k) SchemesCurvesNs652))

end Arithmetic2.Parshin.Scheme
