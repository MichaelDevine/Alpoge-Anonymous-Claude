import Proofs.CoreArithmetic.CompleteVarietiesSchemesCurves20
import Proofs.SchemesCurves.SchemesCurvesNs816SchemesCurves1270
import Proofs.SchemesCurves.CompleteVarietiesSchemesCurvesEqPart3
import Proofs.SchemesCurves.CompleteVarietiesNormsWittSubspaceLe
import Proofs.CoreArithmetic.CompleteVarietiesPolynomialRings1238
import Proofs.SchemesCurves.SchemesCurvesNs300SchemesCurvesExists
import Proofs.SchemesCurves.SchemesCurvesValuesNs2ValuesAbsEq1068
import Proofs.SchemesCurves.CompleteVarietiesValuesAbelianHeights178
import Proofs.MatrixLinear.MatrixLinearNs2336SumProdEq
import Proofs.MatrixLinear.MatrixLinearNs2096IdealSubmoduleEq
import Proofs.SchemesCurves.SchemesCurvesNs764SchemesCurvesIdeal
import Proofs.SchemesCurves.CompleteVarietiesSchemeArtinGaloisMem
import Proofs.SchemesCurves.SchemesCurvesNs702PolynomialRings680
import Proofs.SchemesCurves.CompleteVarietiesSchemesCurvesEqPart4
import Proofs.SchemesCurves.SchemesCurvesNs616SchemesCurves1516
import Proofs.SchemesCurves.CompleteVarietiesPolynomialRingsEq
import Proofs.WittSubspace.CompleteVarietiesMatrixLinearNe
import Proofs.ArtinGalois.SchemeSettingArtinGaloisExists

namespace Arithmetic2.CompleteVarieties
open Arithmetic2.V.SchemeSetting SchemesCurvesPointsNs

theorem core_arithmetic_eq_lem_6388 : PolynomialRingsStruct268 :=
  IsAbsExistsPred4.atlas core_arithmetic_eq_lem_13762.contDef_14 IsAbsExistsPred4.mvpolyPolyDef_1202 IsAbsExistsPred4.schemesCurvesDef_644 (IsAbsExistsPred4.val_fld_1754 IsAbsExistsPred4.schemesCurvesDef_644)

theorem finrankDef : AbelianHeightsStruct226 := IsAbsExistsPred4.dualBasis IsAbsExistsPred4.rank core_arithmetic_eq_lem_13762.basis core_arithmetic_eq_lem_13762.dual

theorem core_arithmetic_eq_lem_10078 : PolynomialRingsStruct262 := IsAbsExistsPred4.core_arithmetic_eq_lem_10078 IsAbsExistsPred4.card_le_lem_860

theorem core_arithmetic_eq_lem_3552 : LogAbsStruct2 := IsAbsExistsPred4.core_arithmetic_eq_lem_3552 IsAbsExistsPred4.card_le_lem_860 core_arithmetic_eq_lem_10078 IsAbsExistsPred4.val_fld_2234

theorem core_arithmetic_eq_lem_5284 : LogStruct14 := schemes_curves_eq_lem_2270 IsAbsExistsPred4.card_le_lem_860 core_arithmetic_eq_lem_10078 schemes_curves_eq_lem_2388 schemes_curves_eq_lem_926

theorem core_arithmetic_eq_lem_11878 : MatrixLinearNs2628 := schemes_curves_eq_lem_478 core_arithmetic_eq_lem_6388 core_arithmetic_eq_lem_5284

theorem core_arithmetic_eq_lem_21236 : SchemesCurvesStruct294 :=
  schemes_curves_eq_lem_3204 IsAbsExistsPred4.mvpolyPolyDef_1202 IsAbsExistsPred4.schemesCurvesDef_644 (IsAbsExistsPred4.val_fld_1754 IsAbsExistsPred4.schemesCurvesDef_644) IsAbsExistsPred4.rank core_arithmetic_eq_lem_13762.wedge

theorem coreArithmeticDef_2678 : IsLogHeightDiscrMatrixLePred :=
  schemes_curves_eq_lem_2690 IsAbsExistsPred4.card_le_lem_860 core_arithmetic_eq_lem_6388 finrankDef core_arithmetic_eq_lem_10078 core_arithmetic_eq_lem_3552 IsAbsExistsPred4.val_fld_2268 _ schemes_curves_prop_lem_20.2.2.2

theorem core_arithmetic_iff_lem_204 : LogHeightFinrankLogStruct4 := schemes_curves_eq_lem_2282 IsAbsExistsPred4.card_le_lem_860 core_arithmetic_eq_lem_6388 finrankDef
  core_arithmetic_eq_lem_10078 core_arithmetic_eq_lem_3552 IsAbsExistsPred4.val_fld_2268 _ schemes_curves_prop_lem_20.2.2.2

theorem core_arithmetic_iff_lem_626 {k : Type} [Field k] [NumberField k] {V : SchemesCurvesPointsNs k} (A : V.SchemesCurvesNs8) :
    A.MatrixLinearNs2662 ↔ ∃ m σ, A.IsCoreArithmeticNeZeroPred6 m σ :=
  have dim := IsAbsExistsPred4.val_fld_5890 IsAbsExistsPred4.val_fld_6300 IsAbsExistsPred4.val_fld_5260
  ⟨IsAbsExistsPred4.val_fld_2672 dim core_arithmetic_eq_lem_6388 finrankDef IsAbsExistsPred4.centre k V A,
    fun ⟨m, σ, h⟩ => matrix_linear_eq_lem_7792 dim core_arithmetic_eq_lem_6388 finrankDef IsAbsExistsPred4.centre k V A m σ h⟩

theorem core_arithmetic_eq_lem_12488 : WittSubspaceStruct148 :=
  schemes_curves_eq_lem_1008 IsAbsExistsPred4.schemesCurvesDef_644 core_arithmetic_eq_lem_6388 finrankDef fun _ _ _ _ A m σ h => (core_arithmetic_iff_lem_626 A).2 ⟨m, σ, h⟩

theorem core_arithmetic_eq_lem_4866 : IdealSuppStruct := schemes_curves_eq_lem_3628 schemes_curves_eq_lem_3360

theorem core_arithmetic_eq_lem_13010 : CoreArithmeticStruct320 → IdealFinrankSuppStruct :=
  witt_subspace_eq_lem_2148 IsAbsExistsPred4.card_le_lem_860 core_arithmetic_eq_lem_11878 (IsAbsExistsPred4.val_fld_1530 IsAbsExistsPred4.card_le_lem_860) core_arithmetic_eq_lem_21236 coreArithmeticDef_2678
    core_arithmetic_iff_lem_204 IsAbsExistsPred4.val_fld_2268 IsAbsExistsPred4.rank core_arithmetic_eq_lem_4866 core_arithmetic_eq_lem_12488 schemes_curves_eq_lem_1044
    schemes_curves_eq_lem_328 (schemes_curves_eq_lem_408 IsAbsExistsPred4.card_le_lem_860 schemes_curves_eq_lem_50 core_arithmetic_eq_lem_11878 core_arithmetic_eq_lem_12488
      coreArithmeticDef_2678 core_arithmetic_iff_lem_204 IsAbsExistsPred4.val_fld_2268)

theorem core_arithmetic_eq_lem_16730 (h : CoreArithmeticStruct320) : AbcStatement.IsCoreArithmeticExistsPred98 :=
  core_arithmetic_eq_lem_8950 (core_arithmetic_eq_lem_13010 h)

theorem supp_val_exists_lem (G : ℕ → ℕ) (h : IsCoreArithmeticEqPred1300 G) : AbcStatement.IsCoreArithmeticExistsPred98 :=
  core_arithmetic_eq_lem_16730 ((IsAbsExistsPred4.val_fld_866 IsAbsExistsPred4.card_le_lem_860 core_arithmetic_eq_lem_6388 (fun _ _ _ _ A => (core_arithmetic_iff_lem_626 A).1) finrankDef
    IsAbsExistsPred4.rank core_arithmetic_eq_lem_13762.evaluation core_arithmetic_eq_lem_10078 core_arithmetic_eq_lem_3552 IsAbsExistsPred4.val_fld_2268 _ schemes_curves_prop_lem_20.2.2.2 G).1 h)

theorem idealDef_306 : ∃ (K D A : (wittSubspaceDef_994 schemesCurvesDef_468).SchemesCurvesNs8)
    (h_step_hyp_62784 discrLogAbsDef_6 abelianHeightsDef_64 : (wittSubspaceDef_994 schemesCurvesDef_468).SchemesCurvesNs790), K.WittSubspaceNs614 ∧ D.IsClosedExistsPred2 ∧ A.MatrixLinearNs2662 ∧
      D.supp_eventually_lem = (idealSchemeDef_44.support : Set mvpolyPolySchemeDef_2) ∧ K.IsLogAbsExistsPred14 h_step_hyp_62784 ∧ D.IsLogAbsExistsPred14 discrLogAbsDef_6 ∧
        A.IsLogAbsExistsPred14 abelianHeightsDef_64 := by
  obtain ⟨K, hK⟩ := (core_arithmetic_eq_lem_21236 ℚ (wittSubspaceDef_994 schemesCurvesDef_468)).2
  obtain ⟨D, -, hD, supp⟩ := core_arithmetic_eq_lem_4866 ℚ (wittSubspaceDef_994 schemesCurvesDef_468) _ supp_exists_lem_22.1
  obtain ⟨A, -, hA⟩ := core_arithmetic_eq_lem_12488 ℚ schemesCurvesDef_468
  obtain ⟨h_step_hyp_62784, wK⟩ := core_arithmetic_eq_lem_11878 ℚ _ K
  obtain ⟨discrLogAbsDef_6, wittSubspaceDef_192⟩ := core_arithmetic_eq_lem_11878 ℚ _ D
  obtain ⟨abelianHeightsDef_64, h_step_hyp_23128⟩ := core_arithmetic_eq_lem_11878 ℚ _ A
  exact ⟨K, D, A, h_step_hyp_62784, discrLogAbsDef_6, abelianHeightsDef_64, hK, hD, hA, supp, wK, wittSubspaceDef_192, h_step_hyp_23128⟩

end Arithmetic2.CompleteVarieties
