import Proofs.CoreArithmetic.ParshinCoreArithmeticEqPart3
import Proofs.CoreArithmetic.SchemeSettingCoreArithmeticEqPart7
import Proofs.LinearRecurrence.SchemeSettingDetEq72

namespace Arithmetic2.Parshin.SchemeSetting

theorem IsCoreArithmeticNeZeroPred34 : ArtinGaloisNs206 :=
  have a := SmoothCurve.core_arithmetic_prop_lem_216.core_arithmetic_eq_lem_136 (SmoothCurve.core_arithmetic_prop_lem_2590.before SmoothCurve.core_arithmetic_eq_lem_15968)
  have b := SmoothCurve.AbelianHeightsStateNs.core_arithmetic_eq_lem_1570 SmoothCurve.submodulePrimeDef_10 a MilnorWood.MatrixLinearNs110.WittSubspaceNs592
  have s := SmoothCurve.AbelianHeightsStateNs.core_arithmetic_prop_lem_2590
  have u := s.val_fld_298 b
  have v := s.val_fld_5084 b u
  ⟨WittSubspaceNs958.scheme_eq_lem_210, WittSubspaceNs958.matrix_linear_eq_lem_7804.polynomial_rings_mem_of_has_deriv_deriv_lem, WittSubspaceNs958.change, a.val_fld_6026, a.val_fld_5638, SmoothCurve.submodulePrimeDef_10.val_fld_2908 a, b.IsMvpolyPolyAbsEventuallyPred,
    SmoothCurve.submodulePrimeDef_10.val_fld_608 a, s.val_fld_2970 b, s.val_fld_5234 b, s.val_fld_2166 b,
    SmoothCurve.AbelianHeightsStateNs.core_arithmetic_eq_lem_2052.val_fld_5958, u, v, s.val_fld_5934 b, s.val_fld_4058 b u v, s.val_fld_4466 b u v,
    s.val_fld_1242 b⟩

theorem IsCombinatoricsGraphIffPred16 : SectionIdentities ∧ DegreeIdentities ∧ NodeIdentities ∧ RankEq :=
  ⟨core_arithmetic_eq_lem_11456 IsCoreArithmeticNeZeroPred34, core_arithmetic_eq_lem_5792 IsCoreArithmeticNeZeroPred34, core_arithmetic_eq_lem_22526 IsCoreArithmeticNeZeroPred34, core_arithmetic_eq_lem_18354 IsCoreArithmeticNeZeroPred34⟩

theorem core_arithmetic_le_lem_5394 : IsFinrankLogLtPred ∧ IdealSchemeStruct18 ∧ PrimeSpectrumIdealCardStruct ∧ PrimeSpectrumIdealValStruct6 ∧ IsFinrankLePred16 ∧ IsSchemesCurvesLePred :=
  ⟨core_arithmetic_eq_lem_17806 IsCoreArithmeticNeZeroPred34, core_arithmetic_eq_lem_24586 IsCoreArithmeticNeZeroPred34, core_arithmetic_eq_lem_15716 IsCoreArithmeticNeZeroPred34, core_arithmetic_eq_lem_22692 IsCoreArithmeticNeZeroPred34, core_arithmetic_eq_lem_14328 IsCoreArithmeticNeZeroPred34, core_arithmetic_eq_lem_8238 IsCoreArithmeticNeZeroPred34⟩

theorem row : CoreArithmeticNs190 ∧ SchemesCurvesStruct182 ∧ ArtinGaloisNs2320 :=
  core_arithmetic_eq_lem_24482 IsCoreArithmeticNeZeroPred34 scheme_eq_lem_356 Parshin.exact abelian_heights_eq_lem_2048 core_arithmetic_eq_lem_3728 core_arithmetic_eq_lem_15142 core_arithmetic_eq_lem_12772 core_arithmetic_eq_lem_14506

theorem core_arithmetic_eq_lem_14212 : GlobalModel := linear_recurrence_eq_lem_556 IsCoreArithmeticNeZeroPred34 WittSubspaceNs958.convexMeasureDef_638.1 WittSubspaceNs958.convexMeasureDef_638.2.1

end Arithmetic2.Parshin.SchemeSetting
