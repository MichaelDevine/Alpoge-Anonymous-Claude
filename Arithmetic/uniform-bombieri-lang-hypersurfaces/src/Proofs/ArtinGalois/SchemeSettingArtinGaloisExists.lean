import Proofs.CoreArithmetic.SchemeSettingCoreArithmetic1382
import Proofs.CoreArithmetic.SchemeSettingCoreArithmeticEqPart4

namespace Arithmetic2.V.SchemeSetting
open SchemesCurvesNs610

theorem artin_galois_exists_lem_500 : IdealStruct42 :=
  schemes_curves_eq_lem_4048 (schemes_curves_eq_lem_2280 artin_galois_eq_lem_9918 schemes_curves_eq_lem_1646
    schemes_curves_eq_lem_3636 schemes_curves_eq_lem_320 schemes_curves_eq_lem_50 artin_galois_eq_lem_4658 matrix_linear_eq_lem_1524)
    schemes_curves_eq_lem_3636 schemes_curves_eq_lem_4010 schemes_curves_eq_lem_3082 schemes_curves_eq_lem_362

theorem supp_exists_lem_22 : SchemesCurvesNs636 idealSchemeDef_44 ∧
    (∀ i, schemesCurvesDef_468.IsMvpolyPolyIdealExistsPred140 idealSchemeDef_44 0 (schemesCurvesDef_450 i)) ∧
    (∃ (g : ℕ) (d : schemesCurvesDef_468.CoreArithmeticNs244 idealSchemeDef_44)
      (T : Fin schemesCurvesDef_468.dim → Fin (schemesCurvesDef_468.M + 1)), IsIdealPropPred4 g d T schemesCurvesDef_450) ∧
    ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
      ∃ (P : schemesCurvesDef_468.CoreArithmeticNs62 (IntermediateField.adjoin ℚ {x})) (ξ : IntermediateField.adjoin ℚ {x}),
        (ξ : F) = x ∧ P.pt ∉ idealSchemeDef_44.support ∧ IsSchemesCurvesPropPred26 P schemesCurvesDef_468.coord ![1, ξ] ∧
          IsSchemesCurvesPropPred26 P schemesCurvesDef_450 ![1, ξ] := by
  have artin_galois_eq_lem_7100 := schemes_curves_eq_lem_1216
  have mvpolyPolyDef_636 := schemes_curves_eq_lem_1788 (schemes_curves_eq_lem_2084 artin_galois_eq_lem_7100)
  have val_fld_1686 : SchemesCurvesNs636 idealSchemeDef_44 := fun y =>
    ⟨abs_eq_lem_1558 artin_galois_eq_lem_7100 y, schemes_curves_exists_lem_244 artin_galois_eq_lem_7100 mvpolyPolyDef_636 y⟩
  obtain ⟨g, d, T, h⟩ := artin_galois_exists_lem_500 ℚ schemesCurvesDef_468 idealSchemeDef_44 val_fld_1686 _ schemesCurvesDef_450
  refine ⟨val_fld_1686, schemes_curves_ne_zero_lem_172 mvpolyPolyDef_636, ⟨g, d, T, h.1, h.2.1, h.2.2.2⟩, fun F _ _ x h₀ h₁ => ?_⟩
  obtain ⟨P, s, hs, hP⟩ := schemes_curves_eq_lem_3016 artin_galois_eq_lem_7100 F x
  exact ⟨P, _, rfl, schemes_curves_eq_zero_lem_22 mvpolyPolyDef_636 _ P s _ hs hP (fun h => h₀ (congrArg Subtype.val h))
    (fun h => h₁ (congrArg Subtype.val h)), schemes_curves_ne_zero_lem_124 _ P s _ hs hP⟩

theorem artin_galois_eq_lem_4536 (G : ℕ → ℕ) (h : IsSchemesCurvesEqPred344 G) : AbcStatement.IsCoreArithmeticExistsPred98 :=
  core_arithmetic_eq_lem_8950 (abelian_heights_eq_lem_514 artin_galois_exists_lem_500 G h)

end Arithmetic2.V.SchemeSetting
