import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936CenterSchemesCurvesNs646
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936ProdEqIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct34
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme66
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesPred78
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEqSchemePart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart7
import Reductions.SchemesCurves.SchemesCurvesNs936AppendIdealIdealLe
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs356
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart63
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart14
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesIdealPart10
import Reductions.SchemesCurves.SchemesCurvesNs936ListsIdealEq482
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesIdealPart11
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936CoreArithmeticEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs308

theorem schemes_curves_prop_lem_1112
    (h_eq_hyp_2502 : _root_.SchemesCurvesNs936.SchemesCurvesNs356.{u}) (hinv : IdealSchemeStruct56.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → SchemesCurvesNs54.{u}) (IsCoreArithmeticEqPred2670 : SchemesCurvesNs54.{u})
    (hspec : ∀ i : ℕ, SchemesCurvesNs880 P i (A i) IsCoreArithmeticEqPred2670)
    (hshift : SchemesCurvesNs544 P A)
    (T : SchemesCurvesNs932.{u}) (h_step_hyp_50318 : P T.dim)
    (S : SchemesCurvesNs932.{u}) (hV : S.CoreArithmeticModelNs)
    (hO : ∀ x : ↥S.scheme, idealIdealDef_62 S.ideal x ≤ (S.mult : ℕ∞))
    (h_step_hyp_34806 : S.dim ≤ T.dim)
    (H : S.scheme.IdealSheafData)
    (hH : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.schemesCurvesDef_52],
      SchemesCurvesNs646 S.base S.schemesCurvesDef_52 S.ideal S.mult H)
    (h_step_hyp_41032 : SchemesCurvesNs108 S.schemesCurvesDef_52 [H])
    {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
    (hV' : (SchemesCurvesListsNs2.schemeDef_16 S q).CoreArithmeticModelNs)
    (h_le_hyp_68 : (SchemesCurvesListsNs2.schemeDef_16 S q).dim ≤ T.dim)
    (h_lt_hyp_1960 : ∀ [AlgebraicGeometry.LocallyOfFiniteType (SchemesCurvesListsNs2.schemeDef_16 S q).schemesCurvesDef_52],
      SchemesCurvesNs646 (SchemesCurvesListsNs2.schemeDef_16 S q).base
        (SchemesCurvesListsNs2.schemeDef_16 S q).schemesCurvesDef_52 (SchemesCurvesListsNs2.schemeDef_16 S q).ideal
        (SchemesCurvesListsNs2.schemeDef_16 S q).mult (H.comap q))
    (h_step_hyp_61448 : SchemesCurvesNs108 (SchemesCurvesListsNs2.schemeDef_16 S q).schemesCurvesDef_52 [H.comap q]) :
    SchemesCurvesNs566 q
      (SchemesCurvesNs346.idealDef_50 hinv T (fun S₀ _ i => A i S₀)
        (SchemesCurvesListsNs2.schemeDef_16 S q) (H.comap q)).schemesCurvesDef_138.toSchemesCurvesNs174
      (SchemesCurvesNs346.idealDef_50 hinv T (fun S₀ _ i => A i S₀) S H).schemesCurvesDef_138.toSchemesCurvesNs174 := by
  have h_step_hyp_51620 : SchemesCurvesListsNs2.schemeDef_142 S q S.boundary.length
      = (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length := SchemesCurvesListsNs2.schemes_curves_eq_of_scheme_lem_852 S q
  have h_eq_hyp_8770 := SchemesCurvesListsNs2.schemeDef_88 P hmono A IsCoreArithmeticEqPred2670 hspec hshift h_eq_hyp_2502 hinv T h_step_hyp_50318 S q hV hO
    h_step_hyp_34806 hV' h_le_hyp_68 S.boundary.length le_rfl
  rw [h_step_hyp_51620] at h_eq_hyp_8770
  have h_finite_hyp_148 : AlgebraicGeometry.LocallyOfFiniteType
      ((SchemesCurvesNs384.schemesCurvesDef_800 hinv T A S S.boundary.length).proj
        (SchemesCurvesNs384.schemesCurvesDef_800 hinv T A S S.boundary.length).length ≫ S.schemesCurvesDef_52) :=
    SchemesCurvesNs246.schemes_curves_finite_lem_52 h_eq_hyp_2502 S hV _ _ le_rfl
  have h_finite_hyp_58 : AlgebraicGeometry.LocallyOfFiniteType
      ((SchemesCurvesNs384.schemesCurvesDef_800 hinv T A (SchemesCurvesListsNs2.schemeDef_16 S q)
          (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length).proj
        (SchemesCurvesNs384.schemesCurvesDef_800 hinv T A (SchemesCurvesListsNs2.schemeDef_16 S q)
          (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length).length
        ≫ (SchemesCurvesListsNs2.schemeDef_16 S q).schemesCurvesDef_52) :=
    SchemesCurvesNs246.schemes_curves_finite_lem_52 h_eq_hyp_2502 (SchemesCurvesListsNs2.schemeDef_16 S q) hV' _ _
      le_rfl
  have hF := SchemesCurvesNs384.schemes_curves_prop_lem_518 h_eq_hyp_2502 hinv P hmono A IsCoreArithmeticEqPred2670 hspec T h_step_hyp_50318 S
    hV hO h_step_hyp_34806 H h_step_hyp_41032 S.boundary.length le_rfl
  have hF' := SchemesCurvesNs384.schemes_curves_prop_lem_518 h_eq_hyp_2502 hinv P hmono A IsCoreArithmeticEqPred2670 hspec T h_step_hyp_50318
    (SchemesCurvesListsNs2.schemeDef_16 S q) hV' (SchemesCurvesNs384.schemes_curves_le_of_scheme_lem_44 S q hV hO) h_le_hyp_68 (H.comap q)
    h_step_hyp_61448 (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length le_rfl
  have hm : 1 ≤ S.mult := hV.one_le_mult
  have h_eq_hyp_4800 : ∀ x : ↥(SchemesCurvesListsNs2.schemeDef_16 S q).scheme,
      idealIdealDef_62 (SchemesCurvesListsNs2.schemeDef_16 S q).ideal x ≤ ((S.mult : ℕ) : ℕ∞) :=
    SchemesCurvesNs384.schemes_curves_le_of_scheme_lem_44 S q hV hO
  have h_step_hyp_48006 : (SchemesCurvesNs504.idealDef_54 S
      (SchemesCurvesNs384.schemesCurvesDef_800 hinv T A S S.boundary.length) h_finite_hyp_148
      [SchemesCurvesNs346.idealIdealDef_58 (SchemesCurvesNs384.schemesCurvesDef_800 hinv T A S S.boundary.length) H]
      S.boundary.length).dim ≤ T.dim :=
    h_eq_hyp_2502.schemes_curves_le_of_ideal_lem_74 hV _ h_finite_hyp_148 _ _ h_step_hyp_34806
  have h_eq_hyp_6392 : P (SchemesCurvesNs504.idealDef_54 S
      (SchemesCurvesNs384.schemesCurvesDef_800 hinv T A S S.boundary.length) h_finite_hyp_148
      [SchemesCurvesNs346.idealIdealDef_58 (SchemesCurvesNs384.schemesCurvesDef_800 hinv T A S S.boundary.length) H]
      S.boundary.length).dim := hmono _ _ h_step_hyp_48006 h_step_hyp_50318
  have h_step_hyp_39970 : SchemesCurvesNs108
      ((SchemesCurvesNs384.schemesCurvesDef_800 hinv T A S S.boundary.length).proj
        (SchemesCurvesNs384.schemesCurvesDef_800 hinv T A S S.boundary.length).length ≫ S.schemesCurvesDef_52)
      ([SchemesCurvesNs346.idealIdealDef_58 (SchemesCurvesNs384.schemesCurvesDef_800 hinv T A S S.boundary.length) H] ++
        List.drop S.boundary.length
          ((SchemesCurvesNs384.schemesCurvesDef_800 hinv T A S S.boundary.length).boundary
            (SchemesCurvesNs384.schemesCurvesDef_800 hinv T A S S.boundary.length).length)) := by
    simpa [SchemesCurvesNs346.schemes_curves_eq_of_ideal_lem_104] using
      schemes_curves_prop_of_ideal_lem_108 h_eq_hyp_2502 S hV hO H (@hH hV.val_fld_6262)
        (SchemesCurvesNs384.schemesCurvesDef_800 hinv T A S S.boundary.length) hF.2.2 _ le_rfl
  have hVU := SchemesCurvesNs246.schemes_curves_prop_of_ideal_lem_18 h_eq_hyp_2502 S hV
    (SchemesCurvesNs384.schemesCurvesDef_800 hinv T A S S.boundary.length) h_finite_hyp_148
    [SchemesCurvesNs346.idealIdealDef_58 (SchemesCurvesNs384.schemesCurvesDef_800 hinv T A S S.boundary.length) H]
    S.boundary.length h_step_hyp_39970
  have h_step_hyp_31118 : (SchemesCurvesNs504.idealDef_54 (SchemesCurvesListsNs2.schemeDef_16 S q)
      (SchemesCurvesNs384.schemesCurvesDef_800 hinv T A (SchemesCurvesListsNs2.schemeDef_16 S q)
        (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length) h_finite_hyp_58
      [SchemesCurvesNs346.idealIdealDef_58 (SchemesCurvesNs384.schemesCurvesDef_800 hinv T A (SchemesCurvesListsNs2.schemeDef_16 S q)
        (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length) (H.comap q)]
      (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length).dim ≤ T.dim :=
    h_eq_hyp_2502.schemes_curves_le_of_ideal_lem_74 hV' _ h_finite_hyp_58 _ _ h_le_hyp_68
  have h_step_hyp_38140 : P (SchemesCurvesNs504.idealDef_54 (SchemesCurvesListsNs2.schemeDef_16 S q)
      (SchemesCurvesNs384.schemesCurvesDef_800 hinv T A (SchemesCurvesListsNs2.schemeDef_16 S q)
        (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length) h_finite_hyp_58
      [SchemesCurvesNs346.idealIdealDef_58 (SchemesCurvesNs384.schemesCurvesDef_800 hinv T A (SchemesCurvesListsNs2.schemeDef_16 S q)
        (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length) (H.comap q)]
      (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length).dim := hmono _ _ h_step_hyp_31118 h_step_hyp_50318
  have h_step_hyp_33598 : SchemesCurvesNs108
      ((SchemesCurvesNs384.schemesCurvesDef_800 hinv T A (SchemesCurvesListsNs2.schemeDef_16 S q)
        (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length).proj
        (SchemesCurvesNs384.schemesCurvesDef_800 hinv T A (SchemesCurvesListsNs2.schemeDef_16 S q)
          (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length).length
        ≫ (SchemesCurvesListsNs2.schemeDef_16 S q).schemesCurvesDef_52)
      ([SchemesCurvesNs346.idealIdealDef_58 (SchemesCurvesNs384.schemesCurvesDef_800 hinv T A (SchemesCurvesListsNs2.schemeDef_16 S q)
          (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length) (H.comap q)] ++
        List.drop (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length
          ((SchemesCurvesNs384.schemesCurvesDef_800 hinv T A (SchemesCurvesListsNs2.schemeDef_16 S q)
            (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length).boundary
            (SchemesCurvesNs384.schemesCurvesDef_800 hinv T A (SchemesCurvesListsNs2.schemeDef_16 S q)
              (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length).length)) := by
    simpa [SchemesCurvesNs346.schemes_curves_eq_of_ideal_lem_104] using
      schemes_curves_prop_of_ideal_lem_108 h_eq_hyp_2502 (SchemesCurvesListsNs2.schemeDef_16 S q) hV'
        (SchemesCurvesNs384.schemes_curves_le_of_scheme_lem_44 S q hV hO) (H.comap q) (@h_lt_hyp_1960 hV'.val_fld_6262)
        (SchemesCurvesNs384.schemesCurvesDef_800 hinv T A (SchemesCurvesListsNs2.schemeDef_16 S q)
          (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length) hF'.2.2 _ le_rfl
  have hVU' := SchemesCurvesNs246.schemes_curves_prop_of_ideal_lem_18 h_eq_hyp_2502 (SchemesCurvesListsNs2.schemeDef_16 S q) hV'
    (SchemesCurvesNs384.schemesCurvesDef_800 hinv T A (SchemesCurvesListsNs2.schemeDef_16 S q)
      (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length) h_finite_hyp_58
    [SchemesCurvesNs346.idealIdealDef_58 (SchemesCurvesNs384.schemesCurvesDef_800 hinv T A (SchemesCurvesListsNs2.schemeDef_16 S q)
      (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length) (H.comap q)]
    (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length h_step_hyp_33598
  have hsep : SchemesCurvesNs246.IsSchemesCurvesPropPred78 S
      (SchemesCurvesNs384.schemesCurvesDef_800 hinv T A S S.boundary.length) S.boundary.length := hF.1
  have h_step_hyp_61926 : SchemesCurvesNs246.IsSchemesCurvesPropPred78 (SchemesCurvesListsNs2.schemeDef_16 S q)
      (SchemesCurvesNs384.schemesCurvesDef_800 hinv T A (SchemesCurvesListsNs2.schemeDef_16 S q)
        (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length)
      (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length := hF'.1
  simp only [SchemesCurvesNs504.schemes_curves_eq_of_ideal_lem_112]
  exact SchemesCurvesNs166.schemes_curves_prop_of_ideal_lem_336 (P := P) (A := A) (IsCoreArithmeticEqPred2670 := IsCoreArithmeticEqPred2670) (S := S) (q := q)
    (s := SchemesCurvesNs384.schemesCurvesDef_800 hinv T A S S.boundary.length)
    (s' := SchemesCurvesNs384.schemesCurvesDef_800 hinv T A (SchemesCurvesListsNs2.schemeDef_16 S q)
      (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length)
    (PolynomialRingsNs280 := h_eq_hyp_8770) (h_finite_hyp_148 := h_finite_hyp_148) (h_finite_hyp_58 := h_finite_hyp_58) (hinv := hinv) (T := T) (h_eq_hyp_2502 := h_eq_hyp_2502)
    (hspec := hspec 0) (H := H) (hV := hV) (hV' := hV') (hm := hm) (hO := hO) (h_eq_hyp_4800 := h_eq_hyp_4800)
    (h_step_hyp_48006 := h_step_hyp_48006) (h_eq_hyp_6392 := h_eq_hyp_6392) (hVU := hVU) (h_step_hyp_31118 := h_step_hyp_31118) (h_step_hyp_38140 := h_step_hyp_38140) (hVU' := hVU')
    (hsep := hsep) (h_step_hyp_61926 := h_step_hyp_61926)

theorem schemes_curves_prop_lem_298
    (h_eq_hyp_2502 : _root_.SchemesCurvesNs936.SchemesCurvesNs356.{u})
    (h_step_hyp_5126 : _root_.SchemesCurvesNs936.SchemesCurvesNs934.SchemesCurvesNs278)
    (h_step_hyp_2144 : _root_.SchemesCurvesNs936.SchemesCurvesNs384.IdealSchemeStruct6.{u})
    (h_step_hyp_57048 : _root_.SchemesCurvesNs936.SchemesCurvesNs384.IdealSchemeStruct52.{u})
    (hinv : IdealSchemeStruct56.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → SchemesCurvesNs54.{u}) (IsCoreArithmeticEqPred2670 : SchemesCurvesNs54.{u})
    (hspec : ∀ i : ℕ, SchemesCurvesNs880 P i (A i) IsCoreArithmeticEqPred2670)
    (hshift : SchemesCurvesNs544 P A)
    (T T' : SchemesCurvesNs932.{u}) (h_step_hyp_50318 : P T.dim) (h_step_hyp_58448 : P T'.dim)
    (S : SchemesCurvesNs932.{u}) (hV : S.CoreArithmeticModelNs)
    (hO : ∀ x : ↥S.scheme, idealIdealDef_62 S.ideal x ≤ (S.mult : ℕ∞))
    (h_step_hyp_34806 : S.dim ≤ T.dim)
    (h_ne_hyp_178 : ∀ D ∈ S.boundary, D ≠ ⊤)
    (H : S.scheme.IdealSheafData)
    (hH : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.schemesCurvesDef_52],
      SchemesCurvesNs646 S.base S.schemesCurvesDef_52 S.ideal S.mult H)
    (h_step_hyp_41032 : SchemesCurvesNs108 S.schemesCurvesDef_52 [H])
    {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
    (hV' : (SchemesCurvesListsNs2.schemeDef_16 S q).CoreArithmeticModelNs)
    (h_le_hyp_68 : (SchemesCurvesListsNs2.schemeDef_16 S q).dim ≤ T'.dim)
    (h_lt_hyp_1960 : ∀ [AlgebraicGeometry.LocallyOfFiniteType (SchemesCurvesListsNs2.schemeDef_16 S q).schemesCurvesDef_52],
      SchemesCurvesNs646 (SchemesCurvesListsNs2.schemeDef_16 S q).base
        (SchemesCurvesListsNs2.schemeDef_16 S q).schemesCurvesDef_52 (SchemesCurvesListsNs2.schemeDef_16 S q).ideal
        (SchemesCurvesListsNs2.schemeDef_16 S q).mult (H.comap q))
    (h_step_hyp_61448 : SchemesCurvesNs108 (SchemesCurvesListsNs2.schemeDef_16 S q).schemesCurvesDef_52 [H.comap q]) :
    SchemesCurvesNs566 q
      (SchemesCurvesNs346.idealDef_50 hinv T' (IsSchemesCurvesLePred2 A T')
        (SchemesCurvesListsNs2.schemeDef_16 S q) (H.comap q)).schemesCurvesDef_138.toSchemesCurvesNs174
      (SchemesCurvesNs346.idealDef_50 hinv T (IsSchemesCurvesLePred2 A T) S H).schemesCurvesDef_138.toSchemesCurvesNs174 := by
  rcases le_total T.dim T'.dim with hle | hle
  · rw [schemes_curves_eq_of_ideal_lem_20 h_eq_hyp_2502 hinv A T T' hle S hV h_step_hyp_34806 H]
    exact schemes_curves_prop_lem_1112 h_eq_hyp_2502 hinv P hmono A IsCoreArithmeticEqPred2670 hspec hshift T' h_step_hyp_58448 S hV hO
      (le_trans h_step_hyp_34806 hle) H hH h_step_hyp_41032 q hV' h_le_hyp_68 h_lt_hyp_1960 h_step_hyp_61448
  · rw [schemes_curves_eq_of_ideal_lem_20 h_eq_hyp_2502 hinv A T' T hle (SchemesCurvesListsNs2.schemeDef_16 S q) hV' h_le_hyp_68
      (H.comap q)]
    exact schemes_curves_prop_lem_1112 h_eq_hyp_2502 hinv P hmono A IsCoreArithmeticEqPred2670 hspec hshift T h_step_hyp_50318 S hV hO h_step_hyp_34806
      H hH h_step_hyp_41032 q hV' (le_trans h_le_hyp_68 hle) h_lt_hyp_1960 h_step_hyp_61448

end SchemesCurvesNs308

end SchemesCurvesNs936

end
