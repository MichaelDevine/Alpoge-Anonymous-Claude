import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SplittingIdealIdeal52
import Reductions.SchemesCurves.SchemesCurvesNs936InvariantsSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart2
import Reductions.SchemesCurves.SchemesCurvesNs936ProdEqIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs178
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart10
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme66
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesPred78
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEqSchemePart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart7
import Reductions.SchemesCurves.SchemesCurvesNs936AppendIdealIdealLe
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart59
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs356
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart63
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart54
import Reductions.SchemesCurves.SchemesCurvesNs936ListsIdealEq482
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936CoreArithmeticEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs166

variable (P : ℕ → Prop) (A : ℕ → SchemesCurvesNs54.{u}) (IsCoreArithmeticEqPred2670 : SchemesCurvesNs54.{u})
  (S : SchemesCurvesNs932.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
  (s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary)
  (s' : SchemesCurvesDataNs (SchemesCurvesListsNs2.schemeDef_16 S q).schemesCurvesDef_52 (SchemesCurvesListsNs2.schemeDef_16 S q).ideal
      (SchemesCurvesListsNs2.schemeDef_16 S q).mult (SchemesCurvesListsNs2.schemeDef_16 S q).boundary)
  (PolynomialRingsNs280 : SchemesCurvesNs654 q s'.schemesCurvesDef_138.toSchemesCurvesNs174 s.schemesCurvesDef_138.toSchemesCurvesNs174)
  (h_finite_hyp_148 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.schemesCurvesDef_52))
  (h_finite_hyp_58 : AlgebraicGeometry.LocallyOfFiniteType
    (s'.proj s'.length ≫ (SchemesCurvesListsNs2.schemeDef_16 S q).schemesCurvesDef_52))

theorem schemes_curves_prop_of_ideal_scheme_lem_446
    (h_eq_hyp_2502 : SchemesCurvesNs356.{u})
    (hV : S.CoreArithmeticModelNs) (hV' : (SchemesCurvesListsNs2.schemeDef_16 S q).CoreArithmeticModelNs)
    (H : S.scheme.IdealSheafData) :
    SchemesCurvesNs346.idealIdealDef_58 s' (H.comap q)
      = (SchemesCurvesNs346.idealIdealDef_58 s H).comap PolynomialRingsNs280.schemesCurvesDef_12 := by
  have : AlgebraicGeometry.Flat q := inferInstance
  have h1 : SchemesCurvesNs346.idealIdealDef_58 s' (H.comap q) = s'.convex_measure_le_lem_14 s'.length (H.comap q) := by
    rw [SchemesCurvesNs346.schemes_curves_eq_of_ideal_lem_104, SchemesCurvesNs246.schemes_curves_eq_of_ideal_scheme_lem_936]
  have h2 : SchemesCurvesNs346.idealIdealDef_58 s H = s.convex_measure_le_lem_14 s.length H := by
    rw [SchemesCurvesNs346.schemes_curves_eq_of_ideal_lem_104, SchemesCurvesNs246.schemes_curves_eq_of_ideal_scheme_lem_936]
  rw [h1, h2]
  exact (SchemesCurvesListsNs2.schemes_curves_eq_of_ideal_lem_98 S q s s' PolynomialRingsNs280 h_eq_hyp_2502 hV hV' H).symm

include PolynomialRingsNs280 in
theorem schemes_curves_prop_of_ideal_lem_336
    (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u})
    (h_eq_hyp_2502 : SchemesCurvesNs356.{u})
    (hspec : SchemesCurvesNs880 P 0 (A 0) IsCoreArithmeticEqPred2670)
    (H : S.scheme.IdealSheafData)
    (hV : S.CoreArithmeticModelNs) (hV' : (SchemesCurvesListsNs2.schemeDef_16 S q).CoreArithmeticModelNs)
    (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, idealIdealDef_62 S.ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (h_eq_hyp_4800 : ∀ x : ↥(SchemesCurvesListsNs2.schemeDef_16 S q).scheme,
      idealIdealDef_62 (SchemesCurvesListsNs2.schemeDef_16 S q).ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (h_step_hyp_48006 : (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148
        [SchemesCurvesNs346.idealIdealDef_58 s H] S.boundary.length).dim ≤ T.dim)
    (h_eq_hyp_6392 : P (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148
        [SchemesCurvesNs346.idealIdealDef_58 s H] S.boundary.length).dim)
    (hVU : (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148
        [SchemesCurvesNs346.idealIdealDef_58 s H] S.boundary.length).CoreArithmeticModelNs)
    (h_step_hyp_31118 : (SchemesCurvesNs504.idealDef_54 (SchemesCurvesListsNs2.schemeDef_16 S q) s' h_finite_hyp_58
        [SchemesCurvesNs346.idealIdealDef_58 s' (H.comap q)]
        (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length).dim ≤ T.dim)
    (h_step_hyp_38140 : P (SchemesCurvesNs504.idealDef_54 (SchemesCurvesListsNs2.schemeDef_16 S q) s' h_finite_hyp_58
        [SchemesCurvesNs346.idealIdealDef_58 s' (H.comap q)]
        (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length).dim)
    (hVU' : (SchemesCurvesNs504.idealDef_54 (SchemesCurvesListsNs2.schemeDef_16 S q) s' h_finite_hyp_58
        [SchemesCurvesNs346.idealIdealDef_58 s' (H.comap q)]
        (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length).CoreArithmeticModelNs)
    (hsep : SchemesCurvesNs246.IsSchemesCurvesPropPred78 S s S.boundary.length)
    (h_step_hyp_61926 : SchemesCurvesNs246.IsSchemesCurvesPropPred78 (SchemesCurvesListsNs2.schemeDef_16 S q) s'
      (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length) :
    SchemesCurvesNs566 q
      (SchemesCurvesNs346.idealDef_188 hinv T (fun S₀ _ i => A i S₀) (SchemesCurvesListsNs2.schemeDef_16 S q) s'
        [SchemesCurvesNs346.idealIdealDef_58 s' (H.comap q)]
        (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length 0).schemesCurvesDef_138.toSchemesCurvesNs174
      (SchemesCurvesNs346.idealDef_188 hinv T (fun S₀ _ i => A i S₀) S s
        [SchemesCurvesNs346.idealIdealDef_58 s H] S.boundary.length 0).schemesCurvesDef_138.toSchemesCurvesNs174 := by
  have : AlgebraicGeometry.Flat q := inferInstance
  have h_step_hyp_2326 : AlgebraicGeometry.Smooth PolynomialRingsNs280.schemesCurvesDef_12 := SchemesCurvesNs654.schemes_curves_prop_lem_36 PolynomialRingsNs280
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.schemesCurvesDef_52) :=
    SchemesCurvesNs246.schemes_curves_prop_lem_1256 h_eq_hyp_2502 S hV s s.length le_rfl
  have h_finite_hyp_210 : SchemesCurvesNs346.idealIdealDef_58 s' (H.comap q)
      = (SchemesCurvesNs346.idealIdealDef_58 s H).comap PolynomialRingsNs280.schemesCurvesDef_12 :=
    schemes_curves_prop_of_ideal_scheme_lem_446 S q s s' PolynomialRingsNs280 h_eq_hyp_2502 hV hV' H
  have hlist : List.map (fun Z : (s.obj s.length).IdealSheafData => Z.comap PolynomialRingsNs280.schemesCurvesDef_12)
      [SchemesCurvesNs346.idealIdealDef_58 s H] = [SchemesCurvesNs346.idealIdealDef_58 s' (H.comap q)] :=
    congrArg (fun Z => [Z]) h_finite_hyp_210.symm
  have h_step_hyp_35236 : SchemesCurvesNs932.SchemesCurvesNs256
      (List.map (fun Z : (s.obj s.length).IdealSheafData => Z.comap PolynomialRingsNs280.schemesCurvesDef_12)
        (List.drop S.boundary.length (s.boundary s.length)))
      (List.drop (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length (s'.boundary s'.length)) :=
    SchemesCurvesListsNs2.schemes_curves_prop_of_ideal_lem_338
      (SchemesCurvesListsNs2.schemes_curves_eq_lem_358 S q s s' PolynomialRingsNs280 h_eq_hyp_2502 hV hV')
  have e1 : ((SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 [SchemesCurvesNs346.idealIdealDef_58 s H]
        S.boundary.length).schemeDef_36 (s'.obj s'.length)
      (PolynomialRingsNs280.schemesCurvesDef_12 ≫ (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 [SchemesCurvesNs346.idealIdealDef_58 s H]
        S.boundary.length).schemesCurvesDef_52) PolynomialRingsNs280.schemesCurvesDef_12).boundary
      = List.map (fun D => D.comap PolynomialRingsNs280.schemesCurvesDef_12)
        (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 [SchemesCurvesNs346.idealIdealDef_58 s H]
          S.boundary.length).boundary :=
    SchemesCurvesNs932.schemes_curves_eq_of_scheme_lem_1166 _ _ _ _
  have e2 := SchemesCurvesNs504.schemes_curves_eq_of_ideal_lem_4 S s h_finite_hyp_148
    [SchemesCurvesNs346.idealIdealDef_58 s H] S.boundary.length
  have matrix_linear_eq_lem_9940 := SchemesCurvesNs504.schemes_curves_eq_of_ideal_lem_4 (SchemesCurvesListsNs2.schemeDef_16 S q) s' h_finite_hyp_58
    [SchemesCurvesNs346.idealIdealDef_58 s' (H.comap q)] (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length
  have hbe : SchemesCurvesNs932.SchemesCurvesNs256
      ((SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 [SchemesCurvesNs346.idealIdealDef_58 s H]
          S.boundary.length).schemeDef_36 (s'.obj s'.length)
        (PolynomialRingsNs280.schemesCurvesDef_12 ≫ (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 [SchemesCurvesNs346.idealIdealDef_58 s H]
          S.boundary.length).schemesCurvesDef_52) PolynomialRingsNs280.schemesCurvesDef_12).boundary
      (SchemesCurvesNs504.idealDef_54 (SchemesCurvesListsNs2.schemeDef_16 S q) s' h_finite_hyp_58
        [SchemesCurvesNs346.idealIdealDef_58 s' (H.comap q)]
        (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length).boundary := by
    rw [e1, e2, matrix_linear_eq_lem_9940, h_finite_hyp_210]
    exact SchemesCurvesListsNs2.schemes_curves_prop_of_ideal_lem_240 h_step_hyp_35236
  have h_step_hyp_61534 : List.take (0 + 1)
        (SchemesCurvesNs504.idealDef_54 (SchemesCurvesListsNs2.schemeDef_16 S q) s' h_finite_hyp_58
          [SchemesCurvesNs346.idealIdealDef_58 s' (H.comap q)]
          (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length).boundary
      = List.take (0 + 1)
        ((SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 [SchemesCurvesNs346.idealIdealDef_58 s H]
            S.boundary.length).schemeDef_36 (s'.obj s'.length)
          (PolynomialRingsNs280.schemesCurvesDef_12 ≫ (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 [SchemesCurvesNs346.idealIdealDef_58 s H]
            S.boundary.length).schemesCurvesDef_52) PolynomialRingsNs280.schemesCurvesDef_12).boundary := by
    have t : [SchemesCurvesNs346.idealIdealDef_58 s' (H.comap q)]
        = [(SchemesCurvesNs346.idealIdealDef_58 s H).comap PolynomialRingsNs280.schemesCurvesDef_12] := congrArg (fun Z => [Z]) h_finite_hyp_210
    rw [e1, e2, matrix_linear_eq_lem_9940]
    exact t
  have h_lt_hyp_728 : 0 < (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 [SchemesCurvesNs346.idealIdealDef_58 s H]
      S.boundary.length).boundary.length := by
    rw [e2]
    simp
  have h_lt_hyp_386 : 0 < (SchemesCurvesNs504.idealDef_54 (SchemesCurvesListsNs2.schemeDef_16 S q) s' h_finite_hyp_58
      [SchemesCurvesNs346.idealIdealDef_58 s' (H.comap q)]
      (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length).boundary.length := by
    rw [matrix_linear_eq_lem_9940]
    simp
  have h_eq_hyp_5208 := SchemesCurvesNs182.schemes_curves_prop_of_ideal_lem_58 h_eq_hyp_2502 S hV hm hO s h_finite_hyp_148
    [SchemesCurvesNs346.idealIdealDef_58 s H] S.boundary.length hVU
  have h_step_hyp_40914 := SchemesCurvesNs182.schemes_curves_prop_of_ideal_lem_244 h_eq_hyp_2502 S hV hm hO s h_finite_hyp_148
    [SchemesCurvesNs346.idealIdealDef_58 s H] S.boundary.length hVU
  have h_eq_hyp_9612 := SchemesCurvesNs182.schemes_curves_prop_of_ideal_lem_58 h_eq_hyp_2502 (SchemesCurvesListsNs2.schemeDef_16 S q) hV' hm h_eq_hyp_4800 s'
    h_finite_hyp_58 [SchemesCurvesNs346.idealIdealDef_58 s' (H.comap q)]
    (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length hVU'
  have hpb := SchemesCurvesListsNs2.schemes_curves_prop_of_ideal_lem_334 S q s s' PolynomialRingsNs280 h_eq_hyp_2502 hV hV' h_finite_hyp_148 h_finite_hyp_58 polynomial_rings_eq_of_mvpoly_poly_lem_560
    [SchemesCurvesNs346.idealIdealDef_58 s H] S.boundary.length
    (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length
  have h_mem_hyp_680 : List.append
        (List.map (fun Z : (s.obj s.length).IdealSheafData => Z.comap PolynomialRingsNs280.schemesCurvesDef_12)
          [SchemesCurvesNs346.idealIdealDef_58 s H])
        (List.drop (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length (s'.boundary s'.length))
      = (SchemesCurvesNs504.idealDef_54 (SchemesCurvesListsNs2.schemeDef_16 S q) s' h_finite_hyp_58
          [SchemesCurvesNs346.idealIdealDef_58 s' (H.comap q)]
          (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length).boundary :=
    (congrArg (fun L => List.append L
      (List.drop (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length (s'.boundary s'.length)))
      hlist).trans matrix_linear_eq_lem_9940.symm
  have h_step_hyp_32158 :
      ((SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 [SchemesCurvesNs346.idealIdealDef_58 s H]
          S.boundary.length).schemeDef_36 (s'.obj s'.length)
        (PolynomialRingsNs280.schemesCurvesDef_12 ≫ (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 [SchemesCurvesNs346.idealIdealDef_58 s H]
          S.boundary.length).schemesCurvesDef_52) PolynomialRingsNs280.schemesCurvesDef_12).idealDef_138
        (SchemesCurvesNs504.idealDef_54 (SchemesCurvesListsNs2.schemeDef_16 S q) s' h_finite_hyp_58
          [SchemesCurvesNs346.idealIdealDef_58 s' (H.comap q)]
          (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length).boundary
      = SchemesCurvesNs504.idealDef_54 (SchemesCurvesListsNs2.schemeDef_16 S q) s' h_finite_hyp_58
          [SchemesCurvesNs346.idealIdealDef_58 s' (H.comap q)]
          (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length :=
    ((congrArg (fun L =>
        ((SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 [SchemesCurvesNs346.idealIdealDef_58 s H]
            S.boundary.length).schemeDef_36 (s'.obj s'.length)
          (PolynomialRingsNs280.schemesCurvesDef_12 ≫ (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 [SchemesCurvesNs346.idealIdealDef_58 s H]
            S.boundary.length).schemesCurvesDef_52) PolynomialRingsNs280.schemesCurvesDef_12).idealDef_138 L) h_mem_hyp_680).symm.trans hpb).trans
      (congrArg (fun E => SchemesCurvesNs504.idealDef_54 (SchemesCurvesListsNs2.schemeDef_16 S q) s' h_finite_hyp_58 E
        (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length) hlist)
  have h_step_hyp_22384 : ∀ W : SchemesCurvesNs932.{u},
      W = SchemesCurvesNs504.idealDef_54 (SchemesCurvesListsNs2.schemeDef_16 S q) s' h_finite_hyp_58
        [SchemesCurvesNs346.idealIdealDef_58 s' (H.comap q)]
        (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length → W.CoreArithmeticModelNs := by
    intro W hW
    subst hW
    exact hVU'
  have h_eq_zero_hyp_86 : ∀ W : SchemesCurvesNs932.{u},
      W = SchemesCurvesNs504.idealDef_54 (SchemesCurvesListsNs2.schemeDef_16 S q) s' h_finite_hyp_58
        [SchemesCurvesNs346.idealIdealDef_58 s' (H.comap q)]
        (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length → P W.dim := by
    intro W hW
    subst hW
    exact h_step_hyp_38140
  have h_step_hyp_18456 : ∀ W : SchemesCurvesNs932.{u},
      W = SchemesCurvesNs504.idealDef_54 (SchemesCurvesListsNs2.schemeDef_16 S q) s' h_finite_hyp_58
        [SchemesCurvesNs346.idealIdealDef_58 s' (H.comap q)]
        (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length → W.IsSchemesCurvesIffPred20 := by
    intro W hW
    subst hW
    exact h_eq_hyp_9612
  have h_step_hyp_844 : ∀ W : SchemesCurvesNs932.{u},
      W = SchemesCurvesNs504.idealDef_54 (SchemesCurvesListsNs2.schemeDef_16 S q) s' h_finite_hyp_58
        [SchemesCurvesNs346.idealIdealDef_58 s' (H.comap q)]
        (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length → 0 < W.boundary.length := by
    intro W hW
    subst hW
    exact h_lt_hyp_386
  have h_step_hyp_8716 : ∀ W : SchemesCurvesNs932.{u},
      W = SchemesCurvesNs504.idealDef_54 (SchemesCurvesListsNs2.schemeDef_16 S q) s' h_finite_hyp_58
        [SchemesCurvesNs346.idealIdealDef_58 s' (H.comap q)]
        (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length →
      ∀ hft : AlgebraicGeometry.LocallyOfFiniteType W.schemesCurvesDef_52, W.IsSchemesCurvesPropPred64 hft := by
    intro W hW hft
    subst hW
    exact SchemesCurvesNs182.schemes_curves_prop_of_ideal_lem_244 h_eq_hyp_2502 (SchemesCurvesListsNs2.schemeDef_16 S q) hV' hm h_eq_hyp_4800 s' h_finite_hyp_58
      [SchemesCurvesNs346.idealIdealDef_58 s' (H.comap q)]
      (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length hVU'
  have h_eq_hyp_1244 := @SchemesCurvesNs880.val_fld_6136 P 0 (A 0) IsCoreArithmeticEqPred2670 hspec
    (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 [SchemesCurvesNs346.idealIdealDef_58 s H] S.boundary.length)
    hVU h_eq_hyp_6392 h_eq_hyp_5208 h_step_hyp_40914 h_lt_hyp_728 (s'.obj s'.length)
    (PolynomialRingsNs280.schemesCurvesDef_12 ≫ (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 [SchemesCurvesNs346.idealIdealDef_58 s H]
      S.boundary.length).schemesCurvesDef_52) PolynomialRingsNs280.schemesCurvesDef_12 (SchemesCurvesNs654.schemes_curves_prop_lem_36 PolynomialRingsNs280) rfl
    (SchemesCurvesNs504.idealDef_54 (SchemesCurvesListsNs2.schemeDef_16 S q) s' h_finite_hyp_58
      [SchemesCurvesNs346.idealIdealDef_58 s' (H.comap q)]
      (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length).boundary
    hbe h_step_hyp_61534 (h_step_hyp_22384 _ h_step_hyp_32158) (h_eq_zero_hyp_86 _ h_step_hyp_32158) (h_step_hyp_18456 _ h_step_hyp_32158) (h_step_hyp_8716 _ h_step_hyp_32158 _)
    (h_step_hyp_844 _ h_step_hyp_32158)
  have hp : PolynomialRingsNs280.schemesCurvesDef_12 ≫ (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148
        [SchemesCurvesNs346.idealIdealDef_58 s H] S.boundary.length).schemesCurvesDef_52
      = (SchemesCurvesNs504.idealDef_54 (SchemesCurvesListsNs2.schemeDef_16 S q) s' h_finite_hyp_58
          [SchemesCurvesNs346.idealIdealDef_58 s' (H.comap q)]
          (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length).schemesCurvesDef_52 :=
    (congrArg (fun mm => PolynomialRingsNs280.schemesCurvesDef_12 ≫ mm)
        (SchemesCurvesNs504.schemes_curves_eq_of_ideal_lem_142 S s h_finite_hyp_148
          [SchemesCurvesNs346.idealIdealDef_58 s H] S.boundary.length)).trans
      ((SchemesCurvesListsNs2.schemes_curves_eq_lem_1466 S q s s' PolynomialRingsNs280).trans
        (SchemesCurvesNs504.schemes_curves_eq_of_ideal_lem_142 (SchemesCurvesListsNs2.schemeDef_16 S q) s' h_finite_hyp_58
          [SchemesCurvesNs346.idealIdealDef_58 s' (H.comap q)]
          (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length).symm)
  have hI : (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 [SchemesCurvesNs346.idealIdealDef_58 s H]
        S.boundary.length).ideal.comap PolynomialRingsNs280.schemesCurvesDef_12
      = (SchemesCurvesNs504.idealDef_54 (SchemesCurvesListsNs2.schemeDef_16 S q) s' h_finite_hyp_58
          [SchemesCurvesNs346.idealIdealDef_58 s' (H.comap q)]
          (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length).ideal :=
    (congrArg (fun J => J.comap PolynomialRingsNs280.schemesCurvesDef_12)
        (SchemesCurvesNs182.schemes_curves_eq_of_ideal_lem_396 S s h_finite_hyp_148
          [SchemesCurvesNs346.idealIdealDef_58 s H] S.boundary.length)).trans
      ((SchemesCurvesListsNs2.schemes_curves_eq_lem_970 S q s s' PolynomialRingsNs280 h_eq_hyp_2502 hV hV' h_finite_hyp_148 h_finite_hyp_58 polynomial_rings_eq_of_mvpoly_poly_lem_560).trans
        (SchemesCurvesNs182.schemes_curves_eq_of_ideal_lem_396 (SchemesCurvesListsNs2.schemeDef_16 S q) s' h_finite_hyp_58
          [SchemesCurvesNs346.idealIdealDef_58 s' (H.comap q)]
          (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length).symm)
  have matrix_linear_eq_zero_lem_508 : (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 [SchemesCurvesNs346.idealIdealDef_58 s H]
        S.boundary.length).mult
      = (SchemesCurvesNs504.idealDef_54 (SchemesCurvesListsNs2.schemeDef_16 S q) s' h_finite_hyp_58
          [SchemesCurvesNs346.idealIdealDef_58 s' (H.comap q)]
          (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length).mult :=
    (SchemesCurvesNs504.schemes_curves_eq_of_ideal_lem_106 S s h_finite_hyp_148
        [SchemesCurvesNs346.idealIdealDef_58 s H] S.boundary.length).trans
      (SchemesCurvesNs504.schemes_curves_eq_of_ideal_lem_106 (SchemesCurvesListsNs2.schemeDef_16 S q) s' h_finite_hyp_58
        [SchemesCurvesNs346.idealIdealDef_58 s' (H.comap q)]
        (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length).symm
  have inner : SchemesCurvesNs566 PolynomialRingsNs280.schemesCurvesDef_12
      (A 0 (SchemesCurvesNs504.idealDef_54 (SchemesCurvesListsNs2.schemeDef_16 S q) s' h_finite_hyp_58
          [SchemesCurvesNs346.idealIdealDef_58 s' (H.comap q)]
          (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length)).toSchemesCurvesNs174
      (A 0 (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 [SchemesCurvesNs346.idealIdealDef_58 s H]
          S.boundary.length)).toSchemesCurvesNs174 :=
    schemes_curves_prop_of_ideal_scheme_lem_154 (A 0) _ _ _ _ PolynomialRingsNs280.schemesCurvesDef_12 _ _ _ _ _ _ _ _ hp hI matrix_linear_eq_zero_lem_508 rfl h_eq_hyp_1244
  have h_lt_hyp_636 : 0 < ([SchemesCurvesNs346.idealIdealDef_58 s H] ++
      (s.boundary s.length).drop S.boundary.length).length := by simp
  have h_lt_hyp_2018 : 0 < ([SchemesCurvesNs346.idealIdealDef_58 s' (H.comap q)] ++
      (s'.boundary s'.length).drop (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length).length := by simp
  obtain ⟨artin_galois_eq_lem_782, heq, -⟩ := SchemesCurvesNs182.schemes_curves_prop_lem_126 h_eq_hyp_2502 hinv T P A IsCoreArithmeticEqPred2670 0 hspec
    (fun S₀ _ i => A i S₀) (fun _ _ _ => rfl) S hV hm hO s
    [SchemesCurvesNs346.idealIdealDef_58 s H] S.boundary.length h_finite_hyp_148 h_step_hyp_48006 h_eq_hyp_6392 hVU h_lt_hyp_636
    (SchemesCurvesNs384.supp_mem_lem_22 S s S.boundary.length hsep)
  obtain ⟨h_le_hyp_5362, heq', -⟩ := SchemesCurvesNs182.schemes_curves_prop_lem_126 h_eq_hyp_2502 hinv T P A IsCoreArithmeticEqPred2670 0 hspec
    (fun S₀ _ i => A i S₀) (fun _ _ _ => rfl) (SchemesCurvesListsNs2.schemeDef_16 S q) hV' hm h_eq_hyp_4800 s'
    [SchemesCurvesNs346.idealIdealDef_58 s' (H.comap q)] (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length
    h_finite_hyp_58 h_step_hyp_31118 h_step_hyp_38140 hVU' h_lt_hyp_2018
    (SchemesCurvesNs384.supp_mem_lem_22 (SchemesCurvesListsNs2.schemeDef_16 S q) s'
      (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length h_step_hyp_61926)
  rw [heq, heq']
  exact schemes_curves_prop_of_ideal_scheme_lem_300 q s _ s' _ hinv PolynomialRingsNs280
    (inner.schemes_curves_nonempty_of_scheme_lem_2.some.toData2)

include PolynomialRingsNs280 in
def idealDef_190
    (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u})
    (h_eq_hyp_2502 : SchemesCurvesNs356.{u})
    (hspec : SchemesCurvesNs880 P 0 (A 0) IsCoreArithmeticEqPred2670)
    (H : S.scheme.IdealSheafData)
    (hV : S.CoreArithmeticModelNs) (hV' : (SchemesCurvesListsNs2.schemeDef_16 S q).CoreArithmeticModelNs)
    (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, idealIdealDef_62 S.ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (h_eq_hyp_4800 : ∀ x : ↥(SchemesCurvesListsNs2.schemeDef_16 S q).scheme,
      idealIdealDef_62 (SchemesCurvesListsNs2.schemeDef_16 S q).ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (h_step_hyp_48006 : (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148
        [SchemesCurvesNs346.idealIdealDef_58 s H] S.boundary.length).dim ≤ T.dim)
    (h_eq_hyp_6392 : P (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148
        [SchemesCurvesNs346.idealIdealDef_58 s H] S.boundary.length).dim)
    (hVU : (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148
        [SchemesCurvesNs346.idealIdealDef_58 s H] S.boundary.length).CoreArithmeticModelNs)
    (h_step_hyp_31118 : (SchemesCurvesNs504.idealDef_54 (SchemesCurvesListsNs2.schemeDef_16 S q) s' h_finite_hyp_58
        [SchemesCurvesNs346.idealIdealDef_58 s' (H.comap q)]
        (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length).dim ≤ T.dim)
    (h_step_hyp_38140 : P (SchemesCurvesNs504.idealDef_54 (SchemesCurvesListsNs2.schemeDef_16 S q) s' h_finite_hyp_58
        [SchemesCurvesNs346.idealIdealDef_58 s' (H.comap q)]
        (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length).dim)
    (hVU' : (SchemesCurvesNs504.idealDef_54 (SchemesCurvesListsNs2.schemeDef_16 S q) s' h_finite_hyp_58
        [SchemesCurvesNs346.idealIdealDef_58 s' (H.comap q)]
        (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length).CoreArithmeticModelNs)
    (hsep : SchemesCurvesNs246.IsSchemesCurvesPropPred78 S s S.boundary.length)
    (h_step_hyp_61926 : SchemesCurvesNs246.IsSchemesCurvesPropPred78 (SchemesCurvesListsNs2.schemeDef_16 S q) s'
      (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length) :
    SchemesCurvesNs654 q
      (SchemesCurvesNs346.idealDef_188 hinv T (fun S₀ _ i => A i S₀) (SchemesCurvesListsNs2.schemeDef_16 S q) s'
        [SchemesCurvesNs346.idealIdealDef_58 s' (H.comap q)]
        (SchemesCurvesListsNs2.schemeDef_16 S q).boundary.length 0).schemesCurvesDef_138.toSchemesCurvesNs174
      (SchemesCurvesNs346.idealDef_188 hinv T (fun S₀ _ i => A i S₀) S s
        [SchemesCurvesNs346.idealIdealDef_58 s H] S.boundary.length 0).schemesCurvesDef_138.toSchemesCurvesNs174 :=
  (SchemesCurvesNs566.schemes_curves_nonempty_of_scheme_lem_2
    (schemes_curves_prop_of_ideal_lem_336 (P := P) (A := A) (IsCoreArithmeticEqPred2670 := IsCoreArithmeticEqPred2670) (S := S) (q := q)
      (s := s) (s' := s') (PolynomialRingsNs280 := PolynomialRingsNs280) (h_finite_hyp_148 := h_finite_hyp_148) (h_finite_hyp_58 := h_finite_hyp_58)
      (hinv := hinv) (T := T) (h_eq_hyp_2502 := h_eq_hyp_2502) (hspec := hspec) (H := H)
      (hV := hV) (hV' := hV') (hm := hm) (hO := hO) (h_eq_hyp_4800 := h_eq_hyp_4800)
      (h_step_hyp_48006 := h_step_hyp_48006) (h_eq_hyp_6392 := h_eq_hyp_6392) (hVU := hVU)
      (h_step_hyp_31118 := h_step_hyp_31118) (h_step_hyp_38140 := h_step_hyp_38140) (hVU' := hVU')
      (hsep := hsep) (h_step_hyp_61926 := h_step_hyp_61926))).some

end SchemesCurvesNs166

end SchemesCurvesNs936

end
