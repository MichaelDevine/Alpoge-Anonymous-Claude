import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq184
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs350
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealIff
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart37
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme66
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart86
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart7
import Reductions.SchemesCurves.SchemesCurvesNs936AppendIdealIdealLe
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936CoreArithmeticEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemesCurvesNs936

private theorem supp_eq_of_ideal_scheme_lem_8 {X : Scheme.{u}} (I : X.IdealSheafData) :
    (↑I.support : Set ↥X) = Set.range (⇑I.subschemeι.base) := by
  simp

private theorem ideal_prop_of_scheme_lem_12 (X : Scheme.{u}) :
    IsEmpty ↥((⊤ : X.IdealSheafData).subscheme) := by
  have h2 : (↑(⊤ : X.IdealSheafData).support : Set ↥X) = ∅ :=
    (Scheme.IdealSheafData.supp_iff_of_ideal_scheme_lem_10 (⊤ : X.IdealSheafData)).mp rfl
  rw [supp_eq_of_ideal_scheme_lem_8] at h2
  exact Set.range_eq_empty_iff.mp h2

theorem schemes_curves_eq_of_ideal_scheme_lem_590 {S X : Scheme.{u}} (σ : S ⟶ X) (J : S.IdealSheafData)
    (h : idealSchemeIdealDef_14 σ J = ⊤) : J = ⊤ := by
  have det_exists_lem_30 : (J.subschemeι ≫ σ).ker = ⊤ := by
    rw [← schemes_curves_eq_of_ideal_scheme_lem_714]
    exact h
  have hle : (⊤ : X.IdealSheafData).subschemeι.ker ≤ (J.subschemeι ≫ σ).ker :=
    le_of_eq (by rw [AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι, det_exists_lem_30])
  have IsConvexMeasureExistsPred82 : IsEmpty ↥J.subscheme := by
    refine ⟨fun z => ?_⟩
    exact (ideal_prop_of_scheme_lem_12 X).elim
      ((IsClosedImmersion.lift (⊤ : X.IdealSheafData).subschemeι (J.subschemeι ≫ σ) hle).base z)
  rw [Scheme.IdealSheafData.supp_iff_of_ideal_scheme_lem_10, supp_eq_of_ideal_scheme_lem_8,
    Set.range_eq_empty_iff]
  exact IsConvexMeasureExistsPred82

private theorem schemes_curves_eq_lem_538 (T : SchemesCurvesNs932.{u}) (h : T.boundary = []) :
    (SchemesCurvesNs346.schemesCurvesDef_4 T).boundary = [] := by
  unfold SchemesCurvesNs346.schemesCurvesDef_4
  simp [h]

private theorem schemes_curves_prop_lem_210 (T : SchemesCurvesNs932.{u})
    (hft : AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52) (h : T.mult = 1) :
    T.IsSchemesCurvesPropPred64 hft := by
  unfold SchemesCurvesNs932.IsSchemesCurvesPropPred64
  simp only [h]
  apply schemes_curves_eq_zero_of_ideal_lem_10

private theorem schemes_curves_prop_lem_1044 {S₁ S₂ : SchemesCurvesNs932.{u}} (h : S₁ = S₂)
    (L : SchemesCurvesNs54.{u}) : HEq (L S₁).toSchemesCurvesNs174 (L S₂).toSchemesCurvesNs174 := by
  cases h
  rfl

namespace SchemesCurvesNs308

theorem schemes_curves_prop_lem_526
    (hinv : IdealSchemeStruct56.{u}) (P Q : ℕ → Prop) (A : ℕ → SchemesCurvesNs54.{u})
    (L L' : SchemesCurvesNs54.{u})
    (h_eq_hyp_2502 : SchemesCurvesNs356 hinv P A)
    (h_step_hyp_16692 : SchemesCurvesStruct248 hinv P A L)
    (log_height_le_lem_26 : ∀ j : ℕ, SchemesCurvesNs880 P j (A j) L)
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : SchemesCurvesNs734 Q L L')
    (h_step_hyp_41082 : ∀ a b : ℕ, a < b → P b → Q a)
    (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs) (hP : P T.dim) (h_step_hyp_30152 : T.IsSchemesCurvesIffPred20)
    (h_step_hyp_21574 : T.boundary = []) (h_step_hyp_6248 : T.mult = 1)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (e : Y ⟶ T.scheme)
    [IsClosedImmersion e] (hq : e ≫ T.schemesCurvesDef_52 = q)
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : IsIdealSchemePropPred2 T.schemesCurvesDef_52 (Scheme.Hom.ker e))
    (J : Y.IdealSheafData) (h_step_hyp_43376 : (T.subst Y q J []).CoreArithmeticModelNs)
    (h_step_hyp_27060 : (T.subst Y q J []).dim < T.dim)
    (h_step_hyp_23678 : T.ideal = idealSchemeIdealDef_14 e J) :
    SchemesCurvesNs960 e (L (T.subst Y q J [])).toSchemesCurvesNs174
      (schemesCurvesDef_776 hinv A T).toSchemesCurvesNs174 := by
  have h_le_hyp_14824 : ∀ x : ↥T.scheme, idealIdealDef_62 T.ideal x ≤ (T.mult : ℕ∞) :=
    (SchemesCurvesNs932.schemes_curves_le_lem_36 T).mp h_step_hyp_30152
  have h_step_hyp_38172 : Q (T.subst Y q J []).dim := h_step_hyp_41082 _ _ h_step_hyp_27060 hP
  by_cases hemp : IsIdealAbsIdealIffPred2 T.ideal T.mult = ∅
  · have hlen0 : (schemesCurvesDef_776 hinv A T).length = 0 :=
      schemes_curves_eq_zero_lem_160 hinv P A T core_arithmetic_eq_lem_15176 hP h_le_hyp_14824 hemp
    have h1 : IsIdealAbsIdealIffPred2 T.ideal 1 = ∅ := by
      rw [← h_step_hyp_6248]
      exact hemp
    have hsupp : (↑T.ideal.support : Set ↥T.scheme) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro x hx
      have hx1 : x ∈ IsIdealAbsIdealIffPred2 T.ideal 1 := (supp_iff_of_ideal_lem_2 T.ideal x).mpr hx
      rw [h1] at hx1
      exact hx1
    have htop : T.ideal = ⊤ :=
      (Scheme.IdealSheafData.supp_iff_of_ideal_scheme_lem_10 T.ideal).mpr hsupp
    have h_step_hyp_53178 : J = ⊤ := by
      refine schemes_curves_eq_of_ideal_scheme_lem_590 e J ?_
      rw [← h_step_hyp_23678]
      exact htop
    have hS : (L (T.subst Y q J [])).length = 0 := by
      refine polynomial_rings_le_of_mvpoly_poly_lem_152.val_fld_4784 (T.subst Y q J []) h_step_hyp_43376 h_step_hyp_38172 ?_
      rw [SchemesCurvesNs932.schemes_curves_eq_of_ideal_scheme_lem_38, SchemesCurvesNs932.schemes_curves_eq_of_ideal_scheme_lem_872, h_step_hyp_53178, h_step_hyp_6248]
      exact ideal_eq_lem_438 1 le_rfl
    exact SchemesCurvesNs960.schemes_curves_prop_of_closed_scheme_lem_26 e _ _ hS hlen0
  · have coeff_ne_zero_of_val_lem : (IsIdealAbsIdealIffPred2 T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hemp
    have hH : MatrixLinearNs104 P T := ⟨hP, h_le_hyp_14824, coeff_ne_zero_of_val_lem, core_arithmetic_eq_lem_15176⟩
    have h_step_hyp_10084 : MatrixLinearNs104 P (SchemesCurvesNs346.schemesCurvesDef_4 T) := hH.schemesCurvesDef_4 h_step_hyp_16692
    have h_nat_deg_hyp_62 : (SchemesCurvesNs346.schemesCurvesDef_4 T).boundary = [] := schemes_curves_eq_lem_538 T h_step_hyp_21574
    have h_step_hyp_57186 : (SchemesCurvesNs346.schemesCurvesDef_4 T).mult = 1 := h_step_hyp_6248
    have h_ideal_hyp_96 : e ≫ (SchemesCurvesNs346.schemesCurvesDef_4 T).schemesCurvesDef_52 = q := hq
    have h_step_hyp_46312 : IsIdealSchemePropPred2 (SchemesCurvesNs346.schemesCurvesDef_4 T).schemesCurvesDef_52 (Scheme.Hom.ker e) := polynomial_rings_eq_of_mvpoly_poly_lem_560
    have h_mem_hyp_3302 : ((SchemesCurvesNs346.schemesCurvesDef_4 T).subst Y q J []).CoreArithmeticModelNs := h_step_hyp_43376
    have h_eq_hyp_796 : (SchemesCurvesNs346.schemesCurvesDef_4 T).ideal = idealSchemeIdealDef_14 e J := h_step_hyp_23678
    have hci : @IsClosedImmersion Y (SchemesCurvesNs346.schemesCurvesDef_4 T).scheme e :=
      inferInstanceAs (IsClosedImmersion e)
    have h_step_hyp_40516 : SchemesCurvesNs138 (SchemesCurvesNs504.schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_step_hyp_10084.valid)
        (schemesCurvesDef_60 hinv A (SchemesCurvesNs346.schemesCurvesDef_4 T) h_step_hyp_10084.valid).schemesCurvesDef_28
        (A 0 ((SchemesCurvesNs346.schemesCurvesDef_4 T).idealDef_138 [Scheme.Hom.ker e])).toSchemesCurvesNs174 :=
      h_eq_hyp_2502.ideal_exists_of_mvpoly_poly_lem_16 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_step_hyp_10084 h_nat_deg_hyp_62 h_step_hyp_57186 Y q e h_ideal_hyp_96 h_step_hyp_46312 J h_mem_hyp_3302 h_eq_hyp_796
    obtain ⟨d, hm, hpb, h_eq_hyp_1326⟩ := schemes_curves_exists_lem_98 hinv P A L h_eq_hyp_2502 h_step_hyp_16692 T hH
    have matrix_linear_exists_of_mvpoly_poly_lem_80 := h_step_hyp_16692.prop_fld_1158 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_step_hyp_10084
    have hsurj := h_step_hyp_16692.surj_prop_lem_26 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_step_hyp_10084
    have hequiv : d.schemesCurvesDef_28.SchemesCurvesNs26
        (A 0 ((SchemesCurvesNs346.schemesCurvesDef_4 T).idealDef_138 [Scheme.Hom.ker e])).toSchemesCurvesNs174 :=
      @SchemesCurvesNs138.core_arithmetic_prop_lem_28 _ _ _ matrix_linear_exists_of_mvpoly_poly_lem_80 hsurj _ _ _ _ hpb h_step_hyp_40516 (SchemesCurvesNs174.closed_scheme_lt_lem _)
    have h_eq_hyp_7216 : (schemesCurvesDef_776 hinv A T).toSchemesCurvesNs174 = d.schemesCurvesDef_28 := by
      rw [h_eq_hyp_1326, ← SchemesCurvesNs504.schemes_curves_eq_lem_3026 T d hm]
      exact SchemesCurvesNs504.schemes_curves_eq_lem_1196 T d hm
    have h_step_hyp_41962 :
        (A 0 ((SchemesCurvesNs346.schemesCurvesDef_4 T).idealDef_138 [Scheme.Hom.ker e])).toSchemesCurvesNs174.SchemesCurvesNs26
          (schemesCurvesDef_776 hinv A T).toSchemesCurvesNs174 := by
      rw [h_eq_hyp_7216]
      exact hequiv.symm
    have h_integrable_hyp_54 : (schemeClosedSchemeDef e).inv ≫ (Scheme.Hom.ker e).subschemeι = e :=
      scheme_eq_of_closed_lem_12 e
    have h_step_hyp_9256 : AlgebraicGeometry.Smooth ((schemeClosedSchemeDef e).inv) := inferInstance
    have h_surj_hyp_48 : AlgebraicGeometry.Surjective ((schemeClosedSchemeDef e).inv) := inferInstance
    have h_eq_hyp_7586 := h_step_hyp_16692.prop_fld_2370 T core_arithmetic_eq_lem_15176 Y q e hq J h_step_hyp_43376 (schemeClosedSchemeDef e).inv h_integrable_hyp_54
    have h_scheme_eq_hyp : ((SchemesCurvesNs346.schemesCurvesDef_4 T).idealDef_138 [Scheme.Hom.ker e]).CoreArithmeticModelNs :=
      h_step_hyp_16692.prop_fld_1672 T core_arithmetic_eq_lem_15176 h_step_hyp_21574 Y q e hq polynomial_rings_eq_of_mvpoly_poly_lem_560
    have h_step_hyp_42316 : P ((SchemesCurvesNs346.schemesCurvesDef_4 T).idealDef_138 [Scheme.Hom.ker e]).dim := by
      rw [SchemesCurvesNs932.schemes_curves_eq_of_ideal_lem_62]
      exact hP
    have h_scheme_eq_hyp_8 : ((SchemesCurvesNs346.schemesCurvesDef_4 T).idealDef_138 [Scheme.Hom.ker e]).IsSchemesCurvesIffPred20 := by
      rw [SchemesCurvesNs932.schemes_curves_le_lem_36]
      exact h_le_hyp_14824
    have h_finite_hyp_8 : AlgebraicGeometry.LocallyOfFiniteType
        ((SchemesCurvesNs346.schemesCurvesDef_4 T).idealDef_138 [Scheme.Hom.ker e]).schemesCurvesDef_52 :=
      h_scheme_eq_hyp.val_fld_6262
    have h_scheme_eq_hyp_4 : ((SchemesCurvesNs346.schemesCurvesDef_4 T).idealDef_138 [Scheme.Hom.ker e]).mult = 1 := by
      rw [SchemesCurvesNs932.schemes_curves_eq_of_ideal_lem_408]
      exact h_step_hyp_57186
    have h_scheme_eq_hyp_6 : ((SchemesCurvesNs346.schemesCurvesDef_4 T).idealDef_138 [Scheme.Hom.ker e]).IsSchemesCurvesPropPred64 h_finite_hyp_8 :=
      schemes_curves_prop_lem_210 _ h_finite_hyp_8 h_scheme_eq_hyp_4
    have h_lt_hyp_1212 : 0 < ((SchemesCurvesNs346.schemesCurvesDef_4 T).idealDef_138 [Scheme.Hom.ker e]).boundary.length := by
      rw [SchemesCurvesNs932.schemes_curves_eq_of_ideal_lem_486]
      exact Nat.zero_lt_one
    have h_scheme_hyp_2 : (T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.schemesCurvesDef_52)
        (idealSchemeIdealDef_14 (schemeClosedSchemeDef e).inv J) []).CoreArithmeticModelNs := h_eq_hyp_7586.1
    have h_supp_subset_hyp_10 : (T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.schemesCurvesDef_52)
        (idealSchemeIdealDef_14 (schemeClosedSchemeDef e).inv J) []).dim < T.dim := by
      rw [h_eq_hyp_7586.2]
      exact h_step_hyp_27060
    have h_step_hyp_28370 : T.ideal
        = idealSchemeIdealDef_14 (Scheme.Hom.ker e).subschemeι
            (idealSchemeIdealDef_14 (schemeClosedSchemeDef e).inv J) := by
      have h1 := schemes_curves_eq_of_ideal_scheme_lem_754 (schemeClosedSchemeDef e).inv
        (Scheme.Hom.ker e).subschemeι (idealSchemeIdealDef_14 (schemeClosedSchemeDef e).inv J)
      rw [schemes_curves_eq_of_ideal_closed_lem_12, h_integrable_hyp_54] at h1
      rw [h_step_hyp_23678]
      exact h1
    have h_step_hyp_18890 : SchemesCurvesNs960 (Scheme.Hom.ker e).subschemeι
        (L (T.subst (Scheme.Hom.ker e).subscheme
            ((Scheme.Hom.ker e).subschemeι ≫ T.schemesCurvesDef_52)
            (idealSchemeIdealDef_14 (schemeClosedSchemeDef e).inv J) [])).toSchemesCurvesNs174
        (A 0 ((SchemesCurvesNs346.schemesCurvesDef_4 T).idealDef_138 [Scheme.Hom.ker e])).toSchemesCurvesNs174 :=
      (log_height_le_lem_26 0).pushforward ((SchemesCurvesNs346.schemesCurvesDef_4 T).idealDef_138 [Scheme.Hom.ker e]) h_scheme_eq_hyp
        h_step_hyp_42316 h_scheme_eq_hyp_8 h_scheme_eq_hyp_6 h_lt_hyp_1212 h_scheme_eq_hyp_4 (idealSchemeIdealDef_14 (schemeClosedSchemeDef e).inv J) h_scheme_hyp_2 h_supp_subset_hyp_10 h_step_hyp_28370
    have h_step_hyp_60 : Q (T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.schemesCurvesDef_52)
        (idealSchemeIdealDef_14 (schemeClosedSchemeDef e).inv J) []).dim := h_step_hyp_41082 _ _ h_supp_subset_hyp_10 hP
    have h_scheme_hyp_16 : (schemeClosedSchemeDef e).inv ≫ (T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.schemesCurvesDef_52)
        (idealSchemeIdealDef_14 (schemeClosedSchemeDef e).inv J) []).schemesCurvesDef_52 = q := by
      have h0 : (schemeClosedSchemeDef e).inv
          ≫ ((Scheme.Hom.ker e).subschemeι ≫ T.schemesCurvesDef_52) = q := by
        rw [← Category.assoc, h_integrable_hyp_54]
        exact hq
      exact h0
    have h_scheme_hyp_40 : ((T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.schemesCurvesDef_52)
        (idealSchemeIdealDef_14 (schemeClosedSchemeDef e).inv J) []).schemeDef_36 Y q
          (schemeClosedSchemeDef e).inv).idealDef_138 []
        = T.subst Y q J [] := by
      show T.subst Y q
          ((idealSchemeIdealDef_14 (schemeClosedSchemeDef e).inv J).comap (schemeClosedSchemeDef e).inv) []
        = T.subst Y q J []
      rw [schemes_curves_eq_of_ideal_closed_lem_12]
    have hbe : SchemesCurvesNs932.SchemesCurvesNs256
        ((T.subst (Scheme.Hom.ker e).subscheme
          ((Scheme.Hom.ker e).subschemeι ≫ T.schemesCurvesDef_52)
          (idealSchemeIdealDef_14 (schemeClosedSchemeDef e).inv J) []).schemeDef_36 Y q
            (schemeClosedSchemeDef e).inv).boundary [] :=
      SchemesCurvesNs932.SchemesCurvesNs256.core_arithmetic_eq_lem_114 []
    have hvalid' : (((T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.schemesCurvesDef_52)
        (idealSchemeIdealDef_14 (schemeClosedSchemeDef e).inv J) []).schemeDef_36 Y q
          (schemeClosedSchemeDef e).inv).idealDef_138 []).CoreArithmeticModelNs := by
      rw [h_scheme_hyp_40]
      exact h_step_hyp_43376
    have hQ' : Q (((T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.schemesCurvesDef_52)
        (idealSchemeIdealDef_14 (schemeClosedSchemeDef e).inv J) []).schemeDef_36 Y q
          (schemeClosedSchemeDef e).inv).idealDef_138 []).dim := by
      rw [h_scheme_hyp_40]
      exact h_step_hyp_38172
    have hstrict := @SchemesCurvesNs734.val_fld_3690 Q L L' polynomial_rings_le_of_mvpoly_poly_lem_152
      (T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.schemesCurvesDef_52)
        (idealSchemeIdealDef_14 (schemeClosedSchemeDef e).inv J) []) h_scheme_hyp_2 h_step_hyp_60 Y q ((schemeClosedSchemeDef e).inv)
      h_step_hyp_9256 h_surj_hyp_48 h_scheme_hyp_16 [] hbe hvalid' hQ'
    have h_scheme_hyp_4 : (L (((T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.schemesCurvesDef_52)
        (idealSchemeIdealDef_14 (schemeClosedSchemeDef e).inv J) []).schemeDef_36 Y q
          (schemeClosedSchemeDef e).inv).idealDef_138 [])).toSchemesCurvesNs174
        = (L (T.subst Y q J [])).toSchemesCurvesNs174 :=
      eq_of_heq (schemes_curves_prop_lem_1044 h_scheme_hyp_40 L)
    have h_step_hyp_43792 : SchemesCurvesNs138 ((schemeClosedSchemeDef e).inv)
        (L (T.subst Y q J [])).toSchemesCurvesNs174
        (L (T.subst (Scheme.Hom.ker e).subscheme
            ((Scheme.Hom.ker e).subschemeι ≫ T.schemesCurvesDef_52)
            (idealSchemeIdealDef_14 (schemeClosedSchemeDef e).inv J) [])).toSchemesCurvesNs174 := by
      rw [← h_scheme_hyp_4]
      exact hstrict
    have h_step_hyp_3514 : SchemesCurvesNs960 e (L (T.subst Y q J [])).toSchemesCurvesNs174
        (A 0 ((SchemesCurvesNs346.schemesCurvesDef_4 T).idealDef_138 [Scheme.Hom.ker e])).toSchemesCurvesNs174 :=
      SchemesCurvesNs960.schemes_curves_prop_of_scheme_lem_324 (schemeClosedSchemeDef e).inv (Scheme.Hom.ker e).subschemeι e
        h_integrable_hyp_54.symm h_step_hyp_43792 h_step_hyp_18890
    exact SchemesCurvesNs960.core_arithmetic_prop_lem_14 e h_step_hyp_3514 h_step_hyp_41962

end SchemesCurvesNs308

end SchemesCurvesNs936
