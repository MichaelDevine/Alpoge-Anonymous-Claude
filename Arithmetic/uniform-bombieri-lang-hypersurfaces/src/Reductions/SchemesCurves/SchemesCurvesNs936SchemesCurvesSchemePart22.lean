import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq184
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart56
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves180
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbsScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves650
import Reductions.SchemesCurves.SchemesCurvesNs936InvariantsSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936TransportIdealEqScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart11
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs178
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct58
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemesCurvesNs936

namespace SchemesCurvesNs70

private theorem schemes_curves_prop_of_scheme_lem_138 {A B : Scheme.{u}} (g : A ⟶ B) [IsIso g] :
    AlgebraicGeometry.Smooth g := inferInstance

private theorem surj_prop_lem_40 {A B : Scheme.{u}} (g : A ⟶ B) [IsIso g] :
    AlgebraicGeometry.Surjective g := inferInstance

private theorem schemes_curves_eq_of_ideal_scheme_lem_622 {X W : Scheme.{u}} {a b : W ⟶ X} (h : a = b)
    (I : X.IdealSheafData) : I.comap a = I.comap b := by
  rw [h]

private theorem ideal_eq_of_scheme_lem_92 {X Y W : Scheme.{u}} (a : W ⟶ Y) (b : Y ⟶ X)
    (M : List X.IdealSheafData) :
    List.map (fun D : Y.IdealSheafData => D.comap a)
        (List.map (fun D : X.IdealSheafData => D.comap b) M)
      = List.map (fun D : X.IdealSheafData => D.comap (a ≫ b)) M := by
  induction M with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons]
      rw [← Scheme.IdealSheafData.comap_comp, ih]

private theorem ideal_eq_of_scheme_lem_70 {X W : Scheme.{u}} {a b : W ⟶ X} (h : a = b)
    (M : List X.IdealSheafData) :
    List.map (fun D : X.IdealSheafData => D.comap a) M
      = List.map (fun D : X.IdealSheafData => D.comap b) M := by
  rw [h]

private theorem schemes_curves_prop_of_ideal_scheme_lem_82 {X : Scheme.{u}} {A B B' : List X.IdealSheafData}
    (h : SchemesCurvesNs932.SchemesCurvesNs256 A B) (hB : B = B') : SchemesCurvesNs932.SchemesCurvesNs256 A B' :=
  hB ▸ h

private theorem schemes_curves_prop_of_ideal_lem_154 (T : SchemesCurvesNs932.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (K : Type u) [Field K] (f : T.base →+* K)
    (Z : (T.injDef K f).scheme.IdealSheafData)
    (IsConvexMeasureExistsPred82 : Z = (T.boundary.get ⟨j, hj⟩).comap (schemesCurvesDef_180 T K f)) :
    IsPullback (idealSchemeDef_86 (schemesCurvesDef_180 T K f) (T.boundary.get ⟨j, hj⟩) Z IsConvexMeasureExistsPred82)
      (Z.subschemeι ≫ (T.injDef K f).schemesCurvesDef_52)
      ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.schemesCurvesDef_52)
      (schemesCurvesDef_646 T.base K f) := by
  have h2 : IsPullback (schemesCurvesDef_180 T K f) ((T.injDef K f).schemesCurvesDef_52) T.schemesCurvesDef_52
      (schemesCurvesDef_646 T.base K f) := IsPullback.of_hasPullback _ _
  exact (schemes_curves_prop_of_ideal_scheme_lem_528 _ _ (schemesCurvesDef_180 T K f)
    (T.boundary.get ⟨j, hj⟩) Z IsConvexMeasureExistsPred82).paste_vert h2

theorem schemes_curves_prop_of_ideal_lem_390 (T : SchemesCurvesNs932.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.injDef K f).scheme.IdealSheafData) (h_le_hyp_9772 : j < E'.length)
    (h_eq_hyp_5016 : E'.get ⟨j, h_le_hyp_9772⟩ = (T.boundary.get ⟨j, hj⟩).comap (schemesCurvesDef_180 T K f))
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (I₀' : (T.injDef K f).scheme.IdealSheafData)
    (h_step_hyp_24462 : List (T.injDef K f).scheme.IdealSheafData)
    (h_step_hyp_22872 : I₀' = I₀.comap (schemesCurvesDef_180 T K f))
    (h_det_hyp_4 : SchemesCurvesNs932.SchemesCurvesNs256 (List.take (E'.length - 1) (h_step_hyp_24462.eraseIdx j))
      (List.map (fun D => D.comap (schemesCurvesDef_180 T K f))
        (List.take (T.boundary.length - 1) (E₀.eraseIdx j)))) :
    ∃ (E'' : List ((idealDef_18 T j hj I₀ E₀).injDef K f).scheme.IdealSheafData)
      (e : (E'.get ⟨j, h_le_hyp_9772⟩).subscheme ⟶ ((idealDef_18 T j hj I₀ E₀).injDef K f).scheme),
      AlgebraicGeometry.Smooth e ∧
      AlgebraicGeometry.Surjective e ∧
      SchemesCurvesNs932.SchemesCurvesNs256 E'' ((idealDef_18 T j hj I₀ E₀).injDef K f).boundary ∧
      e ≫ CategoryTheory.Limits.pullback.fst (idealDef_18 T j hj I₀ E₀).schemesCurvesDef_52
            (schemesCurvesDef_646 (idealDef_18 T j hj I₀ E₀).base K f) =
          idealSchemeDef_4 T j hj I₀ E₀ (T.injDef K f).scheme (schemesCurvesDef_180 T K f)
            (E'.get ⟨j, h_le_hyp_9772⟩) h_eq_hyp_5016 ∧
      e ≫ (((idealDef_18 T j hj I₀ E₀).injDef K f).idealDef_138 E'').schemesCurvesDef_52 =
          (E'.get ⟨j, h_le_hyp_9772⟩).subschemeι ≫ (T.injDef K f).schemesCurvesDef_52 ∧
      SchemesCurvesNs932.SchemesCurvesNs256
        (List.map (fun D => D.comap (E'.get ⟨j, h_le_hyp_9772⟩).subschemeι)
          (List.take (E'.length - 1) (h_step_hyp_24462.eraseIdx j)))
        (List.map (fun D => D.comap e) E'') ∧
      (((T.injDef K f).subst (E'.get ⟨j, h_le_hyp_9772⟩).subscheme
            ((E'.get ⟨j, h_le_hyp_9772⟩).subschemeι ≫ (T.injDef K f).schemesCurvesDef_52)
            (I₀'.comap (E'.get ⟨j, h_le_hyp_9772⟩).subschemeι)
            (List.map (fun D => D.comap (E'.get ⟨j, h_le_hyp_9772⟩).subschemeι)
              (List.take (E'.length - 1) (h_step_hyp_24462.eraseIdx j)))).CoreArithmeticModelNs →
          (((idealDef_18 T j hj I₀ E₀).injDef K f).idealDef_138 E'').CoreArithmeticModelNs) ∧
      (((idealDef_18 T j hj I₀ E₀).injDef K f).idealDef_138 E'').dim =
        ((T.injDef K f).subst (E'.get ⟨j, h_le_hyp_9772⟩).subscheme
            ((E'.get ⟨j, h_le_hyp_9772⟩).subschemeι ≫ (T.injDef K f).schemesCurvesDef_52)
            (I₀'.comap (E'.get ⟨j, h_le_hyp_9772⟩).subschemeι)
            (List.map (fun D => D.comap (E'.get ⟨j, h_le_hyp_9772⟩).subschemeι)
              (List.take (E'.length - 1) (h_step_hyp_24462.eraseIdx j)))).dim := by
  classical
  subst h_step_hyp_22872
  have hsq : IsPullback
      (idealSchemeDef_86 (schemesCurvesDef_180 T K f) (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, h_le_hyp_9772⟩) h_eq_hyp_5016)
      ((E'.get ⟨j, h_le_hyp_9772⟩).subschemeι ≫ (T.injDef K f).schemesCurvesDef_52)
      (idealDef_18 T j hj I₀ E₀).schemesCurvesDef_52
      (schemesCurvesDef_646 (idealDef_18 T j hj I₀ E₀).base K f) :=
    schemes_curves_prop_of_ideal_lem_154 T j hj K f (E'.get ⟨j, h_le_hyp_9772⟩) h_eq_hyp_5016
  have hQ : IsPullback
      (CategoryTheory.Limits.pullback.fst (idealDef_18 T j hj I₀ E₀).schemesCurvesDef_52
        (schemesCurvesDef_646 (idealDef_18 T j hj I₀ E₀).base K f))
      (CategoryTheory.Limits.pullback.snd (idealDef_18 T j hj I₀ E₀).schemesCurvesDef_52
        (schemesCurvesDef_646 (idealDef_18 T j hj I₀ E₀).base K f))
      (idealDef_18 T j hj I₀ E₀).schemesCurvesDef_52
      (schemesCurvesDef_646 (idealDef_18 T j hj I₀ E₀).base K f) :=
    IsPullback.of_hasPullback _ _
  obtain ⟨complexAnalyticDef_42, hfst, hsnd, h_step_hyp_1202, h_le_hyp_9106⟩ :
      ∃ complexAnalyticDef_42 : _ ≅ _,
        complexAnalyticDef_42.hom ≫ CategoryTheory.Limits.pullback.fst (idealDef_18 T j hj I₀ E₀).schemesCurvesDef_52
              (schemesCurvesDef_646 (idealDef_18 T j hj I₀ E₀).base K f) =
            idealSchemeDef_86 (schemesCurvesDef_180 T K f) (T.boundary.get ⟨j, hj⟩)
              (E'.get ⟨j, h_le_hyp_9772⟩) h_eq_hyp_5016 ∧
          complexAnalyticDef_42.hom ≫ CategoryTheory.Limits.pullback.snd (idealDef_18 T j hj I₀ E₀).schemesCurvesDef_52
              (schemesCurvesDef_646 (idealDef_18 T j hj I₀ E₀).base K f) =
            (E'.get ⟨j, h_le_hyp_9772⟩).subschemeι ≫ (T.injDef K f).schemesCurvesDef_52 ∧
          complexAnalyticDef_42.inv ≫ idealSchemeDef_86 (schemesCurvesDef_180 T K f) (T.boundary.get ⟨j, hj⟩)
              (E'.get ⟨j, h_le_hyp_9772⟩) h_eq_hyp_5016 =
            CategoryTheory.Limits.pullback.fst (idealDef_18 T j hj I₀ E₀).schemesCurvesDef_52
              (schemesCurvesDef_646 (idealDef_18 T j hj I₀ E₀).base K f) ∧
          complexAnalyticDef_42.inv ≫ ((E'.get ⟨j, h_le_hyp_9772⟩).subschemeι ≫ (T.injDef K f).schemesCurvesDef_52) =
            CategoryTheory.Limits.pullback.snd (idealDef_18 T j hj I₀ E₀).schemesCurvesDef_52
              (schemesCurvesDef_646 (idealDef_18 T j hj I₀ E₀).base K f) :=
    ⟨hsq.isoIsPullback _ _ hQ, hsq.isoIsPullback_hom_fst _ _ hQ,
      hsq.isoIsPullback_hom_snd _ _ hQ, hsq.isoIsPullback_inv_fst _ _ hQ,
      hsq.isoIsPullback_inv_snd _ _ hQ⟩
  have h_step_hyp_14596 : idealSchemeDef_4 T j hj I₀ E₀ (T.injDef K f).scheme (schemesCurvesDef_180 T K f)
        (E'.get ⟨j, h_le_hyp_9772⟩) h_eq_hyp_5016
      = idealSchemeDef_86 (schemesCurvesDef_180 T K f) (T.boundary.get ⟨j, hj⟩)
          (E'.get ⟨j, h_le_hyp_9772⟩) h_eq_hyp_5016 := rfl
  have hbe := schemes_curves_eq_of_ideal_scheme_lem_820 (schemesCurvesDef_180 T K f) (T.boundary.get ⟨j, hj⟩)
      (E'.get ⟨j, h_le_hyp_9772⟩) h_eq_hyp_5016 (List.take (T.boundary.length - 1) (E₀.eraseIdx j))
      (List.take (E'.length - 1) (h_step_hyp_24462.eraseIdx j)) h_det_hyp_4
  refine ⟨List.map (fun D : (E'.get ⟨j, h_le_hyp_9772⟩).subscheme.IdealSheafData => D.comap complexAnalyticDef_42.inv)
      (List.map (fun D : (T.injDef K f).scheme.IdealSheafData =>
        D.comap (E'.get ⟨j, h_le_hyp_9772⟩).subschemeι) (List.take (E'.length - 1) (h_step_hyp_24462.eraseIdx j))),
      complexAnalyticDef_42.hom, ?_, ?_, ?_, hfst.trans h_step_hyp_14596.symm, hsnd, ?_, ?_,
      schemes_curves_eq_of_scheme_lem_476 complexAnalyticDef_42.symm⟩
  · exact schemes_curves_prop_of_scheme_lem_138 complexAnalyticDef_42.hom
  · exact surj_prop_lem_40 complexAnalyticDef_42.hom
  · exact schemes_curves_prop_of_ideal_scheme_lem_82 (SchemesCurvesNs932.SchemesCurvesNs256.tensorLiouvilleDef_10 complexAnalyticDef_42.inv hbe)
      (((ideal_eq_of_scheme_lem_92 complexAnalyticDef_42.inv (idealSchemeDef_86 (schemesCurvesDef_180 T K f)
            (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, h_le_hyp_9772⟩) h_eq_hyp_5016) _).trans
          (ideal_eq_of_scheme_lem_70 h_step_hyp_1202 _)).trans
        (SchemesCurvesNs932.schemes_curves_eq_lem_1090 (idealDef_18 T j hj I₀ E₀) K f).symm)
  · exact schemes_curves_prop_of_ideal_scheme_lem_82 (SchemesCurvesNs932.SchemesCurvesNs256.core_arithmetic_eq_lem_114 _)
      (((ideal_eq_of_scheme_lem_92 complexAnalyticDef_42.hom complexAnalyticDef_42.inv _).trans
          (ideal_eq_of_scheme_lem_70 complexAnalyticDef_42.hom_inv_id _)).trans (ideal_eq_of_scheme_lem_126 _ _)).symm
  · intro hS
    have zmodDef_48 := ideal_eq_of_scheme_lem_88 complexAnalyticDef_42.symm
      ((E'.get ⟨j, h_le_hyp_9772⟩).subschemeι ≫ (T.injDef K f).schemesCurvesDef_52)
      ((I₀.comap (schemesCurvesDef_180 T K f)).comap (E'.get ⟨j, h_le_hyp_9772⟩).subschemeι) T.mult
      (List.map (fun D : (T.injDef K f).scheme.IdealSheafData =>
        D.comap (E'.get ⟨j, h_le_hyp_9772⟩).subschemeι) (List.take (E'.length - 1) (h_step_hyp_24462.eraseIdx j))) hS
    have hp : complexAnalyticDef_42.symm.hom ≫ ((E'.get ⟨j, h_le_hyp_9772⟩).subschemeι ≫ (T.injDef K f).schemesCurvesDef_52)
        = ((idealDef_18 T j hj I₀ E₀).injDef K f).schemesCurvesDef_52 := h_le_hyp_9106
    have s1 : (I₀.comap (schemesCurvesDef_180 T K f)).comap (E'.get ⟨j, h_le_hyp_9772⟩).subschemeι
        = (I₀.comap (T.boundary.get ⟨j, hj⟩).subschemeι).comap
            (idealSchemeDef_86 (schemesCurvesDef_180 T K f) (T.boundary.get ⟨j, hj⟩)
              (E'.get ⟨j, h_le_hyp_9772⟩) h_eq_hyp_5016) :=
      (schemes_curves_eq_of_ideal_scheme_lem_828 (schemesCurvesDef_180 T K f) (T.boundary.get ⟨j, hj⟩)
        (E'.get ⟨j, h_le_hyp_9772⟩) h_eq_hyp_5016 I₀).symm
    have hI : ((I₀.comap (schemesCurvesDef_180 T K f)).comap
          (E'.get ⟨j, h_le_hyp_9772⟩).subschemeι).comap complexAnalyticDef_42.symm.hom
        = ((idealDef_18 T j hj I₀ E₀).injDef K f).ideal :=
      (congrArg (fun J : (E'.get ⟨j, h_le_hyp_9772⟩).subscheme.IdealSheafData => J.comap complexAnalyticDef_42.symm.hom)
          s1).trans
        (((Scheme.IdealSheafData.comap_comp _ complexAnalyticDef_42.symm.hom _).symm.trans
            (schemes_curves_eq_of_ideal_scheme_lem_622 h_step_hyp_1202 _)).trans
          (SchemesCurvesNs932.schemes_curves_eq_lem_98 (idealDef_18 T j hj I₀ E₀) K f).symm)
    exact schemes_curves_prop_of_ideal_scheme_lem_508 hp hI rfl rfl zmodDef_48

end SchemesCurvesNs70

end SchemesCurvesNs936
