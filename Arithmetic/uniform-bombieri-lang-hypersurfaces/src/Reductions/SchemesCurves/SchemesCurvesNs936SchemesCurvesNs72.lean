import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves1666
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbsScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNePart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves760
import Reductions.SchemesCurves.SchemesCurvesNs936Ideal126
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesDisjoint
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct58
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeEqPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbs8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

structure SchemesCurvesNs72 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) : Prop where
  prop_fld_764 :
    ∀ (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs), T.IsSchemesCurvesIffPred20 →
      T.IsSchemesCurvesPropPred64 hV.val_fld_6262 →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          SchemesCurvesNs70.idealDef_124 T j hj = ⊤ →
            (SchemesCurvesNs70.schemesCurvesDef_760 T j hj).CoreArithmeticModelNs →
              ∀ [AlgebraicGeometry.IsNoetherian T.scheme]
                (s : (SchemesCurvesNs70.schemesCurvesDef_760 T j hj).ArtinGaloisNs56)
                (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).IsSuppSchemeLtPred),
                (SchemesCurvesNs70.idealDef_220 hres hno T j hj (SchemesCurvesNs70.idealDef_126 T)
                      (SchemesCurvesNs70.idealDef_74 T) s hpr).SchemesCurvesNs808
                  T.schemesCurvesDef_52 T.ideal T.mult T.boundary
  prop_fld_2188 :
    ∀ (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs), T.IsSchemesCurvesIffPred20 →
      T.IsSchemesCurvesPropPred64 hV.val_fld_6262 →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          SchemesCurvesNs70.idealDef_124 T j hj ≠ ⊤ →
            ∀ (hb : SchemesCurvesNs742 (CategoryTheory.CategoryStruct.id T.scheme)
                (SchemesCurvesNs70.idealDef_124 T j hj)),
              (SchemesCurvesNs70.schemesCurvesDef_400 T j hj).CoreArithmeticModelNs →
                ∀ [AlgebraicGeometry.IsNoetherian T.scheme]
                  (s : (SchemesCurvesNs70.schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
                  (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).IsSuppSchemeLtPred),
                  (SchemesCurvesNs430.idealSchemeDef_78 (SchemesCurvesNs70.idealDef_124 T j hj) hb
                        (SchemesCurvesNs70.idealDef_220 hres hno T j hj
                          (SchemesCurvesNs70.idealDef_6 T j hj)
                          (SchemesCurvesNs70.idealDef_294 T j hj) s hpr)).SchemesCurvesNs808
                    T.schemesCurvesDef_52 T.ideal T.mult T.boundary
  prop_fld_1320 :
    ∀ (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs), T.IsSchemesCurvesIffPred20 →
      T.IsSchemesCurvesPropPred64 hV.val_fld_6262 →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          SchemesCurvesNs70.idealDef_124 T j hj ≠ ⊤ → (SchemesCurvesNs70.schemesCurvesDef_400 T j hj).CoreArithmeticModelNs
  prop_fld_822 :
    ∀ (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs), T.IsSchemesCurvesIffPred20 →
      T.IsSchemesCurvesPropPred64 hV.val_fld_6262 →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          SchemesCurvesNs70.idealDef_124 T j hj = ⊤ →
            (SchemesCurvesNs70.schemesCurvesDef_760 T j hj).CoreArithmeticModelNs →
              ∀ [AlgebraicGeometry.IsNoetherian T.scheme]
                (s : (SchemesCurvesNs70.schemesCurvesDef_760 T j hj).ArtinGaloisNs56)
                (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).IsSuppSchemeLtPred),
                ∀ i ≤ s.length,
                  ∀ (x : ↥((SchemesCurvesNs70.idealDef_220 hres hno T j hj
                            (SchemesCurvesNs70.idealDef_126 T)
                            (SchemesCurvesNs70.idealDef_74 T) s hpr).obj i)),
                    idealIdealDef_62 ((SchemesCurvesNs70.idealDef_220 hres hno T j hj
                          (SchemesCurvesNs70.idealDef_126 T)
                          (SchemesCurvesNs70.idealDef_74 T) s hpr).idealAbsDef_8
                        T.ideal T.mult i) x ≤ (T.mult : ℕ∞)
  prop_fld_1598 :
    ∀ (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs), T.IsSchemesCurvesIffPred20 →
      T.IsSchemesCurvesPropPred64 hV.val_fld_6262 →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          SchemesCurvesNs70.idealDef_124 T j hj ≠ ⊤ →
            ∀ (hb : SchemesCurvesNs742 (CategoryTheory.CategoryStruct.id T.scheme)
                (SchemesCurvesNs70.idealDef_124 T j hj)),
              (SchemesCurvesNs70.schemesCurvesDef_400 T j hj).CoreArithmeticModelNs →
                ∀ [AlgebraicGeometry.IsNoetherian T.scheme]
                  (s : (SchemesCurvesNs70.schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
                  (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).IsSuppSchemeLtPred),
                  ∀ i ≤ s.length + 1,
                    ∀ (x : ↥((SchemesCurvesNs430.idealSchemeDef_78 (SchemesCurvesNs70.idealDef_124 T j hj) hb
                              (SchemesCurvesNs70.idealDef_220 hres hno T j hj
                                (SchemesCurvesNs70.idealDef_6 T j hj)
                                (SchemesCurvesNs70.idealDef_294 T j hj) s hpr)).obj i)),
                      idealIdealDef_62 ((SchemesCurvesNs430.idealSchemeDef_78 (SchemesCurvesNs70.idealDef_124 T j hj) hb
                            (SchemesCurvesNs70.idealDef_220 hres hno T j hj
                              (SchemesCurvesNs70.idealDef_6 T j hj)
                              (SchemesCurvesNs70.idealDef_294 T j hj) s hpr)).idealAbsDef_8
                          T.ideal T.mult i) x ≤ (T.mult : ℕ∞)
  schemes_curves_prop_of_ideal_lem_310 :
    ∀ (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs), T.IsSchemesCurvesIffPred20 →
      T.IsSchemesCurvesPropPred64 hV.val_fld_6262 →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          SchemesCurvesNs70.idealDef_124 T j hj = ⊤ →
            (SchemesCurvesNs70.schemesCurvesDef_760 T j hj).CoreArithmeticModelNs →
              ∀ [AlgebraicGeometry.IsNoetherian T.scheme]
                (s : (SchemesCurvesNs70.schemesCurvesDef_760 T j hj).ArtinGaloisNs56)
                (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).IsSuppSchemeLtPred),
                IsIdealAbsIdealIffPred2 (s.ideal s.length) T.mult = ∅ →
                  IsIdealAbsIdealIffPred2 ((SchemesCurvesNs70.idealDef_220 hres hno T j hj
                          (SchemesCurvesNs70.idealDef_126 T)
                          (SchemesCurvesNs70.idealDef_74 T) s hpr).idealAbsDef_8
                        T.ideal T.mult s.length) T.mult ∩
                      ↑(AlgebraicGeometry.Scheme.Hom.ker
                          (SchemesCurvesNs70.idealDef_80 hres hno T j hj
                            (SchemesCurvesNs70.idealDef_126 T)
                            (SchemesCurvesNs70.idealDef_74 T) s hpr s.length)).support = ∅
  schemes_curves_prop_lem_1484 :
    ∀ (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs), T.IsSchemesCurvesIffPred20 →
      T.IsSchemesCurvesPropPred64 hV.val_fld_6262 →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          SchemesCurvesNs70.idealDef_124 T j hj ≠ ⊤ →
            ∀ (hb : SchemesCurvesNs742 (CategoryTheory.CategoryStruct.id T.scheme)
                (SchemesCurvesNs70.idealDef_124 T j hj)),
              (SchemesCurvesNs70.schemesCurvesDef_400 T j hj).CoreArithmeticModelNs →
                ∀ [AlgebraicGeometry.IsNoetherian T.scheme]
                  (s : (SchemesCurvesNs70.schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
                  (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).IsSuppSchemeLtPred),
                  IsIdealAbsIdealIffPred2 (s.ideal s.length) T.mult = ∅ →
                    IsIdealAbsIdealIffPred2 ((SchemesCurvesNs430.idealSchemeDef_78 (SchemesCurvesNs70.idealDef_124 T j hj) hb
                            (SchemesCurvesNs70.idealDef_220 hres hno T j hj
                              (SchemesCurvesNs70.idealDef_6 T j hj)
                              (SchemesCurvesNs70.idealDef_294 T j hj) s hpr)).idealAbsDef_8
                          T.ideal T.mult (s.length + 1)) T.mult ∩
                        (((AlgebraicGeometry.Scheme.Hom.ker
                            (SchemesCurvesNs70.idealDef_80 hres hno T j hj
                              (SchemesCurvesNs70.idealDef_6 T j hj)
                              (SchemesCurvesNs70.idealDef_294 T j hj) s hpr s.length)).support :
                          Set ↥((SchemesCurvesNs70.idealDef_220 hres hno T j hj
                              (SchemesCurvesNs70.idealDef_6 T j hj)
                              (SchemesCurvesNs70.idealDef_294 T j hj) s hpr).obj s.length))) = ∅
  prop_fld_1376 :
    ∀ (X Y S S' : AlgebraicGeometry.Scheme.{u}) (σ : S ⟶ X) (σ' : S' ⟶ Y) (φ : Y ⟶ X) (ψ : S' ⟶ S)
      [AlgebraicGeometry.IsClosedImmersion σ] [AlgebraicGeometry.IsClosedImmersion σ']
      [AlgebraicGeometry.Flat φ] [AlgebraicGeometry.IsNoetherian X]
      [AlgebraicGeometry.IsNoetherian Y],
      CategoryTheory.IsPullback σ' ψ φ σ →
        ∀ (d : SchemesCurvesNs430 S) (d' : SchemesCurvesNs430 S') (hc : d.IsSuppSchemeLtPred) (hc' : d'.IsSuppSchemeLtPred),
          SchemesCurvesNs566 ψ d'.schemesCurvesDef_28 d.schemesCurvesDef_28 →
            SchemesCurvesNs566 φ (closedSuppDef σ' d' hres hno hc').schemesCurvesDef_28
              (closedSuppDef σ d hres hno hc).schemesCurvesDef_28
  prop_fld_482 :
    ∀ (X Y S S' : AlgebraicGeometry.Scheme.{u}) (σ : S ⟶ X) (σ' : S' ⟶ Y) (φ : Y ⟶ X) (ψ : S' ⟶ S)
      [AlgebraicGeometry.IsClosedImmersion σ] [AlgebraicGeometry.IsClosedImmersion σ']
      [AlgebraicGeometry.Flat φ] [AlgebraicGeometry.IsNoetherian X]
      [AlgebraicGeometry.IsNoetherian Y],
      CategoryTheory.IsPullback σ' ψ φ σ →
        ∀ (d : SchemesCurvesNs430 S) (d' : SchemesCurvesNs430 S') (hc : d.IsSuppSchemeLtPred) (hc' : d'.IsSuppSchemeLtPred),
          SchemesCurvesNs138 ψ d'.schemesCurvesDef_28 d.schemesCurvesDef_28 →
            SchemesCurvesNs138 φ (closedSuppDef σ' d' hres hno hc').schemesCurvesDef_28
              (closedSuppDef σ d hres hno hc).schemesCurvesDef_28
  prop_fld_1474 :
    ∀ (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs), T.IsSchemesCurvesIffPred20 →
      T.IsSchemesCurvesPropPred64 hV.val_fld_6262 →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          SchemesCurvesNs70.idealDef_124 T j hj = ⊤ →
            (SchemesCurvesNs70.schemesCurvesDef_760 T j hj).CoreArithmeticModelNs →
              ∀ [AlgebraicGeometry.IsNoetherian T.scheme]
                (s : (SchemesCurvesNs70.schemesCurvesDef_760 T j hj).ArtinGaloisNs56)
                (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).IsSuppSchemeLtPred),
                ∀ i ≤ s.length,
                  ((SchemesCurvesNs70.idealDef_220 hres hno T j hj (SchemesCurvesNs70.idealDef_126 T)
                            (SchemesCurvesNs70.idealDef_74 T) s hpr).idealAbsDef_8
                        T.ideal T.mult i).comap
                      (SchemesCurvesNs70.idealDef_80 hres hno T j hj (SchemesCurvesNs70.idealDef_126 T)
                        (SchemesCurvesNs70.idealDef_74 T) s hpr i) = s.ideal i
  prop_fld_884 :
    ∀ (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs), T.IsSchemesCurvesIffPred20 →
      T.IsSchemesCurvesPropPred64 hV.val_fld_6262 →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          SchemesCurvesNs70.idealDef_124 T j hj ≠ ⊤ →
            ∀ (hb : SchemesCurvesNs742 (CategoryTheory.CategoryStruct.id T.scheme)
                (SchemesCurvesNs70.idealDef_124 T j hj)),
              (SchemesCurvesNs70.schemesCurvesDef_400 T j hj).CoreArithmeticModelNs →
                ∀ [AlgebraicGeometry.IsNoetherian T.scheme]
                  (s : (SchemesCurvesNs70.schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
                  (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).IsSuppSchemeLtPred),
                  ∀ i ≤ s.length,
                    ((SchemesCurvesNs430.idealSchemeDef_78 (SchemesCurvesNs70.idealDef_124 T j hj) hb
                              (SchemesCurvesNs70.idealDef_220 hres hno T j hj
                                (SchemesCurvesNs70.idealDef_6 T j hj)
                                (SchemesCurvesNs70.idealDef_294 T j hj) s hpr)).idealAbsDef_8
                          T.ideal T.mult (i + 1)).comap
                        (SchemesCurvesNs70.idealDef_80 hres hno T j hj
                          (SchemesCurvesNs70.idealDef_6 T j hj)
                          (SchemesCurvesNs70.idealDef_294 T j hj) s hpr i) = s.ideal i
  prop_fld_2008 :
    ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
      ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L),
        (T.injDef L f).CoreArithmeticModelNs →
          ∀ (j : ℕ) (hj : j < T.boundary.length) (hj' : j < (T.injDef L f).boundary.length),
            SchemesCurvesNs70.idealDef_124 (T.injDef L f) j hj' =
              (SchemesCurvesNs70.idealDef_124 T j hj).comap
                (CategoryTheory.Limits.pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f))
  prop_fld_798 :
    ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
      ∀ (Y : AlgebraicGeometry.Scheme.{u})
        (q : Y ⟶ AlgebraicGeometry.Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h],
        CategoryTheory.CategoryStruct.comp h T.schemesCurvesDef_52 = q →
          (T.schemeDef_36 Y q h).CoreArithmeticModelNs →
            ∀ (j : ℕ) (hj : j < T.boundary.length)
              (hj' : j < (T.schemeDef_36 Y q h).boundary.length),
              SchemesCurvesNs70.idealDef_124 (T.schemeDef_36 Y q h) j hj' =
                (SchemesCurvesNs70.idealDef_124 T j hj).comap h
  schemes_curves_prop_of_ideal_lem_230 :
    ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
      ∀ (j : ℕ) (hj : j < T.boundary.length)
        (J : (T.boundary.get ⟨j, hj⟩).subscheme.IdealSheafData),
        T.mult = 1 →
          (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
                (CategoryTheory.CategoryStruct.comp (T.boundary.get ⟨j, hj⟩).subschemeι
                  T.schemesCurvesDef_52) J
                (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
                  (T.boundary.eraseIdx j))).CoreArithmeticModelNs →
            T.ideal = idealSchemeIdealDef_14 (T.boundary.get ⟨j, hj⟩).subschemeι J →
              SchemesCurvesNs70.idealDef_124 T j hj = ⊤

theorem SchemesCurvesNs72.schemes_curves_prop_lem_14 {hres : SchemesCurvesNs810.{u}}
    {hno : IsIdealSchemeEqPred10.{u}} (h : SchemesCurvesNs72 hres hno) :
    SchemesCurvesNs972 hres hno :=
  { prop_fld_332 := fun T hV _ j hj =>
      ideal_eq_lem_96 T hV j hj
    prop_fld_764 := h.prop_fld_764
    prop_fld_2188 := h.prop_fld_2188
    schemes_curves_prop_lem_1190 := fun T hV j hj => schemes_curves_prop_lem_1190 T hV j hj
    prop_fld_1954 := fun T hV h_mem_hyp_3058 h_step_hyp_40508 j hj IsConvexMeasureExistsPred82 =>
      SchemesCurvesNs70.schemes_curves_prop_lem_612 T hV h_mem_hyp_3058 h_step_hyp_40508 j hj IsConvexMeasureExistsPred82
    prop_fld_1320 := h.prop_fld_1320
    prop_fld_822 := h.prop_fld_822
    prop_fld_1598 := h.prop_fld_1598
    schemes_curves_prop_of_ideal_lem_310 := h.schemes_curves_prop_of_ideal_lem_310
    schemes_curves_prop_lem_1484 := h.schemes_curves_prop_lem_1484
    prop_fld_1376 := h.prop_fld_1376
    prop_fld_482 := h.prop_fld_482
    prop_fld_1474 := h.prop_fld_1474
    prop_fld_884 := h.prop_fld_884
    prop_fld_2008 := h.prop_fld_2008
    prop_fld_798 := h.prop_fld_798
    schemes_curves_prop_of_ideal_lem_230 := h.schemes_curves_prop_of_ideal_lem_230
    prop_fld_1466 := fun T hV j hj => schemes_curves_prop_lem_152 T hV j hj
    schemes_curves_prop_lem_1012 := fun T hV j hj => schemes_curves_prop_lem_1012 T hV j hj
    prop_fld_2036 := fun T hV j hj => supp_subset_lem_22 T hV j hj }

end SchemesCurvesNs936

end
