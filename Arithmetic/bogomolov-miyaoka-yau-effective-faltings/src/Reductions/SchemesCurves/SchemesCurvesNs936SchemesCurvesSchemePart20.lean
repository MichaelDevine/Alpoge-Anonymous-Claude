import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart12
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart56
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbsScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves760
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeEqPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart14
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemesCurvesNs936

namespace SchemesCurvesNs70

theorem schemes_curves_prop_of_scheme_lem_814 (X Y S S' : Scheme.{u}) (σ : S ⟶ X) (σ' : S' ⟶ Y) (φ : Y ⟶ X)
    (ψ : S' ⟶ S) (hpb : IsPullback σ' ψ φ σ) (hφ : AlgebraicGeometry.Smooth φ) :
    AlgebraicGeometry.Smooth ψ :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Smooth) hpb hφ

theorem schemes_curves_ne_of_ideal_surj_lem_2 (X Y : Scheme.{u}) (h : Y ⟶ X)
    [AlgebraicGeometry.Surjective h] (Z : X.IdealSheafData) (IsConvexMeasureExistsPred82 : Z ≠ ⊤) : Z.comap h ≠ ⊤ := by
  intro hc
  have hsupp : ((Z.comap h).support : Set Y) = ∅ :=
    (AlgebraicGeometry.Scheme.IdealSheafData.supp_iff_of_ideal_scheme_lem_10 (Z.comap h)).1 hc
  have coeff_ne_zero_of_val_lem : ((Z.support : Set X)).Nonempty :=
    Set.nonempty_iff_ne_empty.2 fun he =>
      IsConvexMeasureExistsPred82 ((AlgebraicGeometry.Scheme.IdealSheafData.supp_iff_of_ideal_scheme_lem_10 Z).2 he)
  obtain ⟨x, hx⟩ := coeff_ne_zero_of_val_lem
  obtain ⟨y, rfl⟩ := AlgebraicGeometry.Surjective.surj (f := h) x
  have hy0 : y ∉ ((Z.comap h).support : Set Y) := by
    rw [hsupp]
    simp
  have hy : SchemesCurvesNs936.IsIdealPrimeAbsExistsPred4 (Z.comap h) y = ⊤ := by
    by_contra hcon
    exact hy0 ((SchemesCurvesNs936.supp_iff_of_ideal_lem_14 _ _).2 hcon)
  rw [SchemesCurvesNs936.schemes_curves_eq_of_ideal_scheme_lem_734] at hy
  have h_step_hyp_18298 : SchemesCurvesNs936.IsIdealPrimeAbsExistsPred4 Z (h.base y) ≠ ⊤ :=
    (SchemesCurvesNs936.supp_iff_of_ideal_lem_14 _ _).1 hx
  have hle := IsLocalRing.le_maximalIdeal h_step_hyp_18298
  have hsub := (Ideal.map_mono (f := (h.stalkMap y).hom) hle).trans
    (IsLocalRing.map_maximalIdeal_le (h.stalkMap y).hom)
  rw [hy] at hsub
  exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top (top_le_iff.1 hsub)

theorem schemes_curves_eq_of_scheme_lem_450 (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h]
    (_hq : h ≫ T.schemesCurvesDef_52 = q) (m : ℕ) :
    IsIdealAbsIdealIffPred2 (T.ideal.comap h) m = ⇑h ⁻¹' IsIdealAbsIdealIffPred2 T.ideal m := by
  have : CharZero T.base := hV.charZero
  have : AlgebraicGeometry.Smooth T.schemesCurvesDef_52 := hV.smooth
  exact SchemesCurvesNs936.schemes_curves_eq_of_ideal_scheme_lem_246 T.base T.schemesCurvesDef_52 h T.ideal m

private theorem schemes_curves_eq_of_ideal_lem_60 (T : SchemesCurvesNs932.{u})
    (E F : List T.scheme.IdealSheafData) :
    (T.idealDef_138 E).idealDef_138 F = T.idealDef_138 F := rfl

private theorem schemes_curves_prop_of_ideal_lem_196 (S : SchemesCurvesNs932.{u})
    (E : List S.scheme.IdealSheafData) (h_step_hyp_35208 : SchemesCurvesNs932.SchemesCurvesNs256 S.boundary E)
    (hV : (S.idealDef_138 E).CoreArithmeticModelNs) : S.CoreArithmeticModelNs := by
  have h1 : ((S.idealDef_138 E).idealDef_138 S.boundary).CoreArithmeticModelNs :=
    SchemesCurvesNs932.schemes_curves_eq_lem_3484 _ _ hV h_step_hyp_35208.symm
  rw [schemes_curves_eq_of_ideal_lem_60, SchemesCurvesNs932.schemes_curves_eq_lem_3952] at h1
  exact h1

theorem ideal_scheme_prop_lem_4 :
    ∀ (T : SchemesCurvesNs932.{u}) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base))
      (h : Y ⟶ T.scheme) (E' : List Y.IdealSheafData),
      SchemesCurvesNs932.SchemesCurvesNs256 (T.schemeDef_36 Y q h).boundary E' →
        ((T.schemeDef_36 Y q h).idealDef_138 E').CoreArithmeticModelNs → (T.schemeDef_36 Y q h).CoreArithmeticModelNs := by
  intro T Y q h E' h_step_hyp_35208 hV
  exact schemes_curves_prop_of_ideal_lem_196 (T.schemeDef_36 Y q h) E' h_step_hyp_35208 hV

theorem scheme_prop_of_ideal_lem_2
    {hres : SchemesCurvesNs810.{u}} {hno : IsIdealSchemeEqPred10.{u}}
    (h_step_hyp_52744 : SchemesCurvesStruct208 hres hno)
    (h_step_hyp_27386 : ∀ (T : SchemesCurvesNs932.{u}) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base))
      (h : Y ⟶ T.scheme) (E' : List Y.IdealSheafData),
      SchemesCurvesNs932.SchemesCurvesNs256 (T.schemeDef_36 Y q h).boundary E' →
        ((T.schemeDef_36 Y q h).idealDef_138 E').CoreArithmeticModelNs → (T.schemeDef_36 Y q h).CoreArithmeticModelNs) :
    ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
      ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h], h ≫ T.schemesCurvesDef_52 = q →
        ∀ (E' : List Y.IdealSheafData),
          SchemesCurvesNs932.SchemesCurvesNs256 (T.schemeDef_36 Y q h).boundary E' →
          ∀ (j : ℕ) (hj : j < T.boundary.length) (h_le_hyp_9772 : j < E'.length),
            List.take (j + 1) E' = List.take (j + 1) (T.schemeDef_36 Y q h).boundary →
            ((T.schemeDef_36 Y q h).idealDef_138 E').CoreArithmeticModelNs →
              idealDef_124 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772 =
                (idealDef_124 T j hj).comap h := by
  intro T hV Y q h polynomial_rings_eq_of_mvpoly_poly_lem_560 hq E' h_step_hyp_35208 j hj h_le_hyp_9772 h_step_hyp_61534 hV'
  have : AlgebraicGeometry.Smooth h := polynomial_rings_eq_of_mvpoly_poly_lem_560
  have hj' : j < (T.schemeDef_36 Y q h).boundary.length := by
    simpa [SchemesCurvesNs932.schemes_curves_eq_of_scheme_lem_1166] using hj
  have InfPlacePrimeCardStruct : (T.schemeDef_36 Y q h).CoreArithmeticModelNs := h_step_hyp_27386 T Y q h E' h_step_hyp_35208 hV'
  rw [schemes_curves_eq_of_ideal_scheme_lem_1020 T j Y q h E' h_le_hyp_9772 hj' h_step_hyp_61534]
  exact h_step_hyp_52744.prop_fld_798 T hV Y q h hq InfPlacePrimeCardStruct j hj hj'

theorem ideal_scheme_lt_lem {hres : SchemesCurvesNs810.{u}}
    {hno : IsIdealSchemeEqPred10.{u}} (h_step_hyp_52744 : SchemesCurvesStruct208 hres hno) :
    ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
      ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h], h ≫ T.schemesCurvesDef_52 = q →
        ∀ (E' : List Y.IdealSheafData),
          SchemesCurvesNs932.SchemesCurvesNs256 (T.schemeDef_36 Y q h).boundary E' →
          ∀ (j : ℕ) (hj : j < T.boundary.length) (h_le_hyp_9772 : j < E'.length),
            List.take (j + 1) E' = List.take (j + 1) (T.schemeDef_36 Y q h).boundary →
            ((T.schemeDef_36 Y q h).idealDef_138 E').CoreArithmeticModelNs →
              idealDef_124 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772 =
                (idealDef_124 T j hj).comap h :=
  scheme_prop_of_ideal_lem_2 h_step_hyp_52744
    ideal_scheme_prop_lem_4

end SchemesCurvesNs70

end SchemesCurvesNs936
