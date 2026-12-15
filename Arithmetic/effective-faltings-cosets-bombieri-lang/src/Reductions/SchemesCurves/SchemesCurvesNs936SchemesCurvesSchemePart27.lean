import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart42
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealIff
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart5
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart24
import Reductions.SchemesCurves.SchemesCurvesNs936SplittingIdealIdeal52
import Reductions.SchemesCurves.SchemesCurvesNs936BaseSuppSubsetIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart10
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme66
import Reductions.SchemesCurves.SchemesCurvesNs936AppendIdealIdealLe
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs356
import Reductions.SchemesCurves.SchemesCurvesNs936DataSchemesCurvesNs506
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936CoreArithmeticEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbs8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs506

theorem schemes_curves_prop_of_scheme_lem_8 {X' X : Scheme.{u}} {g : X' ⟶ X} [AlgebraicGeometry.Smooth g]
    {t : SchemesCurvesNs174 X'} {s : SchemesCurvesNs174 X} (D : SchemesCurvesNs506 g t s)
    (i : ℕ) (hi : i ≤ t.length) : AlgebraicGeometry.Smooth (D.comp i hi) := by
  have hsq : IsPullback (D.comp i hi) (t.schemesCurvesDef_52 i) (s.schemesCurvesDef_52 i) g :=
    schemes_curves_le_of_scheme_lem_22 g t s t.length D.comp D.comp_zero
      D.pullback i hi
  have hbc : MorphismProperty.IsStableUnderBaseChange
      (@AlgebraicGeometry.Smooth : MorphismProperty Scheme.{u}) := inferInstance
  exact hbc.of_isPullback hsq.flip ‹AlgebraicGeometry.Smooth g›

end SchemesCurvesNs506

namespace SchemesCurvesDataNs

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

theorem schemes_curves_eq_lem_2222 (u : SchemesCurvesDataNs p I m E) {i j : ℕ} (h : i = j) :
    u.proj i = eqToHom (congrArg (fun n => u.obj n) h) ≫ u.proj j := by
  subst h
  simp

theorem schemes_curves_eq_lem_1314 (u : SchemesCurvesDataNs p I m E) {i j : ℕ} (h : i = j) :
    u.ideal i = (u.ideal j).comap (eqToHom (congrArg (fun n => u.obj n) h)) := by
  subst h
  simp

theorem schemes_curves_eq_lem_204 (u : SchemesCurvesDataNs p I m E) {i j : ℕ} (h : i = j) :
    u.boundary i =
      (u.boundary j).map (fun A => A.comap (eqToHom (congrArg (fun n => u.obj n) h))) := by
  subst h
  simp

end SchemesCurvesDataNs

theorem SchemesCurvesNs138.core_arithmetic_eq_lem_216 {X' X : Scheme.{u}} {φ : X' ⟶ X} {B₁ B₂ : SchemesCurvesNs174 X'}
    {C₁ C₂ : SchemesCurvesNs174 X} (h₁ : B₁ = B₂) (h₂ : C₁ = C₂)
    (hh : SchemesCurvesNs138 φ B₁ C₁) : SchemesCurvesNs138 φ B₂ C₂ := by
  subst h₁
  subst h₂
  exact hh

theorem SchemesCurvesNs506.schemes_curves_nonempty_of_scheme_lem {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t t' : SchemesCurvesNs174 X'} {s s' : SchemesCurvesNs174 X} (h₁ : t = t') (h₂ : s = s')
    (h : Nonempty (SchemesCurvesNs506 g t s)) : Nonempty (SchemesCurvesNs506 g t' s') := by
  subst h₁
  subst h₂
  exact h

namespace SchemesCurvesNs182

@[reducible] noncomputable def schemeDef_170 (S : SchemesCurvesNs932.{u}) {Y : Scheme.{u}}
    (g : Y ⟶ S.scheme) : SchemesCurvesNs932.{u} :=
  S.schemeDef_36 Y (g ≫ S.schemesCurvesDef_52) g

variable (S : SchemesCurvesNs932.{u}) {Y : Scheme.{u}} (g : Y ⟶ S.scheme)
  (s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary)
  (t : SchemesCurvesDataNs (schemeDef_170 S g).schemesCurvesDef_52 (schemeDef_170 S g).ideal (schemeDef_170 S g).mult
      (schemeDef_170 S g).boundary)
  (D : SchemesCurvesNs506 g t.schemesCurvesDef_138.toSchemesCurvesNs174 s.schemesCurvesDef_138.toSchemesCurvesNs174)

include D in
theorem schemes_curves_eq_lem_2332 : t.length = s.length :=
  D.length_eq

noncomputable def schemesCurvesDef_702 : t.obj t.length ⟶ s.obj s.length :=
  D.schemesCurvesDef_12

theorem ideal_eq_lem_256 : schemesCurvesDef_702 S g s t D = D.schemesCurvesDef_12 := rfl

@[reducible] noncomputable def idealIdealDef_30 (L : List (s.obj s.length).IdealSheafData) :
    List (t.obj t.length).IdealSheafData :=
  L.map (fun A => A.comap (schemesCurvesDef_702 S g s t D))

private theorem schemes_curves_eq_of_scheme_lem_544 {X : Scheme.{u}} (s : SchemesCurvesNs174 X) {a b : ℕ}
    (h : a = b) :
    eqToHom (congrArg (fun n => s.IsAbsEqPred4 n) h) ≫ s.schemesCurvesDef_52 b = s.schemesCurvesDef_52 a := by
  subst h
  simp

private theorem schemes_curves_eq_lem_1466 {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t : SchemesCurvesNs174 X'} {s : SchemesCurvesNs174 X} (D : SchemesCurvesNs506 g t s) :
    D.schemesCurvesDef_12 ≫ s.schemesCurvesDef_52 s.length = t.schemesCurvesDef_52 t.length ≫ g := by
  have key := schemes_curves_le_of_scheme_lem_22 g t s t.length D.comp D.comp_zero
    D.pullback t.length le_rfl
  rw [SchemesCurvesNs506.schemes_curves_eq_of_scheme_lem_1116, Category.assoc, schemes_curves_eq_of_scheme_lem_544 s D.length_eq]
  exact key.w

theorem schemes_curves_eq_lem_1114 :
    schemesCurvesDef_702 S g s t D ≫ (s.proj s.length ≫ S.schemesCurvesDef_52) =
      t.proj t.length ≫ (g ≫ S.schemesCurvesDef_52) := by
  have h2 : schemesCurvesDef_702 S g s t D ≫ s.proj s.length = t.proj t.length ≫ g := by
    rw [SchemesCurvesDataNs.schemes_curves_eq_lem_3462 s s.length,
      SchemesCurvesDataNs.schemes_curves_eq_lem_3462 t t.length]
    exact schemes_curves_eq_lem_1466 D
  have h3 : (schemesCurvesDef_702 S g s t D ≫ s.proj s.length) ≫ S.schemesCurvesDef_52
      = (t.proj t.length ≫ g) ≫ S.schemesCurvesDef_52 :=
    congrArg (fun φ : t.obj t.length ⟶ S.scheme => φ ≫ S.schemesCurvesDef_52) h2
  exact (Category.assoc _ _ _).symm.trans (h3.trans (Category.assoc _ _ _))

theorem schemes_curves_eq_lem_3310 :
    schemesCurvesDef_702 S g s t D ≫ (s.proj s.length ≫ S.schemesCurvesDef_52) =
      t.proj t.length ≫ (schemeDef_170 S g).schemesCurvesDef_52 := by
  have h : g ≫ S.schemesCurvesDef_52 = (schemeDef_170 S g).schemesCurvesDef_52 :=
    (SchemesCurvesNs932.schemes_curves_eq_of_scheme_lem_912 S Y (g ≫ S.schemesCurvesDef_52) g).symm
  refine (schemes_curves_eq_lem_1114 S g s t D).trans ?_
  exact congrArg (fun f => t.proj t.length ≫ f) h

private theorem schemes_curves_eq_of_ideal_scheme_lem_84
    (F : ℕ → Scheme.{u}) (J : ∀ n : ℕ, (F n).IdealSheafData) {a b : ℕ} (hab : a = b)
    {Z : Scheme.{u}} (f : Z ⟶ F a) :
    (J a).comap f = (J b).comap (f ≫ eqToHom (congrArg F hab)) := by
  subst hab
  simp

theorem schemes_curves_eq_lem_3048 :
    t.ideal t.length = (s.ideal s.length).comap (schemesCurvesDef_702 S g s t D) := by
  have hL : t.length = s.length := D.length_eq
  have key := SchemesCurvesDataNs.schemes_curves_eq_of_ideal_lem_170 (I := S.ideal) (m := S.mult) (E := S.boundary)
    (d := s.toSchemesCurvesNs430) t D s.schemes_curves_eq_lem_3018.schemes_curves_exists_lem_46 t.length le_rfl
  refine key.trans ?_
  rw [s.schemes_curves_eq_lem_3422 t.length hL.le]
  exact schemes_curves_eq_of_ideal_scheme_lem_84 s.obj s.ideal hL _

private theorem schemes_curves_prop_of_ideal_scheme_lem_436 {IsCoreArithmeticLePred110 : Type u} [Field IsCoreArithmeticLePred110] {h_step_hyp_57956 matrixDef_688 : Scheme.{u}}
    {qq : h_step_hyp_57956 ⟶ Spec (CommRingCat.of IsCoreArithmeticLePred110)} {gg : h_step_hyp_57956 ⟶ matrixDef_688} [AlgebraicGeometry.Flat gg]
    {II : matrixDef_688.IdealSheafData} {mm : ℕ} {matrixDef_724 : List matrixDef_688.IdealSheafData} {mvpoly_poly_det_exists_lem_2 : SchemesCurvesNs430 matrixDef_688}
    (tt : SchemesCurvesDataNs qq (II.comap gg) mm (matrixDef_724.map fun A => A.comap gg))
    (polyDef_4 : SchemesCurvesNs506 gg tt.schemesCurvesDef_138.toSchemesCurvesNs174 mvpoly_poly_det_exists_lem_2.schemesCurvesDef_28)
    (h_tot_deg_le_hyp_6 : ∀ i ≤ mvpoly_poly_det_exists_lem_2.length, AlgebraicGeometry.IsLocallyNoetherian (mvpoly_poly_det_exists_lem_2.obj i))
    (h_step_hyp_47464 : ∀ i ≤ tt.length, AlgebraicGeometry.IsLocallyNoetherian (tt.obj i))
    (i j : ℕ) (hi : i ≤ tt.length) (hij : i = j) :
    tt.boundary i =
      (mvpoly_poly_det_exists_lem_2.idealAbsDef_24 matrixDef_724 j).map
        (fun A => A.comap (tt.schemesCurvesDef_724 polyDef_4 i hi ≫ eqToHom (congrArg (fun n => mvpoly_poly_det_exists_lem_2.obj n) hij))) := by
  subst hij
  simp only [eqToHom_refl, Category.comp_id]
  exact tt.schemes_curves_eq_lem_1220 polyDef_4 h_tot_deg_le_hyp_6 h_step_hyp_47464 i hi

theorem schemes_curves_eq_lem_2624 [AlgebraicGeometry.Flat g]
    (h_supp_mem_hyp_60 : ∀ i ≤ s.length, AlgebraicGeometry.IsLocallyNoetherian (s.obj i))
    (h_step_hyp_47464 : ∀ i ≤ t.length, AlgebraicGeometry.IsLocallyNoetherian (t.obj i)) :
    t.boundary t.length =
      (s.boundary s.length).map (fun A => A.comap (schemesCurvesDef_702 S g s t D)) := by
  have hlen : t.length = s.length := D.length_eq
  have key := schemes_curves_prop_of_ideal_scheme_lem_436 (mvpoly_poly_det_exists_lem_2 := s.toSchemesCurvesNs430) (II := S.ideal) (mm := S.mult)
    (matrixDef_724 := S.boundary) (gg := g) t D h_supp_mem_hyp_60 h_step_hyp_47464 t.length s.length le_rfl hlen
  rw [SchemesCurvesDataNs.schemes_curves_eq_lem_1266 s s.length le_rfl] at key
  exact key

private theorem schemes_curves_prop_of_scheme_lem_580 {X Y Y' : Scheme.{u}} (f : X ⟶ Y) (h : Y = Y')
    (hf : AlgebraicGeometry.Smooth f) : AlgebraicGeometry.Smooth (f ≫ eqToHom h) := by
  subst h
  simp only [eqToHom_refl, Category.comp_id]
  exact hf

private theorem schemes_curves_prop_lem_36 {X' X : Scheme.{u}} {g : X' ⟶ X}
    [AlgebraicGeometry.Smooth g] {t : SchemesCurvesNs174 X'} {s : SchemesCurvesNs174 X}
    (D : SchemesCurvesNs506 g t s) : AlgebraicGeometry.Smooth D.schemesCurvesDef_12 := by
  rw [SchemesCurvesNs506.schemes_curves_eq_of_scheme_lem_1116]
  exact schemes_curves_prop_of_scheme_lem_580 _ _ (SchemesCurvesNs506.schemes_curves_prop_of_scheme_lem_8 D t.length le_rfl)

theorem schemes_curves_prop_lem_1110 [AlgebraicGeometry.Smooth g] :
    AlgebraicGeometry.Smooth (schemesCurvesDef_702 S g s t D) := by
  rw [ideal_eq_lem_256]
  exact schemes_curves_prop_lem_36 D

private theorem surj_prop_of_scheme_lem_4 {X Y Z : Scheme.{u}} (f : X ⟶ Y)
    (hf : AlgebraicGeometry.Surjective f) (h : Y = Z) :
    AlgebraicGeometry.Surjective (f ≫ eqToHom h) := by
  subst h
  rw [eqToHom_refl, Category.comp_id]
  exact hf

private theorem surj_prop_of_scheme_lem_16 {X' X : Scheme.{u}} {g : X' ⟶ X}
    [AlgebraicGeometry.Surjective g] {t : SchemesCurvesNs174 X'} {s : SchemesCurvesNs174 X}
    (D : SchemesCurvesNs506 g t s) : AlgebraicGeometry.Surjective D.schemesCurvesDef_12 := by
  rw [SchemesCurvesNs506.schemes_curves_eq_of_scheme_lem_1116]
  exact surj_prop_of_scheme_lem_4 _
    (surj_le_of_scheme_lem g t s t.length D.comp D.comp_zero D.pullback
      t.length le_rfl) _

theorem surj_prop_lem_12 [AlgebraicGeometry.Surjective g] :
    AlgebraicGeometry.Surjective (schemesCurvesDef_702 S g s t D) := by
  rw [ideal_eq_lem_256]
  exact surj_prop_of_scheme_lem_16 D

private theorem schemes_curves_eq_of_ideal_scheme_lem_200 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} {p q : X ⟶ Spec (CommRingCat.of k)} (hpq : p = q)
    (hp : AlgebraicGeometry.LocallyOfFiniteType p)
    (hq : AlgebraicGeometry.LocallyOfFiniteType q)
    {I J : X.IdealSheafData} (hIJ : I = J) {m n : ℕ} (hmn : m = n) :
    @idealIdealSchemeDef_16 k _ _ X p hp I m = @idealIdealSchemeDef_16 k _ _ X q hq J n := by
  subst hpq
  subst hIJ
  subst hmn
  rfl

theorem schemes_curves_eq_of_ideal_lem_124 [AlgebraicGeometry.Smooth g]
    (h_finite_hyp_148 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.schemesCurvesDef_52))
    (h_finite_hyp_58 : AlgebraicGeometry.LocallyOfFiniteType (t.proj t.length ≫ (schemeDef_170 S g).schemesCurvesDef_52))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hVc : (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).CoreArithmeticModelNs) :
    (idealDef_224 S s h_finite_hyp_148).comap (schemesCurvesDef_702 S g s t D) = idealDef_224 (schemeDef_170 S g) t h_finite_hyp_58 := by
  have h_eq_hyp_5218 : schemesCurvesDef_702 S g s t D ≫ (s.proj s.length ≫ S.schemesCurvesDef_52)
      = t.proj t.length ≫ (schemeDef_170 S g).schemesCurvesDef_52 := schemes_curves_eq_lem_3310 S g s t D
  have coreArithmeticDef_2274 : t.ideal t.length = (s.ideal s.length).comap (schemesCurvesDef_702 S g s t D) :=
    schemes_curves_eq_lem_3048 S g s t D
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.schemesCurvesDef_52) := by
    have h0 := hVc.smooth
    rwa [schemes_curves_eq_of_ideal_lem_18 S s h_finite_hyp_148 extra keep] at h0
  have := h_finite_hyp_148
  have := h_finite_hyp_58
  have := schemes_curves_prop_lem_1110 S g s t D
  have : AlgebraicGeometry.LocallyOfFiniteType
      (schemesCurvesDef_702 S g s t D ≫ (s.proj s.length ≫ S.schemesCurvesDef_52)) := by
    rw [h_eq_hyp_5218]
    exact h_finite_hyp_58
  rw [schemes_curves_eq_lem_3034, schemes_curves_eq_lem_3034,
    ← schemes_curves_eq_of_ideal_scheme_lem_940 S.base (s.proj s.length ≫ S.schemesCurvesDef_52) (schemesCurvesDef_702 S g s t D)
      (s.ideal s.length) S.mult]
  exact schemes_curves_eq_of_ideal_scheme_lem_200 S.base h_eq_hyp_5218 _ _ coreArithmeticDef_2274.symm
    (SchemesCurvesNs932.schemes_curves_eq_of_scheme_lem_958 S Y (g ≫ S.schemesCurvesDef_52) g).symm

theorem schemes_curves_prop_of_ideal_lem_356 [AlgebraicGeometry.Smooth g]
    (h_finite_hyp_148 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.schemesCurvesDef_52))
    (h_finite_hyp_58 : AlgebraicGeometry.LocallyOfFiniteType (t.proj t.length ≫ (schemeDef_170 S g).schemesCurvesDef_52))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hVc : (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).CoreArithmeticModelNs) :
    ((SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).schemeDef_36 (t.obj t.length)
          (schemesCurvesDef_702 S g s t D ≫ (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).schemesCurvesDef_52)
          (schemesCurvesDef_702 S g s t D)).idealDef_138
        (@List.append (t.obj t.length).IdealSheafData (idealIdealDef_30 S g s t D extra)
          ((t.boundary t.length).drop keep)) =
      SchemesCurvesNs504.idealDef_54 (schemeDef_170 S g) t h_finite_hyp_58 (idealIdealDef_30 S g s t D extra) keep := by
  have h_step_hyp_11072 : schemesCurvesDef_702 S g s t D ≫ (s.proj s.length ≫ S.schemesCurvesDef_52)
      = t.proj t.length ≫ (schemeDef_170 S g).schemesCurvesDef_52 := schemes_curves_eq_lem_3310 S g s t D
  have h_ideal_norm_ideal_le_hyp_10 : (idealDef_224 S s h_finite_hyp_148).comap (schemesCurvesDef_702 S g s t D) = idealDef_224 (schemeDef_170 S g) t h_finite_hyp_58 :=
    schemes_curves_eq_of_ideal_lem_124 S g s t D h_finite_hyp_148 h_finite_hyp_58 extra keep hVc
  simp only [SchemesCurvesNs504.idealDef_54, SchemesCurvesNs932.schemeDef_36, SchemesCurvesNs932.idealDef_138]
  congr 1

private theorem ideal_eq_of_scheme_lem_12 {X₁ X₂ : Scheme.{u}} (f : X₁ ⟶ X₂)
    (E AbelianHeightsNs314 : List X₂.IdealSheafData) (h_ideal_hyp_120 : List X₁.IdealSheafData) (n : ℕ)
    (h : h_ideal_hyp_120 = AbelianHeightsNs314.map (fun A' => A'.comap f)) :
    List.map (fun CoreArithmeticNs1746 : X₂.IdealSheafData => CoreArithmeticNs1746.comap f) (E ++ AbelianHeightsNs314.drop n)
      = List.map (fun CoreArithmeticNs1746 : X₂.IdealSheafData => CoreArithmeticNs1746.comap f) E ++ h_ideal_hyp_120.drop n := by
  subst h
  rw [List.map_append, List.map_drop]

private theorem schemes_curves_prop_of_surj_scheme_lem_8 {P : ℕ → Prop} {combinatoricsGraphDef_306 : ℕ} {A B : SchemesCurvesNs54.{u}}
    (hspec : SchemesCurvesNs880 P combinatoricsGraphDef_306 A B) (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (hP : P T.dim)
    (hO : T.IsSchemesCurvesIffPred20)
    (hft : AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52) (hD : T.IsSchemesCurvesPropPred64 hft)
    (h_step_hyp_15650 : combinatoricsGraphDef_306 < T.boundary.length)
    (IsArtinGaloisLtPred22 : Scheme.{u}) (q : IsArtinGaloisLtPred22 ⟶ Spec (CommRingCat.of T.base)) (h : IsArtinGaloisLtPred22 ⟶ T.scheme)
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth h) (artin_galois_eq_lem_9628 : AlgebraicGeometry.Surjective h)
    (hq : h ≫ T.schemesCurvesDef_52 = q) (E' : List IsArtinGaloisLtPred22.IdealSheafData)
    (hbe : SchemesCurvesNs932.SchemesCurvesNs256 (T.schemeDef_36 IsArtinGaloisLtPred22 q h).boundary E')
    (h_step_hyp_61534 : List.take (combinatoricsGraphDef_306 + 1) E' = List.take (combinatoricsGraphDef_306 + 1) (T.schemeDef_36 IsArtinGaloisLtPred22 q h).boundary)
    (hV2 : ((T.schemeDef_36 IsArtinGaloisLtPred22 q h).idealDef_138 E').CoreArithmeticModelNs)
    (hP2 : P ((T.schemeDef_36 IsArtinGaloisLtPred22 q h).idealDef_138 E').dim)
    (h_step_hyp_5546 : ((T.schemeDef_36 IsArtinGaloisLtPred22 q h).idealDef_138 E').IsSchemesCurvesIffPred20)
    (h_finite_hyp_128 : AlgebraicGeometry.LocallyOfFiniteType
      ((T.schemeDef_36 IsArtinGaloisLtPred22 q h).idealDef_138 E').schemesCurvesDef_52)
    (val_fld_5152 : ((T.schemeDef_36 IsArtinGaloisLtPred22 q h).idealDef_138 E').IsSchemesCurvesPropPred64 h_finite_hyp_128)
    (h_lt_hyp_566 : combinatoricsGraphDef_306 < ((T.schemeDef_36 IsArtinGaloisLtPred22 q h).idealDef_138 E').boundary.length) :
    SchemesCurvesNs138 h (A ((T.schemeDef_36 IsArtinGaloisLtPred22 q h).idealDef_138 E')).toSchemesCurvesNs174
      (A T).toSchemesCurvesNs174 := by
  have := polynomial_rings_eq_of_mvpoly_poly_lem_560
  have := artin_galois_eq_lem_9628
  exact hspec.val_fld_3690 T hV hP hO hD h_step_hyp_15650 IsArtinGaloisLtPred22 q h hq E' hbe h_step_hyp_61534 hV2 hP2 h_step_hyp_5546 val_fld_5152 h_lt_hyp_566

theorem schemes_curves_prop_of_ideal_surj_lem_6 [AlgebraicGeometry.Smooth g] [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.Surjective g]
    (h_eq_hyp_2502 : SchemesCurvesNs356.{u}) (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u})
    (P : ℕ → Prop) (A : ℕ → SchemesCurvesNs54.{u}) (B : SchemesCurvesNs54.{u}) (j : ℕ)
    (hspec : SchemesCurvesNs880 P j (A j) B)
    (rc : (S' : SchemesCurvesNs932.{u}) → S'.dim ≤ T.dim → ℕ → S'.ArtinGaloisNs56)
    (hrc : ∀ (S' : SchemesCurvesNs932.{u}) (h : S'.dim ≤ T.dim) (i : ℕ), rc S' h i = A i S')
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (h_finite_hyp_148 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.schemesCurvesDef_52))
    (h_finite_hyp_58 : AlgebraicGeometry.LocallyOfFiniteType (t.proj t.length ≫ (schemeDef_170 S g).schemesCurvesDef_52))
    (hV : S.CoreArithmeticModelNs) (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, idealIdealDef_62 S.ideal x ≤ (S.mult : ℕ∞))
    (h_supp_mem_hyp_60 : ∀ i ≤ s.length, AlgebraicGeometry.IsLocallyNoetherian (s.obj i))
    (hV' : (schemeDef_170 S g).CoreArithmeticModelNs)
    (h_eq_hyp_4800 : ∀ x : ↥(schemeDef_170 S g).scheme,
      idealIdealDef_62 (schemeDef_170 S g).ideal x ≤ (((schemeDef_170 S g).mult : ℕ) : ℕ∞))
    (h_step_hyp_47464 : ∀ i ≤ t.length, AlgebraicGeometry.IsLocallyNoetherian (t.obj i))
    (hdim : (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).dim ≤ T.dim)
    (hP : P (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).dim)
    (hVc : (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).CoreArithmeticModelNs)
    (hj : j < (extra ++ (s.boundary s.length).drop keep).length)
    (hsep : ∀ CoreArithmeticNs1746 ∈ (s.boundary s.length).take keep,
      IsIdealAbsIdealIffPred2 (s.ideal s.length) S.mult ∩ (CoreArithmeticNs1746.support : Set ↥(s.obj s.length)) = ∅)
    (h_le_hyp_68 : (SchemesCurvesNs504.idealDef_54 (schemeDef_170 S g) t h_finite_hyp_58
      (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.schemesCurvesDef_12) keep).dim ≤ T.dim)
    (hP' : P (SchemesCurvesNs504.idealDef_54 (schemeDef_170 S g) t h_finite_hyp_58
      (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.schemesCurvesDef_12) keep).dim)
    (h_step_hyp_4602 : (SchemesCurvesNs504.idealDef_54 (schemeDef_170 S g) t h_finite_hyp_58
      (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.schemesCurvesDef_12) keep).CoreArithmeticModelNs)
    (hj' : j < (@List.append (t.obj t.length).IdealSheafData
      (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.schemesCurvesDef_12)
      ((t.boundary t.length).drop keep)).length)
    (h_step_hyp_61926 : ∀ CoreArithmeticNs1746 ∈ (t.boundary t.length).take keep,
      IsIdealAbsIdealIffPred2 (t.ideal t.length) (schemeDef_170 S g).mult ∩
        (CoreArithmeticNs1746.support : Set ↥(t.obj t.length)) = ∅) :
    Nonempty (SchemesCurvesNs506 g
      (SchemesCurvesNs346.idealDef_188 hinv T rc (schemeDef_170 S g) t
        (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.schemesCurvesDef_12)
        keep j).schemesCurvesDef_138.toSchemesCurvesNs174
      (SchemesCurvesNs346.idealDef_188 hinv T rc S s extra keep j).schemesCurvesDef_138.toSchemesCurvesNs174) := by
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth (schemesCurvesDef_702 S g s t D) := schemes_curves_prop_lem_1110 S g s t D
  have artin_galois_eq_lem_9628 : AlgebraicGeometry.Surjective (schemesCurvesDef_702 S g s t D) := surj_prop_lem_12 S g s t D
  have h_step_hyp_6248 : (schemeDef_170 S g).mult = S.mult :=
    SchemesCurvesNs932.schemes_curves_eq_of_scheme_lem_958 S Y (g ≫ S.schemesCurvesDef_52) g
  have hm' : 1 ≤ (schemeDef_170 S g).mult := le_of_le_of_eq hm h_step_hyp_6248.symm
  have hb1 : (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).boundary
      = extra ++ (s.boundary s.length).drop keep := rfl
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ((SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).schemeDef_36 (t.obj t.length)
        (schemesCurvesDef_702 S g s t D ≫ (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).schemesCurvesDef_52)
        (schemesCurvesDef_702 S g s t D)).boundary
      = idealIdealDef_30 S g s t D extra ++ (t.boundary t.length).drop keep := by
    refine (SchemesCurvesNs932.schemes_curves_eq_of_scheme_lem_1166 (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep)
        (t.obj t.length)
        (schemesCurvesDef_702 S g s t D ≫ (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).schemesCurvesDef_52)
        (schemesCurvesDef_702 S g s t D)).trans ?_
    exact ideal_eq_of_scheme_lem_12 (schemesCurvesDef_702 S g s t D) extra (s.boundary s.length)
      (t.boundary t.length) keep (schemes_curves_eq_lem_2624 S g s t D h_supp_mem_hyp_60 h_step_hyp_47464)
  have hbe : SchemesCurvesNs932.SchemesCurvesNs256
      ((SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).schemeDef_36 (t.obj t.length)
        (schemesCurvesDef_702 S g s t D ≫ (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).schemesCurvesDef_52)
        (schemesCurvesDef_702 S g s t D)).boundary
      (idealIdealDef_30 S g s t D extra ++ (t.boundary t.length).drop keep) := by
    have hrefl : ∀ L L' : List (t.obj t.length).IdealSheafData,
        L = L' → SchemesCurvesNs932.SchemesCurvesNs256 L L' := by
      rintro L L' rfl
      exact SchemesCurvesNs932.SchemesCurvesNs256.core_arithmetic_eq_lem_114 L
    exact hrefl _ _ supp_coeff_le_of_mvpoly_poly_lem_80
  have h_step_hyp_61534 : List.take (j + 1) (idealIdealDef_30 S g s t D extra ++ (t.boundary t.length).drop keep)
      = List.take (j + 1)
          (((SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).schemeDef_36 (t.obj t.length)
            (schemesCurvesDef_702 S g s t D ≫ (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).schemesCurvesDef_52)
            (schemesCurvesDef_702 S g s t D)).boundary) :=
    congrArg (fun l => List.take (j + 1) l) supp_coeff_le_of_mvpoly_poly_lem_80.symm
  have h_eq_hyp_322 : ((SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).schemeDef_36 (t.obj t.length)
        (schemesCurvesDef_702 S g s t D ≫ (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).schemesCurvesDef_52)
        (schemesCurvesDef_702 S g s t D)).idealDef_138
        (idealIdealDef_30 S g s t D extra ++ (t.boundary t.length).drop keep)
      = SchemesCurvesNs504.idealDef_54 (schemeDef_170 S g) t h_finite_hyp_58
          (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.schemesCurvesDef_12) keep :=
    schemes_curves_prop_of_ideal_lem_356 S g s t D h_finite_hyp_148 h_finite_hyp_58 extra keep hVc
  have h_step_hyp_37896 : (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).IsSchemesCurvesIffPred20 :=
    schemes_curves_prop_of_ideal_lem_58 h_eq_hyp_2502 S hV hm hO s h_finite_hyp_148 extra keep hVc
  have hD1 := schemes_curves_prop_of_ideal_lem_244 h_eq_hyp_2502 S hV hm hO s h_finite_hyp_148 extra keep hVc
  have h_lt_hyp_760 : j < (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).boundary.length := by
    rw [hb1]
    exact hj
  have h_step_hyp_25852 := schemes_curves_prop_of_ideal_lem_58 h_eq_hyp_2502 (schemeDef_170 S g) hV' hm' h_eq_hyp_4800 t h_finite_hyp_58
      (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.schemesCurvesDef_12) keep h_step_hyp_4602
  have h_eq_hyp_1092 := schemes_curves_prop_of_ideal_lem_244 h_eq_hyp_2502 (schemeDef_170 S g) hV' hm' h_eq_hyp_4800 t h_finite_hyp_58
      (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.schemesCurvesDef_12) keep h_step_hyp_4602
  have h_step_hyp_52744 : ∀ T' : SchemesCurvesNs932.{u},
      T' = SchemesCurvesNs504.idealDef_54 (schemeDef_170 S g) t h_finite_hyp_58
        (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.schemesCurvesDef_12) keep →
      T'.CoreArithmeticModelNs ∧ P T'.dim ∧ T'.IsSchemesCurvesIffPred20 ∧ j < T'.boundary.length ∧
        ∀ hft : AlgebraicGeometry.LocallyOfFiniteType T'.schemesCurvesDef_52, T'.IsSchemesCurvesPropPred64 hft := by
    rintro T' rfl
    exact ⟨h_step_hyp_4602, hP', h_step_hyp_25852, hj', fun _ => h_eq_hyp_1092⟩
  obtain ⟨hV2, hP2, h_step_hyp_5546, h_lt_hyp_566, val_fld_5152⟩ := h_step_hyp_52744 _ h_eq_hyp_322
  have h0 := schemes_curves_prop_of_surj_scheme_lem_8 hspec (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep)
      hVc hP h_step_hyp_37896 _ hD1 h_lt_hyp_760 (t.obj t.length)
      (schemesCurvesDef_702 S g s t D ≫ (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).schemesCurvesDef_52)
      (schemesCurvesDef_702 S g s t D) polynomial_rings_eq_of_mvpoly_poly_lem_560 artin_galois_eq_lem_9628 rfl
      (idealIdealDef_30 S g s t D extra ++ (t.boundary t.length).drop keep) hbe h_step_hyp_61534
      hV2 hP2 h_step_hyp_5546 hV2.val_fld_6262 (val_fld_5152 hV2.val_fld_6262) h_lt_hyp_566
  have h_step_hyp_59354 : SchemesCurvesNs138 (schemesCurvesDef_702 S g s t D)
      (A j (SchemesCurvesNs504.idealDef_54 (schemeDef_170 S g) t h_finite_hyp_58
        (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.schemesCurvesDef_12) keep)).toSchemesCurvesNs174
      (A j (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep)).toSchemesCurvesNs174 :=
    SchemesCurvesNs138.core_arithmetic_eq_lem_216 (eq_of_heq ((A j).schemes_curves_prop_lem_1044 h_eq_hyp_322)) rfl h0
  obtain ⟨h_step_hyp_37750, h_step_hyp_30506, -⟩ := schemes_curves_prop_lem_126 h_eq_hyp_2502 hinv T P A B j hspec rc hrc S hV hm hO s
    extra keep h_finite_hyp_148 hdim hP hVc hj hsep
  obtain ⟨h_le_hyp_13740, h_step_hyp_61742, -⟩ := schemes_curves_prop_lem_126 h_eq_hyp_2502 hinv T P A B j hspec rc hrc (schemeDef_170 S g)
    hV' hm' h_eq_hyp_4800 t (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.schemesCurvesDef_12) keep
    h_finite_hyp_58 h_le_hyp_68 hP' h_step_hyp_4602 hj' h_step_hyp_61926
  rw [h_step_hyp_30506, h_step_hyp_61742]
  refine ⟨(SchemesCurvesDataNs.schemes_curves_prop_of_scheme_lem_756 g s _ t _ hinv D ?_).schemeDef_22⟩
  exact (SchemesCurvesNs138.core_arithmetic_eq_lem_216
    (SchemesCurvesNs430.schemes_curves_eq_lem_274 _ _ _ _ _ h_le_hyp_13740).symm
    (SchemesCurvesNs430.schemes_curves_eq_lem_274 _ _ _ _ _ h_step_hyp_37750).symm
    ((h_step_hyp_59354.schemes_curves_prop_of_scheme_lem_502 (SchemesCurvesNs430.schemes_curves_prop_of_scheme_lem_860 _).symm).schemes_curves_prop_of_scheme_lem_594
      (SchemesCurvesNs430.schemes_curves_prop_of_scheme_lem_860 _).symm)).schemeDef_22

end SchemesCurvesNs182

end SchemesCurvesNs936

end
