import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart34
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEqSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme52
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart56
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves1666
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart20
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbsScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNePart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesDisjoint
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme4
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct58
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936DisjointSchemeStruct
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

theorem irred_prop_lem_26 (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs)
    (j : ℕ) (hj : j < T.boundary.length) (z : ↥(T.boundary.get ⟨j, hj⟩).subscheme) :
    IsIrreducible (connectedComponent z) := by
  have : TopologicalSpace.NoetherianSpace ↥(T.boundary.get ⟨j, hj⟩).subscheme :=
    schemes_curves_prop_lem_1666 T hV j hj
  have artin_galois_eq_lem_3870 : IsIdealSchemePropPred2 T.schemesCurvesDef_52 (T.boundary.get ⟨j, hj⟩) :=
    schemes_curves_prop_lem_1380 T hV j hj
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.schemesCurvesDef_52) :=
    ((schemes_curves_iff_of_ideal_scheme_lem_28 T.schemesCurvesDef_52 (T.boundary.get ⟨j, hj⟩)).mp artin_galois_eq_lem_3870).2
  have hsep := schemes_curves_eq_lem_2506 T.base (T.boundary.get ⟨j, hj⟩).subscheme
    ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.schemesCurvesDef_52) polynomial_rings_eq_of_mvpoly_poly_lem_560
  have h1 : connectedComponent z ⊆ irreducibleComponent z :=
    schemes_curves_subset_of_disjoint_lem hsep
      (irreducibleComponent_mem_irreducibleComponents z) mem_irreducibleComponent
  have h2 : irreducibleComponent z ⊆ connectedComponent z :=
    (isIrreducible_irreducibleComponent (x := z)).2.isPreconnected.subset_connectedComponent
      mem_irreducibleComponent
  have he : connectedComponent z = irreducibleComponent z := Set.Subset.antisymm h1 h2
  rw [he]
  exact isIrreducible_irreducibleComponent

theorem schemes_curves_prop_of_ideal_closed_lem_22 {X Y : Scheme.{u}} (g : Y ⟶ X)
    [AlgebraicGeometry.Flat g] (D : X.IdealSheafData) (A : Set X) (hA : IsClosed A)
    (hirr : ∀ w : ↥D.subscheme, IsIrreducible (connectedComponent w))
    (hN : TopologicalSpace.NoetherianSpace ↥D.subscheme)
    (hN' : TopologicalSpace.NoetherianSpace ↥(D.comap g).subscheme)
    (hopen : IsOpen {w : ↥D.subscheme | connectedComponent w ⊆ ⇑D.subschemeι.base ⁻¹' A})
    (h_step_hyp_19098 : IsOpen {w : ↥(D.comap g).subscheme |
      connectedComponent w ⊆ ⇑(D.comap g).subschemeι.base ⁻¹' (⇑g.base ⁻¹' A)}) :
    idealIdealSchemeDef_18 (D.comap g)
        ⟨{w : ↥(D.comap g).subscheme |
            connectedComponent w ⊆ ⇑(D.comap g).subschemeι.base ⁻¹' (⇑g.base ⁻¹' A)}, h_step_hyp_19098⟩ =
      (idealIdealSchemeDef_18 D
        ⟨{w : ↥D.subscheme | connectedComponent w ⊆ ⇑D.subschemeι.base ⁻¹' A}, hopen⟩).comap g := by
  have := hN
  have := hN'
  exact schemes_curves_prop_of_ideal_closed_lem_28 g D A hA ⟨_, hopen⟩ ⟨_, h_step_hyp_19098⟩ rfl rfl
    (TopologicalSpace.NoetherianSpace.closed_abs_subset_lem_2 ↥D.subscheme
      (⇑D.subschemeι.base ⁻¹' A))
    (TopologicalSpace.NoetherianSpace.closed_abs_subset_lem_2
      ↥(D.comap g).subscheme
      (⇑(D.comap g).subschemeι.base ⁻¹' (⇑g.base ⁻¹' A))) hirr

private theorem schemes_curves_eq_of_ideal_scheme_lem_1032 {X Y : Scheme.{u}} (g : Y ⟶ X) (E : List X.IdealSheafData)
    (F : List Y.IdealSheafData) (hF : F = E.map (fun D => D.comap g)) (j : ℕ)
    (hj : j < E.length) (hj' : j < F.length) :
    F.get ⟨j, hj'⟩ = (E.get ⟨j, hj⟩).comap g := by
  subst hF
  simp [List.get_eq_getElem]

private theorem schemes_curves_eq_of_closed_lem (T T' : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs)
    (hV' : T'.CoreArithmeticModelNs) (g : T'.scheme ⟶ T.scheme) (matrix_linear_exists_of_mvpoly_poly_lem_80 : AlgebraicGeometry.Flat g) (j : ℕ)
    (hj : j < T.boundary.length) (hj' : j < T'.boundary.length)
    (hD : T'.boundary.get ⟨j, hj'⟩ = (T.boundary.get ⟨j, hj⟩).comap g)
    (hcs : IsIdealAbsIdealIffPred2 T'.ideal T'.mult = ⇑g.base ⁻¹' IsIdealAbsIdealIffPred2 T.ideal T.mult)
    (polynomial_rings_eq_lem_148 : IsClosed (IsIdealAbsIdealIffPred2 T.ideal T.mult)) :
    SchemesCurvesNs70.idealDef_124 T' j hj' = (SchemesCurvesNs70.idealDef_124 T j hj).comap g := by
  have := matrix_linear_exists_of_mvpoly_poly_lem_80
  have hopen := abs_subset_lem_16 T hV j hj
  have h_step_hyp_19098 := abs_subset_lem_16 T' hV' j hj'
  have hirr : ∀ w : ↥(T.boundary.get ⟨j, hj⟩).subscheme, IsIrreducible (connectedComponent w) :=
    fun w => irred_prop_lem_26 T hV j hj w
  have hN : TopologicalSpace.NoetherianSpace ↥(T.boundary.get ⟨j, hj⟩).subscheme :=
    schemes_curves_prop_lem_1666 T hV j hj
  have hN' : TopologicalSpace.NoetherianSpace ↥(T'.boundary.get ⟨j, hj'⟩).subscheme :=
    schemes_curves_prop_lem_1666 T' hV' j hj'
  have key : ∀ (D' : T'.scheme.IdealSheafData), D' = (T.boundary.get ⟨j, hj⟩).comap g →
      ∀ (S' : Set ↥D'.subscheme),
        S' = {w : ↥D'.subscheme | connectedComponent w ⊆
            ⇑D'.subschemeι.base ⁻¹' (⇑g.base ⁻¹' IsIdealAbsIdealIffPred2 T.ideal T.mult)} →
        ∀ (h_step_hyp_44972 : IsOpen S'), TopologicalSpace.NoetherianSpace ↥D'.subscheme →
          idealIdealSchemeDef_18 D' ⟨S', h_step_hyp_44972⟩ =
            (idealIdealSchemeDef_18 (T.boundary.get ⟨j, hj⟩) ⟨schemesCurvesDef_278 T j hj, hopen⟩).comap g := by
    rintro D' rfl S' rfl h_step_hyp_44972 hNN
    exact schemes_curves_prop_of_ideal_closed_lem_22 g (T.boundary.get ⟨j, hj⟩)
      (IsIdealAbsIdealIffPred2 T.ideal T.mult) polynomial_rings_eq_lem_148 hirr hN hNN hopen h_step_hyp_44972
  have h_closed_hyp_32 : schemesCurvesDef_278 T' j hj' =
      {w : ↥(T'.boundary.get ⟨j, hj'⟩).subscheme | connectedComponent w ⊆
        ⇑(T'.boundary.get ⟨j, hj'⟩).subschemeι.base ⁻¹'
          (⇑g.base ⁻¹' IsIdealAbsIdealIffPred2 T.ideal T.mult)} :=
    congrArg (fun A : Set ↥T'.scheme =>
      {w : ↥(T'.boundary.get ⟨j, hj'⟩).subscheme | connectedComponent w ⊆
        ⇑(T'.boundary.get ⟨j, hj'⟩).subschemeι.base ⁻¹' A}) hcs
  rw [schemes_curves_eq_lem_1258 T j hj hopen, schemes_curves_eq_lem_1258 T' j hj' h_step_hyp_19098]
  exact key _ hD _ h_closed_hyp_32 h_step_hyp_19098 hN'

theorem schemes_curves_eq_of_scheme_lem_12 (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h]
    (hq : h ≫ T.schemesCurvesDef_52 = q) (hV' : (T.schemeDef_36 Y q h).CoreArithmeticModelNs) (j : ℕ)
    (hj : j < T.boundary.length) (hj' : j < (T.schemeDef_36 Y q h).boundary.length) :
    SchemesCurvesNs70.idealDef_124 (T.schemeDef_36 Y q h) j hj' =
      (SchemesCurvesNs70.idealDef_124 T j hj).comap h := by
  have : CharZero T.base := hV.charZero
  have : AlgebraicGeometry.Smooth T.schemesCurvesDef_52 := hV.smooth
  have hfl : AlgebraicGeometry.Flat h := inferInstance
  have hD : (T.schemeDef_36 Y q h).boundary.get ⟨j, hj'⟩ =
      (T.boundary.get ⟨j, hj⟩).comap h :=
    schemes_curves_eq_of_ideal_scheme_lem_1032 h T.boundary (T.schemeDef_36 Y q h).boundary
      (SchemesCurvesNs932.schemes_curves_eq_of_scheme_lem_1166 T Y q h) j hj hj'
  have hcs : IsIdealAbsIdealIffPred2 (T.schemeDef_36 Y q h).ideal (T.schemeDef_36 Y q h).mult =
      ⇑h.base ⁻¹' IsIdealAbsIdealIffPred2 T.ideal T.mult :=
    SchemesCurvesNs70.schemes_curves_eq_of_scheme_lem_450 T hV Y q h hq T.mult
  have polynomial_rings_eq_lem_148 : IsClosed (IsIdealAbsIdealIffPred2 T.ideal T.mult) :=
    closed_prop_of_ideal_scheme_lem T.base T.schemesCurvesDef_52 T.ideal T.mult
  exact schemes_curves_eq_of_closed_lem T (T.schemeDef_36 Y q h) hV hV' h hfl j hj hj' hD hcs polynomial_rings_eq_lem_148

theorem schemes_curves_eq_lem_1200 (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (L : Type u) [Field L]
    [CharZero L] (f : T.base →+* L) (hV' : (T.injDef L f).CoreArithmeticModelNs) (j : ℕ)
    (hj : j < T.boundary.length) (hj' : j < (T.injDef L f).boundary.length) :
    SchemesCurvesNs70.idealDef_124 (T.injDef L f) j hj' =
      (SchemesCurvesNs70.idealDef_124 T j hj).comap
        (pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f)) := by
  have : CharZero T.base := hV.charZero
  have : AlgebraicGeometry.Smooth T.schemesCurvesDef_52 := hV.smooth
  have hfl : AlgebraicGeometry.Flat (pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f)) :=
    schemes_curves_prop_lem_422 T L f
  have hD : (T.injDef L f).boundary.get ⟨j, hj'⟩ =
      (T.boundary.get ⟨j, hj⟩).comap (pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f)) :=
    schemes_curves_eq_of_ideal_scheme_lem_1032 (pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f)) T.boundary
      (T.injDef L f).boundary (SchemesCurvesNs932.schemes_curves_eq_lem_1090 T L f) j hj hj'
  have hcs : IsIdealAbsIdealIffPred2 (T.injDef L f).ideal (T.injDef L f).mult =
      ⇑(pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f)).base ⁻¹'
        IsIdealAbsIdealIffPred2 T.ideal T.mult :=
    schemes_curves_eq_of_ideal_scheme_lem_880 T.schemesCurvesDef_52 (CommRingCat.ofHom f) T.ideal T.mult
  have polynomial_rings_eq_lem_148 : IsClosed (IsIdealAbsIdealIffPred2 T.ideal T.mult) :=
    closed_prop_of_ideal_scheme_lem T.base T.schemesCurvesDef_52 T.ideal T.mult
  exact schemes_curves_eq_of_closed_lem T (T.injDef L f) hV hV'
    (pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f)) hfl j hj hj' hD hcs polynomial_rings_eq_lem_148

end SchemesCurvesNs936

end
