import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq184
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme84
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.OpensIndexedSchemesCurvesEq
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936CenterSchemesCurvesNs646
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealIff
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEq106
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme66
import Reductions.SchemesCurves.SchemesCurvesNs936AppendIdealIdealLe
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart11
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936.SchemesCurvesNs928

private theorem ideal_eq_of_bij_lem_6 {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (hφ : Function.Bijective φ) {ι : Type*} (K : ι → Ideal A) :
    Ideal.map φ (⨅ i, K i) = ⨅ i, Ideal.map φ (K i) :=
  (Ideal.relIsoOfBijective φ hφ).symm.map_iInf K

private theorem bij_scheme_prop_lem_4 {A B : Scheme.{u}} (g : A ⟶ B) [IsOpenImmersion g]
    (S : A.Opens) (e : S ≤ g ⁻¹ᵁ (g ''ᵁ S)) :
    Function.Bijective (CommRingCat.Hom.hom (Scheme.Hom.appLE g (g ''ᵁ S) S e)) := by
  have : IsIso (Scheme.Hom.appLE g (g ''ᵁ S) S e) := by
    rw [← Scheme.Hom.appIso_hom' g S]
    infer_instance
  exact ConcreteCategory.bijective_of_isIso _

private theorem schemes_curves_eq_of_ideal_scheme_lem_924 {X : Scheme.{u}} {ι : Type v} [Finite ι]
    (I : ι → X.IdealSheafData) (U : X.affineOpens) :
    (⨅ i, I i).ideal U = ⨅ i, (I i).ideal U := by
  simp only [AlgebraicGeometry.Scheme.IdealSheafData.ideal_iInf, iInf_apply]

theorem convex_measure_eq_of_matrix_lem_6 {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    {ι : Type v} [Finite ι] (J : ι → Y.IdealSheafData) :
    (⨅ i, J i).comap f = ⨅ i, (J i).comap f := by
  refine Scheme.IdealSheafData.ext ?_
  funext V
  have hU : IsAffineOpen (f ''ᵁ (V : X.Opens)) := V.2.image_of_isOpenImmersion f
  have e : (V : X.Opens) ≤ f ⁻¹ᵁ (f ''ᵁ (V : X.Opens)) :=
    (f.preimage_image_eq (V : X.Opens)).ge
  have hbij : Function.Bijective
      (f.appLE (f ''ᵁ (V : X.Opens)) (V : X.Opens) e).hom :=
    bij_scheme_prop_lem_4 f (V : X.Opens) e
  have key : ∀ I : Y.IdealSheafData, (I.comap f).ideal V =
      (I.ideal ⟨f ''ᵁ (V : X.Opens), hU⟩).map
        (f.appLE (f ''ᵁ (V : X.Opens)) (V : X.Opens) e).hom := fun I =>
    Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 I f ⟨f ''ᵁ (V : X.Opens), hU⟩ V e
  have h1 : (⨅ i, J i).ideal ⟨f ''ᵁ (V : X.Opens), hU⟩
      = ⨅ i, (J i).ideal ⟨f ''ᵁ (V : X.Opens), hU⟩ :=
    schemes_curves_eq_of_ideal_scheme_lem_924 J ⟨f ''ᵁ (V : X.Opens), hU⟩
  have h2 : (⨅ i, (J i).comap f).ideal V = ⨅ i, ((J i).comap f).ideal V :=
    schemes_curves_eq_of_ideal_scheme_lem_924 (fun i => (J i).comap f) V
  rw [h2, key (⨅ i, J i), h1, ideal_eq_of_bij_lem_6 _ hbij]
  exact iInf_congr fun i => (key (J i)).symm

theorem schemes_curves_eq_of_ideal_scheme_lem_1116 {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] [QuasiCompact f]
    (I : X.IdealSheafData) :
    ((I.subschemeι ≫ f).ker).comap f = I := by
  exact SchemesCurvesNs936.schemes_curves_eq_of_ideal_scheme_lem_318 I f

theorem schemes_curves_eq_of_ideal_scheme_lem_830 {X X' Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    (g : X' ⟶ Y) [QuasiCompact g]
    (hdisj : ∀ (x : ↥X) (x' : ↥X'), f.base x ≠ g.base x') (J : X'.IdealSheafData) :
    ((J.subschemeι ≫ g).ker).comap f = ⊤ := by
  refine SchemesCurvesNs936.schemes_curves_eq_of_ideal_supp_lem_40 f ((J.subschemeι ≫ g).ker) ?_
  intro x hx
  have hx' : f.base x ∈ (((J.subschemeι ≫ g).ker).support : Set ↥Y) := hx
  rw [Scheme.Hom.support_ker] at hx'
  have hopen : IsOpen (Set.range ⇑f.base) := f.isOpenEmbedding.isOpen_range
  obtain ⟨y, hy1, hy2⟩ :=
    mem_closure_iff.mp hx' (Set.range ⇑f.base) hopen (Set.mem_range_self x)
  obtain ⟨x₀, hx₀⟩ := hy1
  obtain ⟨w, hw⟩ := hy2
  have hwe : g.base (J.subschemeι.base w) = y := by
    rw [← hw]
    simp
  exact hdisj x₀ (J.subschemeι.base w) (hx₀.trans hwe.symm)

variable (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs)

instance h_step_hyp_10936 (i : (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).idx) :
    IsClosedImmersion (SchemesCurvesNs680.schemesCurvesDef_348 T core_arithmetic_eq_lem_15176 i) :=
  SchemesCurvesNs936.closed_eq_lem_24
    (fun j : (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).idx => SchemesCurvesNs680.schemeDef_260 T core_arithmetic_eq_lem_15176 j) i

theorem closed_prop_lem_14 (i : (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).idx) :
    IsClosedImmersion (SchemesCurvesNs680.schemesCurvesDef_348 T core_arithmetic_eq_lem_15176 i) :=
  h_step_hyp_10936 T core_arithmetic_eq_lem_15176 i

theorem schemes_curves_prop_lem_1116 (i : (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).idx) :
    QuasiCompact (SchemesCurvesNs680.schemesCurvesDef_348 T core_arithmetic_eq_lem_15176 i) :=
  SchemesCurvesNs936.schemes_curves_eq_lem_3188
    (fun j : (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).idx => SchemesCurvesNs680.schemeDef_260 T core_arithmetic_eq_lem_15176 j) i

instance h_step_hyp_26262 (i : (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).idx) :
    QuasiCompact (SchemesCurvesNs680.schemesCurvesDef_348 T core_arithmetic_eq_lem_15176 i) :=
  schemes_curves_prop_lem_1116 T core_arithmetic_eq_lem_15176 i

theorem schemes_curves_ne_lem_60 {i j : (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).idx} (hij : i ≠ j)
    (x : ↥(SchemesCurvesNs680.schemeDef_260 T core_arithmetic_eq_lem_15176 i)) (y : ↥(SchemesCurvesNs680.schemeDef_260 T core_arithmetic_eq_lem_15176 j)) :
    (SchemesCurvesNs680.schemesCurvesDef_348 T core_arithmetic_eq_lem_15176 i).base x ≠ (SchemesCurvesNs680.schemesCurvesDef_348 T core_arithmetic_eq_lem_15176 j).base y := by
  exact SchemesCurvesNs936.schemes_curves_ne_lem_40
    (fun k : (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).idx => SchemesCurvesNs680.schemeDef_260 T core_arithmetic_eq_lem_15176 k) hij x y

theorem schemes_curves_eq_lem_2548 (i : (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).idx) :
    ((((SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).polyIdealDef i).subschemeι ≫
        SchemesCurvesNs680.schemesCurvesDef_348 T core_arithmetic_eq_lem_15176 i).ker).comap (SchemesCurvesNs680.schemesCurvesDef_348 T core_arithmetic_eq_lem_15176 i) =
      (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).polyIdealDef i := by
  exact schemes_curves_eq_of_ideal_scheme_lem_1116 (SchemesCurvesNs680.schemesCurvesDef_348 T core_arithmetic_eq_lem_15176 i) _

theorem schemes_curves_eq_lem_3144 {i j : (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).idx} (hij : i ≠ j) :
    ((((SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).polyIdealDef j).subschemeι ≫
        SchemesCurvesNs680.schemesCurvesDef_348 T core_arithmetic_eq_lem_15176 j).ker).comap (SchemesCurvesNs680.schemesCurvesDef_348 T core_arithmetic_eq_lem_15176 i) = ⊤ := by
  exact schemes_curves_eq_of_ideal_scheme_lem_830 (SchemesCurvesNs680.schemesCurvesDef_348 T core_arithmetic_eq_lem_15176 i) (SchemesCurvesNs680.schemesCurvesDef_348 T core_arithmetic_eq_lem_15176 j)
    (schemes_curves_ne_lem_60 T core_arithmetic_eq_lem_15176 hij) _

theorem schemes_curves_eq_lem_1056 (i : (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).idx) :
    (SchemesCurvesNs504.idealDef_108 T core_arithmetic_eq_lem_15176).comap (SchemesCurvesNs680.schemesCurvesDef_348 T core_arithmetic_eq_lem_15176 i) =
      (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).polyIdealDef i := by
  have key : (⨅ j : (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).idx,
      (((SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).polyIdealDef j).subschemeι ≫
        SchemesCurvesNs680.schemesCurvesDef_348 T core_arithmetic_eq_lem_15176 j).ker).comap (SchemesCurvesNs680.schemesCurvesDef_348 T core_arithmetic_eq_lem_15176 i) =
      (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).polyIdealDef i := by
    rw [convex_measure_eq_of_matrix_lem_6]
    refine le_antisymm (le_trans (iInf_le _ i) (le_of_eq (schemes_curves_eq_lem_2548 T core_arithmetic_eq_lem_15176 i)))
      (le_iInf fun j => ?_)
    rcases eq_or_ne j i with rfl | h
    · exact le_of_eq (schemes_curves_eq_lem_2548 T core_arithmetic_eq_lem_15176 _).symm
    · rw [schemes_curves_eq_lem_3144 T core_arithmetic_eq_lem_15176 h.symm]
      exact le_top
  exact key

theorem schemes_curves_prop_lem_588 (i : (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).idx) :
    idealSchemeIdealDef_4 (X := (SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).scheme)
        (SchemesCurvesNs504.idealDef_108 T core_arithmetic_eq_lem_15176) (SchemesCurvesNs680.schemesCurvesDef_104 T core_arithmetic_eq_lem_15176 i) =
      ((SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).polyIdealDef i).comap (SchemesCurvesNs680.schemesCurvesDef_88 T core_arithmetic_eq_lem_15176 i).inv := by
  rw [SchemesCurvesNs680.schemes_curves_eq_of_ideal_lem_102 T core_arithmetic_eq_lem_15176 i (SchemesCurvesNs504.idealDef_108 T core_arithmetic_eq_lem_15176)]
  exact congrArg
    (fun J : (SchemesCurvesNs680.schemeDef_260 T core_arithmetic_eq_lem_15176 i).IdealSheafData =>
      J.comap (SchemesCurvesNs680.schemesCurvesDef_88 T core_arithmetic_eq_lem_15176 i).inv)
    (schemes_curves_eq_lem_1056 T core_arithmetic_eq_lem_15176 i)

theorem schemes_curves_prop_lem_310
    [AlgebraicGeometry.LocallyOfFiniteType (SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).schemesCurvesDef_52]
    (h_step_hyp_58940 : SchemesCurvesNs346.IdealStruct76 T (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176) core_arithmetic_eq_lem_15176.val_fld_6262
      (SchemesCurvesNs504.IsIdealIdealLePred T core_arithmetic_eq_lem_15176) (SchemesCurvesNs504.schemesCurvesDef_746 T)) :
    SchemesCurvesNs646 (SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).base
      (SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).schemesCurvesDef_52 (SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).ideal
      (SchemesCurvesNs504.schemesCurvesDef_746 T) (SchemesCurvesNs504.idealDef_108 T core_arithmetic_eq_lem_15176) :=
  SchemesCurvesNs936.schemes_curves_prop_lem_1280 T core_arithmetic_eq_lem_15176 h_step_hyp_58940 (schemes_curves_eq_lem_1056 T core_arithmetic_eq_lem_15176)

theorem schemes_curves_prop_lem_1454
    (h_step_hyp_58940 : SchemesCurvesNs346.IdealStruct76 T (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176) core_arithmetic_eq_lem_15176.val_fld_6262
      (SchemesCurvesNs504.IsIdealIdealLePred T core_arithmetic_eq_lem_15176) (SchemesCurvesNs504.schemesCurvesDef_746 T))
    (x : ↥(SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).scheme) :
    SchemesCurvesNs908 (SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).schemesCurvesDef_52
      [SchemesCurvesNs504.idealDef_108 T core_arithmetic_eq_lem_15176] x :=
  SchemesCurvesNs936.schemes_curves_prop_lem_456 T core_arithmetic_eq_lem_15176 h_step_hyp_58940 (schemes_curves_eq_lem_1056 T core_arithmetic_eq_lem_15176) x

theorem schemes_curves_prop_lem_1622
    (h_step_hyp_58940 : SchemesCurvesNs346.IdealStruct76 T (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176) core_arithmetic_eq_lem_15176.val_fld_6262
      (SchemesCurvesNs504.IsIdealIdealLePred T core_arithmetic_eq_lem_15176) (SchemesCurvesNs504.schemesCurvesDef_746 T))
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : IsIdealSchemePropPred2 (SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).schemesCurvesDef_52
      (SchemesCurvesNs504.idealDef_108 T core_arithmetic_eq_lem_15176)) :
    SchemesCurvesNs108 (SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).schemesCurvesDef_52
      [SchemesCurvesNs504.idealDef_108 T core_arithmetic_eq_lem_15176] :=
  SchemesCurvesNs936.schemes_curves_prop_lem_562 T core_arithmetic_eq_lem_15176 h_step_hyp_58940 (schemes_curves_eq_lem_1056 T core_arithmetic_eq_lem_15176) polynomial_rings_eq_of_mvpoly_poly_lem_560

end SchemesCurvesNs936.SchemesCurvesNs928

end
