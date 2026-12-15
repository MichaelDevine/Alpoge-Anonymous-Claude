import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936CombinatoricsIdealIdeal14
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart85
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs932

def schemeDef_92 (T : SchemesCurvesNs932.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) : SchemesCurvesNs932.{u} where
  base := k'
  instField := inferInstance
  scheme := Y
  schemesCurvesDef_52 := q
  ideal := T.ideal.comap h
  mult := T.mult
  boundary := T.boundary.map fun D => D.comap h

theorem schemes_curves_eq_of_scheme_lem_328 (T : SchemesCurvesNs932.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) :
    (T.schemeDef_92 Y k' q h).base = k' := rfl

@[simp] theorem schemes_curves_eq_of_scheme_lem_34 (T : SchemesCurvesNs932.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) :
    (T.schemeDef_92 Y k' q h).scheme = Y := rfl

theorem schemes_curves_eq_of_scheme_lem_938 (T : SchemesCurvesNs932.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) :
    (T.schemeDef_92 Y k' q h).schemesCurvesDef_52 = q := rfl

@[simp] theorem schemes_curves_eq_of_scheme_lem_284 (T : SchemesCurvesNs932.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) :
    (T.schemeDef_92 Y k' q h).ideal = T.ideal.comap h := rfl

@[simp] theorem schemes_curves_eq_of_scheme_lem_222 (T : SchemesCurvesNs932.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) :
    (T.schemeDef_92 Y k' q h).mult = T.mult := rfl

@[simp] theorem schemes_curves_eq_of_scheme_lem_224 (T : SchemesCurvesNs932.{u}) (Y : Scheme.{u}) (k' : Type u)
    [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) :
    (T.schemeDef_92 Y k' q h).boundary = T.boundary.map fun D => D.comap h := rfl

theorem schemes_curves_eq_of_scheme_lem_1014 (T : SchemesCurvesNs932.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    T.schemeDef_92 Y T.base q h = T.schemeDef_36 Y q h :=
  rfl

theorem schemes_curves_eq_of_scheme_lem_336 (T : SchemesCurvesNs932.{u}) (Y : Scheme.{u}) (k' : Type u)
    [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) :
    (T.schemeDef_92 Y k' q h).boundary.length = T.boundary.length :=
  List.length_map _

theorem schemes_curves_eq_of_scheme_lem_84 (T : SchemesCurvesNs932.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    (T.schemeDef_36 Y q h).boundary.length = T.boundary.length :=
  (congrArg List.length (SchemesCurvesNs932.schemes_curves_eq_of_scheme_lem_1166 T Y q h)).trans (List.length_map _)

end SchemesCurvesNs932

def schemeDef_28 (T : SchemesCurvesNs932.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) :
    Fin T.boundary.length → Fin (T.schemeDef_92 Y k' q h).boundary.length :=
  Fin.cast (SchemesCurvesNs932.schemes_curves_eq_of_scheme_lem_336 T Y k' q h).symm

theorem schemes_curves_eq_of_scheme_lem_576 (T : SchemesCurvesNs932.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) (j : Fin T.boundary.length) :
    ((schemeDef_28 T Y k' q h j : Fin (T.schemeDef_92 Y k' q h).boundary.length) : ℕ)
      = (j : ℕ) := rfl

def schemeDef_286 (T : SchemesCurvesNs932.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    Fin T.boundary.length → Fin (T.schemeDef_36 Y q h).boundary.length :=
  Fin.cast (SchemesCurvesNs932.schemes_curves_eq_of_scheme_lem_84 T Y q h).symm

theorem schemes_curves_eq_of_scheme_lem_1128 (T : SchemesCurvesNs932.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) (j : Fin T.boundary.length) :
    ((schemeDef_286 T Y q h j : Fin (T.schemeDef_36 Y q h).boundary.length) : ℕ)
      = (j : ℕ) := rfl

def SchemesCurvesNs172 {Y : Scheme.{u}} (C S : Set ↥Y) : Prop :=
  IsIrreducible C ∧ C ⊆ S ∧ ∀ C' : Set ↥Y, IsIrreducible C' → C ⊆ C' → C' ⊆ S → C' = C

theorem supp_iff_of_ideal_scheme_lem_4 {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (J : Finset (Fin L.length)) (C : Set ↥Y) :
    C ∈ mvpoly_poly_ideal_eq_lem_2 L J ↔ SchemesCurvesNs172 C ↑(idealIdealDef_14 L J).support :=
  Iff.rfl

abbrev idealIdealSchemeDef_14 {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) : List X'.IdealSheafData :=
  L.map (idealIdealSchemeDef_4 π Z) ++ [idealIdealSchemeDef_24 π Z]

theorem schemes_curves_eq_of_ideal_scheme_lem_20 {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) :
    (idealIdealSchemeDef_14 π Z L).length = L.length + 1 := by
  simp [idealIdealSchemeDef_14]

def idealSchemeDef_20 {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) (j : Fin L.length) :
    Fin (idealIdealSchemeDef_14 π Z L).length :=
  Fin.cast (schemes_curves_eq_of_ideal_scheme_lem_20 π Z L).symm j.castSucc

theorem schemes_curves_eq_of_ideal_scheme_lem_364 {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) (j : Fin L.length) :
    ((idealSchemeDef_20 π Z L j : Fin (idealIdealSchemeDef_14 π Z L).length) : ℕ) = (j : ℕ) := rfl

def idealSchemeDef_76 {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) : Fin (idealIdealSchemeDef_14 π Z L).length :=
  Fin.cast (schemes_curves_eq_of_ideal_scheme_lem_20 π Z L).symm (Fin.last L.length)

theorem schemes_curves_eq_of_ideal_scheme_lem_594 {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) :
    ((idealSchemeDef_76 π Z L : Fin (idealIdealSchemeDef_14 π Z L).length) : ℕ) = L.length := rfl

def idealSchemeDef_16 {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData)
    (J' : Finset (Fin (idealIdealSchemeDef_14 π Z L).length)) : Finset (Fin L.length) :=
  Finset.univ.filter fun j => idealSchemeDef_20 π Z L j ∈ J'

theorem schemes_curves_iff_of_ideal_scheme_lem_6 {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData)
    (J' : Finset (Fin (idealIdealSchemeDef_14 π Z L).length)) (j : Fin L.length) :
    j ∈ idealSchemeDef_16 π Z L J' ↔ idealSchemeDef_20 π Z L j ∈ J' := by
  simp [idealSchemeDef_16]

def idealSchemeDef_34 {Y : Scheme.{u}} (L : List Y.IdealSheafData) (J : Finset (Fin L.length))
    (𝒞 : Set (Set ↥Y)) (complex_analytic_eq_lem_858 : IsOpen (⇑(idealIdealDef_14 L J).subschemeι ⁻¹' ⋃₀ 𝒞)) :
    (idealIdealDef_14 L J).subscheme.Opens :=
  ⟨⇑(idealIdealDef_14 L J).subschemeι ⁻¹' ⋃₀ 𝒞, complex_analytic_eq_lem_858⟩

def idealIdealSchemeDef_28 {Y : Scheme.{u}} (L : List Y.IdealSheafData) (J : Finset (Fin L.length))
    (𝒞 : Set (Set ↥Y)) (complex_analytic_eq_lem_858 : IsOpen (⇑(idealIdealDef_14 L J).subschemeι ⁻¹' ⋃₀ 𝒞)) :
    Y.IdealSheafData :=
  Scheme.Hom.ker ((idealSchemeDef_34 L J 𝒞 complex_analytic_eq_lem_858).ι ≫ (idealIdealDef_14 L J).subschemeι)

theorem scheme_eq_of_ideal_lem_40 {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (J : Finset (Fin L.length)) (𝒞 : Set (Set ↥Y))
    (complex_analytic_eq_lem_858 : IsOpen (⇑(idealIdealDef_14 L J).subschemeι ⁻¹' ⋃₀ 𝒞)) :
    idealIdealSchemeDef_28 L J 𝒞 complex_analytic_eq_lem_858 =
      Scheme.Hom.ker ((idealSchemeDef_34 L J 𝒞 complex_analytic_eq_lem_858).ι ≫ (idealIdealDef_14 L J).subschemeι) := rfl

structure SchemesCurvesNs584 : Prop where
  prop_fld_992 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
    ∀ J : Finset (Fin T.boundary.length),
      (mvpoly_poly_ideal_eq_lem_2 T.boundary J).Nonempty → J.card < schemeSchemeDef_8 T.scheme
  schemes_curves_prop_of_scheme_lem_244 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
    ∀ (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
      (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g],
      (T.schemeDef_92 Y k' q g).CoreArithmeticModelNs →
      ∀ (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme)),
        𝒞 ⊆ mvpoly_poly_ideal_eq_lem_2 T.boundary J →
        ∀ complex_analytic_eq_lem_858 : IsOpen (⇑(idealIdealDef_14 T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞),
          ∃ h_step_hyp_44972 : IsOpen (⇑(idealIdealDef_14 (T.schemeDef_92 Y k' q g).boundary
                  (J.image (schemeDef_28 T Y k' q g))).subschemeι ⁻¹'
                ⋃₀ {C' : Set ↥Y | C' ∈ mvpoly_poly_ideal_eq_lem_2 (T.schemeDef_92 Y k' q g).boundary
                    (J.image (schemeDef_28 T Y k' q g)) ∧
                  ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C}),
            (idealIdealSchemeDef_28 T.boundary J 𝒞 complex_analytic_eq_lem_858).comap g =
              idealIdealSchemeDef_28 (T.schemeDef_92 Y k' q g).boundary
                (J.image (schemeDef_28 T Y k' q g))
                {C' : Set ↥Y | C' ∈ mvpoly_poly_ideal_eq_lem_2 (T.schemeDef_92 Y k' q g).boundary
                    (J.image (schemeDef_28 T Y k' q g)) ∧
                  ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C} h_step_hyp_44972
  schemes_curves_subset_lem_8 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
    ∀ (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme)),
      𝒞 ⊆ mvpoly_poly_ideal_eq_lem_2 T.boundary J →
      ∀ complex_analytic_eq_lem_858 : IsOpen (⇑(idealIdealDef_14 T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞),
        AlgebraicGeometry.Smooth ((idealIdealSchemeDef_28 T.boundary J 𝒞 complex_analytic_eq_lem_858).subschemeι ≫ T.schemesCurvesDef_52)
  schemes_curves_subset_lem : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
    ∀ (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme)),
      𝒞 ⊆ mvpoly_poly_ideal_eq_lem_2 T.boundary J →
      ∀ complex_analytic_eq_lem_858 : IsOpen (⇑(idealIdealDef_14 T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞),
        SchemesCurvesBaseNs2 T.schemesCurvesDef_52 (idealIdealSchemeDef_28 T.boundary J 𝒞 complex_analytic_eq_lem_858) T.boundary
  prop_fld_746 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
    ∀ (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme)),
      𝒞 ⊆ mvpoly_poly_ideal_eq_lem_2 T.boundary J →
      ∀ complex_analytic_eq_lem_858 : IsOpen (⇑(idealIdealDef_14 T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞),
        (↑(idealIdealSchemeDef_28 T.boundary J 𝒞 complex_analytic_eq_lem_858).support : Set ↥T.scheme) = ⋃₀ 𝒞
  val_fld_3872 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
    ∀ Z : T.scheme.IdealSheafData,
      AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.schemesCurvesDef_52) →
      SchemesCurvesBaseNs2 T.schemesCurvesDef_52 Z T.boundary →
      ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), SchemesCurvesNs742 π Z →
      ∀ D ∈ T.boundary, ∀ x' : ↥X',
        ∃ (U' : X'.Opens) (ε : ℕ), x' ∈ U' ∧ (ε = 0 ∨ ε = 1) ∧
          (ε = 1 ↔ ∃ V : T.scheme.Opens, π x' ∈ V ∧
            ((↑Z.support : Set ↥T.scheme) ∩ (V : Set ↥T.scheme)) ⊆ (↑D.support : Set ↥T.scheme)) ∧
          (D.comap π).comap U'.ι =
            (idealIdealSchemeDef_4 π Z D).comap U'.ι * ((idealIdealSchemeDef_24 π Z).comap U'.ι) ^ ε
  schemes_curves_exists_of_scheme_lem_30 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
    ∀ (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
      (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g],
      (T.schemeDef_92 Y k' q g).CoreArithmeticModelNs →
      ∀ (J : Finset (Fin T.boundary.length)) (C' : Set ↥Y),
        C' ∈ mvpoly_poly_ideal_eq_lem_2 (T.schemeDef_92 Y k' q g).boundary
            (J.image (schemeDef_28 T Y k' q g)) →
        ∃ C ∈ mvpoly_poly_ideal_eq_lem_2 T.boundary J,
          Set.MapsTo (⇑g) C' C ∧
            ∀ (val_fld_48 : ↥Y) (ξ : ↥T.scheme), IsGenericPoint val_fld_48 C' → IsGenericPoint ξ C → g val_fld_48 = ξ
  schemes_curves_exists_of_scheme_lem_32 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
    ∀ (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
      (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g],
      (T.schemeDef_92 Y k' q g).CoreArithmeticModelNs →
      ∀ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
        C ∈ mvpoly_poly_ideal_eq_lem_2 T.boundary J →
        ∀ y : ↥Y, g y ∈ C →
          ∃ C' ∈ mvpoly_poly_ideal_eq_lem_2 (T.schemeDef_92 Y k' q g).boundary
              (J.image (schemeDef_28 T Y k' q g)),
            y ∈ C' ∧
              ∀ (val_fld_48 : ↥Y) (ξ : ↥T.scheme), IsGenericPoint val_fld_48 C' → IsGenericPoint ξ C → g val_fld_48 = ξ
  prop_fld_938 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h],
      h ≫ T.schemesCurvesDef_52 = q →
      (T.schemeDef_36 Y q h).CoreArithmeticModelNs →
      ∀ (J : Finset (Fin T.boundary.length)) (C' : Set ↥Y),
        C' ∈ mvpoly_poly_ideal_eq_lem_2 (T.schemeDef_36 Y q h).boundary
            (J.image (schemeDef_286 T Y q h)) →
        ∃ C ∈ mvpoly_poly_ideal_eq_lem_2 T.boundary J,
          Set.MapsTo (⇑h) C' C ∧
            ∀ (val_fld_48 : ↥Y) (ξ : ↥T.scheme), IsGenericPoint val_fld_48 C' → IsGenericPoint ξ C → h val_fld_48 = ξ
  prop_fld_848 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h],
      h ≫ T.schemesCurvesDef_52 = q →
      (T.schemeDef_36 Y q h).CoreArithmeticModelNs →
      ∀ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
        C ∈ mvpoly_poly_ideal_eq_lem_2 T.boundary J →
        ∀ y : ↥Y, h y ∈ C →
          ∃ C' ∈ mvpoly_poly_ideal_eq_lem_2 (T.schemeDef_36 Y q h).boundary
              (J.image (schemeDef_286 T Y q h)),
            y ∈ C' ∧
              ∀ (val_fld_48 : ↥Y) (ξ : ↥T.scheme), IsGenericPoint val_fld_48 C' → IsGenericPoint ξ C → h val_fld_48 = ξ
  disjoint_ne_lem : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
    ∀ J : Finset (Fin T.boundary.length),
      ∀ C ∈ mvpoly_poly_ideal_eq_lem_2 T.boundary J, ∀ C' ∈ mvpoly_poly_ideal_eq_lem_2 T.boundary J, C ≠ C' → Disjoint C C'
  schemes_curves_finite_lem_22 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
    ∀ J : Finset (Fin T.boundary.length), (mvpoly_poly_ideal_eq_lem_2 T.boundary J).Finite
  supp_iff_lem_26 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
    ∀ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
      C ∈ mvpoly_poly_ideal_eq_lem_2 T.boundary J →
      ∀ i : Fin T.boundary.length,
        (C ⊆ (↑(T.boundary.get i).support : Set ↥T.scheme) ↔ i ∈ J)
  val_fld_3338 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
    ∀ (J₀ : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme)),
      𝒞 ⊆ mvpoly_poly_ideal_eq_lem_2 T.boundary J₀ →
      ∀ complex_analytic_eq_lem_858 : IsOpen (⇑(idealIdealDef_14 T.boundary J₀).subschemeι ⁻¹' ⋃₀ 𝒞),
      ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme),
        SchemesCurvesNs742 π (idealIdealSchemeDef_28 T.boundary J₀ 𝒞 complex_analytic_eq_lem_858) →
        ∀ (J : Finset (Fin T.boundary.length)) (C' : Set ↥X'),
          C' ∈ mvpoly_poly_ideal_eq_lem_2
              (idealIdealSchemeDef_14 π (idealIdealSchemeDef_28 T.boundary J₀ 𝒞 complex_analytic_eq_lem_858) T.boundary)
              (J.image (idealSchemeDef_20 π (idealIdealSchemeDef_28 T.boundary J₀ 𝒞 complex_analytic_eq_lem_858) T.boundary)) →
          ∀ val_fld_48 : ↥X', IsGenericPoint val_fld_48 C' →
            val_fld_48 ∉ (idealIdealSchemeDef_24 π (idealIdealSchemeDef_28 T.boundary J₀ 𝒞 complex_analytic_eq_lem_858)).support ∧
              ∃ C ∈ mvpoly_poly_ideal_eq_lem_2 T.boundary J, C ∉ 𝒞 ∧
                C' = closure ((⇑π ⁻¹' C) \
                    (↑(idealIdealSchemeDef_24 π (idealIdealSchemeDef_28 T.boundary J₀ 𝒞 complex_analytic_eq_lem_858)).support :
                      Set ↥X')) ∧
                  ∀ ξ : ↥T.scheme, IsGenericPoint ξ C → π val_fld_48 = ξ
  prop_fld_70 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
    ∀ (s : T.ArtinGaloisNs56) (i : ℕ), i ≤ s.toSchemesCurvesNs174.length →
      schemeSchemeDef_8 (s.toSchemesCurvesNs174.IsAbsEqPred4 i) ≤ T.dim
  schemes_curves_prop_lem_1528 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
    ∀ J : Finset (Fin T.boundary.length),
      AlgebraicGeometry.Smooth ((idealIdealDef_14 T.boundary J).subschemeι ≫ T.schemesCurvesDef_52)
  prop_fld_2056 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
    ∀ (s : T.ArtinGaloisNs56) (i : ℕ), i ≤ s.toSchemesCurvesNs174.length → (T.artinGaloisDef_40 s i).CoreArithmeticModelNs
  prop_fld_1904 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
    ∀ I : T.scheme.IdealSheafData, SchemesCurvesNs420 I →
      ∃ B : ℕ, ∀ x : ↥T.scheme, idealIdealDef_62 I x ≤ (B : ℕ∞)
  prop_fld_1662 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
    ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (Z : T.scheme.IdealSheafData), SchemesCurvesNs742 π Z →
      ∀ x' : ↥X', x' ∉ (idealIdealSchemeDef_24 π Z).support →
        ∀ A : T.scheme.IdealSheafData, idealIdealDef_62 (A.comap π) x' = idealIdealDef_62 A (π x')
  supp_mem_lem_74 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
    ∀ D ∈ T.boundary, ∀ x : ↥T.scheme, x ∈ D.support → idealIdealDef_62 D x = 1
  prop_fld_602 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
    ∀ (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme)),
      𝒞 ⊆ mvpoly_poly_ideal_eq_lem_2 T.boundary J →
      IsOpen (⇑(idealIdealDef_14 T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)
  prop_fld_1714 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
    ∀ E' : List T.scheme.IdealSheafData, SchemesCurvesNs932.SchemesCurvesNs256 T.boundary E' →
      (T.idealDef_138 E').CoreArithmeticModelNs

end SchemesCurvesNs936

end
