import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq184
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPolyIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEq76
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme52
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeScheme48
import Reductions.SchemesCurves.SchemesCurvesNs936GeometrySchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealIff
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLtPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart10
import Reductions.SchemesCurves.SchemesCurvesNs936Surj26
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct34
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme66
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart7
import Reductions.SchemesCurves.SchemesCurvesNs936AppendIdealIdealLe
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs680

private theorem schemes_curves_prop_of_scheme_lem_102
    {P' X' Y' Z' : Scheme.{u}} {p₁ : P' ⟶ X'} {p₂ : P' ⟶ Y'} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
    (hsq : IsPullback p₁ p₂ f' g') (hg : IsOpenImmersion g') : IsOpenImmersion p₁ :=
  MorphismProperty.of_isPullback hsq.flip hg

theorem schemes_curves_prop_of_scheme_lem_386 {P X Y Z : Scheme.{u}}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (hsq : IsPullback fst snd f g)
    (hg : SchemesCurvesNs308.SchemesCurvesNs964 g) :
    SchemesCurvesNs308.SchemesCurvesNs964 fst := by
  intro x
  obtain ⟨U, hxU, hU⟩ := hg (snd.base x)
  refine ⟨_, ?_, schemes_curves_prop_of_scheme_lem_102
    ((isPullback_morphismRestrict snd U).flip.paste_horiz hsq) hU⟩
  exact hxU

abbrev schemeDef_260 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs)
    (i : (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).idx) : Scheme.{u} :=
  (((SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).val_fld_1310 i : T.scheme.Opens) : Scheme.{u})

abbrev schemesCurvesDef_348 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs)
    (i : (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).idx) :
    schemeDef_260 T core_arithmetic_eq_lem_15176 i ⟶ (SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).scheme :=
  Sigma.ι (fun j : (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).idx =>
    (((SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).val_fld_1310 j : T.scheme.Opens) : Scheme.{u})) i

theorem schemes_curves_prop_lem_1006 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs)
    (i : (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).idx) :
    IsOpenImmersion (schemesCurvesDef_348 T core_arithmetic_eq_lem_15176 i) := by
  have h : IsOpenImmersion (Sigma.ι (fun j : (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).idx =>
      (((SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).val_fld_1310 j : T.scheme.Opens) : Scheme.{u})) i) :=
    inferInstance
  exact h

instance h_step_hyp_4480 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs)
    (i : (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).idx) :
    IsOpenImmersion (schemesCurvesDef_348 T core_arithmetic_eq_lem_15176 i) :=
  schemes_curves_prop_lem_1006 T core_arithmetic_eq_lem_15176 i

abbrev schemesCurvesDef_104 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs)
    (i : (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).idx) :
    (SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).scheme.Opens :=
  (schemesCurvesDef_348 T core_arithmetic_eq_lem_15176 i).opensRange

abbrev schemeDef_154 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs)
    (i : (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).idx) : Scheme.{u} :=
  ((schemesCurvesDef_104 T core_arithmetic_eq_lem_15176 i : (SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).scheme.Opens) : Scheme.{u})

theorem schemes_curves_eq_lem_3976 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs)
    (i : (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).idx) :
    Set.range (schemesCurvesDef_348 T core_arithmetic_eq_lem_15176 i).base = Set.range (schemesCurvesDef_104 T core_arithmetic_eq_lem_15176 i).ι.base :=
  ((schemesCurvesDef_104 T core_arithmetic_eq_lem_15176 i).range_ι).symm

def schemesCurvesDef_88 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs)
    (i : (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).idx) :
    schemeDef_260 T core_arithmetic_eq_lem_15176 i ≅ schemeDef_154 T core_arithmetic_eq_lem_15176 i :=
  IsOpenImmersion.isoOfRangeEq (schemesCurvesDef_348 T core_arithmetic_eq_lem_15176 i) (schemesCurvesDef_104 T core_arithmetic_eq_lem_15176 i).ι (schemes_curves_eq_lem_3976 T core_arithmetic_eq_lem_15176 i)

theorem schemes_curves_eq_lem_1016 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs)
    (i : (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).idx) :
    (schemesCurvesDef_88 T core_arithmetic_eq_lem_15176 i).hom ≫ (schemesCurvesDef_104 T core_arithmetic_eq_lem_15176 i).ι = schemesCurvesDef_348 T core_arithmetic_eq_lem_15176 i :=
  IsOpenImmersion.lift_fac (schemesCurvesDef_104 T core_arithmetic_eq_lem_15176 i).ι (schemesCurvesDef_348 T core_arithmetic_eq_lem_15176 i)
    (le_of_eq (schemes_curves_eq_lem_3976 T core_arithmetic_eq_lem_15176 i))

theorem schemes_curves_mem_lem_34 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs)
    (x : ↥(SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).scheme) :
    ∃ i : (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).idx, x ∈ schemesCurvesDef_104 T core_arithmetic_eq_lem_15176 i := by
  obtain ⟨⟨i, y⟩, hy⟩ := (AlgebraicGeometry.sigmaMk
    (fun j : (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).idx =>
      (((SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).val_fld_1310 j : T.scheme.Opens) : Scheme.{u}))).surjective x
  refine ⟨i, ?_⟩
  show x ∈ Set.range (Sigma.ι (fun j : (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).idx =>
    (((SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).val_fld_1310 j : T.scheme.Opens) : Scheme.{u})) i).base
  refine ⟨y, ?_⟩
  rw [← hy]
  simp

private theorem schemes_curves_eq_lem_2018 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs)
    (i : (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).idx) :
    (schemesCurvesDef_88 T core_arithmetic_eq_lem_15176 i).inv ≫ schemesCurvesDef_348 T core_arithmetic_eq_lem_15176 i = (schemesCurvesDef_104 T core_arithmetic_eq_lem_15176 i).ι := by
  apply AlgebraicGeometry.IsOpenImmersion.lift_fac

private theorem schemes_curves_eq_lem_2224 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs)
    (i : (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).idx) :
    schemesCurvesDef_348 T core_arithmetic_eq_lem_15176 i ≫ SchemesCurvesNs504.schemesCurvesDef_756 T core_arithmetic_eq_lem_15176 =
      ((SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).val_fld_1310 i).ι := by
  rw [SchemesCurvesNs504.schemes_curves_eq_lem_2752]
  exact scheme_eq_lem_96 T.scheme (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).val_fld_1310 i

theorem schemes_curves_eq_lem_3512 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs)
    (i : (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).idx) :
    (schemesCurvesDef_104 T core_arithmetic_eq_lem_15176 i).ι ≫ SchemesCurvesNs504.schemesCurvesDef_756 T core_arithmetic_eq_lem_15176 =
      (schemesCurvesDef_88 T core_arithmetic_eq_lem_15176 i).inv ≫ ((SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).val_fld_1310 i).ι := by
  have h := schemes_curves_eq_lem_2018 T core_arithmetic_eq_lem_15176 i
  calc (schemesCurvesDef_104 T core_arithmetic_eq_lem_15176 i).ι ≫ SchemesCurvesNs504.schemesCurvesDef_756 T core_arithmetic_eq_lem_15176
      = ((schemesCurvesDef_88 T core_arithmetic_eq_lem_15176 i).inv ≫ schemesCurvesDef_348 T core_arithmetic_eq_lem_15176 i) ≫ SchemesCurvesNs504.schemesCurvesDef_756 T core_arithmetic_eq_lem_15176 := by rw [h]
    _ = (schemesCurvesDef_88 T core_arithmetic_eq_lem_15176 i).inv ≫ (schemesCurvesDef_348 T core_arithmetic_eq_lem_15176 i ≫ SchemesCurvesNs504.schemesCurvesDef_756 T core_arithmetic_eq_lem_15176) :=
        Category.assoc _ _ _
    _ = (schemesCurvesDef_88 T core_arithmetic_eq_lem_15176 i).inv ≫ ((SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).val_fld_1310 i).ι := by
        rw [schemes_curves_eq_lem_2224 T core_arithmetic_eq_lem_15176 i]

theorem schemes_curves_eq_of_ideal_lem_102 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs)
    (i : (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).idx)
    (J : (SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).scheme.IdealSheafData) :
    idealSchemeIdealDef_4 J (schemesCurvesDef_104 T core_arithmetic_eq_lem_15176 i) = (J.comap (schemesCurvesDef_348 T core_arithmetic_eq_lem_15176 i)).comap (schemesCurvesDef_88 T core_arithmetic_eq_lem_15176 i).inv := by
  simp only [schemes_curves_eq_of_ideal_scheme_lem_962, ← schemes_curves_eq_lem_2018 T core_arithmetic_eq_lem_15176 i,
    Scheme.IdealSheafData.comap_comp]

theorem schemes_curves_prop_lem_316 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs) :
    SchemesCurvesNs308.SchemesCurvesNs964 (SchemesCurvesNs504.schemesCurvesDef_756 T core_arithmetic_eq_lem_15176) := by
  intro x
  obtain ⟨i, hxi⟩ := schemes_curves_mem_lem_34 T core_arithmetic_eq_lem_15176 x
  have hψ : IsOpenImmersion ((schemesCurvesDef_104 T core_arithmetic_eq_lem_15176 i).ι ≫ SchemesCurvesNs504.schemesCurvesDef_756 T core_arithmetic_eq_lem_15176) := by
    rw [schemes_curves_eq_lem_3512 T core_arithmetic_eq_lem_15176 i]
    infer_instance
  refine ⟨schemesCurvesDef_104 T core_arithmetic_eq_lem_15176 i, hxi, ?_⟩
  exact hψ

private theorem schemes_curves_eq_lem_3714 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs)
    (i : (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).idx) {n : ℕ}
    (c : SchemesCurvesNs632 T.schemesCurvesDef_52 ((SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).val_fld_1310 i) n) :
    ((schemesCurvesDef_88 T core_arithmetic_eq_lem_15176 i).inv ≫ c.map) ≫ schemesCurvesDef_378 T.base n =
      (schemesCurvesDef_104 T core_arithmetic_eq_lem_15176 i).ι ≫ (SchemesCurvesNs504.schemesCurvesDef_756 T core_arithmetic_eq_lem_15176 ≫ T.schemesCurvesDef_52) := by
  have h1 : c.map ≫ schemesCurvesDef_378 T.base n =
      ((SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).val_fld_1310 i).ι ≫ T.schemesCurvesDef_52 := c.val_fld_5964
  have h2 := schemes_curves_eq_lem_3512 T core_arithmetic_eq_lem_15176 i
  calc ((schemesCurvesDef_88 T core_arithmetic_eq_lem_15176 i).inv ≫ c.map) ≫ schemesCurvesDef_378 T.base n
      = (schemesCurvesDef_88 T core_arithmetic_eq_lem_15176 i).inv ≫ (c.map ≫ schemesCurvesDef_378 T.base n) := Category.assoc _ _ _
    _ = (schemesCurvesDef_88 T core_arithmetic_eq_lem_15176 i).inv ≫ (((SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).val_fld_1310 i).ι ≫ T.schemesCurvesDef_52) := by
        rw [h1]
    _ = ((schemesCurvesDef_88 T core_arithmetic_eq_lem_15176 i).inv ≫ ((SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).val_fld_1310 i).ι) ≫ T.schemesCurvesDef_52 :=
        (Category.assoc _ _ _).symm
    _ = ((schemesCurvesDef_104 T core_arithmetic_eq_lem_15176 i).ι ≫ SchemesCurvesNs504.schemesCurvesDef_756 T core_arithmetic_eq_lem_15176) ≫ T.schemesCurvesDef_52 := by rw [h2]
    _ = (schemesCurvesDef_104 T core_arithmetic_eq_lem_15176 i).ι ≫ (SchemesCurvesNs504.schemesCurvesDef_756 T core_arithmetic_eq_lem_15176 ≫ T.schemesCurvesDef_52) :=
        Category.assoc _ _ _

private theorem schemes_curves_prop_lem_868 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs)
    (i : (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).idx) {n : ℕ}
    (c : SchemesCurvesNs632 T.schemesCurvesDef_52 ((SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).val_fld_1310 i) n) :
    AlgebraicGeometry.Etale ((schemesCurvesDef_88 T core_arithmetic_eq_lem_15176 i).inv ≫ c.map) := by
  have : AlgebraicGeometry.Etale c.map := c.val_fld_5402
  have : IsIso (schemesCurvesDef_88 T core_arithmetic_eq_lem_15176 i).inv := inferInstance
  have : IsOpenImmersion (schemesCurvesDef_88 T core_arithmetic_eq_lem_15176 i).inv := inferInstance
  have : AlgebraicGeometry.Etale (schemesCurvesDef_88 T core_arithmetic_eq_lem_15176 i).inv := inferInstance
  infer_instance

def schemesCurvesDef_572 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs)
    (i : (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).idx) {n : ℕ}
    (c : SchemesCurvesNs632 T.schemesCurvesDef_52 ((SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).val_fld_1310 i) n) :
    SchemesCurvesNs632 (SchemesCurvesNs504.schemesCurvesDef_756 T core_arithmetic_eq_lem_15176 ≫ T.schemesCurvesDef_52) (schemesCurvesDef_104 T core_arithmetic_eq_lem_15176 i) n where
  map := (schemesCurvesDef_88 T core_arithmetic_eq_lem_15176 i).inv ≫ c.map
  val_fld_5964 := schemes_curves_eq_lem_3714 T core_arithmetic_eq_lem_15176 i c
  val_fld_5402 := schemes_curves_prop_lem_868 T core_arithmetic_eq_lem_15176 i c

theorem schemes_curves_eq_lem_1596 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs)
    (i : (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).idx) {n : ℕ}
    (c : SchemesCurvesNs632 T.schemesCurvesDef_52 ((SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).val_fld_1310 i) n)
    (S : Finset (Fin n)) :
    (schemesCurvesDef_572 T core_arithmetic_eq_lem_15176 i c).mvpolyPolyIdealDef_54 S = (c.mvpolyPolyIdealDef_54 S).comap (schemesCurvesDef_88 T core_arithmetic_eq_lem_15176 i).inv := by
  have key : (idealDef_246 T.base n S).comap ((schemesCurvesDef_88 T core_arithmetic_eq_lem_15176 i).inv ≫ c.map)
      = ((idealDef_246 T.base n S).comap c.map).comap (schemesCurvesDef_88 T core_arithmetic_eq_lem_15176 i).inv := by
    rw [Scheme.IdealSheafData.comap_comp]
  have h1 : (schemesCurvesDef_572 T core_arithmetic_eq_lem_15176 i c).mvpolyPolyIdealDef_54 S
      = (idealDef_246 T.base n S).comap ((schemesCurvesDef_88 T core_arithmetic_eq_lem_15176 i).inv ≫ c.map) :=
    SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_210 (schemesCurvesDef_572 T core_arithmetic_eq_lem_15176 i c) S
  have h2 : (c.mvpolyPolyIdealDef_54 S).comap (schemesCurvesDef_88 T core_arithmetic_eq_lem_15176 i).inv
      = ((idealDef_246 T.base n S).comap c.map).comap (schemesCurvesDef_88 T core_arithmetic_eq_lem_15176 i).inv :=
    congrArg (fun J => J.comap (schemesCurvesDef_88 T core_arithmetic_eq_lem_15176 i).inv) (SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_210 c S)
  exact h1.trans (key.trans h2.symm)

private theorem schemes_curves_prop_of_scheme_lem_202 {X : Scheme.{u}} {R : CommRingCat.{u}}
    (f : X ⟶ Spec R) (hf : AlgebraicGeometry.QuasiCompact f) : CompactSpace ↥X := by
  have := hf
  exact QuasiCompact.compactSpace_of_compactSpace f

private theorem ideal_disjoint_scheme_exists_lem (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs)
    [AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52]
    (h : ∀ x : ↥T.scheme,
      idealIdealDef_62 (SchemesCurvesNs504.IsIdealIdealLePred T core_arithmetic_eq_lem_15176) x ≤ ((SchemesCurvesNs504.schemesCurvesDef_746 T : ℕ) : ℕ∞))
    (x : ↥T.scheme) :
    ∃ (V : T.scheme.Opens) (J : (V : Scheme.{u}).IdealSheafData),
      x ∈ V ∧ AlgebraicGeometry.IsAffineOpen V ∧
        ((Disjoint (IsIdealAbsIdealIffPred2 (SchemesCurvesNs504.IsIdealIdealLePred T core_arithmetic_eq_lem_15176) (SchemesCurvesNs504.schemesCurvesDef_746 T))
              (V : Set ↥T.scheme) ∧ J = ⊤) ∨
          ∃ (n : ℕ) (c : SchemesCurvesNs632 T.schemesCurvesDef_52 V n) (j : Fin n),
            J = c.mvpolyPolyIdealDef_54 {j} ∧
              SchemesCurvesNs346.IsIdealSchemePropPred16 T.base T.schemesCurvesDef_52
                (SchemesCurvesNs504.IsIdealIdealLePred T core_arithmetic_eq_lem_15176) (SchemesCurvesNs504.schemesCurvesDef_746 T) c j) := by
  classical
  have := core_arithmetic_eq_lem_15176.charZero
  have := core_arithmetic_eq_lem_15176.smooth
  have hm : 1 ≤ SchemesCurvesNs504.schemesCurvesDef_746 T := abs_le_lem_1602 T.mult
  by_cases hx : x ∈ IsIdealAbsIdealIffPred2 (SchemesCurvesNs504.IsIdealIdealLePred T core_arithmetic_eq_lem_15176) (SchemesCurvesNs504.schemesCurvesDef_746 T)
  · have h_step_hyp_30152 : idealIdealDef_62 (SchemesCurvesNs504.IsIdealIdealLePred T core_arithmetic_eq_lem_15176) x
        = ((SchemesCurvesNs504.schemesCurvesDef_746 T : ℕ) : ℕ∞) :=
      le_antisymm (h x) ((schemes_curves_iff_of_ideal_lem_38 _ _ _).1 hx)
    obtain ⟨V, h_step_hyp_28078, hxV, n, c, j, matrix_eq_lem_588, -⟩ :=
      ideal_exists_lem_42 T.base T.schemesCurvesDef_52 (SchemesCurvesNs504.IsIdealIdealLePred T core_arithmetic_eq_lem_15176) hm x h_step_hyp_30152
    exact ⟨V, c.mvpolyPolyIdealDef_54 {j}, hxV, h_step_hyp_28078, Or.inr ⟨n, c, j, rfl, matrix_eq_lem_588⟩⟩
  · have polynomial_rings_eq_lem_148 : IsClosed
        (IsIdealAbsIdealIffPred2 (SchemesCurvesNs504.IsIdealIdealLePred T core_arithmetic_eq_lem_15176) (SchemesCurvesNs504.schemesCurvesDef_746 T)) :=
      closed_prop_of_ideal_scheme_lem T.base T.schemesCurvesDef_52 _ _
    obtain ⟨V, n, hxV, hVW, h_step_hyp_28078, -⟩ :=
      schemes_curves_exists_of_scheme_lem_24 T.schemesCurvesDef_52 x
        ⟨(IsIdealAbsIdealIffPred2 (SchemesCurvesNs504.IsIdealIdealLePred T core_arithmetic_eq_lem_15176) (SchemesCurvesNs504.schemesCurvesDef_746 T))ᶜ,
          polynomial_rings_eq_lem_148.isOpen_compl⟩ hx
    refine ⟨V, ⊤, hxV, h_step_hyp_28078, Or.inl ⟨?_, rfl⟩⟩
    refine Set.disjoint_left.2 ?_
    intro y hyS hyV
    exact (hVW hyV) hyS

theorem schemes_curves_prop_lem_762 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs)
    (h : ∀ x : ↥T.scheme,
      idealIdealDef_62 (SchemesCurvesNs504.IsIdealIdealLePred T core_arithmetic_eq_lem_15176) x ≤ ((SchemesCurvesNs504.schemesCurvesDef_746 T : ℕ) : ℕ∞)) :
    ∃ D : SchemesCurvesNs346.SchemesCurvesNs352 T,
      SchemesCurvesNs346.IdealStruct76 T D core_arithmetic_eq_lem_15176.val_fld_6262 (SchemesCurvesNs504.IsIdealIdealLePred T core_arithmetic_eq_lem_15176)
        (SchemesCurvesNs504.schemesCurvesDef_746 T) := by
  classical
  have := core_arithmetic_eq_lem_15176.val_fld_6262
  have : CompactSpace ↥T.scheme := schemes_curves_prop_of_scheme_lem_202 T.schemesCurvesDef_52 core_arithmetic_eq_lem_15176.quasiCompact
  choose V J hxV h_step_hyp_28078 h_mem_hyp_1630 using ideal_disjoint_scheme_exists_lem T core_arithmetic_eq_lem_15176 h
  have hcover : (Set.univ : Set ↥T.scheme) ⊆
      ⋃ x : ↥T.scheme, ((V x : T.scheme.Opens) : Set ↥T.scheme) := by
    intro y _
    exact Set.mem_iUnion.2 ⟨y, hxV y⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : ↥T.scheme => ((V x : T.scheme.Opens) : Set ↥T.scheme))
    (fun x => (V x).isOpen) hcover
  refine ⟨{ idx := {y : ↥T.scheme // y ∈ t},
            val_fld_5396 := inferInstance,
            val_fld_1310 := fun i => V i.1,
            polyIdealDef := fun i => J i.1 }, ?_, ?_, ?_⟩
  · refine le_antisymm le_top ?_
    intro y _
    obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨i, hi⟩, hyi⟩
  · exact fun i => h_step_hyp_28078 i.1
  · exact fun i => h_mem_hyp_1630 i.1

def schemesCurvesDef_478 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs) : SchemesCurvesNs932.{u} where
  base := T.base
  scheme := T.scheme
  schemesCurvesDef_52 := T.schemesCurvesDef_52
  ideal := SchemesCurvesNs504.IsIdealIdealLePred T core_arithmetic_eq_lem_15176
  mult := SchemesCurvesNs504.schemesCurvesDef_746 T
  boundary := T.boundary

@[simp] theorem schemes_curves_eq_lem_916 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs) :
    (schemesCurvesDef_478 T core_arithmetic_eq_lem_15176).base = T.base := rfl

@[simp] theorem schemes_curves_eq_lem_3086 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs) :
    (schemesCurvesDef_478 T core_arithmetic_eq_lem_15176).scheme = T.scheme := rfl

@[simp] theorem schemes_curves_eq_lem_3664 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs) :
    (schemesCurvesDef_478 T core_arithmetic_eq_lem_15176).schemesCurvesDef_52 = T.schemesCurvesDef_52 := rfl

@[simp] theorem schemes_curves_eq_lem_2552 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs) :
    (schemesCurvesDef_478 T core_arithmetic_eq_lem_15176).ideal = SchemesCurvesNs504.IsIdealIdealLePred T core_arithmetic_eq_lem_15176 := rfl

@[simp] theorem schemes_curves_eq_lem_878 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs) :
    (schemesCurvesDef_478 T core_arithmetic_eq_lem_15176).mult = SchemesCurvesNs504.schemesCurvesDef_746 T := rfl

@[simp] theorem schemes_curves_eq_lem_3314 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs) :
    (schemesCurvesDef_478 T core_arithmetic_eq_lem_15176).boundary = T.boundary := rfl

theorem schemes_curves_prop_lem_542 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs)
    (hnz : SchemesCurvesNs420 (SchemesCurvesNs504.IsIdealIdealLePred T core_arithmetic_eq_lem_15176)) :
    (schemesCurvesDef_478 T core_arithmetic_eq_lem_15176).CoreArithmeticModelNs :=
  { charZero := core_arithmetic_eq_lem_15176.charZero
    val_fld_6262 := core_arithmetic_eq_lem_15176.val_fld_6262
    val_fld_2740 := hnz
    one_le_mult := abs_le_lem_1602 T.mult
    quasiCompact := core_arithmetic_eq_lem_15176.quasiCompact
    smooth := core_arithmetic_eq_lem_15176.smooth
    val_fld_1686 := core_arithmetic_eq_lem_15176.val_fld_1686 }

theorem schemes_curves_eq_lem_2778 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs) :
    SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176 =
      (schemesCurvesDef_478 T core_arithmetic_eq_lem_15176).schemeDef_36 (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).matrix_linear_eq_lem_60
        (SchemesCurvesNs504.schemesCurvesDef_756 T core_arithmetic_eq_lem_15176 ≫ T.schemesCurvesDef_52) (SchemesCurvesNs504.schemesCurvesDef_756 T core_arithmetic_eq_lem_15176) :=
  rfl

theorem schemes_curves_prop_lem_540 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs)
    (h_step_hyp_58940 : SchemesCurvesNs346.IdealStruct76 T (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176) core_arithmetic_eq_lem_15176.val_fld_6262
      (SchemesCurvesNs504.IsIdealIdealLePred T core_arithmetic_eq_lem_15176) (SchemesCurvesNs504.schemesCurvesDef_746 T)) :
    AlgebraicGeometry.IsAffine (SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).scheme :=
  schemes_curves_prop_of_scheme_lem_262 T.scheme (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).val_fld_1310 h_step_hyp_58940.prop_fld_2292

theorem schemes_curves_prop_lem_1134 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs)
    (h_step_hyp_58940 : SchemesCurvesNs346.IdealStruct76 T (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176) core_arithmetic_eq_lem_15176.val_fld_6262
      (SchemesCurvesNs504.IsIdealIdealLePred T core_arithmetic_eq_lem_15176) (SchemesCurvesNs504.schemesCurvesDef_746 T)) :
    AlgebraicGeometry.QuasiCompact (SchemesCurvesNs504.schemesCurvesDef_756 T core_arithmetic_eq_lem_15176 ≫ T.schemesCurvesDef_52) := by
  have : AlgebraicGeometry.IsAffine ((SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).matrix_linear_eq_lem_60) :=
    schemes_curves_prop_lem_540 T core_arithmetic_eq_lem_15176 h_step_hyp_58940
  have : AlgebraicGeometry.IsAffine (SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).scheme :=
    schemes_curves_prop_lem_540 T core_arithmetic_eq_lem_15176 h_step_hyp_58940
  have : Subsingleton ↥(AlgebraicGeometry.Spec (CommRingCat.of T.base)) := inferInstance
  constructor
  intro U h_closed_hyp_8 h_step_hyp_60268
  by_cases h_mem_hyp_2146 : U = ∅
  · subst h_mem_hyp_2146
    rw [Set.preimage_empty]
    exact isCompact_empty
  · have h_eq_hyp_734 : U = Set.univ := by
      obtain ⟨u, hu⟩ := Set.nonempty_iff_ne_empty.mpr h_mem_hyp_2146
      refine Set.eq_univ_of_forall fun z => ?_
      rwa [Subsingleton.elim z u]
    subst h_eq_hyp_734
    rw [Set.preimage_univ]
    exact isCompact_univ

theorem schemes_curves_prop_lem_782 (ci : SchemesCurvesNs934.SchemesCurvesNs278.{u}) (T : SchemesCurvesNs932.{u})
    (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs)
    (h_step_hyp_58940 : SchemesCurvesNs346.IdealStruct76 T (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176) core_arithmetic_eq_lem_15176.val_fld_6262
      (SchemesCurvesNs504.IsIdealIdealLePred T core_arithmetic_eq_lem_15176) (SchemesCurvesNs504.schemesCurvesDef_746 T))
    (hnz : SchemesCurvesNs420 (SchemesCurvesNs504.IsIdealIdealLePred T core_arithmetic_eq_lem_15176)) :
    (SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).CoreArithmeticModelNs := by
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth (SchemesCurvesNs504.schemesCurvesDef_756 T core_arithmetic_eq_lem_15176) :=
    SchemesCurvesNs504.schemes_curves_prop_lem_552 T core_arithmetic_eq_lem_15176
  have hqc : AlgebraicGeometry.QuasiCompact (SchemesCurvesNs504.schemesCurvesDef_756 T core_arithmetic_eq_lem_15176 ≫ T.schemesCurvesDef_52) :=
    schemes_curves_prop_lem_1134 T core_arithmetic_eq_lem_15176 h_step_hyp_58940
  have key :=
    @SchemesCurvesNs934.SchemesCurvesNs278.scheme_fld_14 ci (schemesCurvesDef_478 T core_arithmetic_eq_lem_15176)
      (schemes_curves_prop_lem_542 T core_arithmetic_eq_lem_15176 hnz) (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).matrix_linear_eq_lem_60
      (SchemesCurvesNs504.schemesCurvesDef_756 T core_arithmetic_eq_lem_15176 ≫ T.schemesCurvesDef_52) (SchemesCurvesNs504.schemesCurvesDef_756 T core_arithmetic_eq_lem_15176) polynomial_rings_eq_of_mvpoly_poly_lem_560 hqc rfl
  exact key

private theorem irred_prop_lem_28 {C : Type u} [TopologicalSpace C] (h : IsEmpty C) :
    IsEmpty (TopologicalSpace.IrreducibleCloseds C) :=
  ⟨fun Z => h.elim Z.2.1.choose⟩

private theorem schemes_curves_le_lem_166 {C B : Type u} [TopologicalSpace C]
    [TopologicalSpace B] (h : IsEmpty C) :
    topologicalKrullDim C ≤ topologicalKrullDim B := by
  have := irred_prop_lem_28 h
  show Order.krullDim (TopologicalSpace.IrreducibleCloseds C)
      ≤ Order.krullDim (TopologicalSpace.IrreducibleCloseds B)
  exact Order.krullDim_le_of_strictMono
    (fun Z : TopologicalSpace.IrreducibleCloseds C => isEmptyElim Z)
    (fun a _ _ => isEmptyElim a)

private theorem schemes_curves_ne_lem_54 {B : Type u} [TopologicalSpace B] (b : B) :
    topologicalKrullDim B ≠ ⊥ := by
  intro hb
  have hb' : Order.krullDim (TopologicalSpace.IrreducibleCloseds B) = ⊥ := hb
  have hE : IsEmpty (TopologicalSpace.IrreducibleCloseds B) := Order.krullDim_eq_bot_iff.mp hb'
  exact hE.elim ⟨closure {b}, isIrreducible_singleton.closure, isClosed_closure⟩

private theorem schemes_curves_le_of_scheme_lem_56 {P Q : Scheme.{u}} (f : P ⟶ Q)
    (h : IsOpenImmersion f) : topologicalKrullDim ↥P ≤ topologicalKrullDim ↥Q := by
  have := h
  exact f.isOpenEmbedding.isInducing.topologicalKrullDim_le

private theorem schemes_curves_le_lem_234 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs)
    (i : (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).idx) :
    topologicalKrullDim
        ↥(↑(schemesCurvesDef_104 T core_arithmetic_eq_lem_15176 i) : Set ↥(SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).scheme)
      ≤ topologicalKrullDim ↥T.scheme := by
  have hψ : IsOpenImmersion ((schemesCurvesDef_104 T core_arithmetic_eq_lem_15176 i).ι ≫ SchemesCurvesNs504.schemesCurvesDef_756 T core_arithmetic_eq_lem_15176) := by
    rw [schemes_curves_eq_lem_3512 T core_arithmetic_eq_lem_15176 i]
    infer_instance
  exact schemes_curves_le_of_scheme_lem_56
    ((schemesCurvesDef_104 T core_arithmetic_eq_lem_15176 i).ι ≫ SchemesCurvesNs504.schemesCurvesDef_756 T core_arithmetic_eq_lem_15176) hψ

theorem schemes_curves_le_lem_278 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs) :
    schemeSchemeDef_8 (SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).scheme ≤ T.dim := by
  have hd : topologicalKrullDim ↥T.scheme < ⊤ := core_arithmetic_eq_lem_15176.schemes_curves_lt_lem_116
  by_cases h_step_hyp_45116 : IsEmpty ↥T.scheme
  · have hce : IsEmpty ↥(SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).scheme :=
      ⟨fun x => h_step_hyp_45116.elim ((SchemesCurvesNs504.schemesCurvesDef_756 T core_arithmetic_eq_lem_15176).base x)⟩
    exact schemes_curves_le_of_scheme_lem_4 _ _
      (schemes_curves_le_lem_166 hce) hd
  · obtain ⟨y⟩ : Nonempty ↥T.scheme := not_isEmpty_iff.mp h_step_hyp_45116
    have hbot : topologicalKrullDim ↥T.scheme ≠ ⊥ := schemes_curves_ne_lem_54 y
    obtain ⟨m, hm⟩ := WithBot.ne_bot_iff_exists.mp hbot
    have h_ne_hyp_414 : m ≠ ⊤ := by
      rintro rfl
      rw [WithBot.coe_top] at hm
      rw [← hm] at hd
      exact lt_irrefl _ hd
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp h_ne_hyp_414
    have h_step_hyp_45606 : topologicalKrullDim ↥T.scheme = ((k : ℕ) : WithBot ℕ∞) := by
      rw [← hm, ← hk]
      norm_cast
    refine schemes_curves_le_of_scheme_lem_4 _ _ ?_ hd
    rw [h_step_hyp_45606]
    refine schemes_curves_le_lem_296
      (fun i : (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).idx =>
        (↑(schemesCurvesDef_104 T core_arithmetic_eq_lem_15176 i) : Set ↥(SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).scheme))
      (fun i => (schemesCurvesDef_104 T core_arithmetic_eq_lem_15176 i).isOpen) ?_ k ?_
    · refine Set.eq_univ_of_forall fun x => ?_
      obtain ⟨i, hi⟩ := schemes_curves_mem_lem_34 T core_arithmetic_eq_lem_15176 x
      exact Set.mem_iUnion.mpr ⟨i, hi⟩
    · intro i
      have h_step_hyp_22144 := schemes_curves_le_lem_234 T core_arithmetic_eq_lem_15176 i
      rw [h_step_hyp_45606] at h_step_hyp_22144
      exact h_step_hyp_22144

end SchemesCurvesNs680

end SchemesCurvesNs936

end
