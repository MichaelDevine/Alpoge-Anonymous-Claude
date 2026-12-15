import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

def absDef_482 : WithBot ℕ∞ → ℕ
  | ⊥ => 0
  | (n : ℕ∞) => n.toNat + 1

theorem schemes_curves_eq_zero_lem_94 : absDef_482 ⊥ = 0 := rfl

theorem scheme_eq_lem_170 (n : ℕ∞) : absDef_482 (n : WithBot ℕ∞) = n.toNat + 1 := rfl

def schemeSchemeDef_8 (X : Scheme.{u}) : ℕ := absDef_482 (topologicalKrullDim ↥X)

theorem scheme_le_lem_16 (X : Scheme.{u}) : schemeSchemeDef_8 X = absDef_482 (topologicalKrullDim ↥X) := rfl

theorem schemes_curves_le_of_scheme_lem_4 (X Y : Scheme.{u})
    (h : topologicalKrullDim ↥X ≤ topologicalKrullDim ↥Y)
    (hY : topologicalKrullDim ↥Y < ⊤) :
    schemeSchemeDef_8 X ≤ schemeSchemeDef_8 Y := by
  rcases eq_or_ne (topologicalKrullDim ↥X) ⊥ with hX | hX
  · simp [scheme_le_lem_16, hX, schemes_curves_eq_zero_lem_94]
  · obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp hX
    have h_step_hyp_36436 : topologicalKrullDim ↥Y ≠ ⊥ := by
      intro polynomial_rings_eq_lem_496
      rw [polynomial_rings_eq_lem_496, le_bot_iff] at h
      exact hX h
    obtain ⟨b, hb⟩ := WithBot.ne_bot_iff_exists.mp h_step_hyp_36436
    have hab : a ≤ b := by
      rw [← ha, ← hb] at h
      exact_mod_cast h
    have h_submodule_le_hyp_6 : b ≠ ⊤ := by
      intro hbt
      rw [← hb, hbt] at hY
      exact lt_irrefl _ hY
    have h_ne_hyp_422 : a ≠ ⊤ := by
      intro hat
      rw [hat, top_le_iff] at hab
      exact h_submodule_le_hyp_6 hab
    have hle : a.toNat ≤ b.toNat := by
      lift a to ℕ using h_ne_hyp_422
      lift b to ℕ using h_submodule_le_hyp_6
      simpa using hab
    rw [scheme_le_lem_16 X, scheme_le_lem_16 Y, ← ha, ← hb, scheme_eq_lem_170, scheme_eq_lem_170]
    omega

structure SchemesCurvesNs932 : Type (u + 1) where
  base : Type u
  [instField : Field base]
  scheme : Scheme.{u}
  schemesCurvesDef_52 : scheme ⟶ Spec (CommRingCat.of base)
  ideal : scheme.IdealSheafData
  mult : ℕ
  boundary : List scheme.IdealSheafData

attribute [instance] SchemesCurvesNs932.instField

theorem SchemesCurvesNs932.tendsto_abs_iff_lem {k : Type u} [h_step_hyp_15118 : Field k] (X : Scheme.{u}) (m : ℕ)
    {p p' : X ⟶ Spec (CommRingCat.of k)} {I I' : X.IdealSheafData}
    {E E' : List X.IdealSheafData} (hp : p = p') (hI : I = I') (hE : E = E') :
    @SchemesCurvesNs932.mk k h_step_hyp_15118 X p I m E = @SchemesCurvesNs932.mk k h_step_hyp_15118 X p' I' m E' := by
  subst hp
  subst hI
  subst hE
  rfl

abbrev SchemesCurvesNs932.dim (T : SchemesCurvesNs932.{u}) : ℕ := schemeSchemeDef_8 T.scheme

theorem SchemesCurvesNs932.mvpoly_poly_ideal_eq_lem (T : SchemesCurvesNs932.{u}) : T.dim = schemeSchemeDef_8 T.scheme := rfl

structure SchemesCurvesNs932.CoreArithmeticModelNs (T : SchemesCurvesNs932.{u}) : Prop where
  charZero : CharZero T.base
  val_fld_6262 : AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52
  val_fld_2740 : SchemesCurvesNs420 T.ideal
  one_le_mult : 1 ≤ T.mult
  quasiCompact : AlgebraicGeometry.QuasiCompact T.schemesCurvesDef_52
  smooth : AlgebraicGeometry.Smooth T.schemesCurvesDef_52
  val_fld_1686 : SchemesCurvesNs108 T.schemesCurvesDef_52 T.boundary

theorem SchemesCurvesNs932.CoreArithmeticModelNs.schemes_curves_prop_lem_1220 {T : SchemesCurvesNs932.{u}} (h : T.CoreArithmeticModelNs) :
    CharZero T.base := h.charZero

theorem SchemesCurvesNs932.CoreArithmeticModelNs.schemes_curves_prop_lem_534 {T : SchemesCurvesNs932.{u}} (h : T.CoreArithmeticModelNs) :
    AlgebraicGeometry.Smooth T.schemesCurvesDef_52 := h.smooth

theorem SchemesCurvesNs932.CoreArithmeticModelNs.schemes_curves_finite_lem_12 {T : SchemesCurvesNs932.{u}} (h : T.CoreArithmeticModelNs) :
    AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52 := h.val_fld_6262

theorem SchemesCurvesNs932.CoreArithmeticModelNs.schemes_curves_prop_lem_1196 {T : SchemesCurvesNs932.{u}} (h : T.CoreArithmeticModelNs) :
    AlgebraicGeometry.QuasiCompact T.schemesCurvesDef_52 := h.quasiCompact

theorem SchemesCurvesNs932.CoreArithmeticModelNs.schemes_curves_le_lem_90 {T : SchemesCurvesNs932.{u}} (h : T.CoreArithmeticModelNs) :
    SchemesCurvesNs420 T.ideal := h.val_fld_2740

theorem SchemesCurvesNs932.CoreArithmeticModelNs.schemes_curves_prop_lem_98 {T : SchemesCurvesNs932.{u}} (h : T.CoreArithmeticModelNs) :
    SchemesCurvesNs108 T.schemesCurvesDef_52 T.boundary := h.val_fld_1686

theorem SchemesCurvesNs932.CoreArithmeticModelNs.schemes_curves_le_lem_300 {T : SchemesCurvesNs932.{u}} (h : T.CoreArithmeticModelNs) :
    1 ≤ T.mult := h.one_le_mult

structure SchemesCurvesNs590 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) extends SchemesCurvesNs174 X where
  ideal : ∀ i : ℕ, (toSchemesCurvesNs174.IsAbsEqPred4 i).IdealSheafData
  boundary : ∀ i : ℕ, List (toSchemesCurvesNs174.IsAbsEqPred4 i).IdealSheafData
  matrix_linear_eq_zero_of_mvpoly_poly_lem_48 : ideal 0 = I.comap toSchemesCurvesNs174.isoZero.hom
  boundary_zero : boundary 0 = E.map (fun D => D.comap toSchemesCurvesNs174.isoZero.hom)
  schemes_curves_subset_lem_8 : ∀ i, i < toSchemesCurvesNs174.length →
    AlgebraicGeometry.Smooth
      ((toSchemesCurvesNs174.center i).subschemeι ≫ toSchemesCurvesNs174.schemesCurvesDef_52 i ≫ p)
  schemes_curves_subset_lem : ∀ i, i < toSchemesCurvesNs174.length →
    SchemesCurvesBaseNs2 (toSchemesCurvesNs174.schemesCurvesDef_52 i ≫ p) (toSchemesCurvesNs174.center i) (boundary i)
  prop_fld_1038 : ∀ i, i < toSchemesCurvesNs174.length →
    ((toSchemesCurvesNs174.center i).support : Set ↥(toSchemesCurvesNs174.IsAbsEqPred4 i)) ⊆ IsIdealAbsIdealIffPred2 (ideal i) m
  prop_fld_1732 : ∀ i, i < toSchemesCurvesNs174.length →
    idealIdealSchemeDef_24 (toSchemesCurvesNs174.schemesCurvesDef_78 i) (toSchemesCurvesNs174.center i) ^ m * ideal (i + 1) =
      (ideal i).comap (toSchemesCurvesNs174.schemesCurvesDef_78 i)
  prop_fld_34 : ∀ i, i < toSchemesCurvesNs174.length →
    boundary (i + 1) =
      (boundary i).map (idealIdealSchemeDef_4 (toSchemesCurvesNs174.schemesCurvesDef_78 i) (toSchemesCurvesNs174.center i)) ++
        [idealIdealSchemeDef_24 (toSchemesCurvesNs174.schemesCurvesDef_78 i) (toSchemesCurvesNs174.center i)]

namespace SchemesCurvesNs590

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def schemesCurvesDef_454 (s : SchemesCurvesNs590 p I m E) (i : ℕ) :
    s.toSchemesCurvesNs174.IsAbsEqPred4 i ⟶ Spec (CommRingCat.of k) :=
  s.toSchemesCurvesNs174.schemesCurvesDef_52 i ≫ p

theorem schemes_curves_eq_lem_2644 (s : SchemesCurvesNs590 p I m E) (i : ℕ) :
    s.schemesCurvesDef_454 i = s.toSchemesCurvesNs174.schemesCurvesDef_52 i ≫ p := rfl

def mvpoly_poly_tot_deg_ne_zero_lem_28 (s : SchemesCurvesNs590 p I m E) (i : ℕ) :
    (s.toSchemesCurvesNs174.IsAbsEqPred4 (i + 1)).IdealSheafData :=
  idealIdealSchemeDef_24 (s.toSchemesCurvesNs174.schemesCurvesDef_78 i) (s.toSchemesCurvesNs174.center i)

theorem ideal_eq_lem_180 (s : SchemesCurvesNs590 p I m E) (i : ℕ) :
    s.mvpoly_poly_tot_deg_ne_zero_lem_28 i = (s.toSchemesCurvesNs174.center i).comap (s.toSchemesCurvesNs174.schemesCurvesDef_78 i) := rfl

def idealDef_48 (s : SchemesCurvesNs590 p I m E) :
    (s.toSchemesCurvesNs174.IsAbsEqPred4 s.toSchemesCurvesNs174.length).IdealSheafData :=
  s.ideal s.toSchemesCurvesNs174.length

theorem schemes_curves_eq_lem_1822 (s : SchemesCurvesNs590 p I m E) :
    s.idealDef_48 = s.ideal s.toSchemesCurvesNs174.length := rfl

def idealDef_282 (s : SchemesCurvesNs590 p I m E) :
    List (s.toSchemesCurvesNs174.IsAbsEqPred4 s.toSchemesCurvesNs174.length).IdealSheafData :=
  s.boundary s.toSchemesCurvesNs174.length

theorem schemes_curves_eq_lem_3106 (s : SchemesCurvesNs590 p I m E) :
    s.idealDef_282 = s.boundary s.toSchemesCurvesNs174.length := rfl

def IsSchemesCurvesIffPred30 (s : SchemesCurvesNs590 p I m E) : Prop :=
  IsIdealAbsIdealIffPred2 s.idealDef_48 m = ∅

theorem schemes_curves_iff_lem_168 (s : SchemesCurvesNs590 p I m E) :
    s.IsSchemesCurvesIffPred30 ↔ IsIdealAbsIdealIffPred2 s.idealDef_48 m = ∅ := Iff.rfl

end SchemesCurvesNs590

def schemeDef_60 (X : Scheme.{u}) : SchemesCurvesNs174 X where
  length := 0
  tower := (CategoryTheory.Functor.const ℕᵒᵖ).obj X
  isoZero := Iso.refl X
  center := fun _ => ⊥
  prop_fld_1030 := fun i hi => absurd hi (Nat.not_lt_zero i)

theorem ideal_scheme_eq_zero_lem (X : Scheme.{u}) : (schemeDef_60 X).length = 0 := rfl

def idealSchemeDef_2 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) : SchemesCurvesNs590 p I m E where
  toSchemesCurvesNs174 := schemeDef_60 X
  ideal := fun _ => I.comap (schemeDef_60 X).isoZero.hom
  boundary := fun _ => E.map (fun D => D.comap (schemeDef_60 X).isoZero.hom)
  matrix_linear_eq_zero_of_mvpoly_poly_lem_48 := rfl
  boundary_zero := rfl
  schemes_curves_subset_lem_8 := fun i hi => absurd hi (Nat.not_lt_zero i)
  schemes_curves_subset_lem := fun i hi => absurd hi (Nat.not_lt_zero i)
  prop_fld_1038 := fun i hi => absurd hi (Nat.not_lt_zero i)
  prop_fld_1732 := fun i hi => absurd hi (Nat.not_lt_zero i)
  prop_fld_34 := fun i hi => absurd hi (Nat.not_lt_zero i)

theorem schemes_curves_eq_zero_of_ideal_scheme_lem_4 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) :
    (idealSchemeDef_2 p I m E).toSchemesCurvesNs174.length = 0 := rfl

abbrev SchemesCurvesNs932.ArtinGaloisNs56 (T : SchemesCurvesNs932.{u}) : Type (u + 1) :=
  SchemesCurvesNs590 T.schemesCurvesDef_52 T.ideal T.mult T.boundary

def SchemesCurvesNs54 : Type (u + 1) := ∀ T : SchemesCurvesNs932.{u}, T.ArtinGaloisNs56

theorem SchemesCurvesNs54.schemes_curves_prop_lem_1044 (L : SchemesCurvesNs54.{u})
    {T T' : SchemesCurvesNs932.{u}} (h : T = T') :
    HEq (L T).toSchemesCurvesNs174 (L T').toSchemesCurvesNs174 := by
  subst h; rfl

def schemesCurvesDef_554 : SchemesCurvesNs54.{u} :=
  fun (T : SchemesCurvesNs932.{u}) => idealSchemeDef_2 T.schemesCurvesDef_52 T.ideal T.mult T.boundary

structure SchemesCurvesStruct160 : Type (u + 1) where
  prop_fld_2174 : SchemesCurvesNs54.{u}
  prop_fld_462 : SchemesCurvesNs54.{u}

def schemesCurvesDef_290 : SchemesCurvesStruct160.{u} where
  prop_fld_2174 := schemesCurvesDef_554
  prop_fld_462 := schemesCurvesDef_554

section h_step_hyp_58150

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def IsIdealSuppLePred (s : SchemesCurvesNs590 p I m E) : Prop :=
  ∀ i, i < s.toSchemesCurvesNs174.length → ∀ J : (s.toSchemesCurvesNs174.IsAbsEqPred4 i).IdealSheafData,
    ((s.toSchemesCurvesNs174.center i).support : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 i)) ⊆
        (J.support : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 i)) →
      J ≤ s.toSchemesCurvesNs174.center i

theorem schemes_curves_eq_lem_3062 (s : SchemesCurvesNs590 p I m E) :
    s.ideal 0 = I.comap (s.toSchemesCurvesNs174.schemesCurvesDef_52 0) := by
  rw [s.matrix_linear_eq_zero_of_mvpoly_poly_lem_48, s.toSchemesCurvesNs174.schemes_curves_eq_lem_120]

theorem schemes_curves_eq_lem_64 (s : SchemesCurvesNs590 p I m E) :
    s.boundary 0 = E.map (fun D => D.comap (s.toSchemesCurvesNs174.schemesCurvesDef_52 0)) := by
  rw [s.boundary_zero, s.toSchemesCurvesNs174.schemes_curves_eq_lem_120]

theorem schemes_curves_eq_lem_3656 (s : SchemesCurvesNs590 p I 1 E) (i : ℕ)
    (h : i < s.toSchemesCurvesNs174.length) :
    idealIdealSchemeDef_24 (s.toSchemesCurvesNs174.schemesCurvesDef_78 i) (s.toSchemesCurvesNs174.center i) * s.ideal (i + 1) =
      (s.ideal i).comap (s.toSchemesCurvesNs174.schemesCurvesDef_78 i) := by
  have hs := s.prop_fld_1732 i h
  rwa [pow_one] at hs

theorem schemes_curves_prop_lem_672 (s : SchemesCurvesNs590 p I 1 E)
    (hmax : IsIdealSuppLePred s) (i : ℕ) (h : i < s.toSchemesCurvesNs174.length) :
    IsIdealSchemeIdealIffPred (s.ideal i) (s.toSchemesCurvesNs174.center i) := by
  rw [schemes_curves_iff_of_ideal_scheme_lem_12]
  refine hmax i h (s.ideal i) ?_
  intro x hx
  have hx' := s.prop_fld_1038 i h hx
  rw [supp_iff_of_ideal_lem_2] at hx'
  exact hx'

def SchemesCurvesNs590.schemesCurvesDef_138 (s : SchemesCurvesNs590 p I 1 E) (hmax : IsIdealSuppLePred s) :
    SchemesCurvesNs226 p I E where
  toSchemesCurvesNs174 := s.toSchemesCurvesNs174
  ideal := s.ideal
  boundary := s.boundary
  matrix_linear_eq_zero_of_mvpoly_poly_lem_48 := schemes_curves_eq_lem_3062 s
  boundary_zero := schemes_curves_eq_lem_64 s
  schemes_curves_subset_lem_8 := s.schemes_curves_subset_lem_8
  schemes_curves_subset_lem := s.schemes_curves_subset_lem
  val_fld_4044 := fun i h => schemes_curves_prop_lem_672 s hmax i h
  prop_fld_1732 := fun i h => schemes_curves_eq_lem_3656 s i h
  prop_fld_34 := s.prop_fld_34

@[simp]
theorem SchemesCurvesNs590.schemes_curves_eq_lem_406 (s : SchemesCurvesNs590 p I 1 E)
    (hmax : IsIdealSuppLePred s) :
    (s.schemesCurvesDef_138 hmax).toSchemesCurvesNs174 = s.toSchemesCurvesNs174 := rfl

@[simp]
theorem SchemesCurvesNs590.schemes_curves_eq_lem_2936 (s : SchemesCurvesNs590 p I 1 E)
    (hmax : IsIdealSuppLePred s) :
    (s.schemesCurvesDef_138 hmax).idealDef_48 = s.idealDef_48 := rfl

end h_step_hyp_58150

end SchemesCurvesNs936
