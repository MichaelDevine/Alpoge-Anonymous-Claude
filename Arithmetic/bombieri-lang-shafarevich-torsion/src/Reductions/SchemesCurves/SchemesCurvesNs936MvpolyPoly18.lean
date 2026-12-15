import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq184
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

open Classical in
noncomputable def mvpolyPolyDef_18 {Y : Scheme.{u}} (A F : Y.IdealSheafData) (m : ℕ) : Y.IdealSheafData :=
  if h : ∃ B : Y.IdealSheafData, F ^ m * B = A then h.choose else ⊤

theorem schemes_curves_eq_of_ideal_scheme_lem_1084 {Y : Scheme.{u}} (A F : Y.IdealSheafData) (m : ℕ)
    (h : ∃ B : Y.IdealSheafData, F ^ m * B = A) : F ^ m * mvpolyPolyDef_18 A F m = A := by
  have hx : mvpolyPolyDef_18 A F m = h.choose := dif_pos h
  rw [hx]
  exact h.choose_spec

private theorem schemes_curves_eq_of_ideal_scheme_lem_826 {X : Scheme.{u}} (E : List X.IdealSheafData) :
    E.map (fun D => D.comap (𝟙 X)) = E := by
  induction E with
  | nil => rfl
  | cons a t ih => simp [Scheme.IdealSheafData.comap_id]

@[simp]
theorem schemes_curves_eq_of_ideal_scheme_lem_132 {X : Scheme.{u}} (Z : X.IdealSheafData) :
    idealIdealSchemeDef_24 (𝟙 X) Z = Z := by
  rw [schemes_curves_eq_of_ideal_scheme_lem_404, Scheme.IdealSheafData.comap_id]

private def idealAbsDef_6 {X : Scheme.{u}} (Z : X.IdealSheafData) : ℕ → Scheme.{u}
  | 0 => X
  | (_ + 1) => SchemesCurvesNs690 Z

private def idealAbsSchemeDef_4 {X : Scheme.{u}} (Z : X.IdealSheafData) :
    ∀ i : ℕ, idealAbsDef_6 Z (i + 1) ⟶ idealAbsDef_6 Z i
  | 0 => SchemesCurvesNs690.proj Z
  | (_ + 1) => 𝟙 (SchemesCurvesNs690 Z)

private def idealAbsIdealDef_2 {X : Scheme.{u}} (Z : X.IdealSheafData) :
    ∀ i : ℕ, (idealAbsDef_6 Z i).IdealSheafData
  | 0 => Z
  | (_ + 1) => ⊤

private def idealAbsIdealDef {X : Scheme.{u}} (Z : X.IdealSheafData) : ∀ i : ℕ, idealAbsDef_6 Z i ⟶ X
  | 0 => 𝟙 X
  | (_ + 1) => SchemesCurvesNs690.proj Z

private def idealAbsIdealDef_4 {X : Scheme.{u}} (I Z : X.IdealSheafData) (m : ℕ) :
    ∀ i : ℕ, (idealAbsDef_6 Z i).IdealSheafData
  | 0 => I.comap (𝟙 X)
  | (_ + 1) => mvpolyPolyDef_18 (I.comap (SchemesCurvesNs690.proj Z)) (Z.comap (SchemesCurvesNs690.proj Z)) m

private def idealAbsDef_18 {X : Scheme.{u}} (Z : X.IdealSheafData) (E : List X.IdealSheafData) :
    ∀ i : ℕ, List (idealAbsDef_6 Z i).IdealSheafData
  | 0 => E.map (fun D => D.comap (𝟙 X))
  | (_ + 1) =>
      E.map (idealIdealSchemeDef_4 (SchemesCurvesNs690.proj Z) Z) ++ [idealIdealSchemeDef_24 (SchemesCurvesNs690.proj Z) Z]

private theorem schemes_curves_prop_of_ideal_scheme_lem_396 {X : Scheme.{u}} (Z : X.IdealSheafData) (i : ℕ) (hi : i < 1) :
    SchemesCurvesNs742 (idealAbsSchemeDef_4 Z i) (idealAbsIdealDef_2 Z i) := by
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  show SchemesCurvesNs742 (SchemesCurvesNs690.proj Z) Z
  exact SchemesCurvesNs690.schemes_curves_prop_of_ideal_scheme_lem_118 Z

private def idealSchemeDef_80 {X : Scheme.{u}} (Z : X.IdealSheafData) : SchemesCurvesNs430 X where
  length := 1
  obj := idealAbsDef_6 Z
  map := idealAbsSchemeDef_4 Z
  isoZero := Iso.refl X
  center := idealAbsIdealDef_2 Z
  prop_fld_1030 := fun i hi => schemes_curves_prop_of_ideal_scheme_lem_396 Z i hi

private theorem schemes_curves_eq_of_ideal_scheme_lem_12 {X : Scheme.{u}} (Z : X.IdealSheafData) (i : ℕ) :
    idealAbsIdealDef Z (i + 1) = idealAbsSchemeDef_4 Z i ≫ idealAbsIdealDef Z i := by
  cases i with
  | zero =>
      show SchemesCurvesNs690.proj Z = SchemesCurvesNs690.proj Z ≫ 𝟙 X
      exact (Category.comp_id _).symm
  | succ j =>
      show SchemesCurvesNs690.proj Z = 𝟙 (SchemesCurvesNs690 Z) ≫ SchemesCurvesNs690.proj Z
      exact (Category.id_comp _).symm

private theorem supp_lt_of_ideal_lem {X : Scheme.{u}} (I Z : X.IdealSheafData) (m : ℕ)
    (h_step_hyp_30152 : (Z.support : Set ↥X) ⊆ IsIdealAbsIdealIffPred2 I m) :
    ∀ i : ℕ, i < 1 →
      ((idealAbsIdealDef_2 Z i).support : Set ↥(idealAbsDef_6 Z i)) ⊆ IsIdealAbsIdealIffPred2 (idealAbsIdealDef_4 I Z m i) m := by
  intro i hi
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  show (Z.support : Set ↥X) ⊆ IsIdealAbsIdealIffPred2 (I.comap (𝟙 X)) m
  rw [Scheme.IdealSheafData.comap_id]
  exact h_step_hyp_30152

private theorem schemes_curves_lt_of_ideal_scheme_lem_14 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} (Z : X.IdealSheafData)
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p)) :
    ∀ i : ℕ, i < 1 →
      AlgebraicGeometry.Smooth ((idealAbsIdealDef_2 Z i).subschemeι ≫ idealAbsIdealDef Z i ≫ p) := by
  intro i hi
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  show AlgebraicGeometry.Smooth (Z.subschemeι ≫ 𝟙 X ≫ p)
  rw [Category.id_comp]
  exact polynomial_rings_eq_of_mvpoly_poly_lem_560

private theorem schemes_curves_lt_of_ideal_scheme_lem_16 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (h_step_hyp_59650 : SchemesCurvesBaseNs2 p Z E) :
    ∀ i : ℕ, i < 1 →
      SchemesCurvesBaseNs2 (idealAbsIdealDef Z i ≫ p) (idealAbsIdealDef_2 Z i) (idealAbsDef_18 Z E i) := by
  intro i hi
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  show SchemesCurvesBaseNs2 (𝟙 X ≫ p) Z (E.map (fun D => D.comap (𝟙 X)))
  rw [schemes_curves_eq_of_ideal_scheme_lem_826 E, Category.id_comp]
  exact h_step_hyp_59650

private theorem schemes_curves_lt_of_ideal_scheme_lem_8 {X : Scheme.{u}} (I Z : X.IdealSheafData) (m : ℕ)
    (log_height_le_lem_26 : ∃ B : (SchemesCurvesNs690 Z).IdealSheafData,
      (Z.comap (SchemesCurvesNs690.proj Z)) ^ m * B = I.comap (SchemesCurvesNs690.proj Z)) :
    ∀ i : ℕ, i < 1 →
      idealIdealSchemeDef_24 (idealAbsSchemeDef_4 Z i) (idealAbsIdealDef_2 Z i) ^ m * idealAbsIdealDef_4 I Z m (i + 1) =
        (idealAbsIdealDef_4 I Z m i).comap (idealAbsSchemeDef_4 Z i) := by
  intro i hi
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  show idealIdealSchemeDef_24 (SchemesCurvesNs690.proj Z) Z ^ m *
      mvpolyPolyDef_18 (I.comap (SchemesCurvesNs690.proj Z)) (Z.comap (SchemesCurvesNs690.proj Z)) m =
    (I.comap (𝟙 X)).comap (SchemesCurvesNs690.proj Z)
  rw [schemes_curves_eq_of_ideal_scheme_lem_404, Scheme.IdealSheafData.comap_id]
  exact schemes_curves_eq_of_ideal_scheme_lem_1084 _ _ _ log_height_le_lem_26

private theorem schemes_curves_lt_of_ideal_scheme_lem {X : Scheme.{u}} (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    ∀ i : ℕ, i < 1 →
      idealAbsDef_18 Z E (i + 1) =
        (idealAbsDef_18 Z E i).map (idealIdealSchemeDef_4 (idealAbsSchemeDef_4 Z i) (idealAbsIdealDef_2 Z i)) ++
          [idealIdealSchemeDef_24 (idealAbsSchemeDef_4 Z i) (idealAbsIdealDef_2 Z i)] := by
  intro i hi
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  show E.map (idealIdealSchemeDef_4 (SchemesCurvesNs690.proj Z) Z) ++ [idealIdealSchemeDef_24 (SchemesCurvesNs690.proj Z) Z] =
      (E.map (fun D => D.comap (𝟙 X))).map (idealIdealSchemeDef_4 (SchemesCurvesNs690.proj Z) Z) ++
        [idealIdealSchemeDef_24 (SchemesCurvesNs690.proj Z) Z]
  rw [schemes_curves_eq_of_ideal_scheme_lem_826 E]

namespace SchemesCurvesDataNs

def idealSuppDef {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (Z : X.IdealSheafData)
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p))
    (h_step_hyp_59650 : SchemesCurvesBaseNs2 p Z E)
    (h_step_hyp_30152 : (Z.support : Set ↥X) ⊆ IsIdealAbsIdealIffPred2 I m)
    (log_height_le_lem_26 : ∃ B : (SchemesCurvesNs690 Z).IdealSheafData,
      (Z.comap (SchemesCurvesNs690.proj Z)) ^ m * B = I.comap (SchemesCurvesNs690.proj Z)) :
    SchemesCurvesDataNs p I m E where
  toSchemesCurvesNs430 := idealSchemeDef_80 Z
  proj := idealAbsIdealDef Z
  proj_zero := rfl
  schemes_curves_eq_lem_1588 := fun i => schemes_curves_eq_of_ideal_scheme_lem_12 Z i
  ideal := idealAbsIdealDef_4 I Z m
  boundary := idealAbsDef_18 Z E
  matrix_linear_eq_zero_of_mvpoly_poly_lem_48 := rfl
  boundary_zero := rfl
  prop_fld_1038 := supp_lt_of_ideal_lem I Z m h_step_hyp_30152
  schemes_curves_subset_lem_8 := schemes_curves_lt_of_ideal_scheme_lem_14 Z polynomial_rings_eq_of_mvpoly_poly_lem_560
  schemes_curves_subset_lem := schemes_curves_lt_of_ideal_scheme_lem_16 Z E h_step_hyp_59650
  prop_fld_1732 := schemes_curves_lt_of_ideal_scheme_lem_8 I Z m log_height_le_lem_26
  prop_fld_34 := schemes_curves_lt_of_ideal_scheme_lem Z E

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} {Z : X.IdealSheafData}
  (polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p)) (h_step_hyp_59650 : SchemesCurvesBaseNs2 p Z E)
  (h_step_hyp_30152 : (Z.support : Set ↥X) ⊆ IsIdealAbsIdealIffPred2 I m)
  (log_height_le_lem_26 : ∃ B : (SchemesCurvesNs690 Z).IdealSheafData,
    (Z.comap (SchemesCurvesNs690.proj Z)) ^ m * B = I.comap (SchemesCurvesNs690.proj Z))

@[simp]
theorem schemes_curves_eq_lem_1080 :
    (idealSuppDef p I m E Z polynomial_rings_eq_of_mvpoly_poly_lem_560 h_step_hyp_59650 h_step_hyp_30152 log_height_le_lem_26).toSchemesCurvesNs430.length = 1 := rfl

@[simp]
theorem schemes_curves_eq_lem_3590 (i : ℕ) :
    (idealSuppDef p I m E Z polynomial_rings_eq_of_mvpoly_poly_lem_560 h_step_hyp_59650 h_step_hyp_30152 log_height_le_lem_26).toSchemesCurvesNs430.obj (i + 1) = SchemesCurvesNs690 Z := rfl

theorem schemes_curves_eq_lem_1600 :
    (idealSuppDef p I m E Z polynomial_rings_eq_of_mvpoly_poly_lem_560 h_step_hyp_59650 h_step_hyp_30152 log_height_le_lem_26).toSchemesCurvesNs430.obj 0 = X := rfl

theorem schemes_curves_eq_lem_138 :
    (idealSuppDef p I m E Z polynomial_rings_eq_of_mvpoly_poly_lem_560 h_step_hyp_59650 h_step_hyp_30152 log_height_le_lem_26).toSchemesCurvesNs430.map 0 = SchemesCurvesNs690.proj Z := rfl

theorem schemes_curves_eq_lem_2024 :
    (idealSuppDef p I m E Z polynomial_rings_eq_of_mvpoly_poly_lem_560 h_step_hyp_59650 h_step_hyp_30152 log_height_le_lem_26).proj 1 = SchemesCurvesNs690.proj Z := rfl

theorem schemes_curves_eq_lem_582 :
    (idealSuppDef p I m E Z polynomial_rings_eq_of_mvpoly_poly_lem_560 h_step_hyp_59650 h_step_hyp_30152 log_height_le_lem_26).toSchemesCurvesNs430.center 0 = Z := rfl

theorem schemes_curves_eq_lem_3190 :
    (idealSuppDef p I m E Z polynomial_rings_eq_of_mvpoly_poly_lem_560 h_step_hyp_59650 h_step_hyp_30152 log_height_le_lem_26).ideal 1 =
      mvpolyPolyDef_18 (I.comap (SchemesCurvesNs690.proj Z)) (Z.comap (SchemesCurvesNs690.proj Z)) m := rfl

theorem schemes_curves_eq_lem_1990 :
    (idealSuppDef p I m E Z polynomial_rings_eq_of_mvpoly_poly_lem_560 h_step_hyp_59650 h_step_hyp_30152 log_height_le_lem_26).boundary 1 =
      E.map (idealIdealSchemeDef_4 (SchemesCurvesNs690.proj Z) Z) ++ [idealIdealSchemeDef_24 (SchemesCurvesNs690.proj Z) Z] := rfl

end SchemesCurvesDataNs

end SchemesCurvesNs936
