import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart10
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart6

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace SchemesCurvesNs936

variable (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
  (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]

def SchemesCurvesNs350 (I : X.IdealSheafData) (m : ℕ) : Prop :=
  ∀ i < m, idealAbsDef_28 k p i I ^ m ≤ I ^ (m - i)

theorem schemes_curves_iff_of_ideal_lem_2 (I : X.IdealSheafData) (m : ℕ) :
    SchemesCurvesNs350 k p I m ↔ ∀ i < m, idealAbsDef_28 k p i I ^ m ≤ I ^ (m - i) :=
  Iff.rfl

theorem SchemesCurvesNs350.artin_galois_le_of_nat_deg_lem {I : X.IdealSheafData} {m : ℕ} (h : SchemesCurvesNs350 k p I m)
    {i : ℕ} (hi : i < m) : idealAbsDef_28 k p i I ^ m ≤ I ^ (m - i) :=
  h i hi

theorem schemes_curves_prop_of_ideal_lem_64 {I : X.IdealSheafData} {m : ℕ}
    (h : ∀ i < m, idealAbsDef_28 k p i I ^ m ≤ I ^ (m - i)) : SchemesCurvesNs350 k p I m :=
  h

theorem schemes_curves_eq_zero_of_ideal_lem_10 (I : X.IdealSheafData) : SchemesCurvesNs350 k p I 1 := by
  intro i hi
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  have h : idealAbsDef_28 k p 0 I = I := schemes_curves_eq_of_ideal_scheme_lem_36 k p I
  exact le_of_eq (by rw [h, Nat.sub_zero])

theorem ideal_eq_lem_240 (I : X.IdealSheafData) : SchemesCurvesNs350 k p I 0 := by
  intro i hi
  exact absurd hi (Nat.not_lt_zero i)

noncomputable def idealIdealDef_2 (I : X.IdealSheafData) (m : ℕ) : X.IdealSheafData :=
  idealAbsDef_28 k p (m - 1) I

@[simp] theorem schemes_curves_eq_of_ideal_lem_392 (I : X.IdealSheafData) (m : ℕ) :
    idealIdealDef_2 k p I m = idealAbsDef_28 k p (m - 1) I :=
  rfl

theorem ideal_eq_lem_126 (I : X.IdealSheafData) : idealIdealDef_2 k p I 1 = I :=
  rfl

theorem schemes_curves_eq_of_ideal_lem_406 (I : X.IdealSheafData) (m : ℕ) (U : X.affineOpens) :
    (idealIdealDef_2 k p I m).ideal U =
      @idealAbsDef_12 k _ _ _ (schemesCurvesDef_540 k p U.1) (m - 1) (I.ideal U) :=
  schemes_curves_eq_of_ideal_scheme_lem_632 k p (m - 1) I U

theorem schemes_curves_le_of_ideal_lem_90 {I J : X.IdealSheafData} (m : ℕ) (h : I ≤ J) :
    idealIdealDef_2 k p I m ≤ idealIdealDef_2 k p J m :=
  mono_prop_of_scheme_lem_2 k p (m - 1) h

theorem ideal_le_lem_68 (I : X.IdealSheafData) (m : ℕ) : I ≤ idealIdealDef_2 k p I m :=
  schemes_curves_le_of_ideal_scheme_lem_76 k p (m - 1) I

def SchemesCurvesNs822 (I : X.IdealSheafData) (m : ℕ) : Prop :=
  idealIdealDef_2 k p I m * idealIdealSchemeDef_22 k p I ≤ I

theorem schemes_curves_iff_of_ideal_lem_10 (I : X.IdealSheafData) (m : ℕ) :
    SchemesCurvesNs822 k p I m ↔ idealIdealDef_2 k p I m * idealIdealSchemeDef_22 k p I ≤ I :=
  Iff.rfl

theorem SchemesCurvesNs822.tensor_liouville_le_lem_8 {I : X.IdealSheafData} {m : ℕ}
    (h : SchemesCurvesNs822 k p I m) : idealIdealDef_2 k p I m * idealIdealSchemeDef_22 k p I ≤ I :=
  h

theorem schemes_curves_prop_of_ideal_lem_210 {I : X.IdealSheafData} {m : ℕ}
    (h : idealIdealDef_2 k p I m * idealIdealSchemeDef_22 k p I ≤ I) : SchemesCurvesNs822 k p I m :=
  h

end SchemesCurvesNs936
