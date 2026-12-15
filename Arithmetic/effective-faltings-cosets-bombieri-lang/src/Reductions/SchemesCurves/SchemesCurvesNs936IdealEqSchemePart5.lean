import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart6
import Reductions.MatrixLinear.SchemesCurvesNs936SubmoduleIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart8

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace SchemesCurvesNs936

private theorem ideal_eq_of_scheme_lem_4 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P I : X.IdealSheafData) :
    ∀ (U : X.affineOpens) (f : Γ(X, U.1)),
      Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom
          (@IsIdealAbsIdealExistsPred k _ _ _ (schemesCurvesDef_540 k p U.1) (P.ideal U) (I.ideal U)) =
        @IsIdealAbsIdealExistsPred k _ _ _ (schemesCurvesDef_540 k p (X.affineBasicOpen f).1)
          (P.ideal (X.affineBasicOpen f)) (I.ideal (X.affineBasicOpen f)) := by
  intro U f
  have h_step_hyp_37136 : IsAffineOpen U.1 := U.2
  let polynomial_rings_prop_of_matrix_det_lem_4 : Algebra k Γ(X, U.1) := schemesCurvesDef_540 k p U.1
  let h_step_hyp_62960 : Algebra k Γ(X, X.basicOpen f) := schemesCurvesDef_540 k p (X.basicOpen f)
  let h_step_hyp_36604 : Algebra Γ(X, U.1) Γ(X, X.basicOpen f) :=
    (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom.toAlgebra
  have tower : IsScalarTower k Γ(X, U.1) Γ(X, X.basicOpen f) :=
    schemes_curves_prop_lem_1158 k p U.1 f rfl rfl rfl
  have loc : IsLocalization.Away f Γ(X, X.basicOpen f) := h_step_hyp_37136.isLocalization_basicOpen f
  have sum_le_lem_864 : Module.FinitePresentation Γ(X, U.1) (KaehlerDifferential k Γ(X, U.1)) :=
    schemes_curves_finite_of_scheme_lem_8 k p U rfl
  have polynomial_rings_prop_lem_686 : IsNoetherianRing Γ(X, U.1) := schemes_curves_prop_lem_690 k p U rfl
  have hP : (P.ideal U).FG := IsNoetherian.noetherian _
  have key := schemes_curves_eq_of_ideal_lem_94 (S' := Γ(X, X.basicOpen f)) k f hP (I.ideal U)
  rw [← P.map_ideal_basicOpen U f, ← I.map_ideal_basicOpen U f]
  exact key

noncomputable def idealIdealSchemeDef_8 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P I : X.IdealSheafData) : X.IdealSheafData where
  ideal U := @IsIdealAbsIdealExistsPred k _ _ _ (schemesCurvesDef_540 k p U.1) (P.ideal U) (I.ideal U)
  map_ideal_basicOpen := ideal_eq_of_scheme_lem_4 k p P I

@[simp] theorem schemes_curves_eq_of_ideal_scheme_lem_1076 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P I : X.IdealSheafData) (U : X.affineOpens) :
    (idealIdealSchemeDef_8 k p P I).ideal U =
      @IsIdealAbsIdealExistsPred k _ _ _ (schemesCurvesDef_540 k p U.1) (P.ideal U) (I.ideal U) :=
  rfl

theorem schemes_curves_le_of_ideal_scheme_lem_134 (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (P I : X.IdealSheafData) :
    I ≤ idealIdealSchemeDef_8 k p P I := by
  intro U
  exact @ideal_le_lem_114 k _ _ _ (schemesCurvesDef_540 k p U.1) (P.ideal U) (I.ideal U)

theorem mono_prop_of_ideal_scheme_lem (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (P : X.IdealSheafData) :
    Monotone (idealIdealSchemeDef_8 k p P) := by
  intro I J h U
  exact @matrix_linear_le_of_ideal_lem_52 k _ _ _ (schemesCurvesDef_540 k p U.1) (P.ideal U)
    (I.ideal U) (J.ideal U) (h U)

theorem schemes_curves_le_of_ideal_scheme_lem_22 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P I : X.IdealSheafData) :
    idealIdealSchemeDef_8 k p P I ≤ idealIdealSchemeDef_22 k p I := by
  intro U
  exact @matrix_linear_le_of_ideal_lem_70 k _ _ _ (schemesCurvesDef_540 k p U.1) (P.ideal U) (I.ideal U)

noncomputable def idealAbsDef_16 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P : X.IdealSheafData) : ℕ → X.IdealSheafData → X.IdealSheafData
  | 0, I => I
  | (r + 1), I => idealIdealSchemeDef_8 k p P (idealAbsDef_16 k p P r I)

@[simp] theorem schemes_curves_eq_of_ideal_scheme_lem_418 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P I : X.IdealSheafData) : idealAbsDef_16 k p P 0 I = I :=
  rfl

theorem schemes_curves_eq_of_ideal_scheme_lem_178 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P : X.IdealSheafData) (r : ℕ) (I : X.IdealSheafData) :
    idealAbsDef_16 k p P (r + 1) I =
      idealIdealSchemeDef_8 k p P (idealAbsDef_16 k p P r I) :=
  rfl

theorem schemes_curves_eq_of_ideal_scheme_lem_252 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P I : X.IdealSheafData) :
    idealAbsDef_16 k p P 1 I = idealIdealSchemeDef_8 k p P I :=
  rfl

theorem schemes_curves_eq_of_ideal_scheme_lem_934 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P : X.IdealSheafData) (r s : ℕ) (I : X.IdealSheafData) :
    idealAbsDef_16 k p P (r + s) I =
      idealAbsDef_16 k p P r (idealAbsDef_16 k p P s I) := by
  induction r with
  | zero =>
      rw [Nat.zero_add, schemes_curves_eq_of_ideal_scheme_lem_418]
  | succ r ih =>
      have hrs : r + 1 + s = (r + s) + 1 := by omega
      rw [hrs, schemes_curves_eq_of_ideal_scheme_lem_178, schemes_curves_eq_of_ideal_scheme_lem_178, ih]

@[simp] theorem schemes_curves_eq_of_ideal_scheme_lem_544 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P : X.IdealSheafData) (r : ℕ) (I : X.IdealSheafData) (U : X.affineOpens) :
    (idealAbsDef_16 k p P r I).ideal U =
      @idealAbsDef_10 k _ _ _ (schemesCurvesDef_540 k p U.1) (P.ideal U) r (I.ideal U) := by
  induction r with
  | zero =>
      rw [schemes_curves_eq_of_ideal_scheme_lem_418,
        @ideal_eq_lem_488 k _ _ _ (schemesCurvesDef_540 k p U.1) (P.ideal U) (I.ideal U)]
  | succ r ih =>
      rw [schemes_curves_eq_of_ideal_scheme_lem_178, schemes_curves_eq_of_ideal_scheme_lem_1076, ih,
        @matrix_linear_eq_of_ideal_lem_18 k _ _ _ (schemesCurvesDef_540 k p U.1) (P.ideal U) r (I.ideal U)]

theorem schemes_curves_le_of_ideal_scheme_lem_36 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P : X.IdealSheafData) (r : ℕ) (I : X.IdealSheafData) :
    I ≤ idealAbsDef_16 k p P r I := by
  induction r with
  | zero => exact le_of_eq (schemes_curves_eq_of_ideal_scheme_lem_418 k p P I).symm
  | succ r ih =>
      rw [schemes_curves_eq_of_ideal_scheme_lem_178]
      exact le_trans ih (schemes_curves_le_of_ideal_scheme_lem_134 k p P (idealAbsDef_16 k p P r I))

theorem mono_prop_of_ideal_scheme_lem_2 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P : X.IdealSheafData) (r : ℕ) :
    Monotone (idealAbsDef_16 k p P r) := by
  induction r with
  | zero =>
      intro I J h
      rw [schemes_curves_eq_of_ideal_scheme_lem_418, schemes_curves_eq_of_ideal_scheme_lem_418]
      exact h
  | succ r ih =>
      intro I J h
      rw [schemes_curves_eq_of_ideal_scheme_lem_178, schemes_curves_eq_of_ideal_scheme_lem_178]
      exact mono_prop_of_ideal_scheme_lem k p P (ih h)

theorem schemes_curves_le_of_ideal_scheme_lem_88 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P : X.IdealSheafData) {r r' : ℕ} (h : r ≤ r') (I : X.IdealSheafData) :
    idealAbsDef_16 k p P r I ≤ idealAbsDef_16 k p P r' I := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [schemes_curves_eq_of_ideal_scheme_lem_934 k p P r s I]
  exact mono_prop_of_ideal_scheme_lem_2 k p P r (schemes_curves_le_of_ideal_scheme_lem_36 k p P s I)

theorem schemes_curves_le_of_ideal_scheme_lem_148 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P : X.IdealSheafData) (r : ℕ) (I : X.IdealSheafData) :
    idealAbsDef_16 k p P r I ≤ idealAbsDef_28 k p r I := by
  induction r with
  | zero =>
      exact le_of_eq
        ((schemes_curves_eq_of_ideal_scheme_lem_418 k p P I).trans (schemes_curves_eq_of_ideal_scheme_lem_36 k p I).symm)
  | succ r ih =>
      rw [schemes_curves_eq_of_ideal_scheme_lem_178, schemes_curves_eq_of_ideal_scheme_lem_434]
      exact le_trans
        (schemes_curves_le_of_ideal_scheme_lem_22 k p P (idealAbsDef_16 k p P r I))
        (mono_prop_of_scheme_lem k p ih)

end SchemesCurvesNs936
