import Mathlib
import Reductions.Scheme.SchemeSheafKaehlerLe
import Reductions.Derivation.DerivationSubmoduleIdeal3
import Reductions.Derivation.DerivationKaehlerSubmoduleMem2

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace AuxNs6572

private theorem ideal_of_scheme_sheaf_lem_2 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P I : X.IdealSheafData) :
    ∀ (U : X.affineOpens) (f : Γ(X, U.1)),
      Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom
          (@idealDef_18 k _ _ _ (schemeDef_172 k p U.1) (P.ideal U) (I.ideal U)) =
        @idealDef_18 k _ _ _ (schemeDef_172 k p (X.affineBasicOpen f).1)
          (P.ideal (X.affineBasicOpen f)) (I.ideal (X.affineBasicOpen f)) := by
  intro U f
  have h_step_32797 : IsAffineOpen U.1 := U.2
  let aux_sym_1971 : Algebra k Γ(X, U.1) := schemeDef_172 k p U.1
  let h_step_55734 : Algebra k Γ(X, X.basicOpen f) := schemeDef_172 k p (X.basicOpen f)
  let h_step_32302 : Algebra Γ(X, U.1) Γ(X, X.basicOpen f) :=
    (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom.toAlgebra
  have aux_sym_8097 : IsScalarTower k Γ(X, U.1) Γ(X, X.basicOpen f) :=
    aux_lem_23479 k p U.1 f rfl rfl rfl
  have loc : IsLocalization.Away f Γ(X, X.basicOpen f) := h_step_32797.isLocalization_basicOpen f
  have aux_sym_6313 : Module.FinitePresentation Γ(X, U.1) (KaehlerDifferential k Γ(X, U.1)) :=
    kaehler_of_scheme_alg_hom_lem k p U rfl
  have aux_sym_3806 : IsNoetherianRing Γ(X, U.1) := aux_lem_14163 k p U rfl
  have hP : (P.ideal U).FG := IsNoetherian.noetherian _
  have key := alg_hom_of_kaehler_ideal_lem (S' := Γ(X, X.basicOpen f)) k f hP (I.ideal U)
  rw [← P.map_ideal_basicOpen U f, ← I.map_ideal_basicOpen U f]
  exact key

noncomputable def schemeSheafDef_21 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P I : X.IdealSheafData) : X.IdealSheafData where
  ideal U := @idealDef_18 k _ _ _ (schemeDef_172 k p U.1) (P.ideal U) (I.ideal U)
  map_ideal_basicOpen := ideal_of_scheme_sheaf_lem_2 k p P I

@[simp] theorem of_scheme_sheaf_lem_290 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P I : X.IdealSheafData) (U : X.affineOpens) :
    (schemeSheafDef_21 k p P I).ideal U =
      @idealDef_18 k _ _ _ (schemeDef_172 k p U.1) (P.ideal U) (I.ideal U) :=
  rfl

theorem le_of_scheme_sheaf_lem_73 (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (P I : X.IdealSheafData) :
    I ≤ schemeSheafDef_21 k p P I := by
  intro U
  exact @le_of_ideal_lem_81 k _ _ _ (schemeDef_172 k p U.1) (P.ideal U) (I.ideal U)

theorem mono_of_scheme_sheaf_lem (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (P : X.IdealSheafData) :
    Monotone (schemeSheafDef_21 k p P) := by
  intro I J h U
  exact @le_of_ideal_lem_68 k _ _ _ (schemeDef_172 k p U.1) (P.ideal U)
    (I.ideal U) (J.ideal U) (h U)

theorem le_of_scheme_sheaf_lem_18 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P I : X.IdealSheafData) :
    schemeSheafDef_21 k p P I ≤ schemeSheafDef_53 k p I := by
  intro U
  exact @le_of_ideal_lem_93 k _ _ _ (schemeDef_172 k p U.1) (P.ideal U) (I.ideal U)

noncomputable def schemeSheafDef_30 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P : X.IdealSheafData) : ℕ → X.IdealSheafData → X.IdealSheafData
  | 0, I => I
  | (r + 1), I => schemeSheafDef_21 k p P (schemeSheafDef_30 k p P r I)

@[simp] theorem eq_of_scheme_sheaf_lem_139 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P I : X.IdealSheafData) : schemeSheafDef_30 k p P 0 I = I :=
  rfl

theorem of_scheme_sheaf_lem_45 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P : X.IdealSheafData) (r : ℕ) (I : X.IdealSheafData) :
    schemeSheafDef_30 k p P (r + 1) I =
      schemeSheafDef_21 k p P (schemeSheafDef_30 k p P r I) :=
  rfl

theorem eq_of_scheme_sheaf_lem_85 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P I : X.IdealSheafData) :
    schemeSheafDef_30 k p P 1 I = schemeSheafDef_21 k p P I :=
  rfl

theorem of_scheme_sheaf_lem_256 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P : X.IdealSheafData) (r s : ℕ) (I : X.IdealSheafData) :
    schemeSheafDef_30 k p P (r + s) I =
      schemeSheafDef_30 k p P r (schemeSheafDef_30 k p P s I) := by
  induction r with
  | zero =>
      rw [Nat.zero_add, eq_of_scheme_sheaf_lem_139]
  | succ r ih =>
      have hrs : r + 1 + s = (r + s) + 1 := by omega
      rw [hrs, of_scheme_sheaf_lem_45, of_scheme_sheaf_lem_45, ih]

@[simp] theorem of_scheme_sheaf_lem_153 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P : X.IdealSheafData) (r : ℕ) (I : X.IdealSheafData) (U : X.affineOpens) :
    (schemeSheafDef_30 k p P r I).ideal U =
      @idealDef_24 k _ _ _ (schemeDef_172 k p U.1) (P.ideal U) r (I.ideal U) := by
  induction r with
  | zero =>
      rw [eq_of_scheme_sheaf_lem_139,
        @eq_of_ideal_lem_109 k _ _ _ (schemeDef_172 k p U.1) (P.ideal U) (I.ideal U)]
  | succ r ih =>
      rw [of_scheme_sheaf_lem_45, of_scheme_sheaf_lem_290, ih,
        @eq_of_ideal_lem_15 k _ _ _ (schemeDef_172 k p U.1) (P.ideal U) r (I.ideal U)]

theorem le_of_scheme_sheaf_lem_24 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P : X.IdealSheafData) (r : ℕ) (I : X.IdealSheafData) :
    I ≤ schemeSheafDef_30 k p P r I := by
  induction r with
  | zero => exact le_of_eq (eq_of_scheme_sheaf_lem_139 k p P I).symm
  | succ r ih =>
      rw [of_scheme_sheaf_lem_45]
      exact le_trans ih (le_of_scheme_sheaf_lem_73 k p P (schemeSheafDef_30 k p P r I))

theorem mono_of_scheme_sheaf_lem_2 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P : X.IdealSheafData) (r : ℕ) :
    Monotone (schemeSheafDef_30 k p P r) := by
  induction r with
  | zero =>
      intro I J h
      rw [eq_of_scheme_sheaf_lem_139, eq_of_scheme_sheaf_lem_139]
      exact h
  | succ r ih =>
      intro I J h
      rw [of_scheme_sheaf_lem_45, of_scheme_sheaf_lem_45]
      exact mono_of_scheme_sheaf_lem k p P (ih h)

theorem le_of_scheme_sheaf_lem_53 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P : X.IdealSheafData) {r r' : ℕ} (h : r ≤ r') (I : X.IdealSheafData) :
    schemeSheafDef_30 k p P r I ≤ schemeSheafDef_30 k p P r' I := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [of_scheme_sheaf_lem_256 k p P r s I]
  exact mono_of_scheme_sheaf_lem_2 k p P r (le_of_scheme_sheaf_lem_24 k p P s I)

theorem le_of_scheme_sheaf_lem_80 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P : X.IdealSheafData) (r : ℕ) (I : X.IdealSheafData) :
    schemeSheafDef_30 k p P r I ≤ schemeSheafDef_58 k p r I := by
  induction r with
  | zero =>
      exact le_of_eq
        ((eq_of_scheme_sheaf_lem_139 k p P I).trans (eq_of_scheme_sheaf_lem_14 k p I).symm)
  | succ r ih =>
      rw [of_scheme_sheaf_lem_45, eq_of_scheme_sheaf_lem_148]
      exact le_trans
        (le_of_scheme_sheaf_lem_18 k p P (schemeSheafDef_30 k p P r I))
        (mono_of_scheme_lem k p ih)

end AuxNs6572
