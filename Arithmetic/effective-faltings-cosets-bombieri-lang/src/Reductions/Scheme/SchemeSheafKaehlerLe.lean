import Mathlib
import Reductions.Derivation.DerivationKaehlerSubmoduleMem3
import Reductions.Derivation.DerivationKaehlerIdealLe
import Reductions.Scheme.SchemeSheafIdealEq4

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace AuxNs6572

theorem le_of_scheme_lem_19 (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) :
    U ≤ p ⁻¹ᵁ ⊤ := by
  intro _ _
  trivial

noncomputable def schemeRingHomDef_31 (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) : k →+* Γ(X, U) :=
  ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appLE ⊤ U (le_of_scheme_lem_19 k p U)).hom

theorem scheme_lem_8 (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) :
    schemeRingHomDef_31 k p U =
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appLE ⊤ U (le_of_scheme_lem_19 k p U)).hom :=
  rfl

theorem of_scheme_lem_267 (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) {U V : X.Opens} (h : V ≤ U) :
    (X.presheaf.map (homOfLE h).op).hom.comp (schemeRingHomDef_31 k p U) =
      schemeRingHomDef_31 k p V := by
  have key : ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appLE ⊤ U (le_of_scheme_lem_19 k p U)) ≫
      X.presheaf.map (homOfLE h).op =
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appLE ⊤ V (le_of_scheme_lem_19 k p V) := by
    rw [Category.assoc, Scheme.Hom.appLE_map]
  rw [scheme_lem_8 k p U, scheme_lem_8 k p V, ← CommRingCat.hom_comp, key]

theorem of_scheme_lem_215 (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) {U V : X.Opens} (h : V ≤ U) (a : k) :
    (X.presheaf.map (homOfLE h).op).hom (schemeRingHomDef_31 k p U a) =
      schemeRingHomDef_31 k p V a :=
  DFunLike.congr_fun (of_scheme_lem_267 k p h) a

@[reducible] noncomputable def schemeDef_172 (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) : Algebra k Γ(X, U) :=
  (schemeRingHomDef_31 k p U).toAlgebra

theorem alg_hom_eq_of_scheme_lem_2 (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) :
    @algebraMap k Γ(X, U) _ _ (schemeDef_172 k p U) = schemeRingHomDef_31 k p U :=
  rfl

theorem aux_lem_23479 (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) (f : Γ(X, U))
    [Algebra k Γ(X, U)] [Algebra k Γ(X, X.basicOpen f)]
    [Algebra Γ(X, U) Γ(X, X.basicOpen f)]
    (hU : algebraMap k Γ(X, U) = schemeRingHomDef_31 k p U)
    (hV : algebraMap k Γ(X, X.basicOpen f) = schemeRingHomDef_31 k p (X.basicOpen f))
    (hres : algebraMap Γ(X, U) Γ(X, X.basicOpen f) =
      (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom) :
    IsScalarTower k Γ(X, U) Γ(X, X.basicOpen f) :=
  IsScalarTower.of_algebraMap_eq fun x => by
    rw [hV, hres, hU, of_scheme_lem_215]

theorem of_scheme_alg_hom_lem_6 (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (U : X.affineOpens)
    [Algebra k Γ(X, U.1)] (h : algebraMap k Γ(X, U.1) = schemeRingHomDef_31 k p U.1) :
    Algebra.FiniteType k Γ(X, U.1) := by
  have hft : (p.appLE ⊤ U.1 (le_of_scheme_lem_19 k p U.1)).hom.FiniteType := by
    apply Scheme.Hom.finiteType_appLE p (isAffineOpen_top _) U.2
  have hcomp : (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom = RingHom.id _ := by
    rw [← CommRingCat.hom_comp, Iso.hom_inv_id, CommRingCat.hom_id]
  have hsurj : Function.Surjective ⇑(Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom := fun y =>
    ⟨(Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom y, DFunLike.congr_fun hcomp y⟩
  have hiso : (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom.FiniteType :=
    RingHom.FiniteType.of_surjective _ hsurj
  have hst : (schemeRingHomDef_31 k p U.1).FiniteType := by
    rw [scheme_lem_8, CommRingCat.hom_comp]
    exact hft.comp hiso
  have hinst : ‹Algebra k Γ(X, U.1)› = (schemeRingHomDef_31 k p U.1).toAlgebra :=
    Algebra.algebra_ext _ _ fun r => DFunLike.congr_fun h r
  rw [hinst]
  exact hst

theorem aux_lem_14163 (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (U : X.affineOpens)
    [Algebra k Γ(X, U.1)] (h : algebraMap k Γ(X, U.1) = schemeRingHomDef_31 k p U.1) :
    IsNoetherianRing Γ(X, U.1) := by
  have : Algebra.FiniteType k Γ(X, U.1) := of_scheme_alg_hom_lem_6 k p U h
  exact Algebra.FiniteType.isNoetherianRing k Γ(X, U.1)

theorem kaehler_of_scheme_alg_hom_lem (k : Type u) [CommRing k]
    [IsNoetherianRing k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType p] (U : X.affineOpens) [Algebra k Γ(X, U.1)]
    (h : algebraMap k Γ(X, U.1) = schemeRingHomDef_31 k p U.1) :
    Module.FinitePresentation Γ(X, U.1) (KaehlerDifferential k Γ(X, U.1)) := by
  have : Algebra.FiniteType k Γ(X, U.1) := of_scheme_alg_hom_lem_6 k p U h
  have : IsNoetherianRing Γ(X, U.1) := aux_lem_14163 k p U h
  have : Module.Finite Γ(X, U.1) (KaehlerDifferential k Γ(X, U.1)) := inferInstance
  exact Module.finitePresentation_of_finite ..

private theorem ideal_of_scheme_sheaf_lem_3 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) :
    ∀ (U : X.affineOpens) (f : Γ(X, U.1)),
      Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom
          (@idealDef_67 k _ _ _ (schemeDef_172 k p U.1) (I.ideal U)) =
        @idealDef_67 k _ _ _ (schemeDef_172 k p (X.affineBasicOpen f).1)
          (I.ideal (X.affineBasicOpen f)) := by
  intro U f
  let aux_sym_1971 : Algebra k Γ(X, U.1) := schemeDef_172 k p U.1
  let h_step_55734 : Algebra k Γ(X, X.basicOpen f) := schemeDef_172 k p (X.basicOpen f)
  let h_step_32302 : Algebra Γ(X, U.1) Γ(X, X.basicOpen f) :=
    (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom.toAlgebra
  have h_step_7012 : IsScalarTower k Γ(X, U.1) Γ(X, X.basicOpen f) :=
    aux_lem_23479 k p U.1 f rfl rfl rfl
  have hloc : IsLocalization.Away f Γ(X, X.basicOpen f) := U.2.isLocalization_basicOpen f
  have hfp : Module.FinitePresentation Γ(X, U.1) (KaehlerDifferential k Γ(X, U.1)) :=
    kaehler_of_scheme_alg_hom_lem k p U rfl
  have hI : Ideal.map (algebraMap Γ(X, U.1) Γ(X, X.basicOpen f)) (I.ideal U) =
      I.ideal (X.affineBasicOpen f) := I.map_ideal_basicOpen U f
  have key := ideal_alg_hom_eq_of_kaehler_lem (k := k) (S' := Γ(X, X.basicOpen f)) f (I.ideal U)
  exact key.trans (congrArg (@idealDef_67 k _ Γ(X, X.basicOpen f) _ h_step_55734) hI)

noncomputable def schemeSheafDef_53 (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData) :
    X.IdealSheafData where
  ideal U := @idealDef_67 k _ _ _ (schemeDef_172 k p U.1) (I.ideal U)
  map_ideal_basicOpen := ideal_of_scheme_sheaf_lem_3 k p I

@[simp] theorem eq_of_scheme_sheaf_lem_120 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (U : X.affineOpens) :
    (schemeSheafDef_53 k p I).ideal U = @idealDef_67 k _ _ _ (schemeDef_172 k p U.1) (I.ideal U) :=
  rfl

theorem le_of_scheme_sheaf_lem_98 (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData) :
    I ≤ schemeSheafDef_53 k p I := by
  have h : ∀ U : X.affineOpens, I.ideal U ≤ (schemeSheafDef_53 k p I).ideal U := by
    intro U
    exact @le_of_ideal_lem_43 k _ _ _ (schemeDef_172 k p U.1) (I.ideal U)
  exact h

theorem mono_of_scheme_lem (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] :
    Monotone (schemeSheafDef_53 k p) := by
  intro I J h
  have key : ∀ U : X.affineOpens,
      (schemeSheafDef_53 k p I).ideal U ≤ (schemeSheafDef_53 k p J).ideal U := by
    intro U
    have hU : I.ideal U ≤ J.ideal U := h U
    rw [eq_of_scheme_sheaf_lem_120, eq_of_scheme_sheaf_lem_120]
    exact @le_of_ideal_lem_40 k _ _ _ (schemeDef_172 k p U.1) _ _ hU
  exact key

theorem le_of_scheme_sheaf_lem_5 (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I J : X.IdealSheafData) :
    schemeSheafDef_53 k p (I * J) ≤ I * schemeSheafDef_53 k p J ⊔ J * schemeSheafDef_53 k p I := by
  have h : ∀ U : X.affineOpens,
      (schemeSheafDef_53 k p (I * J)).ideal U ≤
        (I * schemeSheafDef_53 k p J ⊔ J * schemeSheafDef_53 k p I).ideal U := by
    intro U
    have hmul : ∀ A B : X.IdealSheafData, (A * B).ideal U = A.ideal U * B.ideal U := by
      intro A B
      simp [Scheme.IdealSheafData.ideal_mul]
    have key := @le_of_ideal_lem_91 k _ Γ(X, U.1) _ (schemeDef_172 k p U.1)
      (I.ideal U) (J.ideal U)
    have h1 : (schemeSheafDef_53 k p (I * J)).ideal U =
        @idealDef_67 k _ _ _ (schemeDef_172 k p U.1) (I.ideal U * J.ideal U) := by
      rw [eq_of_scheme_sheaf_lem_120, hmul]
    have h2 : @idealDef_67 k _ _ _ (schemeDef_172 k p U.1) (I.ideal U) =
        (schemeSheafDef_53 k p I).ideal U := (eq_of_scheme_sheaf_lem_120 k p I U).symm
    have h3 : @idealDef_67 k _ _ _ (schemeDef_172 k p U.1) (J.ideal U) =
        (schemeSheafDef_53 k p J).ideal U := (eq_of_scheme_sheaf_lem_120 k p J U).symm
    rw [h1]
    refine key.trans (sup_le ?_ ?_)
    · rw [h3, ← hmul]
      exact Scheme.IdealSheafData.le_def.mp le_sup_left U
    · rw [h2, ← hmul]
      exact Scheme.IdealSheafData.le_def.mp le_sup_right U
  exact h

theorem le_of_scheme_sheaf_lem_55 (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData) (n : ℕ) :
    schemeSheafDef_53 k p (I ^ (n + 1)) ≤ I ^ n * schemeSheafDef_53 k p I := by
  have key : ∀ U : X.affineOpens,
      (schemeSheafDef_53 k p (I ^ (n + 1))).ideal U ≤ (I ^ n * schemeSheafDef_53 k p I).ideal U := by
    intro U
    have hmul : ∀ A B : X.IdealSheafData, (A * B).ideal U = A.ideal U * B.ideal U := by
      intro A B
      simp [Scheme.IdealSheafData.ideal_mul]
    have aux_sym_5406 : ∀ m : ℕ, (I ^ m).ideal U = I.ideal U ^ m := fun m =>
      congrFun (Scheme.IdealSheafData.ideal_pow I m) U
    rw [hmul, eq_of_scheme_sheaf_lem_120, eq_of_scheme_sheaf_lem_120, aux_sym_5406, aux_sym_5406]
    exact @le_of_ideal_lem_70 k _ _ _ (schemeDef_172 k p U.1) (I.ideal U) n
  exact key

noncomputable def schemeSheafDef_58 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] :
    ℕ → X.IdealSheafData → X.IdealSheafData
  | 0, I => I
  | (r + 1), I => schemeSheafDef_53 k p (schemeSheafDef_58 k p r I)

@[simp] theorem eq_of_scheme_sheaf_lem_14 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) : schemeSheafDef_58 k p 0 I = I :=
  rfl

theorem eq_of_scheme_sheaf_lem_148 (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (r : ℕ) (I : X.IdealSheafData) :
    schemeSheafDef_58 k p (r + 1) I = schemeSheafDef_53 k p (schemeSheafDef_58 k p r I) :=
  rfl

theorem eq_of_scheme_sheaf_lem_56 (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData) :
    schemeSheafDef_58 k p 1 I = schemeSheafDef_53 k p I :=
  rfl

theorem of_scheme_sheaf_lem_193 (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (r s : ℕ) (I : X.IdealSheafData) :
    schemeSheafDef_58 k p (r + s) I =
      schemeSheafDef_58 k p r (schemeSheafDef_58 k p s I) := by
  induction r with
  | zero => rw [Nat.zero_add, eq_of_scheme_sheaf_lem_14]
  | succ n ih =>
      rw [add_right_comm, eq_of_scheme_sheaf_lem_148, eq_of_scheme_sheaf_lem_148, ih]

@[simp] theorem of_scheme_sheaf_lem_181 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (r : ℕ)
    (I : X.IdealSheafData) (U : X.affineOpens) :
    (schemeSheafDef_58 k p r I).ideal U =
      @idealDef_43 k _ _ _ (schemeDef_172 k p U.1) r (I.ideal U) := by
  induction r with
  | zero =>
      rw [eq_of_scheme_sheaf_lem_14,
        @eq_of_ideal_lem_76 k _ _ _ (schemeDef_172 k p U.1) (I.ideal U)]
  | succ n ih =>
      rw [eq_of_scheme_sheaf_lem_148, eq_of_scheme_sheaf_lem_120, ih,
        @eq_of_ideal_lem_29 k _ _ _ (schemeDef_172 k p U.1) n (I.ideal U)]

theorem le_of_scheme_sheaf_lem_46 (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (r : ℕ) (I : X.IdealSheafData) :
    I ≤ schemeSheafDef_58 k p r I := by
  induction r with
  | zero => exact le_rfl
  | succ n ih =>
    rw [eq_of_scheme_sheaf_lem_148]
    exact le_trans ih (le_of_scheme_sheaf_lem_98 k p (schemeSheafDef_58 k p n I))

theorem mono_of_scheme_lem_2 (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (r : ℕ) :
    Monotone (schemeSheafDef_58 k p r) := by
  induction r with
  | zero =>
    intro I J h
    exact h
  | succ n ih =>
    intro I J h
    rw [eq_of_scheme_sheaf_lem_148, eq_of_scheme_sheaf_lem_148]
    exact mono_of_scheme_lem k p (ih h)

end AuxNs6572
