import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart10
import Reductions.SchemesCurves.SchemesCurvesNs936IdealLe82
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace SchemesCurvesNs936

theorem schemes_curves_le_of_scheme_lem_28 (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) :
    U ≤ p ⁻¹ᵁ ⊤ := by
  intro _ _
  trivial

noncomputable def schemeDef_282 (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) : k →+* Γ(X, U) :=
  ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appLE ⊤ U (schemes_curves_le_of_scheme_lem_28 k p U)).hom

theorem scheme_eq_lem_26 (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) :
    schemeDef_282 k p U =
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appLE ⊤ U (schemes_curves_le_of_scheme_lem_28 k p U)).hom :=
  rfl

theorem schemes_curves_eq_of_scheme_lem_606 (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) {U V : X.Opens} (h : V ≤ U) :
    (X.presheaf.map (homOfLE h).op).hom.comp (schemeDef_282 k p U) =
      schemeDef_282 k p V := by
  have key : ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appLE ⊤ U (schemes_curves_le_of_scheme_lem_28 k p U)) ≫
      X.presheaf.map (homOfLE h).op =
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appLE ⊤ V (schemes_curves_le_of_scheme_lem_28 k p V) := by
    rw [Category.assoc, Scheme.Hom.appLE_map]
  rw [scheme_eq_lem_26 k p U, scheme_eq_lem_26 k p V, ← CommRingCat.hom_comp, key]

theorem schemes_curves_eq_of_scheme_lem_506 (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) {U V : X.Opens} (h : V ≤ U) (a : k) :
    (X.presheaf.map (homOfLE h).op).hom (schemeDef_282 k p U a) =
      schemeDef_282 k p V a :=
  DFunLike.congr_fun (schemes_curves_eq_of_scheme_lem_606 k p h) a

@[reducible] noncomputable def schemesCurvesDef_540 (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) : Algebra k Γ(X, U) :=
  (schemeDef_282 k p U).toAlgebra

theorem schemes_curves_eq_of_scheme_lem_832 (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) :
    @algebraMap k Γ(X, U) _ _ (schemesCurvesDef_540 k p U) = schemeDef_282 k p U :=
  rfl

theorem schemes_curves_prop_lem_1158 (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) (f : Γ(X, U))
    [Algebra k Γ(X, U)] [Algebra k Γ(X, X.basicOpen f)]
    [Algebra Γ(X, U) Γ(X, X.basicOpen f)]
    (hU : algebraMap k Γ(X, U) = schemeDef_282 k p U)
    (hV : algebraMap k Γ(X, X.basicOpen f) = schemeDef_282 k p (X.basicOpen f))
    (hres : algebraMap Γ(X, U) Γ(X, X.basicOpen f) =
      (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom) :
    IsScalarTower k Γ(X, U) Γ(X, X.basicOpen f) :=
  IsScalarTower.of_algebraMap_eq fun x => by
    rw [hV, hres, hU, schemes_curves_eq_of_scheme_lem_506]

theorem SchemeStruct38 (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (U : X.affineOpens)
    [Algebra k Γ(X, U.1)] (h : algebraMap k Γ(X, U.1) = schemeDef_282 k p U.1) :
    Algebra.FiniteType k Γ(X, U.1) := by
  have hft : (p.appLE ⊤ U.1 (schemes_curves_le_of_scheme_lem_28 k p U.1)).hom.FiniteType := by
    apply Scheme.Hom.finiteType_appLE p (isAffineOpen_top _) U.2
  have hcomp : (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom = RingHom.id _ := by
    rw [← CommRingCat.hom_comp, Iso.hom_inv_id, CommRingCat.hom_id]
  have hsurj : Function.Surjective ⇑(Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom := fun y =>
    ⟨(Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom y, DFunLike.congr_fun hcomp y⟩
  have hiso : (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom.FiniteType :=
    RingHom.FiniteType.of_surjective _ hsurj
  have hst : (schemeDef_282 k p U.1).FiniteType := by
    rw [scheme_eq_lem_26, CommRingCat.hom_comp]
    exact hft.comp hiso
  have hinst : ‹Algebra k Γ(X, U.1)› = (schemeDef_282 k p U.1).toAlgebra :=
    Algebra.algebra_ext _ _ fun r => DFunLike.congr_fun h r
  rw [hinst]
  exact hst

theorem schemes_curves_prop_lem_690 (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (U : X.affineOpens)
    [Algebra k Γ(X, U.1)] (h : algebraMap k Γ(X, U.1) = schemeDef_282 k p U.1) :
    IsNoetherianRing Γ(X, U.1) := by
  have : Algebra.FiniteType k Γ(X, U.1) := SchemeStruct38 k p U h
  exact Algebra.FiniteType.isNoetherianRing k Γ(X, U.1)

theorem schemes_curves_finite_of_scheme_lem_8 (k : Type u) [CommRing k]
    [IsNoetherianRing k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType p] (U : X.affineOpens) [Algebra k Γ(X, U.1)]
    (h : algebraMap k Γ(X, U.1) = schemeDef_282 k p U.1) :
    Module.FinitePresentation Γ(X, U.1) (KaehlerDifferential k Γ(X, U.1)) := by
  have : Algebra.FiniteType k Γ(X, U.1) := SchemeStruct38 k p U h
  have : IsNoetherianRing Γ(X, U.1) := schemes_curves_prop_lem_690 k p U h
  have : Module.Finite Γ(X, U.1) (KaehlerDifferential k Γ(X, U.1)) := inferInstance
  exact Module.finitePresentation_of_finite ..

private theorem ideal_eq_of_scheme_lem_84 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) :
    ∀ (U : X.affineOpens) (f : Γ(X, U.1)),
      Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom
          (@idealIdealDef_28 k _ _ _ (schemesCurvesDef_540 k p U.1) (I.ideal U)) =
        @idealIdealDef_28 k _ _ _ (schemesCurvesDef_540 k p (X.affineBasicOpen f).1)
          (I.ideal (X.affineBasicOpen f)) := by
  intro U f
  let polynomial_rings_prop_of_matrix_det_lem_4 : Algebra k Γ(X, U.1) := schemesCurvesDef_540 k p U.1
  let h_step_hyp_62960 : Algebra k Γ(X, X.basicOpen f) := schemesCurvesDef_540 k p (X.basicOpen f)
  let h_step_hyp_36604 : Algebra Γ(X, U.1) Γ(X, X.basicOpen f) :=
    (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom.toAlgebra
  have h_finrank_hyp_4 : IsScalarTower k Γ(X, U.1) Γ(X, X.basicOpen f) :=
    schemes_curves_prop_lem_1158 k p U.1 f rfl rfl rfl
  have hloc : IsLocalization.Away f Γ(X, X.basicOpen f) := U.2.isLocalization_basicOpen f
  have hfp : Module.FinitePresentation Γ(X, U.1) (KaehlerDifferential k Γ(X, U.1)) :=
    schemes_curves_finite_of_scheme_lem_8 k p U rfl
  have hI : Ideal.map (algebraMap Γ(X, U.1) Γ(X, X.basicOpen f)) (I.ideal U) =
      I.ideal (X.affineBasicOpen f) := I.map_ideal_basicOpen U f
  have key := ideal_eq_lem_224 (k := k) (S' := Γ(X, X.basicOpen f)) f (I.ideal U)
  exact key.trans (congrArg (@idealIdealDef_28 k _ Γ(X, X.basicOpen f) _ h_step_hyp_62960) hI)

noncomputable def idealIdealSchemeDef_22 (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData) :
    X.IdealSheafData where
  ideal U := @idealIdealDef_28 k _ _ _ (schemesCurvesDef_540 k p U.1) (I.ideal U)
  map_ideal_basicOpen := ideal_eq_of_scheme_lem_84 k p I

@[simp] theorem schemes_curves_eq_of_ideal_scheme_lem_344 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (U : X.affineOpens) :
    (idealIdealSchemeDef_22 k p I).ideal U = @idealIdealDef_28 k _ _ _ (schemesCurvesDef_540 k p U.1) (I.ideal U) :=
  rfl

theorem schemes_curves_le_of_ideal_scheme_lem_186 (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData) :
    I ≤ idealIdealSchemeDef_22 k p I := by
  have h : ∀ U : X.affineOpens, I.ideal U ≤ (idealIdealSchemeDef_22 k p I).ideal U := by
    intro U
    exact @schemes_curves_le_of_ideal_lem_54 k _ _ _ (schemesCurvesDef_540 k p U.1) (I.ideal U)
  exact h

theorem mono_prop_of_scheme_lem (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] :
    Monotone (idealIdealSchemeDef_22 k p) := by
  intro I J h
  have key : ∀ U : X.affineOpens,
      (idealIdealSchemeDef_22 k p I).ideal U ≤ (idealIdealSchemeDef_22 k p J).ideal U := by
    intro U
    have hU : I.ideal U ≤ J.ideal U := h U
    rw [schemes_curves_eq_of_ideal_scheme_lem_344, schemes_curves_eq_of_ideal_scheme_lem_344]
    exact @schemes_curves_le_of_ideal_lem_48 k _ _ _ (schemesCurvesDef_540 k p U.1) _ _ hU
  exact key

theorem schemes_curves_le_of_ideal_scheme_lem_2 (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I J : X.IdealSheafData) :
    idealIdealSchemeDef_22 k p (I * J) ≤ I * idealIdealSchemeDef_22 k p J ⊔ J * idealIdealSchemeDef_22 k p I := by
  have h : ∀ U : X.affineOpens,
      (idealIdealSchemeDef_22 k p (I * J)).ideal U ≤
        (I * idealIdealSchemeDef_22 k p J ⊔ J * idealIdealSchemeDef_22 k p I).ideal U := by
    intro U
    have hmul : ∀ A B : X.IdealSheafData, (A * B).ideal U = A.ideal U * B.ideal U := by
      intro A B
      simp [Scheme.IdealSheafData.ideal_mul]
    have key := @schemes_curves_le_of_ideal_lem_148 k _ Γ(X, U.1) _ (schemesCurvesDef_540 k p U.1)
      (I.ideal U) (J.ideal U)
    have h1 : (idealIdealSchemeDef_22 k p (I * J)).ideal U =
        @idealIdealDef_28 k _ _ _ (schemesCurvesDef_540 k p U.1) (I.ideal U * J.ideal U) := by
      rw [schemes_curves_eq_of_ideal_scheme_lem_344, hmul]
    have h2 : @idealIdealDef_28 k _ _ _ (schemesCurvesDef_540 k p U.1) (I.ideal U) =
        (idealIdealSchemeDef_22 k p I).ideal U := (schemes_curves_eq_of_ideal_scheme_lem_344 k p I U).symm
    have h3 : @idealIdealDef_28 k _ _ _ (schemesCurvesDef_540 k p U.1) (J.ideal U) =
        (idealIdealSchemeDef_22 k p J).ideal U := (schemes_curves_eq_of_ideal_scheme_lem_344 k p J U).symm
    rw [h1]
    refine key.trans (sup_le ?_ ?_)
    · rw [h3, ← hmul]
      exact Scheme.IdealSheafData.le_def.mp le_sup_left U
    · rw [h2, ← hmul]
      exact Scheme.IdealSheafData.le_def.mp le_sup_right U
  exact h

theorem schemes_curves_le_of_ideal_scheme_lem_94 (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData) (n : ℕ) :
    idealIdealSchemeDef_22 k p (I ^ (n + 1)) ≤ I ^ n * idealIdealSchemeDef_22 k p I := by
  have key : ∀ U : X.affineOpens,
      (idealIdealSchemeDef_22 k p (I ^ (n + 1))).ideal U ≤ (I ^ n * idealIdealSchemeDef_22 k p I).ideal U := by
    intro U
    have hmul : ∀ A B : X.IdealSheafData, (A * B).ideal U = A.ideal U * B.ideal U := by
      intro A B
      simp [Scheme.IdealSheafData.ideal_mul]
    have deriv_coeff_nat_deg_le_lem_6 : ∀ m : ℕ, (I ^ m).ideal U = I.ideal U ^ m := fun m =>
      congrFun (Scheme.IdealSheafData.ideal_pow I m) U
    rw [hmul, schemes_curves_eq_of_ideal_scheme_lem_344, schemes_curves_eq_of_ideal_scheme_lem_344, deriv_coeff_nat_deg_le_lem_6, deriv_coeff_nat_deg_le_lem_6]
    exact @schemes_curves_le_of_ideal_lem_100 k _ _ _ (schemesCurvesDef_540 k p U.1) (I.ideal U) n
  exact key

noncomputable def idealAbsDef_28 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] :
    ℕ → X.IdealSheafData → X.IdealSheafData
  | 0, I => I
  | (r + 1), I => idealIdealSchemeDef_22 k p (idealAbsDef_28 k p r I)

@[simp] theorem schemes_curves_eq_of_ideal_scheme_lem_36 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) : idealAbsDef_28 k p 0 I = I :=
  rfl

theorem schemes_curves_eq_of_ideal_scheme_lem_434 (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (r : ℕ) (I : X.IdealSheafData) :
    idealAbsDef_28 k p (r + 1) I = idealIdealSchemeDef_22 k p (idealAbsDef_28 k p r I) :=
  rfl

theorem schemes_curves_eq_of_ideal_scheme_lem_162 (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData) :
    idealAbsDef_28 k p 1 I = idealIdealSchemeDef_22 k p I :=
  rfl

theorem schemes_curves_eq_of_ideal_scheme_lem_680 (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (r s : ℕ) (I : X.IdealSheafData) :
    idealAbsDef_28 k p (r + s) I =
      idealAbsDef_28 k p r (idealAbsDef_28 k p s I) := by
  induction r with
  | zero => rw [Nat.zero_add, schemes_curves_eq_of_ideal_scheme_lem_36]
  | succ n ih =>
      rw [add_right_comm, schemes_curves_eq_of_ideal_scheme_lem_434, schemes_curves_eq_of_ideal_scheme_lem_434, ih]

@[simp] theorem schemes_curves_eq_of_ideal_scheme_lem_632 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (r : ℕ)
    (I : X.IdealSheafData) (U : X.affineOpens) :
    (idealAbsDef_28 k p r I).ideal U =
      @idealAbsDef_12 k _ _ _ (schemesCurvesDef_540 k p U.1) r (I.ideal U) := by
  induction r with
  | zero =>
      rw [schemes_curves_eq_of_ideal_scheme_lem_36,
        @schemes_curves_eq_of_ideal_lem_372 k _ _ _ (schemesCurvesDef_540 k p U.1) (I.ideal U)]
  | succ n ih =>
      rw [schemes_curves_eq_of_ideal_scheme_lem_434, schemes_curves_eq_of_ideal_scheme_lem_344, ih,
        @schemes_curves_eq_of_ideal_lem_148 k _ _ _ (schemesCurvesDef_540 k p U.1) n (I.ideal U)]

theorem schemes_curves_le_of_ideal_scheme_lem_76 (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (r : ℕ) (I : X.IdealSheafData) :
    I ≤ idealAbsDef_28 k p r I := by
  induction r with
  | zero => exact le_rfl
  | succ n ih =>
    rw [schemes_curves_eq_of_ideal_scheme_lem_434]
    exact le_trans ih (schemes_curves_le_of_ideal_scheme_lem_186 k p (idealAbsDef_28 k p n I))

theorem mono_prop_of_scheme_lem_2 (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (r : ℕ) :
    Monotone (idealAbsDef_28 k p r) := by
  induction r with
  | zero =>
    intro I J h
    exact h
  | succ n ih =>
    intro I J h
    rw [schemes_curves_eq_of_ideal_scheme_lem_434, schemes_curves_eq_of_ideal_scheme_lem_434]
    exact mono_prop_of_scheme_lem k p (ih h)

end SchemesCurvesNs936
