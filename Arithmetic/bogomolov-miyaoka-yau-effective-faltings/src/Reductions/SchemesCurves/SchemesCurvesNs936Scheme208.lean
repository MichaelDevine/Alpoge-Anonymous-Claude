import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq184
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme84
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme222
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs408
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart6
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936ClosedSchemeStruct14
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart26
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme284
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart45
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme252
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart42
import Reductions.SchemesCurves.OpensIndexedSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

def schemeDef_208 {X : Scheme.{u}} (k : Type u) [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) : k →+* ↑(X.presheaf.obj (Opposite.op ⊤)) :=
  RingHom.comp (Scheme.Hom.appTop p).hom (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom

private theorem scheme_eq_lem_358 (k : Type u) [Field k] (M : ℕ) (a : k) :
    ∃ f : schemeDef_252 k M ⟶ schemeDef_252 k M,
      f ≫ schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
          schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) ∧
        (∀ b : Fin M, schemeDef_82 f (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)) =
          AffineSpace.coord (Spec (CommRingCat.of k))
            (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))) ∧
        (ConcreteCategory.hom (Scheme.Hom.appTop f)) (schemesCurvesDef_736 k M) =
          schemesCurvesDef_736 k M +
            schemeDef_208 k (schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin 1))) a := by
  refine ⟨AffineSpace.homOfVector (schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
      (fun i : ULift.{u, 0} (Fin M ⊕ Fin 1) =>
        Sum.elim
          (fun b : Fin M =>
            AffineSpace.coord (Spec (CommRingCat.of k))
              (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)))
          (fun j : Fin 1 =>
            AffineSpace.coord (Spec (CommRingCat.of k))
                (⟨Sum.inr j⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)) +
              schemeDef_208 k (schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin 1))) a)
          i.down),
    ?_, ?_, ?_⟩
  · simp
  · intro b
    simp [schemes_curves_eq_of_scheme_lem_966]
  · simp

def schemesCurvesDef_588 (k : Type u) [Field k] (M : ℕ) (a : k) : schemeDef_252 k M ⟶ schemeDef_252 k M :=
  (scheme_eq_lem_358 k M a).choose

@[simp]
theorem schemes_curves_eq_lem_3120 (k : Type u) [Field k] (M : ℕ) (a : k) :
    schemesCurvesDef_588 k M a ≫ schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
      schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) :=
  (scheme_eq_lem_358 k M a).choose_spec.1

theorem schemes_curves_eq_of_scheme_lem_736 (k : Type u) [Field k] (M : ℕ) (a : k) {Z : Scheme.{u}}
    (g : Spec (CommRingCat.of k) ⟶ Z) :
    schemesCurvesDef_588 k M a ≫ schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) ≫ g =
      schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) ≫ g := by
  rw [← Category.assoc, schemes_curves_eq_lem_3120]

theorem schemes_curves_eq_lem_424 (k : Type u) [Field k] (M : ℕ) (a : k) (b : Fin M) :
    schemeDef_82 (schemesCurvesDef_588 k M a) (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)) =
      AffineSpace.coord (Spec (CommRingCat.of k))
        (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)) :=
  (scheme_eq_lem_358 k M a).choose_spec.2.1 b

theorem scheme_eq_lem_48 (k : Type u) [Field k] (M : ℕ) (a : k) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (schemesCurvesDef_588 k M a))) (schemesCurvesDef_736 k M) =
      schemesCurvesDef_736 k M +
        schemeDef_208 k (schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin 1))) a :=
  (scheme_eq_lem_358 k M a).choose_spec.2.2

private theorem scheme_eq_lem_94 (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (a : k) :
    schemeDef_208 k p a =
      (ConcreteCategory.hom (Scheme.Hom.appTop p))
        ((ConcreteCategory.hom (Scheme.ΓSpecIso (CommRingCat.of k)).inv) a) :=
  rfl

private theorem scheme_eq_lem_190 (k : Type u) [Field k] {X Y : Scheme.{u}}
    (f : X ⟶ Y) (p : Y ⟶ Spec (CommRingCat.of k)) (a : k) :
    (ConcreteCategory.hom (Scheme.Hom.appTop f)) (schemeDef_208 k p a) =
      schemeDef_208 k (f ≫ p) a := by
  rw [scheme_eq_lem_94, scheme_eq_lem_94, Scheme.Hom.comp_appTop,
    CommRingCat.comp_apply]

private theorem schemes_curves_eq_of_scheme_lem_346 (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (a : k) :
    schemeDef_208 k p (-a) = -schemeDef_208 k p a :=
  map_neg (schemeDef_208 k p) a

theorem schemes_curves_eq_lem_3884 (k : Type u) [Field k] (M : ℕ) (a : k) :
    schemesCurvesDef_588 k M a ≫ schemesCurvesDef_588 k M (-a) = 𝟙 (schemeDef_252 k M) := by
  have h_step_hyp_11072 : ∀ b : k,
      schemesCurvesDef_588 k M b ≫ schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
        schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) := schemes_curves_eq_lem_3120 k M
  have hconst : ∀ b c : k,
      (ConcreteCategory.hom (Scheme.Hom.appTop (schemesCurvesDef_588 k M b)))
          (schemeDef_208 k (schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin 1))) c) =
        schemeDef_208 k (schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin 1))) c := by
    intro b c
    rw [scheme_eq_lem_190, h_step_hyp_11072 b]
  have H0 : (schemesCurvesDef_588 k M a ≫ schemesCurvesDef_588 k M (-a)) ≫
      schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
      𝟙 (schemeDef_252 k M) ≫ schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) := by
    rw [Category.assoc, h_step_hyp_11072, h_step_hyp_11072, Category.id_comp]
  have H : ∀ i : ULift.{u, 0} (Fin M ⊕ Fin 1),
      (ConcreteCategory.hom (Scheme.Hom.appTop (schemesCurvesDef_588 k M a ≫ schemesCurvesDef_588 k M (-a))))
          (AffineSpace.coord (Spec (CommRingCat.of k)) i) =
        (ConcreteCategory.hom (Scheme.Hom.appTop (𝟙 (schemeDef_252 k M))))
          (AffineSpace.coord (Spec (CommRingCat.of k)) i) := by
    rintro ⟨b | j⟩
    · have h1 := schemes_curves_eq_lem_424 k M a b
      have h2 := schemes_curves_eq_lem_424 k M (-a) b
      rw [schemes_curves_eq_of_scheme_lem_966] at h1 h2
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, h2, h1, Scheme.Hom.id_appTop,
        CommRingCat.id_apply]
    · have h1 := scheme_eq_lem_48 k M a
      have h2 := scheme_eq_lem_48 k M (-a)
      rw [← schemes_curves_eq_lem_444 k M j, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, h2,
        map_add, h1, hconst, map_neg, Scheme.Hom.id_appTop, CommRingCat.id_apply,
        add_neg_cancel_right]
  apply AffineSpace.hom_ext
  · exact H0
  · exact H

theorem schemes_curves_eq_lem_176 (k : Type u) [Field k] (M : ℕ) (a : k) :
    schemesCurvesDef_588 k M (-a) ≫ schemesCurvesDef_588 k M a = 𝟙 (schemeDef_252 k M) := by
  have h1 : (schemesCurvesDef_588 k M (-a) ≫ schemesCurvesDef_588 k M a) ≫
      schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
      𝟙 (schemeDef_252 k M) ≫ schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) := by
    rw [Category.assoc, schemes_curves_eq_lem_3120, schemes_curves_eq_lem_3120, Category.id_comp]
  have h2 : ∀ i : ULift.{u, 0} (Fin M ⊕ Fin 1),
      (ConcreteCategory.hom (Scheme.Hom.appTop (schemesCurvesDef_588 k M (-a) ≫ schemesCurvesDef_588 k M a)))
          (AffineSpace.coord (Spec (CommRingCat.of k)) i) =
        (ConcreteCategory.hom (Scheme.Hom.appTop (𝟙 (schemeDef_252 k M))))
          (AffineSpace.coord (Spec (CommRingCat.of k)) i) := by
    intro i
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, Scheme.Hom.id_appTop,
      CommRingCat.id_apply]
    obtain ⟨i⟩ := i
    cases i with
    | inl b =>
      have hg : (ConcreteCategory.hom (Scheme.Hom.appTop (schemesCurvesDef_588 k M a)))
          (AffineSpace.coord (Spec (CommRingCat.of k))
            (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))) =
          AffineSpace.coord (Spec (CommRingCat.of k))
            (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)) := by
        have h := schemes_curves_eq_lem_424 k M a b
        rwa [schemes_curves_eq_of_scheme_lem_966] at h
      have hf : (ConcreteCategory.hom (Scheme.Hom.appTop (schemesCurvesDef_588 k M (-a))))
          (AffineSpace.coord (Spec (CommRingCat.of k))
            (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))) =
          AffineSpace.coord (Spec (CommRingCat.of k))
            (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)) := by
        have h := schemes_curves_eq_lem_424 k M (-a) b
        rwa [schemes_curves_eq_of_scheme_lem_966] at h
      rw [hg, hf]
    | inr j =>
      rw [← schemes_curves_eq_lem_444 k M j, scheme_eq_lem_48, map_add,
        scheme_eq_lem_48, scheme_eq_lem_190, schemes_curves_eq_lem_3120,
        schemes_curves_eq_of_scheme_lem_346]
      ring
  exact AffineSpace.hom_ext h1 h2

def schemesCurvesDef_96 (k : Type u) [Field k] (M : ℕ) (a : k) : schemeDef_252 k M ≅ schemeDef_252 k M where
  hom := schemesCurvesDef_588 k M a
  inv := schemesCurvesDef_588 k M (-a)
  hom_inv_id := schemes_curves_eq_lem_3884 k M a
  inv_hom_id := schemes_curves_eq_lem_176 k M a

@[simp]
theorem schemes_curves_eq_lem_4062 (k : Type u) [Field k] (M : ℕ) (a : k) :
    (schemesCurvesDef_96 k M a).hom = schemesCurvesDef_588 k M a := rfl

@[simp]
theorem schemes_curves_eq_lem_3780 (k : Type u) [Field k] (M : ℕ) (a : k) :
    (schemesCurvesDef_96 k M a).inv = schemesCurvesDef_588 k M (-a) := rfl

private theorem closed_scheme_eq_lem (k : Type u) [Field k] (M : ℕ) (a : k) :
    ∃ f : schemeDef_222 k (ULift.{u, 0} (Fin M)) ⟶ schemeDef_252 k M,
      f ≫ schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
          schemesCurvesDef_584 k (ULift.{u, 0} (Fin M)) ∧
        IsClosedImmersion f ∧
        f ≫ schemesCurvesDef_216 k M 1 = 𝟙 (schemeDef_222 k (ULift.{u, 0} (Fin M))) ∧
        (ConcreteCategory.hom (Scheme.Hom.appTop f)) (schemesCurvesDef_736 k M) =
          schemeDef_208 k (schemesCurvesDef_584 k (ULift.{u, 0} (Fin M))) a := by
  refine ⟨AffineSpace.homOfVector (schemesCurvesDef_584 k (ULift.{u, 0} (Fin M)))
      (fun i : ULift.{u, 0} (Fin M ⊕ Fin 1) =>
        Sum.elim
          (fun b : Fin M =>
            AffineSpace.coord (Spec (CommRingCat.of k)) (⟨b⟩ : ULift.{u, 0} (Fin M)))
          (fun _ : Fin 1 =>
            schemeDef_208 k (schemesCurvesDef_584 k (ULift.{u, 0} (Fin M))) a)
          i.down),
    ?_, ?_, ?_, ?_⟩
  · simp
  · refine closed_prop_of_scheme_lem_20 _ ?_ ?_
    · simp
    · rintro ⟨b⟩
      exact ⟨AffineSpace.coord (Spec (CommRingCat.of k))
        (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)), by simp⟩
  · apply AffineSpace.hom_ext
    · rw [Category.assoc, schemes_curves_eq_lem_4108]
      simp
    · rintro ⟨b⟩
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, schemes_curves_eq_lem_2366]
      simp
  · simp

def schemesCurvesDef_178 (k : Type u) [Field k] (M : ℕ) (a : k) :
    schemeDef_222 k (ULift.{u, 0} (Fin M)) ⟶ schemeDef_252 k M :=
  (closed_scheme_eq_lem k M a).choose

@[simp]
theorem schemes_curves_eq_lem_3070 (k : Type u) [Field k] (M : ℕ) (a : k) :
    schemesCurvesDef_178 k M a ≫ schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
      schemesCurvesDef_584 k (ULift.{u, 0} (Fin M)) :=
  (closed_scheme_eq_lem k M a).choose_spec.1

theorem schemes_curves_eq_of_scheme_lem_514 (k : Type u) [Field k] (M : ℕ) (a : k) {Z : Scheme.{u}}
    (g : Spec (CommRingCat.of k) ⟶ Z) :
    schemesCurvesDef_178 k M a ≫ schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) ≫ g =
      schemesCurvesDef_584 k (ULift.{u, 0} (Fin M)) ≫ g := by
  rw [← Category.assoc, schemes_curves_eq_lem_3070]

theorem closed_prop_lem (k : Type u) [Field k] (M : ℕ) (a : k) :
    IsClosedImmersion (schemesCurvesDef_178 k M a) :=
  (closed_scheme_eq_lem k M a).choose_spec.2.1

instance h_step_hyp_61176 (k : Type u) [Field k] (M : ℕ) (a : k) :
    IsClosedImmersion (schemesCurvesDef_178 k M a) :=
  closed_prop_lem k M a

@[simp]
theorem schemes_curves_eq_lem_2964 (k : Type u) [Field k] (M : ℕ) (a : k) :
    schemesCurvesDef_178 k M a ≫ schemesCurvesDef_216 k M 1 = 𝟙 (schemeDef_222 k (ULift.{u, 0} (Fin M))) :=
  (closed_scheme_eq_lem k M a).choose_spec.2.2.1

@[simp]
theorem schemes_curves_eq_of_scheme_lem_704 (k : Type u) [Field k] (M : ℕ) (a : k) {Z : Scheme.{u}}
    (g : schemeDef_222 k (ULift.{u, 0} (Fin M)) ⟶ Z) :
    schemesCurvesDef_178 k M a ≫ schemesCurvesDef_216 k M 1 ≫ g = g := by
  rw [← Category.assoc, schemes_curves_eq_lem_2964, Category.id_comp]

theorem scheme_eq_lem_236 (k : Type u) [Field k] (M : ℕ) (a : k) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (schemesCurvesDef_178 k M a))) (schemesCurvesDef_736 k M) =
      schemeDef_208 k (schemesCurvesDef_584 k (ULift.{u, 0} (Fin M))) a :=
  (closed_scheme_eq_lem k M a).choose_spec.2.2.2

def schemesCurvesDef_268 (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι] [DecidableEq ι]
    (e : ι → k) (i : ι) : ↑((schemeDef_252 k M).presheaf.obj (Opposite.op ⊤)) :=
  ∏ j ∈ Finset.univ.erase i,
    (schemesCurvesDef_736 k M -
      schemeDef_208 k (schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin 1))) (e j))

def schemesCurvesDef_620 (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι] [DecidableEq ι]
    (e : ι → k) (i : ι) : (schemeDef_252 k M).Opens :=
  (schemeDef_252 k M).basicOpen (schemesCurvesDef_268 k M e i)

abbrev schemeDef_172 (k : Type u) [Field k] (M : ℕ) {ι : Type u} (e : ι → k) {A : ι → Scheme.{u}}
    (ρ : ∀ i, A i ⟶ schemeDef_222 k (ULift.{u, 0} (Fin M))) (i : ι) : A i ⟶ schemeDef_252 k M :=
  ρ i ≫ schemesCurvesDef_178 k M (e i)

def schemeDef_248 (k : Type u) [Field k] (M : ℕ) {ι : Type u} (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ schemeDef_222 k (ULift.{u, 0} (Fin M))) : (∐ A) ⟶ schemeDef_252 k M :=
  Sigma.desc fun i => ρ i ≫ schemesCurvesDef_178 k M (e i)

@[simp]
theorem schemes_curves_eq_of_scheme_lem_360 (k : Type u) [Field k] (M : ℕ) {ι : Type u} (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ schemeDef_222 k (ULift.{u, 0} (Fin M))) (i : ι) :
    Sigma.ι A i ≫ schemeDef_248 k M e A ρ = ρ i ≫ schemesCurvesDef_178 k M (e i) := by
  simp [schemeDef_248]

@[simp]
theorem schemes_curves_eq_of_scheme_lem_904 (k : Type u) [Field k] (M : ℕ) {ι : Type u} (e : ι → k)
    (A : ι → Scheme.{u}) (ρ : ∀ i, A i ⟶ schemeDef_222 k (ULift.{u, 0} (Fin M))) (i : ι)
    {Z : Scheme.{u}} (g : schemeDef_252 k M ⟶ Z) :
    Sigma.ι A i ≫ schemeDef_248 k M e A ρ ≫ g = ρ i ≫ schemesCurvesDef_178 k M (e i) ≫ g := by
  rw [← Category.assoc, schemes_curves_eq_of_scheme_lem_360, Category.assoc]

private theorem scheme_eq_lem_258 (k : Type u) [Field k] (M : ℕ) (a : k)
    (G : ↑((schemeDef_222 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (schemesCurvesDef_178 k M a))) (schemesCurvesDef_402 k M G) = G := by
  have hp : schemesCurvesDef_402 k M G =
      (ConcreteCategory.hom (Scheme.Hom.appTop (schemesCurvesDef_216 k M 1))) G := rfl
  rw [hp, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, schemes_curves_eq_lem_2964,
    Scheme.Hom.id_appTop, CommRingCat.id_apply]

private theorem scheme_eq_lem_86 (k : Type u) [Field k] (M : ℕ) (a x : k) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (schemesCurvesDef_178 k M a)))
        (schemeDef_208 k (schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin 1))) x) =
      schemeDef_208 k (schemesCurvesDef_584 k (ULift.{u, 0} (Fin M))) x := by
  rw [scheme_eq_lem_190, schemes_curves_eq_lem_3070]

private def schemesCurvesDef_820 (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    [DecidableEq ι] (e : ι → k) (j : ι) : ↑((schemeDef_252 k M).presheaf.obj (Opposite.op ⊤)) :=
  schemeDef_208 k (schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
      ((∏ l ∈ Finset.univ.erase j, (e j - e l))⁻¹) *
    ∏ l ∈ Finset.univ.erase j,
      (schemesCurvesDef_736 k M -
        schemeDef_208 k (schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin 1))) (e l))

private theorem scheme_eq_of_inj_lem (k : Type u) [Field k] (M : ℕ) {ι : Type u}
    [Fintype ι] [DecidableEq ι] (e : ι → k) (he : Function.Injective e) (i j : ι) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (schemesCurvesDef_178 k M (e i))))
        (schemesCurvesDef_820 k M e j) = if j = i then 1 else 0 := by
  have h_step_hyp_10222 : schemesCurvesDef_820 k M e j =
      schemeDef_208 k (schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
          ((∏ l ∈ Finset.univ.erase j, (e j - e l))⁻¹) *
        ∏ l ∈ Finset.univ.erase j,
          (schemesCurvesDef_736 k M -
            schemeDef_208 k (schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
              (e l)) := rfl
  rw [h_step_hyp_10222, map_mul, map_prod]
  simp only [map_sub, scheme_eq_lem_86, scheme_eq_lem_236]
  have mvpoly_poly_tot_deg_le_lem_206 : (∏ l ∈ Finset.univ.erase j,
        (schemeDef_208 k (schemesCurvesDef_584 k (ULift.{u, 0} (Fin M))) (e i) -
          schemeDef_208 k (schemesCurvesDef_584 k (ULift.{u, 0} (Fin M))) (e l))) =
      schemeDef_208 k (schemesCurvesDef_584 k (ULift.{u, 0} (Fin M)))
        (∏ l ∈ Finset.univ.erase j, (e i - e l)) := by
    rw [map_prod]
    exact Finset.prod_congr rfl fun l _ => (map_sub _ _ _).symm
  rw [mvpoly_poly_tot_deg_le_lem_206, ← map_mul]
  by_cases hji : j = i
  · rw [if_pos hji, ← hji]
    have coeff_ne_zero_of_val_lem : (∏ l ∈ Finset.univ.erase j, (e j - e l)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro l hl
      exact sub_ne_zero_of_ne fun hcon => (Finset.mem_erase.mp hl).1 (he hcon).symm
    rw [inv_mul_cancel₀ coeff_ne_zero_of_val_lem, map_one]
  · have hz : (∏ l ∈ Finset.univ.erase j, (e i - e l)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨fun hc => hji hc.symm, Finset.mem_univ i⟩)
        (sub_self (e i))
    rw [if_neg hji, hz, mul_zero, map_zero]

private theorem sum_scheme_eq_of_inj_lem (k : Type u) [Field k] (M : ℕ) {ι : Type u}
    [Fintype ι] [DecidableEq ι] (e : ι → k) (he : Function.Injective e)
    (G : ι → ↑((schemeDef_222 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) (i : ι) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (schemesCurvesDef_178 k M (e i))))
        (∑ j : ι, schemesCurvesDef_402 k M (G j) * schemesCurvesDef_820 k M e j) = G i := by
  rw [map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp only [map_mul, scheme_eq_lem_258,
      scheme_eq_of_inj_lem k M e he i i]
    simp
  · intro j _ hj
    simp only [map_mul, scheme_eq_of_inj_lem k M e he i j]
    rw [if_neg hj, mul_zero]

private theorem schemes_curves_eq_of_scheme_lem_160 (k : Type u) [Field k] {ι : Type u} (A : ι → Scheme.{u})
    (q : (∐ A) ⟶ Spec (CommRingCat.of k))
    (s t : ↑((∐ A).presheaf.obj (Opposite.op ⊤)))
    (h : ∀ i : ι, (ConcreteCategory.hom (Scheme.Hom.appTop (Sigma.ι A i))) s =
      (ConcreteCategory.hom (Scheme.Hom.appTop (Sigma.ι A i))) t) : s = t := by
  have core_arithmetic_eq_lem_15176 : ∀ (v : ↑((∐ A).presheaf.obj (Opposite.op ⊤))) (c : ULift.{u, 0} (Fin 1)),
      (ConcreteCategory.hom (Scheme.Hom.appTop
        (AffineSpace.homOfVector q (fun _ : ULift.{u, 0} (Fin 1) => v))))
          (AffineSpace.coord (Spec (CommRingCat.of k)) c) = v := by
    intro v c
    simp
  have hfg : AffineSpace.homOfVector q (fun _ : ULift.{u, 0} (Fin 1) => s) =
      AffineSpace.homOfVector q (fun _ : ULift.{u, 0} (Fin 1) => t) := by
    refine Limits.Sigma.hom_ext _ _ fun i => ?_
    refine AffineSpace.hom_ext ?_ ?_
    · simp
    · intro c
      simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
      rw [core_arithmetic_eq_lem_15176 s c, core_arithmetic_eq_lem_15176 t c]
      exact h i
  calc s = (ConcreteCategory.hom (Scheme.Hom.appTop
        (AffineSpace.homOfVector q (fun _ : ULift.{u, 0} (Fin 1) => s))))
          (AffineSpace.coord (Spec (CommRingCat.of k)) (⟨0⟩ : ULift.{u, 0} (Fin 1))) :=
        (core_arithmetic_eq_lem_15176 s ⟨0⟩).symm
    _ = (ConcreteCategory.hom (Scheme.Hom.appTop
        (AffineSpace.homOfVector q (fun _ : ULift.{u, 0} (Fin 1) => t))))
          (AffineSpace.coord (Spec (CommRingCat.of k)) (⟨0⟩ : ULift.{u, 0} (Fin 1))) := by
        rw [hfg]
    _ = t := core_arithmetic_eq_lem_15176 t ⟨0⟩

theorem closed_prop_of_inj_lem (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    [DecidableEq ι] (e : ι → k) (he : Function.Injective e) (A : ι → Scheme.{u})
    [∀ i, IsAffine (A i)] (ρ : ∀ i, A i ⟶ schemeDef_222 k (ULift.{u, 0} (Fin M)))
    [∀ i, IsClosedImmersion (ρ i)] : IsClosedImmersion (schemeDef_248 k M e A ρ) := by
  have h_step_hyp_49488 : IsAffine (∐ A) := inferInstance
  have hsurj : ∀ F : ↑((∐ A).presheaf.obj (Opposite.op ⊤)),
      ∃ H : ↑((schemeDef_252 k M).presheaf.obj (Opposite.op ⊤)),
        (ConcreteCategory.hom (Scheme.Hom.appTop (schemeDef_248 k M e A ρ))) H = F := by
    intro F
    refine ⟨∑ j : ι, schemesCurvesDef_402 k M (closedSchemeDef_8 k M (ρ j)
        ((ConcreteCategory.hom (Scheme.Hom.appTop (Sigma.ι A j))) F)) *
          schemesCurvesDef_820 k M e j, ?_⟩
    refine schemes_curves_eq_of_scheme_lem_160 k A
      (Sigma.desc fun j => ρ j ≫ schemesCurvesDef_584 k (ULift.{u, 0} (Fin M))) _ _ fun i => ?_
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, schemes_curves_eq_of_scheme_lem_360, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply,
      sum_scheme_eq_of_inj_lem k M e he
        (fun j => closedSchemeDef_8 k M (ρ j)
          ((ConcreteCategory.hom (Scheme.Hom.appTop (Sigma.ι A j))) F)) i,
      scheme_eq_of_closed_lem_8]
  exact IsClosedImmersion.of_surjective_of_isAffine (schemeDef_248 k M e A ρ) hsurj

theorem schemes_curves_eq_of_scheme_lem_468 (k : Type u) [Field k] (M : ℕ) {ι : Type u} (e : ι → k)
    (A : ι → Scheme.{u}) (ρ : ∀ i, A i ⟶ schemeDef_222 k (ULift.{u, 0} (Fin M)))
    (q : (∐ A) ⟶ Spec (CommRingCat.of k))
    (hq : ∀ i, Sigma.ι A i ≫ q = ρ i ≫ schemesCurvesDef_584 k (ULift.{u, 0} (Fin M))) :
    schemeDef_248 k M e A ρ ≫ schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) = q := by
  refine CategoryTheory.Limits.Sigma.hom_ext _ _ fun i => ?_
  rw [schemes_curves_eq_of_scheme_lem_904, schemes_curves_eq_lem_3070, hq i]

private theorem schemes_curves_exists_of_scheme_lem_22 {ι : Type u} (A : ι → Scheme.{u}) (x : ↥(∐ A)) :
    ∃ (j : ι) (b : ↥(A j)), (Sigma.ι A j).base b = x := by
  obtain ⟨⟨i, y⟩, rfl⟩ := (sigmaMk A).surjective x
  exact ⟨i, y, (sigmaMk_mk A i y).symm⟩

private theorem schemes_curves_eq_of_scheme_lem_802 (k : Type u) [Field k] (M : ℕ) {ι : Type u} (e : ι → k)
    (A : ι → Scheme.{u}) (ρ : ∀ i, A i ⟶ schemeDef_222 k (ULift.{u, 0} (Fin M))) (j : ι)
    (b : ↥(A j)) :
    (schemeDef_248 k M e A ρ).base ((Sigma.ι A j).base b) =
      (ρ j ≫ schemesCurvesDef_178 k M (e j)).base b := by
  show (Sigma.ι A j ≫ schemeDef_248 k M e A ρ).base b = (ρ j ≫ schemesCurvesDef_178 k M (e j)).base b
  rw [schemes_curves_eq_of_scheme_lem_360]

private theorem prod_scheme_mem_lem (k : Type u) [Field k] (M : ℕ) {ι : Type u}
    [Fintype ι] [DecidableEq ι] (e : ι → k) (i j : ι) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (schemesCurvesDef_178 k M (e j)))) (schemesCurvesDef_268 k M e i) =
      schemeDef_208 k (schemesCurvesDef_584 k (ULift.{u, 0} (Fin M)))
        (∏ l ∈ Finset.univ.erase i, (e j - e l)) := by
  have h_step_hyp_50860 : schemesCurvesDef_268 k M e i =
      ∏ l ∈ Finset.univ.erase i,
        (schemesCurvesDef_736 k M -
          schemeDef_208 k (schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin 1))) (e l)) := rfl
  rw [h_step_hyp_50860, map_prod, map_prod]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [map_sub, map_sub, scheme_eq_lem_236, scheme_eq_lem_190,
    schemes_curves_eq_lem_3070]

private theorem prod_scheme_mem_lem_4 (k : Type u) [Field k] (M : ℕ) {ι : Type u}
    [Fintype ι] [DecidableEq ι] (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ schemeDef_222 k (ULift.{u, 0} (Fin M))) (i j : ι) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (ρ j ≫ schemesCurvesDef_178 k M (e j))))
        (schemesCurvesDef_268 k M e i) =
      schemeDef_208 k (ρ j ≫ schemesCurvesDef_584 k (ULift.{u, 0} (Fin M)))
        (∏ l ∈ Finset.univ.erase i, (e j - e l)) := by
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, prod_scheme_mem_lem,
    scheme_eq_lem_190]

private theorem schemes_curves_mem_of_inj_scheme_lem (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    [DecidableEq ι] (e : ι → k) (he : Function.Injective e) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ schemeDef_222 k (ULift.{u, 0} (Fin M))) (i : ι) (b : ↥(A i)) :
    (ρ i ≫ schemesCurvesDef_178 k M (e i)).base b ∈ schemesCurvesDef_620 k M e i := by
  have h_step_hyp_11710 : (∏ l ∈ Finset.univ.erase i, (e i - e l)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro l hl
    exact sub_ne_zero.2 fun hx => (Finset.mem_erase.1 hl).1 (he hx).symm
  have hunit : IsUnit ((ConcreteCategory.hom (Scheme.Hom.appTop (ρ i ≫ schemesCurvesDef_178 k M (e i))))
      (schemesCurvesDef_268 k M e i)) := by
    rw [prod_scheme_mem_lem_4]
    exact IsUnit.map _ (isUnit_iff_ne_zero.2 h_step_hyp_11710)
  have h_scheme_hyp_30 : (Opens.map (ρ i ≫ schemesCurvesDef_178 k M (e i)).base).obj (schemesCurvesDef_620 k M e i) =
      (A i).basicOpen ((ConcreteCategory.hom (Scheme.Hom.appTop
        (ρ i ≫ schemesCurvesDef_178 k M (e i)))) (schemesCurvesDef_268 k M e i)) :=
    Scheme.preimage_basicOpen _ _
  have hpre : (Opens.map (ρ i ≫ schemesCurvesDef_178 k M (e i)).base).obj (schemesCurvesDef_620 k M e i) = ⊤ := by
    rw [h_scheme_hyp_30]
    exact (A i).basicOpen_of_isUnit hunit
  have hmem : b ∈ (Opens.map (ρ i ≫ schemesCurvesDef_178 k M (e i)).base).obj (schemesCurvesDef_620 k M e i) := by
    rw [hpre]; trivial
  exact hmem

private theorem schemes_curves_prop_of_scheme_lem_26 (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    [DecidableEq ι] (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ schemeDef_222 k (ULift.{u, 0} (Fin M))) (i j : ι) (coeff_ne_zero_of_val_lem : j ≠ i)
    (b : ↥(A j)) :
    (ρ j ≫ schemesCurvesDef_178 k M (e j)).base b ∉ schemesCurvesDef_620 k M e i := by
  have witt_subspace_eq_zero_lem_174 : (∏ l ∈ Finset.univ.erase i, (e j - e l)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_erase.2 ⟨coeff_ne_zero_of_val_lem, Finset.mem_univ j⟩) (sub_self _)
  have h_scheme_hyp_30 : (Opens.map (ρ j ≫ schemesCurvesDef_178 k M (e j)).base).obj (schemesCurvesDef_620 k M e i) =
      (A j).basicOpen ((ConcreteCategory.hom (Scheme.Hom.appTop
        (ρ j ≫ schemesCurvesDef_178 k M (e j)))) (schemesCurvesDef_268 k M e i)) :=
    Scheme.preimage_basicOpen _ _
  have hpre : (Opens.map (ρ j ≫ schemesCurvesDef_178 k M (e j)).base).obj (schemesCurvesDef_620 k M e i) = ⊥ := by
    rw [h_scheme_hyp_30, prod_scheme_mem_lem_4, witt_subspace_eq_zero_lem_174, map_zero, Scheme.basicOpen_zero]
  intro hmem
  have h_mem_hyp_2002 : b ∈ (Opens.map (ρ j ≫ schemesCurvesDef_178 k M (e j)).base).obj (schemesCurvesDef_620 k M e i) :=
    hmem
  rw [hpre] at h_mem_hyp_2002
  simp at h_mem_hyp_2002

private theorem schemes_curves_prop_of_closed_scheme_lem_42 (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ schemeDef_222 k (ULift.{u, 0} (Fin M))) [∀ i, IsClosedImmersion (ρ i)] :
    QuasiCompact (schemeDef_248 k M e A ρ) := by
  have h_step_hyp_58380 : ∀ j, QuasiCompact (ρ j ≫ schemesCurvesDef_178 k M (e j)) := fun j => inferInstance
  refine ⟨fun V hV1 hV2 => ?_⟩
  have h_closed_hyp_32 : ⇑(schemeDef_248 k M e A ρ).base ⁻¹' V =
      ⋃ j, ⇑(Sigma.ι A j).base '' (⇑(ρ j ≫ schemesCurvesDef_178 k M (e j)).base ⁻¹' V) := by
    apply Set.Subset.antisymm
    · intro y hy
      obtain ⟨j, b, rfl⟩ := schemes_curves_exists_of_scheme_lem_22 A y
      refine Set.mem_iUnion.2 ⟨j, b, ?_, rfl⟩
      show (ρ j ≫ schemesCurvesDef_178 k M (e j)).base b ∈ V
      rw [← schemes_curves_eq_of_scheme_lem_802 k M e A ρ j b]
      exact hy
    · intro y hy
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hy
      obtain ⟨b, hb, rfl⟩ := hj
      show (schemeDef_248 k M e A ρ).base ((Sigma.ι A j).base b) ∈ V
      rw [schemes_curves_eq_of_scheme_lem_802]
      exact hb
  rw [h_closed_hyp_32]
  refine isCompact_iUnion fun j => ?_
  exact (QuasiCompact.isCompact_preimage (f := ρ j ≫ schemesCurvesDef_178 k M (e j)) V hV1 hV2).image
    (Sigma.ι A j).continuous

private theorem scheme_eq_of_closed_lem_14 (k : Type u) [Field k] (M : ℕ) {ι : Type u}
    [Fintype ι] [DecidableEq ι] (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ schemeDef_222 k (ULift.{u, 0} (Fin M))) [∀ i, IsClosedImmersion (ρ i)]
    (i : ι) (U : (schemeDef_252 k M).Opens) (hU : U ≤ schemesCurvesDef_620 k M e i) :
    (Scheme.Hom.ker (schemeDef_248 k M e A ρ)).comap U.ι =
      (Scheme.Hom.ker (ρ i ≫ schemesCurvesDef_178 k M (e i))).comap U.ι := by
  have : QuasiCompact (schemeDef_248 k M e A ρ) := schemes_curves_prop_of_closed_scheme_lem_42 k M e A ρ
  have : QuasiCompact (ρ i ≫ schemesCurvesDef_178 k M (e i)) := inferInstance
  have h_eq_hyp_9734 : ⇑(Scheme.Opens.ι (X := A i)
        ((Opens.map (ρ i ≫ schemesCurvesDef_178 k M (e i)).base).obj U) ≫ Sigma.ι A i).base =
      ⇑(Sigma.ι A i).base ∘
        ⇑(Scheme.Opens.ι (X := A i)
          ((Opens.map (ρ i ≫ schemesCurvesDef_178 k M (e i)).base).obj U)).base :=
    funext fun _ => rfl
  have hrange :
      Set.range ⇑(Scheme.Opens.ι (X := A i)
          ((Opens.map (ρ i ≫ schemesCurvesDef_178 k M (e i)).base).obj U) ≫ Sigma.ι A i).base =
        Set.range ⇑(Scheme.Opens.ι (X := ∐ A)
          ((Opens.map (schemeDef_248 k M e A ρ).base).obj U)).base := by
    rw [h_eq_hyp_9734, Set.range_comp, Scheme.Opens.range_ι, Scheme.Opens.range_ι]
    show ⇑(Sigma.ι A i).base '' (⇑(ρ i ≫ schemesCurvesDef_178 k M (e i)).base ⁻¹'
        (U : Set ↥(schemeDef_252 k M))) =
      ⇑(schemeDef_248 k M e A ρ).base ⁻¹' (U : Set ↥(schemeDef_252 k M))
    apply Set.Subset.antisymm
    · rintro _ ⟨b, hb, rfl⟩
      show (schemeDef_248 k M e A ρ).base ((Sigma.ι A i).base b) ∈ (U : Set ↥(schemeDef_252 k M))
      rw [schemes_curves_eq_of_scheme_lem_802]
      exact hb
    · intro y hy
      obtain ⟨j, b, rfl⟩ := schemes_curves_exists_of_scheme_lem_22 A y
      have hb : (ρ j ≫ schemesCurvesDef_178 k M (e j)).base b ∈ (U : Set ↥(schemeDef_252 k M)) := by
        have hy' : (schemeDef_248 k M e A ρ).base ((Sigma.ι A j).base b) ∈
            (U : Set ↥(schemeDef_252 k M)) := hy
        rwa [schemes_curves_eq_of_scheme_lem_802] at hy'
      rcases eq_or_ne j i with rfl | coeff_ne_zero_of_val_lem
      · exact ⟨b, hb, rfl⟩
      · exact absurd (hU hb) (schemes_curves_prop_of_scheme_lem_26 k M e A ρ i j coeff_ne_zero_of_val_lem b)
  refine (scheme_eq_lem_146 (schemeDef_248 k M e A ρ) U
      ((ρ i ≫ schemesCurvesDef_178 k M (e i)) ∣_ U)
      (IsOpenImmersion.isoOfRangeEq _ _ hrange).hom ?_).trans
    (scheme_dvd_lem (ρ i ≫ schemesCurvesDef_178 k M (e i)) U).symm
  rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc,
    IsOpenImmersion.isoOfRangeEq_hom_fac, Category.assoc, schemes_curves_eq_of_scheme_lem_360, morphismRestrict_ι]

private theorem schemes_curves_eq_lem_104 (k : Type u) [Field k] (M : ℕ) (a : k) :
    schemesCurvesDef_178 k M a = schemesCurvesDef_814 k M 1 ≫ schemesCurvesDef_588 k M a := by
  apply AffineSpace.hom_ext
  · rw [Category.assoc, schemes_curves_eq_lem_3120, schemes_curves_eq_lem_706, schemes_curves_eq_lem_3070]
  · rintro ⟨b | j⟩
    · have h0 := schemes_curves_eq_lem_2964 k M a
      have h1 := congrArg
        (fun m : schemeDef_222 k (ULift.{u, 0} (Fin M)) ⟶
            schemeDef_222 k (ULift.{u, 0} (Fin M)) =>
          (ConcreteCategory.hom (Scheme.Hom.appTop m))
            (AffineSpace.coord (Spec (CommRingCat.of k)) (⟨b⟩ : ULift.{u, 0} (Fin M)))) h0
      simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, schemes_curves_eq_lem_2366,
        Scheme.Hom.id_appTop, CommRingCat.id_apply] at h1
      rw [h1, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
      have h2 := schemes_curves_eq_lem_424 k M a b
      rw [schemes_curves_eq_of_scheme_lem_966] at h2
      rw [h2]
      have h3 := schemes_curves_eq_lem_3332 k M 1 b
      rw [schemes_curves_eq_of_scheme_lem_966] at h3
      rw [h3]
    · rw [← schemes_curves_eq_lem_444 k M j, scheme_eq_lem_236, Scheme.Hom.comp_appTop,
        CommRingCat.comp_apply, scheme_eq_lem_48, map_add, scheme_eq_lem_190,
        schemes_curves_eq_lem_706]
      have h4 := schemes_curves_eq_zero_lem_172 k M 1 (0 : Fin 1)
      rw [schemes_curves_eq_of_scheme_lem_966] at h4
      rw [schemes_curves_eq_lem_3940, h4, zero_add]

private theorem schemes_curves_prop_of_closed_scheme_lem_36 (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) (k : Type u)
    [Field k] (M c : ℕ) (a : k) {B : Scheme.{u}}
    (σ : B ⟶ schemeDef_222 k (ULift.{u, 0} (Fin M))) [IsClosedImmersion σ]
    (hσ : SchemesCurvesNs408 (schemesCurvesDef_584 k (ULift.{u, 0} (Fin M))) σ c) :
    SchemesCurvesNs408 (schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
      (σ ≫ schemesCurvesDef_178 k M a) (c + 1) := by
  have h1 : SchemesCurvesNs408 (schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
      (σ ≫ schemesCurvesDef_814 k M 1) (c + 1) := SchemesCurvesNs408.schemes_curves_prop_of_closed_scheme_lem_4 polynomial_rings_eq_of_mvpoly_poly_lem_560 k σ 1 hσ
  have h2 := h1.schemes_curves_prop_of_closed_scheme_lem_64 (schemesCurvesDef_96 k M a)
      (schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin 1))) (by simp)
  rw [schemes_curves_eq_lem_104, ← Category.assoc]
  exact h2

theorem schemes_curves_prop_of_closed_inj_lem_2 (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) (k : Type u) [Field k]
    (M c : ℕ) {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι → k) (he : Function.Injective e)
    (A : ι → Scheme.{u}) [∀ i, IsAffine (A i)]
    (ρ : ∀ i, A i ⟶ schemeDef_222 k (ULift.{u, 0} (Fin M))) [∀ i, IsClosedImmersion (ρ i)]
    (h : ∀ i, SchemesCurvesNs408 (schemesCurvesDef_584 k (ULift.{u, 0} (Fin M))) (ρ i) c) :
    SchemesCurvesNs408 (schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
      (schemeDef_248 k M e A ρ) (c + 1) := by
  rw [scheme_exists_lem_12]
  intro x
  obtain ⟨i, a, rfl⟩ := schemes_curves_exists_of_scheme_lem_22 A x
  have h_step_hyp_22144 := schemes_curves_prop_of_closed_scheme_lem_36 polynomial_rings_eq_of_mvpoly_poly_lem_560 k M c (e i) (ρ i) (h i)
  rw [scheme_exists_lem_12] at h_step_hyp_22144
  obtain ⟨W, hW, q, h_mem_hyp_2486, h_step_hyp_47928, h_step_hyp_12636⟩ := h_step_hyp_22144 a
  have : Smooth q := h_mem_hyp_2486
  refine ⟨W ⊓ schemesCurvesDef_620 k M e i, ?_,
    (schemeDef_252 k M).homOfLE (inf_le_left) ≫ q, inferInstance, ?_, ?_⟩
  · show (schemeDef_248 k M e A ρ).base ((Sigma.ι A i).base a) ∈ W ⊓ schemesCurvesDef_620 k M e i
    rw [schemes_curves_eq_of_scheme_lem_802]
    exact ⟨hW, schemes_curves_mem_of_inj_scheme_lem k M e he A ρ i a⟩
  · rw [Category.assoc, h_step_hyp_47928, ← Category.assoc, Scheme.homOfLE_ι]
  · have h_eq_hyp_5662 := scheme_eq_of_closed_lem_14 k M e A ρ i (W ⊓ schemesCurvesDef_620 k M e i)
      inf_le_right
    rw [Scheme.IdealSheafData.comap_comp, ← h_step_hyp_12636, schemes_curves_eq_of_ideal_scheme_lem_962, schemes_curves_eq_of_ideal_scheme_lem_962,
      ← Scheme.IdealSheafData.comap_comp, Scheme.homOfLE_ι]
    exact h_eq_hyp_5662

def schemeDef_266 (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι] [DecidableEq ι]
    (e : ι → k) (A : ι → Scheme.{u}) (ρ : ∀ i, A i ⟶ schemeDef_222 k (ULift.{u, 0} (Fin M)))
    (i : ι) : (∐ A).Opens :=
  (Opens.map (schemeDef_248 k M e A ρ).base).obj (schemesCurvesDef_620 k M e i)

private theorem prod_scheme_mem_lem_2 (k : Type u) [Field k] (M : ℕ) {ι : Type u}
    [Fintype ι] [DecidableEq ι] (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ schemeDef_222 k (ULift.{u, 0} (Fin M))) (i j : ι) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (Sigma.ι A j ≫ schemeDef_248 k M e A ρ)))
        (schemesCurvesDef_268 k M e i) =
      schemeDef_208 k (ρ j ≫ schemesCurvesDef_584 k (ULift.{u, 0} (Fin M)))
        (∏ l ∈ Finset.univ.erase i, (e j - e l)) := by
  have h_eq_hyp_9734 : schemesCurvesDef_268 k M e i =
      ∏ l ∈ Finset.univ.erase i,
        (schemesCurvesDef_736 k M -
          schemeDef_208 k (schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin 1))) (e l)) := rfl
  rw [schemes_curves_eq_of_scheme_lem_360, h_eq_hyp_9734, map_prod, map_prod]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [map_sub, map_sub, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, CommRingCat.comp_apply,
    scheme_eq_lem_236, scheme_eq_lem_190, scheme_eq_lem_190,
    scheme_eq_lem_190, schemes_curves_eq_lem_3070]

private theorem schemes_curves_eq_of_inj_scheme_lem_6 (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    [DecidableEq ι] (e : ι → k) (he : Function.Injective e) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ schemeDef_222 k (ULift.{u, 0} (Fin M))) (i : ι) :
    (Opens.map (Sigma.ι A i ≫ schemeDef_248 k M e A ρ).base).obj (schemesCurvesDef_620 k M e i) = ⊤ := by
  have hpre : (Opens.map (Sigma.ι A i ≫ schemeDef_248 k M e A ρ).base).obj (schemesCurvesDef_620 k M e i) =
      (A i).basicOpen ((ConcreteCategory.hom (Scheme.Hom.appTop
        (Sigma.ι A i ≫ schemeDef_248 k M e A ρ))) (schemesCurvesDef_268 k M e i)) :=
    Scheme.preimage_basicOpen _ _
  rw [hpre, prod_scheme_mem_lem_2 k M e A ρ i i]
  have coeff_ne_zero_of_val_lem : (∏ l ∈ Finset.univ.erase i, (e i - e l)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun l hl => ?_
    exact sub_ne_zero_of_ne fun hcon => (Finset.mem_erase.mp hl).1 (he hcon).symm
  apply Scheme.basicOpen_of_isUnit
  exact IsUnit.map (schemeDef_208 k (ρ i ≫ schemesCurvesDef_584 k (ULift.{u, 0} (Fin M))))
    (isUnit_iff_ne_zero.mpr coeff_ne_zero_of_val_lem)

private theorem schemes_curves_eq_of_scheme_lem_130 (k : Type u) [Field k] (M : ℕ) {ι : Type u}
    [Fintype ι] [DecidableEq ι] (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ schemeDef_222 k (ULift.{u, 0} (Fin M))) (i j : ι) (hij : j ≠ i) :
    (Opens.map (Sigma.ι A j ≫ schemeDef_248 k M e A ρ).base).obj (schemesCurvesDef_620 k M e i) = ⊥ := by
  have hpre : (Opens.map (Sigma.ι A j ≫ schemeDef_248 k M e A ρ).base).obj (schemesCurvesDef_620 k M e i) =
      (A j).basicOpen ((ConcreteCategory.hom (Scheme.Hom.appTop
        (Sigma.ι A j ≫ schemeDef_248 k M e A ρ))) (schemesCurvesDef_268 k M e i)) :=
    Scheme.preimage_basicOpen _ _
  have witt_subspace_eq_zero_lem_174 : (∏ l ∈ Finset.univ.erase i, (e j - e l)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩) (sub_self (e j))
  rw [hpre, prod_scheme_mem_lem_2 k M e A ρ i j, witt_subspace_eq_zero_lem_174, map_zero]
  simp

private theorem schemes_curves_eq_of_inj_scheme_lem_4 (k : Type u) [Field k] (M : ℕ)
    {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι → k) (he : Function.Injective e)
    (A : ι → Scheme.{u}) (ρ : ∀ i, A i ⟶ schemeDef_222 k (ULift.{u, 0} (Fin M))) (i : ι) :
    Set.range (Sigma.ι A i).base = Set.range (schemeDef_266 k M e A ρ i).ι.base := by
  rw [Scheme.Opens.range_ι]
  refine Set.Subset.antisymm ?_ ?_
  · rintro x ⟨y, rfl⟩
    have hy : y ∈ (Opens.map (Sigma.ι A i ≫ schemeDef_248 k M e A ρ).base).obj
        (schemesCurvesDef_620 k M e i) := by
      rw [schemes_curves_eq_of_inj_scheme_lem_6 k M e he A ρ i]
      simp
    exact hy
  · intro x hx
    obtain ⟨j, y, rfl⟩ := schemes_curves_exists_of_scheme_lem_22 A x
    by_cases hij : j = i
    · subst hij
      exact Set.mem_range_self y
    · exfalso
      have hy : y ∈ (Opens.map (Sigma.ι A j ≫ schemeDef_248 k M e A ρ).base).obj
          (schemesCurvesDef_620 k M e i) := hx
      rw [schemes_curves_eq_of_scheme_lem_130 k M e A ρ i j hij] at hy
      have hy' : y ∈ ((⊥ : (A j).Opens) : Set ↥(A j)) := hy
      rw [TopologicalSpace.Opens.coe_bot] at hy'
      exact (Set.mem_empty_iff_false y).mp hy'

private theorem scheme_eq_of_inj_lem_2 (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    [DecidableEq ι] (e : ι → k) (he : Function.Injective e) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ schemeDef_222 k (ULift.{u, 0} (Fin M))) (i : ι) :
    ∃ φ : A i ≅ (↑(schemeDef_266 k M e A ρ i) : Scheme.{u}),
      φ.hom ≫ (schemeDef_266 k M e A ρ i).ι = Sigma.ι A i := by
  have hrange := schemes_curves_eq_of_inj_scheme_lem_4 k M e he A ρ i
  refine ⟨IsOpenImmersion.isoOfRangeEq (Sigma.ι A i) (schemeDef_266 k M e A ρ i).ι hrange, ?_⟩
  apply IsOpenImmersion.isoOfRangeEq_hom_fac

def schemeInjSchemeDef (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι] [DecidableEq ι]
    (e : ι → k) (he : Function.Injective e) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ schemeDef_222 k (ULift.{u, 0} (Fin M))) (i : ι) :
    A i ≅ (↑(schemeDef_266 k M e A ρ i) : Scheme.{u}) :=
  (scheme_eq_of_inj_lem_2 k M e he A ρ i).choose

@[simp]
theorem schemes_curves_eq_of_inj_scheme_lem (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    [DecidableEq ι] (e : ι → k) (he : Function.Injective e) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ schemeDef_222 k (ULift.{u, 0} (Fin M))) (i : ι) :
    (schemeInjSchemeDef k M e he A ρ i).hom ≫ (schemeDef_266 k M e A ρ i).ι = Sigma.ι A i :=
  (scheme_eq_of_inj_lem_2 k M e he A ρ i).choose_spec

@[simp]
theorem schemes_curves_eq_of_inj_scheme_lem_8 (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    [DecidableEq ι] (e : ι → k) (he : Function.Injective e) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ schemeDef_222 k (ULift.{u, 0} (Fin M))) (i : ι) {Z : Scheme.{u}}
    (g : (∐ A) ⟶ Z) :
    (schemeInjSchemeDef k M e he A ρ i).hom ≫ (schemeDef_266 k M e A ρ i).ι ≫ g =
      Sigma.ι A i ≫ g := by
  rw [← Category.assoc, schemes_curves_eq_of_inj_scheme_lem]

abbrev schemeDef_202 (k : Type u) [Field k] (M : ℕ) {ι : Type u} (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ schemeDef_222 k (ULift.{u, 0} (Fin M))) :
    (∐ A) ⟶ schemeDef_222 k (ULift.{u, 0} (Fin (M + 1))) :=
  schemeDef_248 k M e A ρ ≫
    (schemesCurvesDef_128 (schemesCurvesDef_370.{u} M 1) (Spec (CommRingCat.of k))).hom

theorem schemes_curves_eq_of_scheme_lem_350 (k : Type u) [Field k] (M : ℕ) {ι : Type u} (e : ι → k)
    (A : ι → Scheme.{u}) (ρ : ∀ i, A i ⟶ schemeDef_222 k (ULift.{u, 0} (Fin M)))
    (q : (∐ A) ⟶ Spec (CommRingCat.of k))
    (hq : ∀ i, Sigma.ι A i ≫ q = ρ i ≫ schemesCurvesDef_584 k (ULift.{u, 0} (Fin M))) :
    schemeDef_202 k M e A ρ ≫ schemesCurvesDef_584 k (ULift.{u, 0} (Fin (M + 1))) = q := by
  rw [Category.assoc, schemes_curves_eq_lem_3318]
  exact schemes_curves_eq_of_scheme_lem_468 k M e A ρ q hq

theorem schemes_curves_prop_of_closed_inj_lem (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) (k : Type u) [Field k]
    (M c : ℕ) {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι → k) (he : Function.Injective e)
    (A : ι → Scheme.{u}) [∀ i, IsAffine (A i)]
    (ρ : ∀ i, A i ⟶ schemeDef_222 k (ULift.{u, 0} (Fin M))) [∀ i, IsClosedImmersion (ρ i)]
    (h : ∀ i, SchemesCurvesNs408 (schemesCurvesDef_584 k (ULift.{u, 0} (Fin M))) (ρ i) c) :
    SchemesCurvesNs408 (schemesCurvesDef_584 k (ULift.{u, 0} (Fin (M + 1))))
      (schemeDef_202 k M e A ρ) (c + 1) := by
  have : IsClosedImmersion (schemeDef_248 k M e A ρ) := closed_prop_of_inj_lem k M e he A ρ
  exact (schemes_curves_prop_of_closed_inj_lem_2 polynomial_rings_eq_of_mvpoly_poly_lem_560 k M c e he A ρ h).schemes_curves_prop_of_closed_scheme_lem_64
    (schemesCurvesDef_128 (schemesCurvesDef_370.{u} M 1) (Spec (CommRingCat.of k)))
    (schemesCurvesDef_584 k (ULift.{u, 0} (Fin (M + 1))))
    (schemes_curves_eq_lem_3318 k (schemesCurvesDef_370.{u} M 1))

end SchemesCurvesNs936

end
