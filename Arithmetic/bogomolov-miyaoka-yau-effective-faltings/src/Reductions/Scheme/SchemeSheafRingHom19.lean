import Mathlib
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeSheafIdealEq16
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafIdeal13
import Reductions.Scheme.SchemeMod
import Reductions.Scheme.SchemeFinsetComap
import Reductions.Scheme.SchemeSheafFinset4
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafList50
import Reductions.Scheme.SchemeSheafFinsetEq3
import Reductions.Scheme.SchemeMod7
import Reductions.Scheme.SchemeMod11
import Reductions.Scheme.SchemeSheaf4
import Reductions.Scheme.SchemeSheafLocalRing
import Reductions.Scheme.SchemeSheafComapEq9
import Reductions.Scheme.SchemeIUnionEq
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

def schemeRingHomDef_26 {X : Scheme.{u}} (k : Type u) [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) : k →+* ↑(X.presheaf.obj (Opposite.op ⊤)) :=
  RingHom.comp (Scheme.Hom.appTop p).hom (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom

private theorem scheme_exists_lem_5 (k : Type u) [Field k] (M : ℕ) (a : k) :
    ∃ f : schemeDef_255 k M ⟶ schemeDef_255 k M,
      f ≫ schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
          schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) ∧
        (∀ b : Fin M, schemeDef_93 f (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)) =
          AffineSpace.coord (Spec (CommRingCat.of k))
            (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))) ∧
        (ConcreteCategory.hom (Scheme.Hom.appTop f)) (schemeDef_233 k M) =
          schemeDef_233 k M +
            schemeRingHomDef_26 k (schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin 1))) a := by
  refine ⟨AffineSpace.homOfVector (schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
      (fun i : ULift.{u, 0} (Fin M ⊕ Fin 1) =>
        Sum.elim
          (fun b : Fin M =>
            AffineSpace.coord (Spec (CommRingCat.of k))
              (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)))
          (fun j : Fin 1 =>
            AffineSpace.coord (Spec (CommRingCat.of k))
                (⟨Sum.inr j⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)) +
              schemeRingHomDef_26 k (schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin 1))) a)
          i.down),
    ?_, ?_, ?_⟩
  · simp
  · intro b
    simp [scheme_eq_lem_77]
  · simp

def auxDef_9498 (k : Type u) [Field k] (M : ℕ) (a : k) : schemeDef_255 k M ⟶ schemeDef_255 k M :=
  (scheme_exists_lem_5 k M a).choose

@[simp]
theorem aux_lem_25566 (k : Type u) [Field k] (M : ℕ) (a : k) :
    auxDef_9498 k M a ≫ schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
      schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) :=
  (scheme_exists_lem_5 k M a).choose_spec.1

theorem of_scheme_lem_335 (k : Type u) [Field k] (M : ℕ) (a : k) {Z : Scheme.{u}}
    (g : Spec (CommRingCat.of k) ⟶ Z) :
    auxDef_9498 k M a ≫ schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) ≫ g =
      schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) ≫ g := by
  rw [← Category.assoc, aux_lem_25566]

theorem scheme_lem_15 (k : Type u) [Field k] (M : ℕ) (a : k) (b : Fin M) :
    schemeDef_93 (auxDef_9498 k M a) (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)) =
      AffineSpace.coord (Spec (CommRingCat.of k))
        (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)) :=
  (scheme_exists_lem_5 k M a).choose_spec.2.1 b

theorem scheme_lem_21 (k : Type u) [Field k] (M : ℕ) (a : k) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (auxDef_9498 k M a))) (schemeDef_233 k M) =
      schemeDef_233 k M +
        schemeRingHomDef_26 k (schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin 1))) a :=
  (scheme_exists_lem_5 k M a).choose_spec.2.2

private theorem scheme_lem_36 (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (a : k) :
    schemeRingHomDef_26 k p a =
      (ConcreteCategory.hom (Scheme.Hom.appTop p))
        ((ConcreteCategory.hom (Scheme.ΓSpecIso (CommRingCat.of k)).inv) a) :=
  rfl

private theorem scheme_lem_62 (k : Type u) [Field k] {X Y : Scheme.{u}}
    (f : X ⟶ Y) (p : Y ⟶ Spec (CommRingCat.of k)) (a : k) :
    (ConcreteCategory.hom (Scheme.Hom.appTop f)) (schemeRingHomDef_26 k p a) =
      schemeRingHomDef_26 k (f ≫ p) a := by
  rw [scheme_lem_36, scheme_lem_36, Scheme.Hom.comp_appTop,
    CommRingCat.comp_apply]

private theorem eq_of_scheme_lem_160 (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (a : k) :
    schemeRingHomDef_26 k p (-a) = -schemeRingHomDef_26 k p a :=
  map_neg (schemeRingHomDef_26 k p) a

theorem aux_eq_lem_15841 (k : Type u) [Field k] (M : ℕ) (a : k) :
    auxDef_9498 k M a ≫ auxDef_9498 k M (-a) = 𝟙 (schemeDef_255 k M) := by
  have h_step_9727 : ∀ b : k,
      auxDef_9498 k M b ≫ schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
        schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) := aux_lem_25566 k M
  have hconst : ∀ b c : k,
      (ConcreteCategory.hom (Scheme.Hom.appTop (auxDef_9498 k M b)))
          (schemeRingHomDef_26 k (schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin 1))) c) =
        schemeRingHomDef_26 k (schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin 1))) c := by
    intro b c
    rw [scheme_lem_62, h_step_9727 b]
  have H0 : (auxDef_9498 k M a ≫ auxDef_9498 k M (-a)) ≫
      schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
      𝟙 (schemeDef_255 k M) ≫ schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) := by
    rw [Category.assoc, h_step_9727, h_step_9727, Category.id_comp]
  have H : ∀ i : ULift.{u, 0} (Fin M ⊕ Fin 1),
      (ConcreteCategory.hom (Scheme.Hom.appTop (auxDef_9498 k M a ≫ auxDef_9498 k M (-a))))
          (AffineSpace.coord (Spec (CommRingCat.of k)) i) =
        (ConcreteCategory.hom (Scheme.Hom.appTop (𝟙 (schemeDef_255 k M))))
          (AffineSpace.coord (Spec (CommRingCat.of k)) i) := by
    rintro ⟨b | j⟩
    · have h1 := scheme_lem_15 k M a b
      have h2 := scheme_lem_15 k M (-a) b
      rw [scheme_eq_lem_77] at h1 h2
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, h2, h1, Scheme.Hom.id_appTop,
        CommRingCat.id_apply]
    · have h1 := scheme_lem_21 k M a
      have h2 := scheme_lem_21 k M (-a)
      rw [← scheme_lem_18 k M j, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, h2,
        map_add, h1, hconst, map_neg, Scheme.Hom.id_appTop, CommRingCat.id_apply,
        add_neg_cancel_right]
  apply AffineSpace.hom_ext
  · exact H0
  · exact H

theorem aux_eq_lem_848 (k : Type u) [Field k] (M : ℕ) (a : k) :
    auxDef_9498 k M (-a) ≫ auxDef_9498 k M a = 𝟙 (schemeDef_255 k M) := by
  have h1 : (auxDef_9498 k M (-a) ≫ auxDef_9498 k M a) ≫
      schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
      𝟙 (schemeDef_255 k M) ≫ schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) := by
    rw [Category.assoc, aux_lem_25566, aux_lem_25566, Category.id_comp]
  have h2 : ∀ i : ULift.{u, 0} (Fin M ⊕ Fin 1),
      (ConcreteCategory.hom (Scheme.Hom.appTop (auxDef_9498 k M (-a) ≫ auxDef_9498 k M a)))
          (AffineSpace.coord (Spec (CommRingCat.of k)) i) =
        (ConcreteCategory.hom (Scheme.Hom.appTop (𝟙 (schemeDef_255 k M))))
          (AffineSpace.coord (Spec (CommRingCat.of k)) i) := by
    intro i
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, Scheme.Hom.id_appTop,
      CommRingCat.id_apply]
    obtain ⟨i⟩ := i
    cases i with
    | inl b =>
      have hg : (ConcreteCategory.hom (Scheme.Hom.appTop (auxDef_9498 k M a)))
          (AffineSpace.coord (Spec (CommRingCat.of k))
            (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))) =
          AffineSpace.coord (Spec (CommRingCat.of k))
            (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)) := by
        have h := scheme_lem_15 k M a b
        rwa [scheme_eq_lem_77] at h
      have hf : (ConcreteCategory.hom (Scheme.Hom.appTop (auxDef_9498 k M (-a))))
          (AffineSpace.coord (Spec (CommRingCat.of k))
            (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))) =
          AffineSpace.coord (Spec (CommRingCat.of k))
            (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)) := by
        have h := scheme_lem_15 k M (-a) b
        rwa [scheme_eq_lem_77] at h
      rw [hg, hf]
    | inr j =>
      rw [← scheme_lem_18 k M j, scheme_lem_21, map_add,
        scheme_lem_21, scheme_lem_62, aux_lem_25566,
        eq_of_scheme_lem_160]
      ring
  exact AffineSpace.hom_ext h1 h2

def auxDef_1501 (k : Type u) [Field k] (M : ℕ) (a : k) : schemeDef_255 k M ≅ schemeDef_255 k M where
  hom := auxDef_9498 k M a
  inv := auxDef_9498 k M (-a)
  hom_inv_id := aux_eq_lem_15841 k M a
  inv_hom_id := aux_eq_lem_848 k M a

@[simp]
theorem aux_eq_lem_16464 (k : Type u) [Field k] (M : ℕ) (a : k) :
    (auxDef_1501 k M a).hom = auxDef_9498 k M a := rfl

@[simp]
theorem aux_eq_lem_15394 (k : Type u) [Field k] (M : ℕ) (a : k) :
    (auxDef_1501 k M a).inv = auxDef_9498 k M (-a) := rfl

private theorem scheme_eq_lem_9 (k : Type u) [Field k] (M : ℕ) (a : k) :
    ∃ f : schemeDef_223 k (ULift.{u, 0} (Fin M)) ⟶ schemeDef_255 k M,
      f ≫ schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
          schemeDef_189 k (ULift.{u, 0} (Fin M)) ∧
        IsClosedImmersion f ∧
        f ≫ schemeDef_57 k M 1 = 𝟙 (schemeDef_223 k (ULift.{u, 0} (Fin M))) ∧
        (ConcreteCategory.hom (Scheme.Hom.appTop f)) (schemeDef_233 k M) =
          schemeRingHomDef_26 k (schemeDef_189 k (ULift.{u, 0} (Fin M))) a := by
  refine ⟨AffineSpace.homOfVector (schemeDef_189 k (ULift.{u, 0} (Fin M)))
      (fun i : ULift.{u, 0} (Fin M ⊕ Fin 1) =>
        Sum.elim
          (fun b : Fin M =>
            AffineSpace.coord (Spec (CommRingCat.of k)) (⟨b⟩ : ULift.{u, 0} (Fin M)))
          (fun _ : Fin 1 =>
            schemeRingHomDef_26 k (schemeDef_189 k (ULift.{u, 0} (Fin M))) a)
          i.down),
    ?_, ?_, ?_, ?_⟩
  · simp
  · refine of_scheme_lem_260 _ ?_ ?_
    · simp
    · rintro ⟨b⟩
      exact ⟨AffineSpace.coord (Spec (CommRingCat.of k))
        (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)), by simp⟩
  · apply AffineSpace.hom_ext
    · rw [Category.assoc, aux_lem_33539]
      simp
    · rintro ⟨b⟩
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, scheme_lem_64]
      simp
  · simp

def auxDef_2591 (k : Type u) [Field k] (M : ℕ) (a : k) :
    schemeDef_223 k (ULift.{u, 0} (Fin M)) ⟶ schemeDef_255 k M :=
  (scheme_eq_lem_9 k M a).choose

@[simp]
theorem aux_lem_25164 (k : Type u) [Field k] (M : ℕ) (a : k) :
    auxDef_2591 k M a ≫ schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
      schemeDef_189 k (ULift.{u, 0} (Fin M)) :=
  (scheme_eq_lem_9 k M a).choose_spec.1

theorem of_scheme_lem_220 (k : Type u) [Field k] (M : ℕ) (a : k) {Z : Scheme.{u}}
    (g : Spec (CommRingCat.of k) ⟶ Z) :
    auxDef_2591 k M a ≫ schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) ≫ g =
      schemeDef_189 k (ULift.{u, 0} (Fin M)) ≫ g := by
  rw [← Category.assoc, aux_lem_25164]

theorem aux_lem_2340 (k : Type u) [Field k] (M : ℕ) (a : k) :
    IsClosedImmersion (auxDef_2591 k M a) :=
  (scheme_eq_lem_9 k M a).choose_spec.2.1

instance h_step_54130 (k : Type u) [Field k] (M : ℕ) (a : k) :
    IsClosedImmersion (auxDef_2591 k M a) :=
  aux_lem_2340 k M a

@[simp]
theorem aux_eq_lem_12054 (k : Type u) [Field k] (M : ℕ) (a : k) :
    auxDef_2591 k M a ≫ schemeDef_57 k M 1 = 𝟙 (schemeDef_223 k (ULift.{u, 0} (Fin M))) :=
  (scheme_eq_lem_9 k M a).choose_spec.2.2.1

@[simp]
theorem eq_of_scheme_lem_324 (k : Type u) [Field k] (M : ℕ) (a : k) {Z : Scheme.{u}}
    (g : schemeDef_223 k (ULift.{u, 0} (Fin M)) ⟶ Z) :
    auxDef_2591 k M a ≫ schemeDef_57 k M 1 ≫ g = g := by
  rw [← Category.assoc, aux_eq_lem_12054, Category.id_comp]

theorem scheme_lem_73 (k : Type u) [Field k] (M : ℕ) (a : k) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (auxDef_2591 k M a))) (schemeDef_233 k M) =
      schemeRingHomDef_26 k (schemeDef_189 k (ULift.{u, 0} (Fin M))) a :=
  (scheme_eq_lem_9 k M a).choose_spec.2.2.2

def finsetProdDef_7 (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι] [DecidableEq ι]
    (e : ι → k) (i : ι) : ↑((schemeDef_255 k M).presheaf.obj (Opposite.op ⊤)) :=
  ∏ j ∈ Finset.univ.erase i,
    (schemeDef_233 k M -
      schemeRingHomDef_26 k (schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin 1))) (e j))

def auxDef_9896 (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι] [DecidableEq ι]
    (e : ι → k) (i : ι) : (schemeDef_255 k M).Opens :=
  (schemeDef_255 k M).basicOpen (finsetProdDef_7 k M e i)

abbrev schemeDef_184 (k : Type u) [Field k] (M : ℕ) {ι : Type u} (e : ι → k) {A : ι → Scheme.{u}}
    (ρ : ∀ i, A i ⟶ schemeDef_223 k (ULift.{u, 0} (Fin M))) (i : ι) : A i ⟶ schemeDef_255 k M :=
  ρ i ≫ auxDef_2591 k M (e i)

def schemeDef_253 (k : Type u) [Field k] (M : ℕ) {ι : Type u} (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ schemeDef_223 k (ULift.{u, 0} (Fin M))) : (∐ A) ⟶ schemeDef_255 k M :=
  Sigma.desc fun i => ρ i ≫ auxDef_2591 k M (e i)

@[simp]
theorem eq_of_scheme_lem_170 (k : Type u) [Field k] (M : ℕ) {ι : Type u} (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ schemeDef_223 k (ULift.{u, 0} (Fin M))) (i : ι) :
    Sigma.ι A i ≫ schemeDef_253 k M e A ρ = ρ i ≫ auxDef_2591 k M (e i) := by
  simp [schemeDef_253]

@[simp]
theorem eq_of_scheme_lem_408 (k : Type u) [Field k] (M : ℕ) {ι : Type u} (e : ι → k)
    (A : ι → Scheme.{u}) (ρ : ∀ i, A i ⟶ schemeDef_223 k (ULift.{u, 0} (Fin M))) (i : ι)
    {Z : Scheme.{u}} (g : schemeDef_255 k M ⟶ Z) :
    Sigma.ι A i ≫ schemeDef_253 k M e A ρ ≫ g = ρ i ≫ auxDef_2591 k M (e i) ≫ g := by
  rw [← Category.assoc, eq_of_scheme_lem_170, Category.assoc]

private theorem scheme_eq_lem_65 (k : Type u) [Field k] (M : ℕ) (a : k)
    (G : ↑((schemeDef_223 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (auxDef_2591 k M a))) (schemeDef_119 k M G) = G := by
  have hp : schemeDef_119 k M G =
      (ConcreteCategory.hom (Scheme.Hom.appTop (schemeDef_57 k M 1))) G := rfl
  rw [hp, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, aux_eq_lem_12054,
    Scheme.Hom.id_appTop, CommRingCat.id_apply]

private theorem scheme_lem_32 (k : Type u) [Field k] (M : ℕ) (a x : k) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (auxDef_2591 k M a)))
        (schemeRingHomDef_26 k (schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin 1))) x) =
      schemeRingHomDef_26 k (schemeDef_189 k (ULift.{u, 0} (Fin M))) x := by
  rw [scheme_lem_62, aux_lem_25164]

private def finsetProdDef_34 (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    [DecidableEq ι] (e : ι → k) (j : ι) : ↑((schemeDef_255 k M).presheaf.obj (Opposite.op ⊤)) :=
  schemeRingHomDef_26 k (schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
      ((∏ l ∈ Finset.univ.erase j, (e j - e l))⁻¹) *
    ∏ l ∈ Finset.univ.erase j,
      (schemeDef_233 k M -
        schemeRingHomDef_26 k (schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin 1))) (e l))

private theorem scheme_eq_lem_14 (k : Type u) [Field k] (M : ℕ) {ι : Type u}
    [Fintype ι] [DecidableEq ι] (e : ι → k) (he : Function.Injective e) (i j : ι) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (auxDef_2591 k M (e i))))
        (finsetProdDef_34 k M e j) = if j = i then 1 else 0 := by
  have h_step_8998 : finsetProdDef_34 k M e j =
      schemeRingHomDef_26 k (schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
          ((∏ l ∈ Finset.univ.erase j, (e j - e l))⁻¹) *
        ∏ l ∈ Finset.univ.erase j,
          (schemeDef_233 k M -
            schemeRingHomDef_26 k (schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
              (e l)) := rfl
  rw [h_step_8998, map_mul, map_prod]
  simp only [map_sub, scheme_lem_32, scheme_lem_73]
  have aux_sym_8200 : (∏ l ∈ Finset.univ.erase j,
        (schemeRingHomDef_26 k (schemeDef_189 k (ULift.{u, 0} (Fin M))) (e i) -
          schemeRingHomDef_26 k (schemeDef_189 k (ULift.{u, 0} (Fin M))) (e l))) =
      schemeRingHomDef_26 k (schemeDef_189 k (ULift.{u, 0} (Fin M)))
        (∏ l ∈ Finset.univ.erase j, (e i - e l)) := by
    rw [map_prod]
    exact Finset.prod_congr rfl fun l _ => (map_sub _ _ _).symm
  rw [aux_sym_8200, ← map_mul]
  by_cases hji : j = i
  · rw [if_pos hji, ← hji]
    have aux_sym_8036 : (∏ l ∈ Finset.univ.erase j, (e j - e l)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro l hl
      exact sub_ne_zero_of_ne fun hcon => (Finset.mem_erase.mp hl).1 (he hcon).symm
    rw [inv_mul_cancel₀ aux_sym_8036, map_one]
  · have hz : (∏ l ∈ Finset.univ.erase j, (e i - e l)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨fun hc => hji hc.symm, Finset.mem_univ i⟩)
        (sub_self (e i))
    rw [if_neg hji, hz, mul_zero, map_zero]

private theorem scheme_sum_eq_lem (k : Type u) [Field k] (M : ℕ) {ι : Type u}
    [Fintype ι] [DecidableEq ι] (e : ι → k) (he : Function.Injective e)
    (G : ι → ↑((schemeDef_223 k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) (i : ι) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (auxDef_2591 k M (e i))))
        (∑ j : ι, schemeDef_119 k M (G j) * finsetProdDef_34 k M e j) = G i := by
  rw [map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp only [map_mul, scheme_eq_lem_65,
      scheme_eq_lem_14 k M e he i i]
    simp
  · intro j _ hj
    simp only [map_mul, scheme_eq_lem_14 k M e he i j]
    rw [if_neg hj, mul_zero]

private theorem eq_of_scheme_lem_83 (k : Type u) [Field k] {ι : Type u} (A : ι → Scheme.{u})
    (q : (∐ A) ⟶ Spec (CommRingCat.of k))
    (s t : ↑((∐ A).presheaf.obj (Opposite.op ⊤)))
    (h : ∀ i : ι, (ConcreteCategory.hom (Scheme.Hom.appTop (Sigma.ι A i))) s =
      (ConcreteCategory.hom (Scheme.Hom.appTop (Sigma.ι A i))) t) : s = t := by
  have aux_sym_6589 : ∀ (v : ↑((∐ A).presheaf.obj (Opposite.op ⊤))) (c : ULift.{u, 0} (Fin 1)),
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
      rw [aux_sym_6589 s c, aux_sym_6589 t c]
      exact h i
  calc s = (ConcreteCategory.hom (Scheme.Hom.appTop
        (AffineSpace.homOfVector q (fun _ : ULift.{u, 0} (Fin 1) => s))))
          (AffineSpace.coord (Spec (CommRingCat.of k)) (⟨0⟩ : ULift.{u, 0} (Fin 1))) :=
        (aux_sym_6589 s ⟨0⟩).symm
    _ = (ConcreteCategory.hom (Scheme.Hom.appTop
        (AffineSpace.homOfVector q (fun _ : ULift.{u, 0} (Fin 1) => t))))
          (AffineSpace.coord (Spec (CommRingCat.of k)) (⟨0⟩ : ULift.{u, 0} (Fin 1))) := by
        rw [hfg]
    _ = t := aux_sym_6589 t ⟨0⟩

theorem of_scheme_lem_230 (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    [DecidableEq ι] (e : ι → k) (he : Function.Injective e) (A : ι → Scheme.{u})
    [∀ i, IsAffine (A i)] (ρ : ∀ i, A i ⟶ schemeDef_223 k (ULift.{u, 0} (Fin M)))
    [∀ i, IsClosedImmersion (ρ i)] : IsClosedImmersion (schemeDef_253 k M e A ρ) := by
  have h_step_43811 : IsAffine (∐ A) := inferInstance
  have hsurj : ∀ F : ↑((∐ A).presheaf.obj (Opposite.op ⊤)),
      ∃ H : ↑((schemeDef_255 k M).presheaf.obj (Opposite.op ⊤)),
        (ConcreteCategory.hom (Scheme.Hom.appTop (schemeDef_253 k M e A ρ))) H = F := by
    intro F
    refine ⟨∑ j : ι, schemeDef_119 k M (schemeDef_238 k M (ρ j)
        ((ConcreteCategory.hom (Scheme.Hom.appTop (Sigma.ι A j))) F)) *
          finsetProdDef_34 k M e j, ?_⟩
    refine eq_of_scheme_lem_83 k A
      (Sigma.desc fun j => ρ j ≫ schemeDef_189 k (ULift.{u, 0} (Fin M))) _ _ fun i => ?_
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, eq_of_scheme_lem_170, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply,
      scheme_sum_eq_lem k M e he
        (fun j => schemeDef_238 k M (ρ j)
          ((ConcreteCategory.hom (Scheme.Hom.appTop (Sigma.ι A j))) F)) i,
      scheme_eq_lem_44]
  exact IsClosedImmersion.of_surjective_of_isAffine (schemeDef_253 k M e A ρ) hsurj

theorem eq_of_scheme_lem_215 (k : Type u) [Field k] (M : ℕ) {ι : Type u} (e : ι → k)
    (A : ι → Scheme.{u}) (ρ : ∀ i, A i ⟶ schemeDef_223 k (ULift.{u, 0} (Fin M)))
    (q : (∐ A) ⟶ Spec (CommRingCat.of k))
    (hq : ∀ i, Sigma.ι A i ≫ q = ρ i ≫ schemeDef_189 k (ULift.{u, 0} (Fin M))) :
    schemeDef_253 k M e A ρ ≫ schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) = q := by
  refine CategoryTheory.Limits.Sigma.hom_ext _ _ fun i => ?_
  rw [eq_of_scheme_lem_408, aux_lem_25164, hq i]

private theorem eq_of_scheme_lem_287 {ι : Type u} (A : ι → Scheme.{u}) (x : ↥(∐ A)) :
    ∃ (j : ι) (b : ↥(A j)), (Sigma.ι A j).base b = x := by
  obtain ⟨⟨i, y⟩, rfl⟩ := (sigmaMk A).surjective x
  exact ⟨i, y, (sigmaMk_mk A i y).symm⟩

private theorem of_scheme_lem_364 (k : Type u) [Field k] (M : ℕ) {ι : Type u} (e : ι → k)
    (A : ι → Scheme.{u}) (ρ : ∀ i, A i ⟶ schemeDef_223 k (ULift.{u, 0} (Fin M))) (j : ι)
    (b : ↥(A j)) :
    (schemeDef_253 k M e A ρ).base ((Sigma.ι A j).base b) =
      (ρ j ≫ auxDef_2591 k M (e j)).base b := by
  show (Sigma.ι A j ≫ schemeDef_253 k M e A ρ).base b = (ρ j ≫ auxDef_2591 k M (e j)).base b
  rw [eq_of_scheme_lem_170]

private theorem scheme_finset_mem_lem (k : Type u) [Field k] (M : ℕ) {ι : Type u}
    [Fintype ι] [DecidableEq ι] (e : ι → k) (i j : ι) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (auxDef_2591 k M (e j)))) (finsetProdDef_7 k M e i) =
      schemeRingHomDef_26 k (schemeDef_189 k (ULift.{u, 0} (Fin M)))
        (∏ l ∈ Finset.univ.erase i, (e j - e l)) := by
  have h_step_45035 : finsetProdDef_7 k M e i =
      ∏ l ∈ Finset.univ.erase i,
        (schemeDef_233 k M -
          schemeRingHomDef_26 k (schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin 1))) (e l)) := rfl
  rw [h_step_45035, map_prod, map_prod]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [map_sub, map_sub, scheme_lem_73, scheme_lem_62,
    aux_lem_25164]

private theorem scheme_finset_mem_lem_3 (k : Type u) [Field k] (M : ℕ) {ι : Type u}
    [Fintype ι] [DecidableEq ι] (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ schemeDef_223 k (ULift.{u, 0} (Fin M))) (i j : ι) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (ρ j ≫ auxDef_2591 k M (e j))))
        (finsetProdDef_7 k M e i) =
      schemeRingHomDef_26 k (ρ j ≫ schemeDef_189 k (ULift.{u, 0} (Fin M)))
        (∏ l ∈ Finset.univ.erase i, (e j - e l)) := by
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, scheme_finset_mem_lem,
    scheme_lem_62]

private theorem mem_of_scheme_lem_13 (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    [DecidableEq ι] (e : ι → k) (he : Function.Injective e) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ schemeDef_223 k (ULift.{u, 0} (Fin M))) (i : ι) (b : ↥(A i)) :
    (ρ i ≫ auxDef_2591 k M (e i)).base b ∈ auxDef_9896 k M e i := by
  have h_step_10306 : (∏ l ∈ Finset.univ.erase i, (e i - e l)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro l hl
    exact sub_ne_zero.2 fun hx => (Finset.mem_erase.1 hl).1 (he hx).symm
  have hunit : IsUnit ((ConcreteCategory.hom (Scheme.Hom.appTop (ρ i ≫ auxDef_2591 k M (e i))))
      (finsetProdDef_7 k M e i)) := by
    rw [scheme_finset_mem_lem_3]
    exact IsUnit.map _ (isUnit_iff_ne_zero.2 h_step_10306)
  have h_step_32330 : (Opens.map (ρ i ≫ auxDef_2591 k M (e i)).base).obj (auxDef_9896 k M e i) =
      (A i).basicOpen ((ConcreteCategory.hom (Scheme.Hom.appTop
        (ρ i ≫ auxDef_2591 k M (e i)))) (finsetProdDef_7 k M e i)) :=
    Scheme.preimage_basicOpen _ _
  have hpre : (Opens.map (ρ i ≫ auxDef_2591 k M (e i)).base).obj (auxDef_9896 k M e i) = ⊤ := by
    rw [h_step_32330]
    exact (A i).basicOpen_of_isUnit hunit
  have hmem : b ∈ (Opens.map (ρ i ≫ auxDef_2591 k M (e i)).base).obj (auxDef_9896 k M e i) := by
    rw [hpre]; trivial
  exact hmem

private theorem of_scheme_lem_15 (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    [DecidableEq ι] (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ schemeDef_223 k (ULift.{u, 0} (Fin M))) (i j : ι) (aux_sym_8036 : j ≠ i)
    (b : ↥(A j)) :
    (ρ j ≫ auxDef_2591 k M (e j)).base b ∉ auxDef_9896 k M e i := by
  have aux_sym_6647 : (∏ l ∈ Finset.univ.erase i, (e j - e l)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_erase.2 ⟨aux_sym_8036, Finset.mem_univ j⟩) (sub_self _)
  have h_step_32330 : (Opens.map (ρ j ≫ auxDef_2591 k M (e j)).base).obj (auxDef_9896 k M e i) =
      (A j).basicOpen ((ConcreteCategory.hom (Scheme.Hom.appTop
        (ρ j ≫ auxDef_2591 k M (e j)))) (finsetProdDef_7 k M e i)) :=
    Scheme.preimage_basicOpen _ _
  have hpre : (Opens.map (ρ j ≫ auxDef_2591 k M (e j)).base).obj (auxDef_9896 k M e i) = ⊥ := by
    rw [h_step_32330, scheme_finset_mem_lem_3, aux_sym_6647, map_zero, Scheme.basicOpen_zero]
  intro hmem
  have h_step_25680 : b ∈ (Opens.map (ρ j ≫ auxDef_2591 k M (e j)).base).obj (auxDef_9896 k M e i) :=
    hmem
  rw [hpre] at h_step_25680
  simp at h_step_25680

private theorem of_scheme_lem_234 (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ schemeDef_223 k (ULift.{u, 0} (Fin M))) [∀ i, IsClosedImmersion (ρ i)] :
    QuasiCompact (schemeDef_253 k M e A ρ) := by
  have h_step_51667 : ∀ j, QuasiCompact (ρ j ≫ auxDef_2591 k M (e j)) := fun j => inferInstance
  refine ⟨fun V hV1 hV2 => ?_⟩
  have h_step_10179 : ⇑(schemeDef_253 k M e A ρ).base ⁻¹' V =
      ⋃ j, ⇑(Sigma.ι A j).base '' (⇑(ρ j ≫ auxDef_2591 k M (e j)).base ⁻¹' V) := by
    apply Set.Subset.antisymm
    · intro y hy
      obtain ⟨j, b, rfl⟩ := eq_of_scheme_lem_287 A y
      refine Set.mem_iUnion.2 ⟨j, b, ?_, rfl⟩
      show (ρ j ≫ auxDef_2591 k M (e j)).base b ∈ V
      rw [← of_scheme_lem_364 k M e A ρ j b]
      exact hy
    · intro y hy
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hy
      obtain ⟨b, hb, rfl⟩ := hj
      show (schemeDef_253 k M e A ρ).base ((Sigma.ι A j).base b) ∈ V
      rw [of_scheme_lem_364]
      exact hb
  rw [h_step_10179]
  refine isCompact_iUnion fun j => ?_
  exact (QuasiCompact.isCompact_preimage (f := ρ j ≫ auxDef_2591 k M (e j)) V hV1 hV2).image
    (Sigma.ι A j).continuous

private theorem scheme_comap_lem_8 (k : Type u) [Field k] (M : ℕ) {ι : Type u}
    [Fintype ι] [DecidableEq ι] (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ schemeDef_223 k (ULift.{u, 0} (Fin M))) [∀ i, IsClosedImmersion (ρ i)]
    (i : ι) (U : (schemeDef_255 k M).Opens) (hU : U ≤ auxDef_9896 k M e i) :
    (Scheme.Hom.ker (schemeDef_253 k M e A ρ)).comap U.ι =
      (Scheme.Hom.ker (ρ i ≫ auxDef_2591 k M (e i))).comap U.ι := by
  have : QuasiCompact (schemeDef_253 k M e A ρ) := of_scheme_lem_234 k M e A ρ
  have : QuasiCompact (ρ i ≫ auxDef_2591 k M (e i)) := inferInstance
  have h_step_55675 : ⇑(Scheme.Opens.ι (X := A i)
        ((Opens.map (ρ i ≫ auxDef_2591 k M (e i)).base).obj U) ≫ Sigma.ι A i).base =
      ⇑(Sigma.ι A i).base ∘
        ⇑(Scheme.Opens.ι (X := A i)
          ((Opens.map (ρ i ≫ auxDef_2591 k M (e i)).base).obj U)).base :=
    funext fun _ => rfl
  have hrange :
      Set.range ⇑(Scheme.Opens.ι (X := A i)
          ((Opens.map (ρ i ≫ auxDef_2591 k M (e i)).base).obj U) ≫ Sigma.ι A i).base =
        Set.range ⇑(Scheme.Opens.ι (X := ∐ A)
          ((Opens.map (schemeDef_253 k M e A ρ).base).obj U)).base := by
    rw [h_step_55675, Set.range_comp, Scheme.Opens.range_ι, Scheme.Opens.range_ι]
    show ⇑(Sigma.ι A i).base '' (⇑(ρ i ≫ auxDef_2591 k M (e i)).base ⁻¹'
        (U : Set ↥(schemeDef_255 k M))) =
      ⇑(schemeDef_253 k M e A ρ).base ⁻¹' (U : Set ↥(schemeDef_255 k M))
    apply Set.Subset.antisymm
    · rintro _ ⟨b, hb, rfl⟩
      show (schemeDef_253 k M e A ρ).base ((Sigma.ι A i).base b) ∈ (U : Set ↥(schemeDef_255 k M))
      rw [of_scheme_lem_364]
      exact hb
    · intro y hy
      obtain ⟨j, b, rfl⟩ := eq_of_scheme_lem_287 A y
      have hb : (ρ j ≫ auxDef_2591 k M (e j)).base b ∈ (U : Set ↥(schemeDef_255 k M)) := by
        have hy' : (schemeDef_253 k M e A ρ).base ((Sigma.ι A j).base b) ∈
            (U : Set ↥(schemeDef_255 k M)) := hy
        rwa [of_scheme_lem_364] at hy'
      rcases eq_or_ne j i with rfl | aux_sym_8036
      · exact ⟨b, hb, rfl⟩
      · exact absurd (hU hb) (of_scheme_lem_15 k M e A ρ i j aux_sym_8036 b)
  refine (scheme_comap_eq_lem_4 (schemeDef_253 k M e A ρ) U
      ((ρ i ≫ auxDef_2591 k M (e i)) ∣_ U)
      (IsOpenImmersion.isoOfRangeEq _ _ hrange).hom ?_).trans
    (scheme_comap_eq_lem_5 (ρ i ≫ auxDef_2591 k M (e i)) U).symm
  rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc,
    IsOpenImmersion.isoOfRangeEq_hom_fac, Category.assoc, eq_of_scheme_lem_170, morphismRestrict_ι]

private theorem aux_eq_lem_556 (k : Type u) [Field k] (M : ℕ) (a : k) :
    auxDef_2591 k M a = auxDef_13159 k M 1 ≫ auxDef_9498 k M a := by
  apply AffineSpace.hom_ext
  · rw [Category.assoc, aux_lem_25566, aux_lem_6014, aux_lem_25164]
  · rintro ⟨b | j⟩
    · have h0 := aux_eq_lem_12054 k M a
      have h1 := congrArg
        (fun m : schemeDef_223 k (ULift.{u, 0} (Fin M)) ⟶
            schemeDef_223 k (ULift.{u, 0} (Fin M)) =>
          (ConcreteCategory.hom (Scheme.Hom.appTop m))
            (AffineSpace.coord (Spec (CommRingCat.of k)) (⟨b⟩ : ULift.{u, 0} (Fin M)))) h0
      simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, scheme_lem_64,
        Scheme.Hom.id_appTop, CommRingCat.id_apply] at h1
      rw [h1, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
      have h2 := scheme_lem_15 k M a b
      rw [scheme_eq_lem_77] at h2
      rw [h2]
      have h3 := scheme_lem_91 k M 1 b
      rw [scheme_eq_lem_77] at h3
      rw [h3]
    · rw [← scheme_lem_18 k M j, scheme_lem_73, Scheme.Hom.comp_appTop,
        CommRingCat.comp_apply, scheme_lem_21, map_add, scheme_lem_62,
        aux_lem_6014]
      have h4 := aux_eq_zero_lem_2026 k M 1 (0 : Fin 1)
      rw [scheme_eq_lem_77] at h4
      rw [scheme_lem_107, h4, zero_add]

private theorem of_scheme_lem_200 (aux_sym_4595 : auxDef_9415.{u}) (k : Type u)
    [Field k] (M c : ℕ) (a : k) {B : Scheme.{u}}
    (σ : B ⟶ schemeDef_223 k (ULift.{u, 0} (Fin M))) [IsClosedImmersion σ]
    (hσ : AuxNs2902 (schemeDef_189 k (ULift.{u, 0} (Fin M))) σ c) :
    AuxNs2902 (schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
      (σ ≫ auxDef_2591 k M a) (c + 1) := by
  have h1 : AuxNs2902 (schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
      (σ ≫ auxDef_13159 k M 1) (c + 1) := AuxNs2902.of_scheme_lem_33 aux_sym_4595 k σ 1 hσ
  have h2 := h1.of_scheme_lem_368 (auxDef_1501 k M a)
      (schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin 1))) (by simp)
  rw [aux_eq_lem_556, ← Category.assoc]
  exact h2

theorem of_scheme_lem_321 (aux_sym_4595 : auxDef_9415.{u}) (k : Type u) [Field k]
    (M c : ℕ) {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι → k) (he : Function.Injective e)
    (A : ι → Scheme.{u}) [∀ i, IsAffine (A i)]
    (ρ : ∀ i, A i ⟶ schemeDef_223 k (ULift.{u, 0} (Fin M))) [∀ i, IsClosedImmersion (ρ i)]
    (h : ∀ i, AuxNs2902 (schemeDef_189 k (ULift.{u, 0} (Fin M))) (ρ i) c) :
    AuxNs2902 (schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
      (schemeDef_253 k M e A ρ) (c + 1) := by
  rw [finset_comap_iff_of_scheme_lem]
  intro x
  obtain ⟨i, a, rfl⟩ := eq_of_scheme_lem_287 A x
  have h_step_19583 := of_scheme_lem_200 aux_sym_4595 k M c (e i) (ρ i) (h i)
  rw [finset_comap_iff_of_scheme_lem] at h_step_19583
  obtain ⟨W, hW, q, h_step_32101, h_step_42393, h_step_11163⟩ := h_step_19583 a
  have : Smooth q := h_step_32101
  refine ⟨W ⊓ auxDef_9896 k M e i, ?_,
    (schemeDef_255 k M).homOfLE (inf_le_left) ≫ q, inferInstance, ?_, ?_⟩
  · show (schemeDef_253 k M e A ρ).base ((Sigma.ι A i).base a) ∈ W ⊓ auxDef_9896 k M e i
    rw [of_scheme_lem_364]
    exact ⟨hW, mem_of_scheme_lem_13 k M e he A ρ i a⟩
  · rw [Category.assoc, h_step_42393, ← Category.assoc, Scheme.homOfLE_ι]
  · have h_step_32551 := scheme_comap_lem_8 k M e A ρ i (W ⊓ auxDef_9896 k M e i)
      inf_le_right
    rw [Scheme.IdealSheafData.comap_comp, ← h_step_11163, comap_eq_of_scheme_sheaf_lem_196, comap_eq_of_scheme_sheaf_lem_196,
      ← Scheme.IdealSheafData.comap_comp, Scheme.homOfLE_ι]
    exact h_step_32551

def schemeDef_268 (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι] [DecidableEq ι]
    (e : ι → k) (A : ι → Scheme.{u}) (ρ : ∀ i, A i ⟶ schemeDef_223 k (ULift.{u, 0} (Fin M)))
    (i : ι) : (∐ A).Opens :=
  (Opens.map (schemeDef_253 k M e A ρ).base).obj (auxDef_9896 k M e i)

private theorem scheme_finset_mem_lem_2 (k : Type u) [Field k] (M : ℕ) {ι : Type u}
    [Fintype ι] [DecidableEq ι] (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ schemeDef_223 k (ULift.{u, 0} (Fin M))) (i j : ι) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (Sigma.ι A j ≫ schemeDef_253 k M e A ρ)))
        (finsetProdDef_7 k M e i) =
      schemeRingHomDef_26 k (ρ j ≫ schemeDef_189 k (ULift.{u, 0} (Fin M)))
        (∏ l ∈ Finset.univ.erase i, (e j - e l)) := by
  have h_step_55675 : finsetProdDef_7 k M e i =
      ∏ l ∈ Finset.univ.erase i,
        (schemeDef_233 k M -
          schemeRingHomDef_26 k (schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin 1))) (e l)) := rfl
  rw [eq_of_scheme_lem_170, h_step_55675, map_prod, map_prod]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [map_sub, map_sub, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, CommRingCat.comp_apply,
    scheme_lem_73, scheme_lem_62, scheme_lem_62,
    scheme_lem_62, aux_lem_25164]

private theorem eq_of_scheme_lem_365 (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    [DecidableEq ι] (e : ι → k) (he : Function.Injective e) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ schemeDef_223 k (ULift.{u, 0} (Fin M))) (i : ι) :
    (Opens.map (Sigma.ι A i ≫ schemeDef_253 k M e A ρ).base).obj (auxDef_9896 k M e i) = ⊤ := by
  have hpre : (Opens.map (Sigma.ι A i ≫ schemeDef_253 k M e A ρ).base).obj (auxDef_9896 k M e i) =
      (A i).basicOpen ((ConcreteCategory.hom (Scheme.Hom.appTop
        (Sigma.ι A i ≫ schemeDef_253 k M e A ρ))) (finsetProdDef_7 k M e i)) :=
    Scheme.preimage_basicOpen _ _
  rw [hpre, scheme_finset_mem_lem_2 k M e A ρ i i]
  have aux_sym_8036 : (∏ l ∈ Finset.univ.erase i, (e i - e l)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun l hl => ?_
    exact sub_ne_zero_of_ne fun hcon => (Finset.mem_erase.mp hl).1 (he hcon).symm
  apply Scheme.basicOpen_of_isUnit
  exact IsUnit.map (schemeRingHomDef_26 k (ρ i ≫ schemeDef_189 k (ULift.{u, 0} (Fin M))))
    (isUnit_iff_ne_zero.mpr aux_sym_8036)

private theorem eq_of_scheme_lem_68 (k : Type u) [Field k] (M : ℕ) {ι : Type u}
    [Fintype ι] [DecidableEq ι] (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ schemeDef_223 k (ULift.{u, 0} (Fin M))) (i j : ι) (hij : j ≠ i) :
    (Opens.map (Sigma.ι A j ≫ schemeDef_253 k M e A ρ).base).obj (auxDef_9896 k M e i) = ⊥ := by
  have hpre : (Opens.map (Sigma.ι A j ≫ schemeDef_253 k M e A ρ).base).obj (auxDef_9896 k M e i) =
      (A j).basicOpen ((ConcreteCategory.hom (Scheme.Hom.appTop
        (Sigma.ι A j ≫ schemeDef_253 k M e A ρ))) (finsetProdDef_7 k M e i)) :=
    Scheme.preimage_basicOpen _ _
  have aux_sym_6647 : (∏ l ∈ Finset.univ.erase i, (e j - e l)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩) (sub_self (e j))
  rw [hpre, scheme_finset_mem_lem_2 k M e A ρ i j, aux_sym_6647, map_zero]
  simp

private theorem eq_of_scheme_lem_234 (k : Type u) [Field k] (M : ℕ)
    {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι → k) (he : Function.Injective e)
    (A : ι → Scheme.{u}) (ρ : ∀ i, A i ⟶ schemeDef_223 k (ULift.{u, 0} (Fin M))) (i : ι) :
    Set.range (Sigma.ι A i).base = Set.range (schemeDef_268 k M e A ρ i).ι.base := by
  rw [Scheme.Opens.range_ι]
  refine Set.Subset.antisymm ?_ ?_
  · rintro x ⟨y, rfl⟩
    have hy : y ∈ (Opens.map (Sigma.ι A i ≫ schemeDef_253 k M e A ρ).base).obj
        (auxDef_9896 k M e i) := by
      rw [eq_of_scheme_lem_365 k M e he A ρ i]
      simp
    exact hy
  · intro x hx
    obtain ⟨j, y, rfl⟩ := eq_of_scheme_lem_287 A x
    by_cases hij : j = i
    · subst hij
      exact Set.mem_range_self y
    · exfalso
      have hy : y ∈ (Opens.map (Sigma.ι A j ≫ schemeDef_253 k M e A ρ).base).obj
          (auxDef_9896 k M e i) := hx
      rw [eq_of_scheme_lem_68 k M e A ρ i j hij] at hy
      have hy' : y ∈ ((⊥ : (A j).Opens) : Set ↥(A j)) := hy
      rw [TopologicalSpace.Opens.coe_bot] at hy'
      exact (Set.mem_empty_iff_false y).mp hy'

private theorem scheme_eq_lem_28 (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    [DecidableEq ι] (e : ι → k) (he : Function.Injective e) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ schemeDef_223 k (ULift.{u, 0} (Fin M))) (i : ι) :
    ∃ φ : A i ≅ (↑(schemeDef_268 k M e A ρ i) : Scheme.{u}),
      φ.hom ≫ (schemeDef_268 k M e A ρ i).ι = Sigma.ι A i := by
  have hrange := eq_of_scheme_lem_234 k M e he A ρ i
  refine ⟨IsOpenImmersion.isoOfRangeEq (Sigma.ι A i) (schemeDef_268 k M e A ρ i).ι hrange, ?_⟩
  apply IsOpenImmersion.isoOfRangeEq_hom_fac

def schemeDef_247 (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι] [DecidableEq ι]
    (e : ι → k) (he : Function.Injective e) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ schemeDef_223 k (ULift.{u, 0} (Fin M))) (i : ι) :
    A i ≅ (↑(schemeDef_268 k M e A ρ i) : Scheme.{u}) :=
  (scheme_eq_lem_28 k M e he A ρ i).choose

@[simp]
theorem eq_of_scheme_lem_117 (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    [DecidableEq ι] (e : ι → k) (he : Function.Injective e) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ schemeDef_223 k (ULift.{u, 0} (Fin M))) (i : ι) :
    (schemeDef_247 k M e he A ρ i).hom ≫ (schemeDef_268 k M e A ρ i).ι = Sigma.ι A i :=
  (scheme_eq_lem_28 k M e he A ρ i).choose_spec

@[simp]
theorem of_scheme_lem_392 (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    [DecidableEq ι] (e : ι → k) (he : Function.Injective e) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ schemeDef_223 k (ULift.{u, 0} (Fin M))) (i : ι) {Z : Scheme.{u}}
    (g : (∐ A) ⟶ Z) :
    (schemeDef_247 k M e he A ρ i).hom ≫ (schemeDef_268 k M e A ρ i).ι ≫ g =
      Sigma.ι A i ≫ g := by
  rw [← Category.assoc, eq_of_scheme_lem_117]

abbrev schemeDef_212 (k : Type u) [Field k] (M : ℕ) {ι : Type u} (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ schemeDef_223 k (ULift.{u, 0} (Fin M))) :
    (∐ A) ⟶ schemeDef_223 k (ULift.{u, 0} (Fin (M + 1))) :=
  schemeDef_253 k M e A ρ ≫
    (schemeDef_40 (auxDef_5605.{u} M 1) (Spec (CommRingCat.of k))).hom

theorem eq_of_scheme_lem_165 (k : Type u) [Field k] (M : ℕ) {ι : Type u} (e : ι → k)
    (A : ι → Scheme.{u}) (ρ : ∀ i, A i ⟶ schemeDef_223 k (ULift.{u, 0} (Fin M)))
    (q : (∐ A) ⟶ Spec (CommRingCat.of k))
    (hq : ∀ i, Sigma.ι A i ≫ q = ρ i ≫ schemeDef_189 k (ULift.{u, 0} (Fin M))) :
    schemeDef_212 k M e A ρ ≫ schemeDef_189 k (ULift.{u, 0} (Fin (M + 1))) = q := by
  rw [Category.assoc, scheme_lem_88]
  exact eq_of_scheme_lem_215 k M e A ρ q hq

theorem of_scheme_lem_141 (aux_sym_4595 : auxDef_9415.{u}) (k : Type u) [Field k]
    (M c : ℕ) {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι → k) (he : Function.Injective e)
    (A : ι → Scheme.{u}) [∀ i, IsAffine (A i)]
    (ρ : ∀ i, A i ⟶ schemeDef_223 k (ULift.{u, 0} (Fin M))) [∀ i, IsClosedImmersion (ρ i)]
    (h : ∀ i, AuxNs2902 (schemeDef_189 k (ULift.{u, 0} (Fin M))) (ρ i) c) :
    AuxNs2902 (schemeDef_189 k (ULift.{u, 0} (Fin (M + 1))))
      (schemeDef_212 k M e A ρ) (c + 1) := by
  have : IsClosedImmersion (schemeDef_253 k M e A ρ) := of_scheme_lem_230 k M e he A ρ
  exact (of_scheme_lem_321 aux_sym_4595 k M c e he A ρ h).of_scheme_lem_368
    (schemeDef_40 (auxDef_5605.{u} M 1) (Spec (CommRingCat.of k)))
    (schemeDef_189 k (ULift.{u, 0} (Fin (M + 1))))
    (scheme_lem_88 k (auxDef_5605.{u} M 1))

end AuxNs6572

end
