import Mathlib
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeMod
import Reductions.Scheme.SchemeSheafList50
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

def schemeDef_285 {n₁ n₂ n : Type u} (e : n₁ ⊕ n₂ ≃ n) (S : Scheme.{u}) {X : Scheme.{u}}
    (f : X ⟶ AffineSpace n₁ S) (g : X ⟶ AffineSpace n₂ S) :
    X ⟶ AffineSpace n S :=
  AffineSpace.homOfVector (f ≫ AffineSpace n₁ S ↘ S)
    (fun i =>
      Sum.elim (fun a => f.appTop (AffineSpace.coord S a))
        (fun b => g.appTop (AffineSpace.coord S b)) (e.symm i))

@[simp]
theorem of_scheme_lem_406 {n₁ n₂ n : Type u} (e : n₁ ⊕ n₂ ≃ n) (S : Scheme.{u})
    {X : Scheme.{u}} (f : X ⟶ AffineSpace n₁ S) (g : X ⟶ AffineSpace n₂ S) (a : n₁) :
    (schemeDef_285 e S f g).appTop (AffineSpace.coord S (e (Sum.inl a))) =
      f.appTop (AffineSpace.coord S a) := by
  simp [schemeDef_285]

@[simp]
theorem of_scheme_lem_487 {n₁ n₂ n : Type u} (e : n₁ ⊕ n₂ ≃ n) (S : Scheme.{u})
    {X : Scheme.{u}} (f : X ⟶ AffineSpace n₁ S) (g : X ⟶ AffineSpace n₂ S) (b : n₂) :
    (schemeDef_285 e S f g).appTop (AffineSpace.coord S (e (Sum.inr b))) =
      g.appTop (AffineSpace.coord S b) := by
  simp [schemeDef_285]

theorem eq_of_scheme_lem_271 {n₁ n₂ n : Type u} (e : n₁ ⊕ n₂ ≃ n) (S : Scheme.{u})
    {X : Scheme.{u}} (f : X ⟶ AffineSpace n₁ S) (g : X ⟶ AffineSpace n₂ S) :
    schemeDef_285 e S f g ≫ AffineSpace n S ↘ S = f ≫ AffineSpace n₁ S ↘ S := by
  simp [schemeDef_285]

private theorem eq_of_scheme_lem_151 {n₁ n₂ n : Type u} (e : n₁ ⊕ n₂ ≃ n) (S : Scheme.{u})
    {X : Scheme.{u}} (f : X ⟶ AffineSpace n₁ S) (g : X ⟶ AffineSpace n₂ S) :
    schemeDef_285 e S f g ≫ AffineSpace.reindex (S := S) (fun a : n₁ => e (Sum.inl a)) = f := by
  refine AffineSpace.hom_ext ?_ (fun a => ?_)
  · simp [schemeDef_285]
  · rw [AlgebraicGeometry.Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    simp

private theorem eq_of_scheme_lem_194 {n₁ n₂ n : Type u} (e : n₁ ⊕ n₂ ≃ n) (S : Scheme.{u})
    {X : Scheme.{u}} (f : X ⟶ AffineSpace n₁ S) (g : X ⟶ AffineSpace n₂ S)
    (hfg : f ≫ (AffineSpace n₁ S ↘ S) = g ≫ (AffineSpace n₂ S ↘ S)) :
    schemeDef_285 e S f g ≫ AffineSpace.reindex (S := S) (fun b : n₂ => e (Sum.inr b)) = g := by
  refine AffineSpace.hom_ext ?_ (fun b => ?_)
  · simpa [schemeDef_285] using hfg
  · rw [AlgebraicGeometry.Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    simp

private theorem eq_of_scheme_lem_497 {n₁ n₂ n : Type u} (e : n₁ ⊕ n₂ ≃ n) (S : Scheme.{u})
    {X : Scheme.{u}} (f : X ⟶ AffineSpace n₁ S) (g : X ⟶ AffineSpace n₂ S)
    (m : X ⟶ AffineSpace n S)
    (h₁ : m ≫ AffineSpace.reindex (S := S) (fun a : n₁ => e (Sum.inl a)) = f)
    (h₂ : m ≫ AffineSpace.reindex (S := S) (fun b : n₂ => e (Sum.inr b)) = g) :
    m = schemeDef_285 e S f g := by
  refine AffineSpace.hom_ext ?_ (fun i => ?_)
  · have h : (m ≫ AffineSpace.reindex (S := S) (fun a : n₁ => e (Sum.inl a))) ≫
        (AffineSpace n₁ S ↘ S) = f ≫ (AffineSpace n₁ S ↘ S) := by rw [h₁]
    simpa [schemeDef_285] using h
  · obtain ⟨j, rfl⟩ : ∃ j, e j = i := ⟨e.symm i, e.apply_symm_apply i⟩
    obtain (a | b) := j
    · have h : (m ≫ AffineSpace.reindex (S := S) (fun a : n₁ => e (Sum.inl a))).appTop
          (AffineSpace.coord S a) = f.appTop (AffineSpace.coord S a) := by rw [h₁]
      rw [AlgebraicGeometry.Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h
      simpa using h
    · have h : (m ≫ AffineSpace.reindex (S := S) (fun b : n₂ => e (Sum.inr b))).appTop
          (AffineSpace.coord S b) = g.appTop (AffineSpace.coord S b) := by rw [h₂]
      rw [AlgebraicGeometry.Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h
      simpa using h

theorem of_scheme_lem_315 {n₁ n₂ n : Type u} (e : n₁ ⊕ n₂ ≃ n) (S : Scheme.{u}) :
    IsPullback
      (AffineSpace.reindex (S := S) (fun a : n₁ => e (Sum.inl a)))
      (AffineSpace.reindex (S := S) (fun b : n₂ => e (Sum.inr b)))
      (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S) := by
  have hcomm : CommSq
      (AffineSpace.reindex (S := S) (fun a : n₁ => e (Sum.inl a)))
      (AffineSpace.reindex (S := S) (fun b : n₂ => e (Sum.inr b)))
      (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S) := ⟨by simp⟩
  have h_step_28198 : Limits.pullback.fst (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S) ≫
      (AffineSpace n₁ S ↘ S) =
      Limits.pullback.snd (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S) ≫
      (AffineSpace n₂ S ↘ S) := Limits.pullback.condition
  have hA : schemeDef_285 e S
      (Limits.pullback.fst (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S))
      (Limits.pullback.snd (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S)) ≫
      AffineSpace.reindex (S := S) (fun a : n₁ => e (Sum.inl a)) =
      Limits.pullback.fst (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S) :=
    eq_of_scheme_lem_151 e S _ _
  have hB : schemeDef_285 e S
      (Limits.pullback.fst (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S))
      (Limits.pullback.snd (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S)) ≫
      AffineSpace.reindex (S := S) (fun b : n₂ => e (Sum.inr b)) =
      Limits.pullback.snd (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S) :=
    eq_of_scheme_lem_194 e S _ _ h_step_28198
  have aux_sym_8526 : (𝟙 (AffineSpace n S)) = schemeDef_285 e S
      (AffineSpace.reindex (S := S) (fun a : n₁ => e (Sum.inl a)))
      (AffineSpace.reindex (S := S) (fun b : n₂ => e (Sum.inr b))) :=
    eq_of_scheme_lem_497 e S _ _ _ (Category.id_comp _) (Category.id_comp _)
  refine IsPullback.of_iso_pullback hcomm
    { hom := Limits.pullback.lift _ _ hcomm.w
      inv := schemeDef_285 e S
        (Limits.pullback.fst (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S))
        (Limits.pullback.snd (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S))
      hom_inv_id := ?_
      inv_hom_id := ?_ }
    (Limits.pullback.lift_fst _ _ _) (Limits.pullback.lift_snd _ _ _)
  · rw [aux_sym_8526]
    refine eq_of_scheme_lem_497 e S _ _ _ ?_ ?_
    · rw [Category.assoc, hA]
      exact Limits.pullback.lift_fst _ _ _
    · rw [Category.assoc, hB]
      exact Limits.pullback.lift_snd _ _ _
  · refine Limits.pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Limits.pullback.lift_fst, Category.id_comp]
      exact hA
    · rw [Category.assoc, Limits.pullback.lift_snd, Category.id_comp]
      exact hB

theorem of_scheme_lem_314 (n₁ n₂ : Type u) (S : Scheme.{u}) :
    IsPullback
      (AffineSpace.reindex (S := S) (Sum.inl : n₁ → n₁ ⊕ n₂))
      (AffineSpace.reindex (S := S) (Sum.inr : n₂ → n₁ ⊕ n₂))
      (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S) := by
  have h := of_scheme_lem_315 (Equiv.refl (n₁ ⊕ n₂)) S
  exact h

def auxDef_5877 (n m : ℕ) :
    (ULift.{u} (Fin n) ⊕ ULift.{u} (Fin m)) ≃ ULift.{u} (Fin n ⊕ Fin m) where
  toFun := Sum.elim (fun a => ULift.up (Sum.inl a.down)) (fun b => ULift.up (Sum.inr b.down))
  invFun := fun i =>
    Sum.elim (fun a => Sum.inl (ULift.up a)) (fun b => Sum.inr (ULift.up b)) i.down
  left_inv := by rintro (⟨a⟩ | ⟨b⟩) <;> rfl
  right_inv := by rintro ⟨a | b⟩ <;> rfl

@[simp]
theorem aux_eq_lem_983 (n m : ℕ) (a : Fin n) :
    auxDef_5877.{u} n m (Sum.inl (ULift.up a)) = ULift.up (Sum.inl a) := rfl

@[simp]
theorem aux_eq_lem_2526 (n m : ℕ) (b : Fin m) :
    auxDef_5877.{u} n m (Sum.inr (ULift.up b)) = ULift.up (Sum.inr b) := rfl

@[simp]
theorem aux_eq_lem_11799 (n m : ℕ) (a : Fin n) :
    (auxDef_5877.{u} n m).symm (ULift.up (Sum.inl a)) = Sum.inl (ULift.up a) := rfl

@[simp]
theorem aux_eq_lem_2251 (n m : ℕ) (b : Fin m) :
    (auxDef_5877.{u} n m).symm (ULift.up (Sum.inr b)) = Sum.inr (ULift.up b) := rfl

def schemeDef_135 (k : Type u) [Field k] (n m : ℕ) :
    schemeDef_223 k (ULift.{u} (Fin n ⊕ Fin m)) ⟶ schemeDef_223 k (ULift.{u} (Fin m)) :=
  AffineSpace.reindex (S := Spec (CommRingCat.of k))
    (fun j : ULift.{u} (Fin m) => (ULift.up (Sum.inr j.down) : ULift.{u} (Fin n ⊕ Fin m)))

def schemeDef_57 (k : Type u) [Field k] (n m : ℕ) :
    schemeDef_223 k (ULift.{u} (Fin n ⊕ Fin m)) ⟶ schemeDef_223 k (ULift.{u} (Fin n)) :=
  AffineSpace.reindex (S := Spec (CommRingCat.of k))
    (fun j : ULift.{u} (Fin n) => (ULift.up (Sum.inl j.down) : ULift.{u} (Fin n ⊕ Fin m)))

@[simp]
theorem aux_lem_10547 (k : Type u) [Field k] (n m : ℕ) :
    schemeDef_135 k n m ≫ schemeDef_189 k (ULift.{u} (Fin m)) =
      schemeDef_189 k (ULift.{u} (Fin n ⊕ Fin m)) := by
  simp [schemeDef_135]

@[simp]
theorem scheme_lem_99 (k : Type u) [Field k] (n m : ℕ) (j : Fin m) :
    (schemeDef_135 k n m).appTop
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)) =
      AffineSpace.coord (Spec (CommRingCat.of k))
        (ULift.up (Sum.inr j) : ULift.{u} (Fin n ⊕ Fin m)) := by
  simp [schemeDef_135]

@[simp]
theorem aux_lem_33539 (k : Type u) [Field k] (n m : ℕ) :
    schemeDef_57 k n m ≫ schemeDef_189 k (ULift.{u} (Fin n)) =
      schemeDef_189 k (ULift.{u} (Fin n ⊕ Fin m)) := by
  simp [schemeDef_57]

@[simp]
theorem scheme_lem_64 (k : Type u) [Field k] (n m : ℕ) (j : Fin n) :
    (schemeDef_57 k n m).appTop
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)) =
      AffineSpace.coord (Spec (CommRingCat.of k))
        (ULift.up (Sum.inl j) : ULift.{u} (Fin n ⊕ Fin m)) := by
  simp [schemeDef_57]

theorem aux_lem_17983 (k : Type u) [Field k] (n m : ℕ) :
    IsPullback (schemeDef_57 k n m) (schemeDef_135 k n m)
      (schemeDef_189 k (ULift.{u} (Fin n)))
      (schemeDef_189 k (ULift.{u} (Fin m))) :=
  of_scheme_lem_315 (auxDef_5877.{u} n m) (Spec (CommRingCat.of k))

theorem aux_lem_15921 (hs : auxDef_9415.{u}) (k : Type u) [Field k] (n m : ℕ) :
    AlgebraicGeometry.Smooth (schemeDef_135 k n m) :=
  MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Smooth)
    (aux_lem_17983 k n m) (hs k n)

theorem aux_lem_30778 (hs : auxDef_9415.{u}) (k : Type u) [Field k] (n m : ℕ) :
    AlgebraicGeometry.Smooth (schemeDef_57 k n m) := by
  have aux_sym_4595 : AlgebraicGeometry.Smooth (schemeDef_189 k (ULift.{u} (Fin m))) := hs k m
  have hpb : IsPullback (schemeDef_57 k n m) (schemeDef_135 k n m)
      (schemeDef_189 k (ULift.{u} (Fin n)))
      (schemeDef_189 k (ULift.{u} (Fin m))) :=
    of_scheme_lem_315 (auxDef_5877.{u} n m) (Spec (CommRingCat.of k))
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback hpb.flip aux_sym_4595

theorem aux_lem_29577 (hs : auxDef_9415.{u}) (k : Type u) [Field k]
    (n m : ℕ) :
    AlgebraicGeometry.Smooth (schemeDef_189 k (ULift.{u} (Fin n ⊕ Fin m))) := by
  have hn : AlgebraicGeometry.Smooth (schemeDef_189 k (ULift.{u} (Fin n))) := hs k n
  have hm : AlgebraicGeometry.Smooth (schemeDef_189 k (ULift.{u} (Fin m))) := hs k m
  have hbc : MorphismProperty.IsStableUnderBaseChange
      (@AlgebraicGeometry.Smooth : MorphismProperty Scheme.{u}) := inferInstance
  have hfst : AlgebraicGeometry.Smooth (schemeDef_57 k n m) :=
    hbc.of_isPullback (aux_lem_17983 k n m).flip hm
  have hcomp : AlgebraicGeometry.Smooth
      (schemeDef_57 k n m ≫ schemeDef_189 k (ULift.{u} (Fin n))) :=
    MorphismProperty.comp_mem (@AlgebraicGeometry.Smooth : MorphismProperty Scheme.{u})
      _ _ hfst hn
  rwa [aux_lem_33539] at hcomp

def schemeDef_199 (k : Type u) [Field k] (n m c : ℕ)
    (U : (schemeDef_223 k (ULift.{u} (Fin n))).Opens)
    (φ : U.toScheme ⟶ schemeDef_223 k (ULift.{u} (Fin c))) :
    (schemeDef_57 k n m ⁻¹ᵁ U).toScheme ⟶ schemeDef_223 k (ULift.{u} (Fin c ⊕ Fin m)) :=
  AffineSpace.homOfVector
    ((schemeDef_57 k n m ⁻¹ᵁ U).ι ≫ schemeDef_189 k (ULift.{u} (Fin n ⊕ Fin m)))
    (fun i =>
      Sum.elim
        (fun a : Fin c =>
          (AlgebraicGeometry.morphismRestrict (schemeDef_57 k n m) U ≫ φ).appTop
            (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up a)))
        (fun b : Fin m =>
          ((schemeDef_57 k n m ⁻¹ᵁ U).ι).appTop
            (AffineSpace.coord (Spec (CommRingCat.of k))
              (ULift.up (Sum.inr b) : ULift.{u} (Fin n ⊕ Fin m))))
        i.down)

theorem aux_lem_28284 (k : Type u) [Field k] (n m c : ℕ)
    (U : (schemeDef_223 k (ULift.{u} (Fin n))).Opens)
    (φ : U.toScheme ⟶ schemeDef_223 k (ULift.{u} (Fin c))) :
    schemeDef_199 k n m c U φ ≫ schemeDef_189 k (ULift.{u} (Fin c ⊕ Fin m)) =
      (schemeDef_57 k n m ⁻¹ᵁ U).ι ≫ schemeDef_189 k (ULift.{u} (Fin n ⊕ Fin m)) := by
  simp [schemeDef_199]

theorem aux_lem_17376 (k : Type u) [Field k] (n m c : ℕ)
    (U : (schemeDef_223 k (ULift.{u} (Fin n))).Opens)
    (φ : U.toScheme ⟶ schemeDef_223 k (ULift.{u} (Fin c))) :
    schemeDef_199 k n m c U φ ≫ schemeDef_135 k c m =
      (schemeDef_57 k n m ⁻¹ᵁ U).ι ≫ schemeDef_135 k n m := by
  refine AffineSpace.hom_ext ?_ ?_
  · rw [Category.assoc, aux_lem_10547, Category.assoc, aux_lem_10547, aux_lem_28284]
  · rintro ⟨j⟩
    simp only [AlgebraicGeometry.Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    rw [scheme_lem_99, scheme_lem_99]
    simp [schemeDef_199]

theorem aux_lem_32578 (k : Type u) [Field k] (n m c : ℕ)
    (U : (schemeDef_223 k (ULift.{u} (Fin n))).Opens)
    (φ : U.toScheme ⟶ schemeDef_223 k (ULift.{u} (Fin c)))
    (hφ : φ ≫ schemeDef_189 k (ULift.{u} (Fin c)) =
      U.ι ≫ schemeDef_189 k (ULift.{u} (Fin n))) :
    AlgebraicGeometry.morphismRestrict (schemeDef_57 k n m) U ≫ φ =
      schemeDef_199 k n m c U φ ≫ schemeDef_57 k c m := by
  refine AffineSpace.hom_ext ?_ ?_
  · have h1 : (AlgebraicGeometry.morphismRestrict (schemeDef_57 k n m) U ≫ φ) ≫
        schemeDef_189 k (ULift.{u} (Fin c)) =
        (schemeDef_57 k n m ⁻¹ᵁ U).ι ≫ schemeDef_189 k (ULift.{u} (Fin n ⊕ Fin m)) := by
      rw [Category.assoc, hφ, morphismRestrict_ι_assoc, aux_lem_33539]
    have h2 : (schemeDef_199 k n m c U φ ≫ schemeDef_57 k c m) ≫
        schemeDef_189 k (ULift.{u} (Fin c)) =
        (schemeDef_57 k n m ⁻¹ᵁ U).ι ≫ schemeDef_189 k (ULift.{u} (Fin n ⊕ Fin m)) := by
      rw [Category.assoc, aux_lem_33539, aux_lem_28284]
    exact h1.trans h2.symm
  · rintro ⟨j⟩
    have h : (schemeDef_199 k n m c U φ ≫ schemeDef_57 k c m).appTop
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)) =
        (AlgebraicGeometry.morphismRestrict (schemeDef_57 k n m) U ≫ φ).appTop
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)) := by
      rw [AlgebraicGeometry.Scheme.Hom.comp_appTop, CommRingCat.comp_apply, scheme_lem_64]
      simp [schemeDef_199]
    exact h.symm

theorem aux_lem_2470 (k : Type u) [Field k] (n m c : ℕ)
    (U : (schemeDef_223 k (ULift.{u} (Fin n))).Opens)
    (φ : U.toScheme ⟶ schemeDef_223 k (ULift.{u} (Fin c)))
    (hφ : φ ≫ schemeDef_189 k (ULift.{u} (Fin c)) =
      U.ι ≫ schemeDef_189 k (ULift.{u} (Fin n))) :
    IsPullback (schemeDef_199 k n m c U φ)
      (AlgebraicGeometry.morphismRestrict (schemeDef_57 k n m) U)
      (schemeDef_57 k c m) φ := by
  have h_step_50534 : IsPullback (AlgebraicGeometry.morphismRestrict (schemeDef_57 k n m) U)
      (schemeDef_57 k n m ⁻¹ᵁ U).ι U.ι (schemeDef_57 k n m) :=
    AlgebraicGeometry.isPullback_morphismRestrict (schemeDef_57 k n m) U
  have h_step_14244 := h_step_50534.paste_vert (aux_lem_17983 k n m)
  have h_step_27804 : IsPullback (AlgebraicGeometry.morphismRestrict (schemeDef_57 k n m) U)
      (schemeDef_199 k n m c U φ ≫ schemeDef_135 k c m)
      (φ ≫ schemeDef_189 k (ULift.{u} (Fin c)))
      (schemeDef_189 k (ULift.{u} (Fin m))) := by
    rw [aux_lem_17376, hφ]
    exact h_step_14244
  exact (h_step_27804.of_bot (aux_lem_32578 k n m c U φ hφ)
    (aux_lem_17983 k c m)).flip

theorem aux_lem_28547 (_hs : auxDef_9415.{u}) (k : Type u) [Field k] (n m c : ℕ)
    (U : (schemeDef_223 k (ULift.{u} (Fin n))).Opens)
    (φ : U.toScheme ⟶ schemeDef_223 k (ULift.{u} (Fin c)))
    [AlgebraicGeometry.Smooth φ]
    (hφ : φ ≫ schemeDef_189 k (ULift.{u} (Fin c)) =
      U.ι ≫ schemeDef_189 k (ULift.{u} (Fin n))) :
    AlgebraicGeometry.Smooth (schemeDef_199 k n m c U φ) := by
  have hsmooth : AlgebraicGeometry.Smooth φ := ‹AlgebraicGeometry.Smooth φ›
  exact MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Smooth)
    (aux_lem_2470 k n m c U φ hφ).flip hsmooth

end AuxNs6572

end
