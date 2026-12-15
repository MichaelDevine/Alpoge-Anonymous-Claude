import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme222
import Reductions.SchemesCurves.SchemesCurvesNs936ClosedSchemeStruct14
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

def schemeDef_284 {n₁ n₂ n : Type u} (e : n₁ ⊕ n₂ ≃ n) (S : Scheme.{u}) {X : Scheme.{u}}
    (f : X ⟶ AffineSpace n₁ S) (g : X ⟶ AffineSpace n₂ S) :
    X ⟶ AffineSpace n S :=
  AffineSpace.homOfVector (f ≫ AffineSpace n₁ S ↘ S)
    (fun i =>
      Sum.elim (fun a => f.appTop (AffineSpace.coord S a))
        (fun b => g.appTop (AffineSpace.coord S b)) (e.symm i))

@[simp]
theorem schemes_curves_eq_of_scheme_lem_910 {n₁ n₂ n : Type u} (e : n₁ ⊕ n₂ ≃ n) (S : Scheme.{u})
    {X : Scheme.{u}} (f : X ⟶ AffineSpace n₁ S) (g : X ⟶ AffineSpace n₂ S) (a : n₁) :
    (schemeDef_284 e S f g).appTop (AffineSpace.coord S (e (Sum.inl a))) =
      f.appTop (AffineSpace.coord S a) := by
  simp [schemeDef_284]

@[simp]
theorem schemes_curves_eq_of_scheme_lem_1094 {n₁ n₂ n : Type u} (e : n₁ ⊕ n₂ ≃ n) (S : Scheme.{u})
    {X : Scheme.{u}} (f : X ⟶ AffineSpace n₁ S) (g : X ⟶ AffineSpace n₂ S) (b : n₂) :
    (schemeDef_284 e S f g).appTop (AffineSpace.coord S (e (Sum.inr b))) =
      g.appTop (AffineSpace.coord S b) := by
  simp [schemeDef_284]

theorem schemes_curves_eq_of_scheme_lem_586 {n₁ n₂ n : Type u} (e : n₁ ⊕ n₂ ≃ n) (S : Scheme.{u})
    {X : Scheme.{u}} (f : X ⟶ AffineSpace n₁ S) (g : X ⟶ AffineSpace n₂ S) :
    schemeDef_284 e S f g ≫ AffineSpace n S ↘ S = f ≫ AffineSpace n₁ S ↘ S := by
  simp [schemeDef_284]

private theorem schemes_curves_prop_of_scheme_lem_238 {n₁ n₂ n : Type u} (e : n₁ ⊕ n₂ ≃ n) (S : Scheme.{u})
    {X : Scheme.{u}} (f : X ⟶ AffineSpace n₁ S) (g : X ⟶ AffineSpace n₂ S) :
    schemeDef_284 e S f g ≫ AffineSpace.reindex (S := S) (fun a : n₁ => e (Sum.inl a)) = f := by
  refine AffineSpace.hom_ext ?_ (fun a => ?_)
  · simp [schemeDef_284]
  · rw [AlgebraicGeometry.Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    simp

private theorem schemes_curves_prop_of_scheme_lem_304 {n₁ n₂ n : Type u} (e : n₁ ⊕ n₂ ≃ n) (S : Scheme.{u})
    {X : Scheme.{u}} (f : X ⟶ AffineSpace n₁ S) (g : X ⟶ AffineSpace n₂ S)
    (hfg : f ≫ (AffineSpace n₁ S ↘ S) = g ≫ (AffineSpace n₂ S ↘ S)) :
    schemeDef_284 e S f g ≫ AffineSpace.reindex (S := S) (fun b : n₂ => e (Sum.inr b)) = g := by
  refine AffineSpace.hom_ext ?_ (fun b => ?_)
  · simpa [schemeDef_284] using hfg
  · rw [AlgebraicGeometry.Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    simp

private theorem schemes_curves_prop_of_scheme_lem_818 {n₁ n₂ n : Type u} (e : n₁ ⊕ n₂ ≃ n) (S : Scheme.{u})
    {X : Scheme.{u}} (f : X ⟶ AffineSpace n₁ S) (g : X ⟶ AffineSpace n₂ S)
    (m : X ⟶ AffineSpace n S)
    (h₁ : m ≫ AffineSpace.reindex (S := S) (fun a : n₁ => e (Sum.inl a)) = f)
    (h₂ : m ≫ AffineSpace.reindex (S := S) (fun b : n₂ => e (Sum.inr b)) = g) :
    m = schemeDef_284 e S f g := by
  refine AffineSpace.hom_ext ?_ (fun i => ?_)
  · have h : (m ≫ AffineSpace.reindex (S := S) (fun a : n₁ => e (Sum.inl a))) ≫
        (AffineSpace n₁ S ↘ S) = f ≫ (AffineSpace n₁ S ↘ S) := by rw [h₁]
    simpa [schemeDef_284] using h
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

theorem schemes_curves_prop_of_scheme_lem_526 {n₁ n₂ n : Type u} (e : n₁ ⊕ n₂ ≃ n) (S : Scheme.{u}) :
    IsPullback
      (AffineSpace.reindex (S := S) (fun a : n₁ => e (Sum.inl a)))
      (AffineSpace.reindex (S := S) (fun b : n₂ => e (Sum.inr b)))
      (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S) := by
  have hcomm : CommSq
      (AffineSpace.reindex (S := S) (fun a : n₁ => e (Sum.inl a)))
      (AffineSpace.reindex (S := S) (fun b : n₂ => e (Sum.inr b)))
      (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S) := ⟨by simp⟩
  have h_diff_on_diff_eventually_hyp : Limits.pullback.fst (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S) ≫
      (AffineSpace n₁ S ↘ S) =
      Limits.pullback.snd (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S) ≫
      (AffineSpace n₂ S ↘ S) := Limits.pullback.condition
  have hA : schemeDef_284 e S
      (Limits.pullback.fst (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S))
      (Limits.pullback.snd (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S)) ≫
      AffineSpace.reindex (S := S) (fun a : n₁ => e (Sum.inl a)) =
      Limits.pullback.fst (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S) :=
    schemes_curves_prop_of_scheme_lem_238 e S _ _
  have hB : schemeDef_284 e S
      (Limits.pullback.fst (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S))
      (Limits.pullback.snd (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S)) ≫
      AffineSpace.reindex (S := S) (fun b : n₂ => e (Sum.inr b)) =
      Limits.pullback.snd (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S) :=
    schemes_curves_prop_of_scheme_lem_304 e S _ _ h_diff_on_diff_eventually_hyp
  have coreArithmeticDef_2274 : (𝟙 (AffineSpace n S)) = schemeDef_284 e S
      (AffineSpace.reindex (S := S) (fun a : n₁ => e (Sum.inl a)))
      (AffineSpace.reindex (S := S) (fun b : n₂ => e (Sum.inr b))) :=
    schemes_curves_prop_of_scheme_lem_818 e S _ _ _ (Category.id_comp _) (Category.id_comp _)
  refine IsPullback.of_iso_pullback hcomm
    { hom := Limits.pullback.lift _ _ hcomm.w
      inv := schemeDef_284 e S
        (Limits.pullback.fst (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S))
        (Limits.pullback.snd (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S))
      hom_inv_id := ?_
      inv_hom_id := ?_ }
    (Limits.pullback.lift_fst _ _ _) (Limits.pullback.lift_snd _ _ _)
  · rw [coreArithmeticDef_2274]
    refine schemes_curves_prop_of_scheme_lem_818 e S _ _ _ ?_ ?_
    · rw [Category.assoc, hA]
      exact Limits.pullback.lift_fst _ _ _
    · rw [Category.assoc, hB]
      exact Limits.pullback.lift_snd _ _ _
  · refine Limits.pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Limits.pullback.lift_fst, Category.id_comp]
      exact hA
    · rw [Category.assoc, Limits.pullback.lift_snd, Category.id_comp]
      exact hB

theorem schemes_curves_prop_of_scheme_lem_524 (n₁ n₂ : Type u) (S : Scheme.{u}) :
    IsPullback
      (AffineSpace.reindex (S := S) (Sum.inl : n₁ → n₁ ⊕ n₂))
      (AffineSpace.reindex (S := S) (Sum.inr : n₂ → n₁ ⊕ n₂))
      (AffineSpace n₁ S ↘ S) (AffineSpace n₂ S ↘ S) := by
  have h := schemes_curves_prop_of_scheme_lem_526 (Equiv.refl (n₁ ⊕ n₂)) S
  exact h

def schemesCurvesDef_390 (n m : ℕ) :
    (ULift.{u} (Fin n) ⊕ ULift.{u} (Fin m)) ≃ ULift.{u} (Fin n ⊕ Fin m) where
  toFun := Sum.elim (fun a => ULift.up (Sum.inl a.down)) (fun b => ULift.up (Sum.inr b.down))
  invFun := fun i =>
    Sum.elim (fun a => Sum.inl (ULift.up a)) (fun b => Sum.inr (ULift.up b)) i.down
  left_inv := by rintro (⟨a⟩ | ⟨b⟩) <;> rfl
  right_inv := by rintro ⟨a | b⟩ <;> rfl

@[simp]
theorem schemes_curves_eq_lem_206 (n m : ℕ) (a : Fin n) :
    schemesCurvesDef_390.{u} n m (Sum.inl (ULift.up a)) = ULift.up (Sum.inl a) := rfl

@[simp]
theorem schemes_curves_eq_lem_564 (n m : ℕ) (b : Fin m) :
    schemesCurvesDef_390.{u} n m (Sum.inr (ULift.up b)) = ULift.up (Sum.inr b) := rfl

@[simp]
theorem schemes_curves_eq_lem_2882 (n m : ℕ) (a : Fin n) :
    (schemesCurvesDef_390.{u} n m).symm (ULift.up (Sum.inl a)) = Sum.inl (ULift.up a) := rfl

@[simp]
theorem schemes_curves_eq_lem_500 (n m : ℕ) (b : Fin m) :
    (schemesCurvesDef_390.{u} n m).symm (ULift.up (Sum.inr b)) = Sum.inr (ULift.up b) := rfl

def schemesCurvesDef_436 (k : Type u) [Field k] (n m : ℕ) :
    schemeDef_222 k (ULift.{u} (Fin n ⊕ Fin m)) ⟶ schemeDef_222 k (ULift.{u} (Fin m)) :=
  AffineSpace.reindex (S := Spec (CommRingCat.of k))
    (fun j : ULift.{u} (Fin m) => (ULift.up (Sum.inr j.down) : ULift.{u} (Fin n ⊕ Fin m)))

def schemesCurvesDef_216 (k : Type u) [Field k] (n m : ℕ) :
    schemeDef_222 k (ULift.{u} (Fin n ⊕ Fin m)) ⟶ schemeDef_222 k (ULift.{u} (Fin n)) :=
  AffineSpace.reindex (S := Spec (CommRingCat.of k))
    (fun j : ULift.{u} (Fin n) => (ULift.up (Sum.inl j.down) : ULift.{u} (Fin n ⊕ Fin m)))

@[simp]
theorem schemes_curves_eq_lem_1302 (k : Type u) [Field k] (n m : ℕ) :
    schemesCurvesDef_436 k n m ≫ schemesCurvesDef_584 k (ULift.{u} (Fin m)) =
      schemesCurvesDef_584 k (ULift.{u} (Fin n ⊕ Fin m)) := by
  simp [schemesCurvesDef_436]

@[simp]
theorem schemes_curves_eq_lem_3614 (k : Type u) [Field k] (n m : ℕ) (j : Fin m) :
    (schemesCurvesDef_436 k n m).appTop
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)) =
      AffineSpace.coord (Spec (CommRingCat.of k))
        (ULift.up (Sum.inr j) : ULift.{u} (Fin n ⊕ Fin m)) := by
  simp [schemesCurvesDef_436]

@[simp]
theorem schemes_curves_eq_lem_4108 (k : Type u) [Field k] (n m : ℕ) :
    schemesCurvesDef_216 k n m ≫ schemesCurvesDef_584 k (ULift.{u} (Fin n)) =
      schemesCurvesDef_584 k (ULift.{u} (Fin n ⊕ Fin m)) := by
  simp [schemesCurvesDef_216]

@[simp]
theorem schemes_curves_eq_lem_2366 (k : Type u) [Field k] (n m : ℕ) (j : Fin n) :
    (schemesCurvesDef_216 k n m).appTop
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)) =
      AffineSpace.coord (Spec (CommRingCat.of k))
        (ULift.up (Sum.inl j) : ULift.{u} (Fin n ⊕ Fin m)) := by
  simp [schemesCurvesDef_216]

theorem schemes_curves_prop_lem_870 (k : Type u) [Field k] (n m : ℕ) :
    IsPullback (schemesCurvesDef_216 k n m) (schemesCurvesDef_436 k n m)
      (schemesCurvesDef_584 k (ULift.{u} (Fin n)))
      (schemesCurvesDef_584 k (ULift.{u} (Fin m))) :=
  schemes_curves_prop_of_scheme_lem_526 (schemesCurvesDef_390.{u} n m) (Spec (CommRingCat.of k))

theorem schemes_curves_prop_lem_770 (hs : SchemesCurvesStruct202.{u}) (k : Type u) [Field k] (n m : ℕ) :
    AlgebraicGeometry.Smooth (schemesCurvesDef_436 k n m) :=
  MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Smooth)
    (schemes_curves_prop_lem_870 k n m) (hs k n)

theorem schemes_curves_prop_lem_1550 (hs : SchemesCurvesStruct202.{u}) (k : Type u) [Field k] (n m : ℕ) :
    AlgebraicGeometry.Smooth (schemesCurvesDef_216 k n m) := by
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth (schemesCurvesDef_584 k (ULift.{u} (Fin m))) := hs k m
  have hpb : IsPullback (schemesCurvesDef_216 k n m) (schemesCurvesDef_436 k n m)
      (schemesCurvesDef_584 k (ULift.{u} (Fin n)))
      (schemesCurvesDef_584 k (ULift.{u} (Fin m))) :=
    schemes_curves_prop_of_scheme_lem_526 (schemesCurvesDef_390.{u} n m) (Spec (CommRingCat.of k))
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback hpb.flip polynomial_rings_eq_of_mvpoly_poly_lem_560

theorem schemes_curves_prop_lem_1476 (hs : SchemesCurvesStruct202.{u}) (k : Type u) [Field k]
    (n m : ℕ) :
    AlgebraicGeometry.Smooth (schemesCurvesDef_584 k (ULift.{u} (Fin n ⊕ Fin m))) := by
  have hn : AlgebraicGeometry.Smooth (schemesCurvesDef_584 k (ULift.{u} (Fin n))) := hs k n
  have hm : AlgebraicGeometry.Smooth (schemesCurvesDef_584 k (ULift.{u} (Fin m))) := hs k m
  have hbc : MorphismProperty.IsStableUnderBaseChange
      (@AlgebraicGeometry.Smooth : MorphismProperty Scheme.{u}) := inferInstance
  have hfst : AlgebraicGeometry.Smooth (schemesCurvesDef_216 k n m) :=
    hbc.of_isPullback (schemes_curves_prop_lem_870 k n m).flip hm
  have hcomp : AlgebraicGeometry.Smooth
      (schemesCurvesDef_216 k n m ≫ schemesCurvesDef_584 k (ULift.{u} (Fin n))) :=
    MorphismProperty.comp_mem (@AlgebraicGeometry.Smooth : MorphismProperty Scheme.{u})
      _ _ hfst hn
  rwa [schemes_curves_eq_lem_4108] at hcomp

def schemeSchemeDef_40 (k : Type u) [Field k] (n m c : ℕ)
    (U : (schemeDef_222 k (ULift.{u} (Fin n))).Opens)
    (φ : U.toScheme ⟶ schemeDef_222 k (ULift.{u} (Fin c))) :
    (schemesCurvesDef_216 k n m ⁻¹ᵁ U).toScheme ⟶ schemeDef_222 k (ULift.{u} (Fin c ⊕ Fin m)) :=
  AffineSpace.homOfVector
    ((schemesCurvesDef_216 k n m ⁻¹ᵁ U).ι ≫ schemesCurvesDef_584 k (ULift.{u} (Fin n ⊕ Fin m)))
    (fun i =>
      Sum.elim
        (fun a : Fin c =>
          (AlgebraicGeometry.morphismRestrict (schemesCurvesDef_216 k n m) U ≫ φ).appTop
            (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up a)))
        (fun b : Fin m =>
          ((schemesCurvesDef_216 k n m ⁻¹ᵁ U).ι).appTop
            (AffineSpace.coord (Spec (CommRingCat.of k))
              (ULift.up (Sum.inr b) : ULift.{u} (Fin n ⊕ Fin m))))
        i.down)

theorem schemes_curves_eq_of_scheme_lem_1002 (k : Type u) [Field k] (n m c : ℕ)
    (U : (schemeDef_222 k (ULift.{u} (Fin n))).Opens)
    (φ : U.toScheme ⟶ schemeDef_222 k (ULift.{u} (Fin c))) :
    schemeSchemeDef_40 k n m c U φ ≫ schemesCurvesDef_584 k (ULift.{u} (Fin c ⊕ Fin m)) =
      (schemesCurvesDef_216 k n m ⁻¹ᵁ U).ι ≫ schemesCurvesDef_584 k (ULift.{u} (Fin n ⊕ Fin m)) := by
  simp [schemeSchemeDef_40]

theorem schemes_curves_eq_of_scheme_lem_632 (k : Type u) [Field k] (n m c : ℕ)
    (U : (schemeDef_222 k (ULift.{u} (Fin n))).Opens)
    (φ : U.toScheme ⟶ schemeDef_222 k (ULift.{u} (Fin c))) :
    schemeSchemeDef_40 k n m c U φ ≫ schemesCurvesDef_436 k c m =
      (schemesCurvesDef_216 k n m ⁻¹ᵁ U).ι ≫ schemesCurvesDef_436 k n m := by
  refine AffineSpace.hom_ext ?_ ?_
  · rw [Category.assoc, schemes_curves_eq_lem_1302, Category.assoc, schemes_curves_eq_lem_1302, schemes_curves_eq_of_scheme_lem_1002]
  · rintro ⟨j⟩
    simp only [AlgebraicGeometry.Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    rw [schemes_curves_eq_lem_3614, schemes_curves_eq_lem_3614]
    simp [schemeSchemeDef_40]

theorem schemes_curves_eq_of_scheme_lem_1172 (k : Type u) [Field k] (n m c : ℕ)
    (U : (schemeDef_222 k (ULift.{u} (Fin n))).Opens)
    (φ : U.toScheme ⟶ schemeDef_222 k (ULift.{u} (Fin c)))
    (hφ : φ ≫ schemesCurvesDef_584 k (ULift.{u} (Fin c)) =
      U.ι ≫ schemesCurvesDef_584 k (ULift.{u} (Fin n))) :
    AlgebraicGeometry.morphismRestrict (schemesCurvesDef_216 k n m) U ≫ φ =
      schemeSchemeDef_40 k n m c U φ ≫ schemesCurvesDef_216 k c m := by
  refine AffineSpace.hom_ext ?_ ?_
  · have h1 : (AlgebraicGeometry.morphismRestrict (schemesCurvesDef_216 k n m) U ≫ φ) ≫
        schemesCurvesDef_584 k (ULift.{u} (Fin c)) =
        (schemesCurvesDef_216 k n m ⁻¹ᵁ U).ι ≫ schemesCurvesDef_584 k (ULift.{u} (Fin n ⊕ Fin m)) := by
      rw [Category.assoc, hφ, morphismRestrict_ι_assoc, schemes_curves_eq_lem_4108]
    have h2 : (schemeSchemeDef_40 k n m c U φ ≫ schemesCurvesDef_216 k c m) ≫
        schemesCurvesDef_584 k (ULift.{u} (Fin c)) =
        (schemesCurvesDef_216 k n m ⁻¹ᵁ U).ι ≫ schemesCurvesDef_584 k (ULift.{u} (Fin n ⊕ Fin m)) := by
      rw [Category.assoc, schemes_curves_eq_lem_4108, schemes_curves_eq_of_scheme_lem_1002]
    exact h1.trans h2.symm
  · rintro ⟨j⟩
    have h : (schemeSchemeDef_40 k n m c U φ ≫ schemesCurvesDef_216 k c m).appTop
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)) =
        (AlgebraicGeometry.morphismRestrict (schemesCurvesDef_216 k n m) U ≫ φ).appTop
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)) := by
      rw [AlgebraicGeometry.Scheme.Hom.comp_appTop, CommRingCat.comp_apply, schemes_curves_eq_lem_2366]
      simp [schemeSchemeDef_40]
    exact h.symm

theorem schemes_curves_prop_of_scheme_lem_58 (k : Type u) [Field k] (n m c : ℕ)
    (U : (schemeDef_222 k (ULift.{u} (Fin n))).Opens)
    (φ : U.toScheme ⟶ schemeDef_222 k (ULift.{u} (Fin c)))
    (hφ : φ ≫ schemesCurvesDef_584 k (ULift.{u} (Fin c)) =
      U.ι ≫ schemesCurvesDef_584 k (ULift.{u} (Fin n))) :
    IsPullback (schemeSchemeDef_40 k n m c U φ)
      (AlgebraicGeometry.morphismRestrict (schemesCurvesDef_216 k n m) U)
      (schemesCurvesDef_216 k c m) φ := by
  have h_step_hyp_57098 : IsPullback (AlgebraicGeometry.morphismRestrict (schemesCurvesDef_216 k n m) U)
      (schemesCurvesDef_216 k n m ⁻¹ᵁ U).ι U.ι (schemesCurvesDef_216 k n m) :=
    AlgebraicGeometry.isPullback_morphismRestrict (schemesCurvesDef_216 k n m) U
  have h_eq_hyp_2502 := h_step_hyp_57098.paste_vert (schemes_curves_prop_lem_870 k n m)
  have h_step_hyp_31522 : IsPullback (AlgebraicGeometry.morphismRestrict (schemesCurvesDef_216 k n m) U)
      (schemeSchemeDef_40 k n m c U φ ≫ schemesCurvesDef_436 k c m)
      (φ ≫ schemesCurvesDef_584 k (ULift.{u} (Fin c)))
      (schemesCurvesDef_584 k (ULift.{u} (Fin m))) := by
    rw [schemes_curves_eq_of_scheme_lem_632, hφ]
    exact h_eq_hyp_2502
  exact (h_step_hyp_31522.of_bot (schemes_curves_eq_of_scheme_lem_1172 k n m c U φ hφ)
    (schemes_curves_prop_lem_870 k c m)).flip

theorem schemes_curves_prop_of_scheme_lem_754 (_hs : SchemesCurvesStruct202.{u}) (k : Type u) [Field k] (n m c : ℕ)
    (U : (schemeDef_222 k (ULift.{u} (Fin n))).Opens)
    (φ : U.toScheme ⟶ schemeDef_222 k (ULift.{u} (Fin c)))
    [AlgebraicGeometry.Smooth φ]
    (hφ : φ ≫ schemesCurvesDef_584 k (ULift.{u} (Fin c)) =
      U.ι ≫ schemesCurvesDef_584 k (ULift.{u} (Fin n))) :
    AlgebraicGeometry.Smooth (schemeSchemeDef_40 k n m c U φ) := by
  have hsmooth : AlgebraicGeometry.Smooth φ := ‹AlgebraicGeometry.Smooth φ›
  exact MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Smooth)
    (schemes_curves_prop_of_scheme_lem_58 k n m c U φ hφ).flip hsmooth

end SchemesCurvesNs936

end
