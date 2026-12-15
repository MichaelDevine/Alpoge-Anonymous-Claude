import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeScheme48
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace SchemesCurvesNs936

noncomputable section

variable {k : Type u} [Field k] {X W : Scheme.{u}}

private theorem schemes_curves_eq_lem_1386 (f : X ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X)
    (K : Type u) [Field K] [Algebra k K] :
    (schemeDef_130 (c ≫ f) K ≫ c) ≫ f = schemeDef_236 (c ≫ f) K ≫ schemesCurvesDef_136 k K := by
  rw [Category.assoc]
  exact pullback.condition

def schemesCurvesDef_488 (f : X ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X)
    (K : Type u) [Field K] [Algebra k K] :
    injDef (c ≫ f) K ⟶ injDef f K :=
  pullback.lift (schemeDef_130 (c ≫ f) K ≫ c) (schemeDef_236 (c ≫ f) K)
    (schemes_curves_eq_lem_1386 f c K)

@[simp]
theorem schemes_curves_eq_lem_884 (f : X ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X)
    (K : Type u) [Field K] [Algebra k K] :
    schemesCurvesDef_488 f c K ≫ schemeDef_130 f K = schemeDef_130 (c ≫ f) K ≫ c :=
  pullback.lift_fst _ _ _

@[simp]
theorem schemes_curves_eq_lem_2618 (f : X ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X)
    (K : Type u) [Field K] [Algebra k K] :
    schemesCurvesDef_488 f c K ≫ schemeDef_236 f K = schemeDef_236 (c ≫ f) K :=
  pullback.lift_snd _ _ _

private theorem schemes_curves_prop_of_scheme_lem_364 {P : MorphismProperty Scheme.{u}}
    [P.IsStableUnderBaseChange] {A B C' D : Scheme.{u}} {h : A ⟶ B} {v : A ⟶ C'} {v' : B ⟶ D}
    {b : C' ⟶ D} (sq : IsPullback h v v' b) (hb : P b) : P h :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback sq.flip hb

private theorem schemes_curves_prop_lem_890 (f : X ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X)
    (K : Type u) [Field K] [Algebra k K] :
    IsPullback (schemesCurvesDef_488 f c K) (schemeDef_130 (c ≫ f) K) (schemeDef_130 f K) c := by
  have h1 : IsPullback (schemeDef_236 (c ≫ f) K) (schemeDef_130 (c ≫ f) K)
      (schemesCurvesDef_136 k K) (c ≫ f) := (IsPullback.of_hasPullback (c ≫ f) (schemesCurvesDef_136 k K)).flip
  have h2 : IsPullback (schemeDef_236 f K) (schemeDef_130 f K) (schemesCurvesDef_136 k K) f :=
    (IsPullback.of_hasPullback f (schemesCurvesDef_136 k K)).flip
  refine IsPullback.of_right ?_ (schemes_curves_eq_lem_884 f c K) h2
  rw [schemes_curves_eq_lem_2618]
  exact h1

theorem schemes_curves_prop_lem_656 (f : X ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X) [Etale c]
    (K : Type u) [Field K] [Algebra k K] : Etale (schemesCurvesDef_488 f c K) :=
  schemes_curves_prop_of_scheme_lem_364 (P := @Etale) (schemes_curves_prop_lem_890 f c K) ‹Etale c›

instance h_step_hyp_53162 (f : X ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X) [Etale c]
    (K : Type u) [Field K] [Algebra k K] : Etale (schemesCurvesDef_488 f c K) :=
  schemes_curves_prop_lem_656 f c K

theorem surj_prop_lem_14 (f : X ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X) [Surjective c]
    (K : Type u) [Field K] [Algebra k K] : Surjective (schemesCurvesDef_488 f c K) :=
  schemes_curves_prop_of_scheme_lem_364 (P := @Surjective) (schemes_curves_prop_lem_890 f c K) ‹Surjective c›

instance h_step_hyp_4966 (f : X ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X) [Surjective c]
    (K : Type u) [Field K] [Algebra k K] : Surjective (schemesCurvesDef_488 f c K) :=
  surj_prop_lem_14 f c K

theorem schemes_curves_prop_lem_76 (p : W ⟶ Spec (CommRingCat.of k)) [IsAffine W]
    (K : Type u) [Field K] [Algebra k K] : IsAffine (injDef p K) := by
  have : IsAffineHom (schemeDef_130 p K) :=
    schemes_curves_prop_of_scheme_lem_364 (P := @IsAffineHom) (IsPullback.of_hasPullback p (schemesCurvesDef_136 k K))
      inferInstance
  exact isAffine_of_isAffineHom (f := schemeDef_130 p K)

theorem schemes_curves_prop_lem_190 (f : X ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X) [IsAffine W]
    (K : Type u) [Field K] [Algebra k K] : IsAffine (injDef (c ≫ f) K) :=
  schemes_curves_prop_lem_76 (c ≫ f) K

private theorem schemes_curves_prop_of_scheme_lem_368 (Y : Scheme.{u})
    (h : ∀ y : ↥Y, _root_.IsReduced (Y.presheaf.stalk y)) : IsReduced Y := by
  have : ∀ y : ↥Y, _root_.IsReduced (Y.presheaf.stalk y) := h
  exact isReduced_of_isReduced_stalk Y

private theorem schemes_curves_prop_of_scheme_lem_322 {A B : Scheme.{u}} (w : A ⟶ B)
    [IsOpenImmersion w] [IsReduced B] (a : ↥A) : _root_.IsReduced (A.presheaf.stalk a) :=
  isReduced_of_injective (CategoryTheory.inv (w.stalkMap a)).hom
    (ConcreteCategory.bijective_of_isIso (CategoryTheory.inv (w.stalkMap a))).1

private theorem schemes_curves_prop_of_scheme_lem_854 {Y : Scheme.{u}} {ι : Type u} {Z : ι → Scheme.{u}}
    (j : ∀ i, Z i ⟶ Y) (hj : ∀ i, IsOpenImmersion (j i))
    (IsConvexMeasureExistsPred82 : ∀ (i : ι) (z : ↥(Z i)), _root_.IsReduced ((Z i).presheaf.stalk z))
    (hcov : ∀ y : ↥Y, ∃ (i : ι) (z : ↥(Z i)), (j i).base z = y) : IsReduced Y := by
  refine schemes_curves_prop_of_scheme_lem_368 Y ?_
  intro y
  obtain ⟨i, z, rfl⟩ := hcov y
  have := hj i
  have := IsConvexMeasureExistsPred82 i z
  exact isReduced_of_injective ((j i).stalkMap z).hom
    (ConcreteCategory.bijective_of_isIso ((j i).stalkMap z)).1

private theorem schemes_curves_exists_of_scheme_lem_8 {ι : Type u} (Z : ι → Scheme.{u}) (x : ↥(∐ Z)) :
    ∃ (i : ι) (y : ↥(Z i)), (Sigma.ι Z i).base y = x := by
  obtain ⟨y, hy⟩ := (sigmaOpenCover Z).covers x
  exact ⟨_, y, hy⟩

private theorem schemes_curves_eq_of_scheme_lem_358 {A B C' : Scheme.{u}} (g1 : A ⟶ C') (g2 : B ⟶ C')
    (a : ↥A) (b : ↥B) (h : g1.base a = g2.base b) :
    ∃ z : ↥(pullback g1 g2), (pullback.snd g1 g2).base z = b := by
  obtain ⟨z, _, hz2⟩ := Scheme.Pullback.exists_preimage_pullback (f := g1) (g := g2) a b h
  exact ⟨z, hz2⟩

theorem schemes_curves_prop_lem_238 (f : X ⟶ Spec (CommRingCat.of k))
    (K : Type u) [Field K] [Algebra k K] [IsReduced (injDef f K)]
    {ι : Type u} (U : ι → X.Opens) :
    IsReduced (injDef (schemeDef_148 X U ≫ f) K) := by
  have hsq : ∀ i : ι, IsPullback
      (pullback.snd (Sigma.ι (fun i => (U i).toScheme) i)
          (schemeDef_130 (schemeDef_148 X U ≫ f) K) ≫
        schemesCurvesDef_488 f (schemeDef_148 X U) K)
      (pullback.fst (Sigma.ι (fun i => (U i).toScheme) i)
        (schemeDef_130 (schemeDef_148 X U ≫ f) K))
      (schemeDef_130 f K) ((U i).ι) := by
    intro i
    have h := IsPullback.paste_horiz
      (IsPullback.of_hasPullback (Sigma.ι (fun i => (U i).toScheme) i)
        (schemeDef_130 (schemeDef_148 X U ≫ f) K)).flip
      (schemes_curves_prop_lem_890 f (schemeDef_148 X U) K)
    rwa [scheme_eq_lem_96 X U i] at h
  refine schemes_curves_prop_of_scheme_lem_854
    (Z := fun i => pullback (Sigma.ι (fun i => (U i).toScheme) i)
      (schemeDef_130 (schemeDef_148 X U ≫ f) K))
    (fun i => pullback.snd (Sigma.ι (fun i => (U i).toScheme) i)
      (schemeDef_130 (schemeDef_148 X U ≫ f) K))
    (fun i => inferInstance) (fun i z => ?_) ?_
  · have : IsOpenImmersion (pullback.snd (Sigma.ι (fun i => (U i).toScheme) i)
        (schemeDef_130 (schemeDef_148 X U ≫ f) K) ≫
        schemesCurvesDef_488 f (schemeDef_148 X U) K) :=
      schemes_curves_prop_of_scheme_lem_364 (P := @IsOpenImmersion) (hsq i) inferInstance
    exact schemes_curves_prop_of_scheme_lem_322
      (pullback.snd (Sigma.ι (fun i => (U i).toScheme) i)
        (schemeDef_130 (schemeDef_148 X U ≫ f) K) ≫
        schemesCurvesDef_488 f (schemeDef_148 X U) K) z
  · intro p
    obtain ⟨i, y, hy⟩ := schemes_curves_exists_of_scheme_lem_8 (fun i => (U i).toScheme)
      ((schemeDef_130 (schemeDef_148 X U ≫ f) K).base p)
    obtain ⟨z, hz⟩ := schemes_curves_eq_of_scheme_lem_358 (Sigma.ι (fun i => (U i).toScheme) i)
      (schemeDef_130 (schemeDef_148 X U ≫ f) K) y p hy
    exact ⟨i, z, hz⟩

theorem surj_scheme_exists_lem (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsReduced X]
    (K : Type u) [Field K] [Algebra k K] [IsReduced (injDef f K)] :
    ∃ (W : Scheme.{u}) (c : W ⟶ X) (g : injDef (c ≫ f) K ⟶ injDef f K),
      IsAffine W ∧ IsReduced W ∧ LocallyOfFiniteType (c ≫ f) ∧ QuasiCompact (c ≫ f) ∧
        Etale c ∧ Surjective c ∧
        IsAffine (injDef (c ≫ f) K) ∧ IsReduced (injDef (c ≫ f) K) ∧
        LocallyOfFiniteType (schemeDef_236 (c ≫ f) K) ∧
        QuasiCompact (schemeDef_236 (c ≫ f) K) ∧
        Etale g ∧ Surjective g ∧
        g ≫ schemeDef_236 f K = schemeDef_236 (c ≫ f) K ∧
        g ≫ schemeDef_130 f K = schemeDef_130 (c ≫ f) K ≫ c := by
  have : CompactSpace ↥X := QuasiCompact.compactSpace_of_compactSpace (f := f)
  obtain ⟨ι, hι, U, h_step_hyp_37136, h_step_hyp_18566⟩ := SchemeStruct X
  have := hι
  have h_step_hyp_50912 : IsAffine (schemeSchemeDef_48 X U) := schemes_curves_prop_of_scheme_lem_262 X U h_step_hyp_37136
  have hsurj : Surjective (schemeDef_148 X U) := surj_prop_of_scheme_lem_18 X U h_step_hyp_18566
  have hqc : QuasiCompact (schemeDef_148 X U ≫ f) := inferInstance
  have h_step_hyp_24534 : IsAffine (injDef (schemeDef_148 X U ≫ f) K) :=
    schemes_curves_prop_lem_190 f (schemeDef_148 X U) K
  refine ⟨schemeSchemeDef_48 X U, schemeDef_148 X U, schemesCurvesDef_488 f (schemeDef_148 X U) K,
    h_step_hyp_50912, inferInstance, inferInstance, hqc, inferInstance, hsurj, h_step_hyp_24534,
    schemes_curves_prop_lem_238 f K U, ?_, ?_, inferInstance, inferInstance,
    schemes_curves_eq_lem_2618 f (schemeDef_148 X U) K,
    schemes_curves_eq_lem_884 f (schemeDef_148 X U) K⟩
  · exact schemes_curves_prop_of_scheme_lem_364 (P := @LocallyOfFiniteType)
      (IsPullback.of_hasPullback (schemeDef_148 X U ≫ f) (schemesCurvesDef_136 k K)).flip inferInstance
  · exact schemes_curves_prop_of_scheme_lem_364 (P := @QuasiCompact)
      (IsPullback.of_hasPullback (schemeDef_148 X U ≫ f) (schemesCurvesDef_136 k K)).flip inferInstance

end

end SchemesCurvesNs936
