import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeScheme48

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace SchemesCurvesNs936

universe u

private theorem schemes_curves_prop_of_scheme_lem_330 {X : Scheme.{u}} {J : Type u} {V : J → Scheme.{u}}
    (m : (j : J) → V j ⟶ X) (hm : ∀ j, IsOpenImmersion (m j))
    (hV : ∀ j, AlgebraicGeometry.IsReduced (V j))
    (hcov : ∀ x : ↥X, ∃ (j : J) (y : ↥(V j)), (m j).base y = x) :
    AlgebraicGeometry.IsReduced X := by
  have : ∀ x : ↥X, _root_.IsReduced ↥(X.presheaf.stalk x) := by
    intro x
    obtain ⟨j, y, hy⟩ := hcov x
    have := hm j
    have := hV j
    subst hy
    exact isReduced_of_injective (CommRingCat.Hom.hom ((m j).stalkMap y))
      (asIso ((m j).stalkMap y)).commRingCatIsoToRingEquiv.injective
  exact isReduced_of_isReduced_stalk X

private theorem schemes_curves_exists_of_scheme_lem_20 {J : Type u} (f : J → Scheme.{u}) (x : ↥(∐ f)) :
    ∃ (j : J) (y : ↥(f j)), (Sigma.ι f j).base y = x := by
  refine ⟨((sigmaMk f).symm x).1, ((sigmaMk f).symm x).2, ?_⟩
  rw [← sigmaMk_mk]
  simp

private theorem schemes_curves_prop_of_scheme_lem_454 {k : Type u} [Field k] {V : Scheme.{u}}
    [CompactSpace ↥V] (f : V ⟶ Spec (CommRingCat.of k)) : QuasiCompact f := by
  have : Subsingleton ↥(Spec (CommRingCat.of k)) := inferInstance
  refine ⟨fun W hW hW' => ?_⟩
  rcases Set.eq_empty_or_nonempty W with rfl | ⟨z, hz⟩
  · simp
  · have val_fld_2744 : W = Set.univ := Set.eq_univ_of_forall fun w => by
      rw [Subsingleton.elim w z]; exact hz
    rw [val_fld_2744]
    simpa using isCompact_univ

private theorem schemes_curves_prop_of_scheme_lem_314 {k : Type u} [Field k] {W' : Scheme.{u}}
    [IsAffine W'] (q : W' ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType q]
    {Z : Scheme.{u}} (g : W' ⟶ Z) : QuasiCompact g := by
  have hft : RingHom.FiniteType (q.appTop).hom :=
    (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)
      (Q := @RingHom.FiniteType) (f := q)).mp inferInstance
  let : Algebra ↥Γ(Spec (CommRingCat.of k), ⊤) ↥Γ(W', ⊤) := (q.appTop).hom.toAlgebra
  have : Algebra.FiniteType ↥Γ(Spec (CommRingCat.of k), ⊤) ↥Γ(W', ⊤) := hft
  have hk : IsNoetherianRing ↥(CommRingCat.of k) := inferInstanceAs (IsNoetherianRing k)
  have : IsNoetherianRing ↥Γ(Spec (CommRingCat.of k), ⊤) := by
    have e : ↥(CommRingCat.of k) ≃+* ↥Γ(Spec (CommRingCat.of k), ⊤) :=
      (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv
    exact isNoetherianRing_of_surjective ↥(CommRingCat.of k) ↥Γ(Spec (CommRingCat.of k), ⊤)
      e.toRingHom e.surjective
  have : IsNoetherianRing ↥Γ(W', ⊤) :=
    Algebra.FiniteType.isNoetherianRing ↥Γ(Spec (CommRingCat.of k), ⊤) ↥Γ(W', ⊤)
  have : TopologicalSpace.NoetherianSpace ↥(Spec Γ(W', ⊤)) :=
    inferInstanceAs (TopologicalSpace.NoetherianSpace (PrimeSpectrum ↥Γ(W', ⊤)))
  have e : ↥W' ≃ₜ ↥(Spec Γ(W', ⊤)) :=
    TopCat.homeoOfIso (Scheme.forgetToTop.mapIso W'.isoSpec)
  refine ⟨fun IsFinrankNeZeroPred10 hVo hVc => ?_⟩
  have he : IsCompact (e '' (⇑g ⁻¹' IsFinrankNeZeroPred10)) := TopologicalSpace.NoetherianSpace.isCompact _
  rwa [Homeomorph.isCompact_image] at he

theorem schemes_curves_prop_of_scheme_lem_418 (Y : Scheme.{u}) {ι : Type u} (U : ι → Y.Opens)
    (W' : Scheme.{u}) [IsReduced W'] (g' : W' ⟶ Y) :
    IsReduced (pullback g' (schemeDef_148 Y U)) := by
  refine schemes_curves_prop_of_scheme_lem_330
    (fun i => pullback.fst (pullback.snd g' (schemeDef_148 Y U))
      (Sigma.ι (fun j => (U j).toScheme) i)) (fun i => inferInstance) ?_ ?_
  · intro i
    have h_step_hyp_40996 : IsOpenImmersion
        (Sigma.ι (fun j => (U j).toScheme) i ≫ schemeDef_148 Y U) := by
      rw [scheme_eq_lem_96]
      infer_instance
    have : IsReduced
        (pullback g' (Sigma.ι (fun j => (U j).toScheme) i ≫ schemeDef_148 Y U)) :=
      isReduced_of_isOpenImmersion
        (pullback.fst g' (Sigma.ι (fun j => (U j).toScheme) i ≫ schemeDef_148 Y U))
    exact isReduced_of_isOpenImmersion
      (pullbackLeftPullbackSndIso g' (schemeDef_148 Y U)
        (Sigma.ι (fun j => (U j).toScheme) i)).hom
  · intro x
    obtain ⟨i, y, hy⟩ :=
      schemes_curves_exists_of_scheme_lem_20 (fun j => (U j).toScheme)
        ((pullback.snd g' (schemeDef_148 Y U)).base x)
    obtain ⟨z, matrix_linear_eq_lem_13028, _⟩ :=
      Scheme.Pullback.exists_preimage_pullback
        (f := pullback.snd g' (schemeDef_148 Y U))
        (g := Sigma.ι (fun j => (U j).toScheme) i) x y hy.symm
    exact ⟨i, z, matrix_linear_eq_lem_13028⟩

theorem schemes_curves_prop_of_scheme_lem_340 (Y : Scheme.{u}) {ι : Type u} [Finite ι]
    (U : ι → Y.Opens) (hU : ∀ i, IsAffineOpen (U i))
    (W' : Scheme.{u}) (g' : W' ⟶ Y) [QuasiCompact g'] :
    CompactSpace ↥(pullback g' (schemeDef_148 Y U)) := by
  have : IsAffine (schemeSchemeDef_48 Y U) := schemes_curves_prop_of_scheme_lem_262 Y U hU
  have : CompactSpace ↥(schemeSchemeDef_48 Y U) := inferInstance
  have : QuasiCompact (pullback.snd g' (schemeDef_148 Y U)) := inferInstance
  constructor
  have hcp := QuasiCompact.isCompact_preimage (f := pullback.snd g' (schemeDef_148 Y U))
    Set.univ isOpen_univ isCompact_univ
  simpa using hcp

theorem scheme_exists_lem_16 {k : Type u} [Field k]
    (Y : Scheme.{u}) (p : Y ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType p] [QuasiCompact p]
    {ι : Type u} [Finite ι] (U : ι → Y.Opens) (hU : ∀ i, IsAffineOpen (U i))
    (W' : Scheme.{u}) [IsAffine W'] [IsReduced W'] (q : W' ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType q] [QuasiCompact q] (g' : W' ⟶ Y) [Etale g'] (_hg : g' ≫ p = q) :
    ∃ (V : Scheme.{u}) (s : V ⟶ Spec (CommRingCat.of k))
      (r : V ⟶ pullback g' (schemeDef_148 Y U)),
      IsAffine V ∧ IsReduced V ∧ LocallyOfFiniteType s ∧ QuasiCompact s ∧
        Etale r ∧ Surjective r ∧
        r ≫ pullback.fst g' (schemeDef_148 Y U) ≫ q = s := by
  have : QuasiCompact g' := schemes_curves_prop_of_scheme_lem_314 q g'
  have : IsReduced (pullback g' (schemeDef_148 Y U)) :=
    schemes_curves_prop_of_scheme_lem_418 Y U W' g'
  have : CompactSpace ↥(pullback g' (schemeDef_148 Y U)) :=
    schemes_curves_prop_of_scheme_lem_340 Y U hU W' g'
  have : LocallyOfFiniteType (pullback.fst g' (schemeDef_148 Y U)) := inferInstance
  have : LocallyOfFiniteType (pullback.fst g' (schemeDef_148 Y U) ≫ q) := inferInstance
  have : QuasiCompact (pullback.fst g' (schemeDef_148 Y U) ≫ q) :=
    schemes_curves_prop_of_scheme_lem_454 _
  obtain ⟨V, s, r, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7⟩ :=
    surj_scheme_exists_lem_2 (pullback g' (schemeDef_148 Y U))
      (pullback.fst g' (schemeDef_148 Y U) ≫ q)
  exact ⟨V, s, r, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7⟩

theorem schemes_curves_prop_of_scheme_lem_42 (Y : Scheme.{u}) {ι : Type u} (U : ι → Y.Opens)
    (W' : Scheme.{u}) (g' : W' ⟶ Y) (V : Scheme.{u})
    (r : V ⟶ pullback g' (schemeDef_148 Y U)) [Etale r] :
    Etale (r ≫ pullback.fst g' (schemeDef_148 Y U)) := by
  have : Etale (pullback.fst g' (schemeDef_148 Y U)) := inferInstance
  infer_instance

theorem schemes_curves_prop_of_scheme_lem_664 (Y : Scheme.{u}) {ι : Type u} (U : ι → Y.Opens)
    (W' : Scheme.{u}) (g' : W' ⟶ Y) [Etale g'] (V : Scheme.{u})
    (r : V ⟶ pullback g' (schemeDef_148 Y U)) [Etale r] :
    Etale (r ≫ pullback.snd g' (schemeDef_148 Y U)) := by
  have : Etale (pullback.snd g' (schemeDef_148 Y U)) := inferInstance
  infer_instance

theorem surj_prop_of_scheme_lem_10 (Y : Scheme.{u}) {ι : Type u}
    (U : ι → Y.Opens) (hU : iSup U = ⊤)
    (W' : Scheme.{u}) (g' : W' ⟶ Y) (V : Scheme.{u})
    (r : V ⟶ pullback g' (schemeDef_148 Y U)) [Surjective r] :
    Surjective (r ≫ pullback.fst g' (schemeDef_148 Y U)) := by
  have := surj_prop_of_scheme_lem_18 Y U hU
  have : Surjective (pullback.fst g' (schemeDef_148 Y U)) := inferInstance
  infer_instance

theorem surj_prop_of_scheme_lem_6 (Y : Scheme.{u}) {ι : Type u}
    (U : ι → Y.Opens)
    (W' : Scheme.{u}) (g' : W' ⟶ Y) [Surjective g'] (V : Scheme.{u})
    (r : V ⟶ pullback g' (schemeDef_148 Y U)) [Surjective r] :
    Surjective (r ≫ pullback.snd g' (schemeDef_148 Y U)) := by
  have : Surjective (pullback.snd g' (schemeDef_148 Y U)) := inferInstance
  infer_instance

theorem schemes_curves_eq_of_scheme_lem_230 (Y : Scheme.{u}) {ι : Type u}
    (U : ι → Y.Opens) (W' : Scheme.{u}) (g' : W' ⟶ Y) (V : Scheme.{u})
    (r : V ⟶ pullback g' (schemeDef_148 Y U)) :
    r ≫ pullback.fst g' (schemeDef_148 Y U) ≫ g' =
      r ≫ pullback.snd g' (schemeDef_148 Y U) ≫ schemeDef_148 Y U := by
  rw [pullback.condition]

end SchemesCurvesNs936
