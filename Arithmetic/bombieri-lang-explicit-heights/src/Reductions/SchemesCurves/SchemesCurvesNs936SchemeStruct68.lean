import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme158
import Reductions.SchemesCurves.SchemesCurvesNs936ClosedSchemeStruct14
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesFinite
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves918
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart3
import Reductions.SchemesCurves.SchemesCurvesNs936Lt66
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeStruct50
import Reductions.SchemesCurves.SchemesCurvesNs936SuppIffIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart16
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppSchemePart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart42
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs144
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeScheme48
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart55
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesTransportPart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct58
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs560
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs374
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart30
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart6
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves840
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme270
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppSchemePart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart88
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIffPrime
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves224
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs48
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

def SchemeStruct68 (B : SchemesCurvesNs402.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y V : Scheme.{u})
    (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)) (polynomial_rings_eq_lem_934 : V ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsAffine V]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced V]
    [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492] [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492]
    [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_934] [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_934]
    (u : V ⟶ Y) (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension r u],
    u ≫ polynomial_rings_eq_lem_6492 = polynomial_rings_eq_lem_934 → SchemesCurvesNs566 u (B k V polynomial_rings_eq_lem_934) (B k Y polynomial_rings_eq_lem_6492)

theorem schemes_curves_prop_lem_584 (A : IdealSchemeStruct58.{u})
    (hAlg : SchemesCurvesNs956 A) (hw : SchemeStruct58 A)
    (h_eq_hyp_2418 : ClosedSchemeStruct14.{u}) (h_step_hyp_31298 : IdealStruct58.{u})
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) (hex : IsSchemesCurvesPropPred68 A h_eq_hyp_2418 h_step_hyp_31298 polynomial_rings_eq_of_mvpoly_poly_lem_560)
    (hcmp : ClosedSchemeStruct4.{u}) :
    SchemeStruct68 (schemesCurvesDef_98 A h_eq_hyp_2418 h_step_hyp_31298 polynomial_rings_eq_of_mvpoly_poly_lem_560 hex) := by
  intro k _ _ Y V polynomial_rings_eq_lem_6492 polynomial_rings_eq_lem_934 _ _ _ _ _ _ _ _ u r _ hu
  exact schemes_curves_prop_of_scheme_lem_232 A hAlg hw h_eq_hyp_2418 h_step_hyp_31298 polynomial_rings_eq_of_mvpoly_poly_lem_560 hex hcmp
    k Y V polynomial_rings_eq_lem_6492 polynomial_rings_eq_lem_934 u r hu

private theorem schemes_curves_prop_of_scheme_lem_36 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension r f]
    [AlgebraicGeometry.SmoothOfRelativeDimension 0 g] :
    AlgebraicGeometry.SmoothOfRelativeDimension r (f ≫ g) := by
  have h : AlgebraicGeometry.SmoothOfRelativeDimension (r + 0) (f ≫ g) := inferInstance
  simpa using h

private theorem schemes_curves_prop_of_scheme_lem_470 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension 0 f]
    [AlgebraicGeometry.SmoothOfRelativeDimension r g] :
    AlgebraicGeometry.SmoothOfRelativeDimension r (f ≫ g) := by
  have h : AlgebraicGeometry.SmoothOfRelativeDimension (0 + r) (f ≫ g) := inferInstance
  simpa using h

private theorem schemes_curves_le_of_scheme_lem_76 {X Y : Scheme.{u}} (f : X ⟶ Y) (Z : X.Opens) (U₀ : Y.Opens)
    (W : Z.toScheme.Opens) (e : W ≤ (Z.ι ≫ f) ⁻¹ᵁ U₀) : Z.ι ''ᵁ W ≤ f ⁻¹ᵁ U₀ := by
  rintro x ⟨w, hw, rfl⟩
  simpa using e hw

private theorem scheme_prop_lem_20 (r : ℕ) :
    MorphismProperty.RespectsIso
      (@AlgebraicGeometry.SmoothOfRelativeDimension r : MorphismProperty Scheme.{u}) := by
  have hL : MorphismProperty.RespectsLeft
      (@AlgebraicGeometry.SmoothOfRelativeDimension r : MorphismProperty Scheme.{u})
      (MorphismProperty.isomorphisms Scheme.{u}) := by
    constructor
    intro X Y Z i hi f hf
    have : CategoryTheory.IsIso i := hi
    have : AlgebraicGeometry.IsOpenImmersion i := inferInstance
    have : AlgebraicGeometry.SmoothOfRelativeDimension 0 i := inferInstance
    have := hf
    exact schemes_curves_prop_of_scheme_lem_470 i f r
  have hR : MorphismProperty.RespectsRight
      (@AlgebraicGeometry.SmoothOfRelativeDimension r : MorphismProperty Scheme.{u})
      (MorphismProperty.isomorphisms Scheme.{u}) := by
    constructor
    intro X Y Z i hi f hf
    have : CategoryTheory.IsIso i := hi
    have : AlgebraicGeometry.IsOpenImmersion i := inferInstance
    have : AlgebraicGeometry.SmoothOfRelativeDimension 0 i := inferInstance
    have := hf
    exact schemes_curves_prop_of_scheme_lem_36 f i r
  exact ⟨⟩

private theorem schemes_curves_prop_of_scheme_lem_696 (r : ℕ) {X Y : Scheme.{u}} (f : X ⟶ Y)
    {ι : Type u} (U : ι → X.Opens) (hU : iSup U = ⊤)
    (H : ∀ i, AlgebraicGeometry.SmoothOfRelativeDimension r ((U i).ι ≫ f)) :
    AlgebraicGeometry.SmoothOfRelativeDimension r f := by
  refine ⟨fun x => ?_⟩
  have htop : x ∈ (⊤ : X.Opens) := trivial
  rw [← hU] at htop
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp htop
  obtain ⟨H'⟩ := H i
  obtain ⟨U₀, hU₀, W, hW, hxW, e, polynomial_rings_eq_of_mvpoly_poly_lem_560⟩ := H' ⟨x, hi⟩
  have e' : (U i).ι ''ᵁ W ≤ f ⁻¹ᵁ U₀ := schemes_curves_le_of_scheme_lem_76 f (U i) U₀ W e
  have hle : W ≤ (U i).ι ⁻¹ᵁ ((U i).ι ''ᵁ W) := by
    intro w hw
    exact ⟨w, hw, rfl⟩
  refine ⟨U₀, hU₀, (U i).ι ''ᵁ W, hW.image_of_isOpenImmersion (U i).ι,
    ⟨⟨x, hi⟩, hxW, rfl⟩, e', ?_⟩
  have h1 := Scheme.Hom.appLE_comp_appLE (U i).ι f U₀ ((U i).ι ''ᵁ W) W e' hle
  have h2 := Scheme.Opens.ι_appLE (U i) ((U i).ι ''ᵁ W) W hle
  have h3 : X.presheaf.map (homOfLE (le_refl ((U i).ι ''ᵁ W))).op
      = 𝟙 (X.presheaf.obj (Opposite.op ((U i).ι ''ᵁ W))) := by
    simp
  have h23 := h2.trans h3
  have key : ((U i).ι ≫ f).appLE U₀ W e = f.appLE U₀ ((U i).ι ''ᵁ W) e' :=
    h1.symm.trans ((congrArg (fun m => f.appLE U₀ ((U i).ι ''ᵁ W) e' ≫ m) h23).trans
      (Category.comp_id _))
  exact Eq.mp (congrArg (fun m =>
    RingHom.IsStandardSmoothOfRelativeDimension r (CommRingCat.Hom.hom m)) key) polynomial_rings_eq_of_mvpoly_poly_lem_560

private theorem scheme_prop_lem_42 (r : ℕ) :
    AlgebraicGeometry.IsZariskiLocalAtSource
      (@AlgebraicGeometry.SmoothOfRelativeDimension r : MorphismProperty Scheme.{u}) := by
  have := scheme_prop_lem_20 r
  refine AlgebraicGeometry.IsZariskiLocalAtSource.mk' ?_ ?_
  · intro X Y f U hf
    have := hf
    have : AlgebraicGeometry.SmoothOfRelativeDimension 0 U.ι := inferInstance
    exact schemes_curves_prop_of_scheme_lem_470 U.ι f r
  · intro X Y f ι U hU H
    exact schemes_curves_prop_of_scheme_lem_696 r f U hU H

theorem schemes_curves_prop_of_scheme_lem_156 {X' X : Scheme.{u}} (φ : X' ⟶ X) (r : ℕ)
    [AlgebraicGeometry.SmoothOfRelativeDimension r φ] {ι κ : Type u}
    (U : ι → X.Opens) (V : κ → X'.Opens) (β : κ → ι)
    (hβ : ∀ a, V a ≤ φ ⁻¹ᵁ (U (β a))) :
    AlgebraicGeometry.SmoothOfRelativeDimension r (schemeDef_220 φ U V β hβ) := by
  have := scheme_prop_lem_42 r
  have h : ∀ a : κ, AlgebraicGeometry.SmoothOfRelativeDimension r
      (φ.resLE (U (β a)) (V a) (hβ a) ≫ Sigma.ι (fun i => (U i).toScheme) (β a)) := by
    intro a
    have : AlgebraicGeometry.SmoothOfRelativeDimension 0
        (Sigma.ι (fun i => (U i).toScheme) (β a)) := inferInstance
    exact schemes_curves_prop_of_scheme_lem_36 _ _ r
  exact AlgebraicGeometry.IsZariskiLocalAtSource.sigmaDesc h

theorem schemes_curves_prop_of_scheme_lem_770 {k : Type u} [Field k]
    {X X' : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) (f' : X' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType f] [AlgebraicGeometry.QuasiCompact f]
    [AlgebraicGeometry.IsReduced X]
    [AlgebraicGeometry.LocallyOfFiniteType f'] [AlgebraicGeometry.QuasiCompact f']
    [AlgebraicGeometry.IsReduced X']
    (φ : X' ⟶ X) (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension r φ]
    (hφ : φ ≫ f = f') :
    ∃ (W : Scheme.{u}) (q : W ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X)
      (W' : Scheme.{u}) (q' : W' ⟶ Spec (CommRingCat.of k)) (c' : W' ⟶ X') (ψ : W' ⟶ W),
      AlgebraicGeometry.IsAffine W ∧ AlgebraicGeometry.IsReduced W ∧
        AlgebraicGeometry.LocallyOfFiniteType q ∧ AlgebraicGeometry.QuasiCompact q ∧
        AlgebraicGeometry.Etale c ∧ AlgebraicGeometry.Surjective c ∧ c ≫ f = q ∧
      AlgebraicGeometry.IsAffine W' ∧ AlgebraicGeometry.IsReduced W' ∧
        AlgebraicGeometry.LocallyOfFiniteType q' ∧ AlgebraicGeometry.QuasiCompact q' ∧
        AlgebraicGeometry.Etale c' ∧ AlgebraicGeometry.Surjective c' ∧ c' ≫ f' = q' ∧
      AlgebraicGeometry.SmoothOfRelativeDimension r ψ ∧ ψ ≫ c = c' ≫ φ ∧ ψ ≫ q = q' := by
  have h_subset_hyp_160 : CompactSpace ↥X := QuasiCompact.compactSpace_of_compactSpace f
  have h_step_hyp_63218 : CompactSpace ↥X' := QuasiCompact.compactSpace_of_compactSpace f'
  obtain ⟨ι, hι, U, h_step_hyp_37136, h_step_hyp_18566⟩ := SchemeStruct X
  have : Finite ι := hι
  obtain ⟨κ, hκ, V, β, h_step_hyp_28078, hβ, h_step_hyp_13262⟩ := SchemeStruct14 φ U h_step_hyp_18566
  have : Finite κ := hκ
  have h_step_hyp_50912 : AlgebraicGeometry.IsAffine (schemeSchemeDef_48 X U) := schemes_curves_prop_of_scheme_lem_262 X U h_step_hyp_37136
  have h_step_hyp_41334 : AlgebraicGeometry.IsAffine (schemeSchemeDef_48 X' V) := schemes_curves_prop_of_scheme_lem_262 X' V h_step_hyp_28078
  have h_step_hyp_42952 : CompactSpace ↥(schemeSchemeDef_48 X U) := inferInstance
  have h_exists_hyp_326 : CompactSpace ↥(schemeSchemeDef_48 X' V) := inferInstance
  exact ⟨schemeSchemeDef_48 X U, schemeDef_148 X U ≫ f, schemeDef_148 X U,
    schemeSchemeDef_48 X' V, schemeDef_148 X' V ≫ f', schemeDef_148 X' V,
    schemeDef_220 φ U V β hβ,
    h_step_hyp_50912, inferInstance, inferInstance,
    schemes_curves_prop_of_scheme_lem_338 (schemeDef_148 X U ≫ f), inferInstance,
    surj_prop_of_scheme_lem_18 X U h_step_hyp_18566, rfl,
    h_step_hyp_41334, inferInstance, inferInstance,
    schemes_curves_prop_of_scheme_lem_338 (schemeDef_148 X' V ≫ f'), inferInstance,
    surj_prop_of_scheme_lem_18 X' V h_step_hyp_13262, rfl,
    schemes_curves_prop_of_scheme_lem_156 φ r U V β hβ,
    schemes_curves_eq_of_scheme_lem_18 φ U V β hβ,
    (by rw [← Category.assoc, schemes_curves_eq_of_scheme_lem_18, Category.assoc, hφ])⟩

theorem schemes_curves_prop_of_scheme_lem_176 (B : SchemesCurvesNs402.{u})
    (hB : SchemeStruct68 B) (R : SchemeStruct64.{u})
    (hR : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
      [AlgebraicGeometry.IsReduced Y], IsSchemePropPred2 B k Y p (R k Y p)) :
    SchemeStruct80 R := by
  intro k _ _ X X' f f' _ _ _ _ _ _ φ r _ hφ
  obtain ⟨W, q, c, W', q', c', ψ, h_step_hyp_50912, h_step_hyp_22992, h_step_hyp_16708, h_step_hyp_10340, h_step_hyp_32082, h_step_hyp_30180, h_le_hyp_2628,
    h_step_hyp_41334, h_step_hyp_2736, h_step_hyp_1204, h_step_hyp_35966, h_step_hyp_18214, h_step_hyp_28144, h_step_hyp_2462, h_step_hyp_24582, h_step_hyp_23174, h_step_hyp_13780⟩ :=
    schemes_curves_prop_of_scheme_lem_770 f f' φ r hφ
  have := h_step_hyp_50912
  have := h_step_hyp_22992
  have := h_step_hyp_16708
  have := h_step_hyp_10340
  have := h_step_hyp_32082
  have := h_step_hyp_30180
  have := h_step_hyp_41334
  have := h_step_hyp_2736
  have := h_step_hyp_1204
  have := h_step_hyp_35966
  have := h_step_hyp_18214
  have := h_step_hyp_28144
  have := h_step_hyp_24582
  have h_step_hyp_27762 : AlgebraicGeometry.Smooth φ :=
    AlgebraicGeometry.SmoothOfRelativeDimension.smooth r φ
  have h_step_hyp_21516 : AlgebraicGeometry.Smooth ψ :=
    AlgebraicGeometry.SmoothOfRelativeDimension.smooth r ψ
  have h_step_hyp_46756 : AlgebraicGeometry.Flat φ := inferInstance
  have h_step_hyp_31984 : AlgebraicGeometry.Flat ψ := inferInstance
  have h_step_hyp_39180 : AlgebraicGeometry.Flat c' := inferInstance
  have hcs : ∀ y : ↥X, ∃ w, c w = y := fun y => h_step_hyp_30180.surj y
  have h_step_hyp_60588 : ∀ y : ↥X', ∃ w, c' w = y := fun y => h_step_hyp_28144.surj y
  have hA : SchemesCurvesNs138 c (B k W q) (R k X f) := hR k X f W q c h_le_hyp_2628 hcs
  have hA' : SchemesCurvesNs138 c' (B k W' q') (R k X' f') := hR k X' f' W' q' c' h_step_hyp_2462 h_step_hyp_60588
  have hC : SchemesCurvesNs566 ψ (B k W' q') (B k W q) := hB k W W' q q' ψ r h_step_hyp_13780
  have h1 : SchemesCurvesNs138 φ ((R k X f).schemeDef_66 φ) (R k X f) :=
    schemes_curves_prop_of_scheme_lem_712 (R k X f) φ
  have h2 : SchemesCurvesNs138 c' (((R k X f).schemeDef_66 φ).schemeDef_66 c')
      ((R k X f).schemeDef_66 φ) :=
    schemes_curves_prop_of_scheme_lem_712 ((R k X f).schemeDef_66 φ) c'
  have h3 : SchemesCurvesNs138 (c' ≫ φ) (((R k X f).schemeDef_66 φ).schemeDef_66 c')
      (R k X f) := h2.comp h1
  have h4 : SchemesCurvesNs138 ψ ((B k W q).schemeDef_66 ψ) (B k W q) :=
    schemes_curves_prop_of_scheme_lem_712 (B k W q) ψ
  have h5 : SchemesCurvesNs138 (c' ≫ φ) ((B k W q).schemeDef_66 ψ) (R k X f) := by
    have h_step_hyp_6076 : SchemesCurvesNs138 (ψ ≫ c) ((B k W q).schemeDef_66 ψ) (R k X f) := h4.comp hA
    rwa [h_step_hyp_23174] at h_step_hyp_6076
  have core_arithmetic_eq_lem_23628 := h3.convex_measure_mem_lem_14 h5
  have h7 := core_arithmetic_eq_lem_23628.schemesCurvesDef_272
  have h_dvd_hyp_98 : SchemesCurvesNs566 ψ ((B k W q).schemeDef_66 ψ).schemesCurvesDef_272 (B k W q) := h4.schemes_curves_prop_of_scheme_lem_422
  have h_eq_hyp_32 := hC.absDef_28 h_dvd_hyp_98
  have h_step_hyp_48100 := h_eq_hyp_32.trans h7.symm
  have h_step_hyp_13094 := h2.schemesCurvesDef_272
  have h12 := hA'.core_arithmetic_prop_lem_28 h_step_hyp_13094 h_step_hyp_48100
  have h13 : SchemesCurvesNs566 φ ((R k X f).schemeDef_66 φ).schemesCurvesDef_272 (R k X f) :=
    h1.schemes_curves_prop_of_scheme_lem_422
  exact h13.core_arithmetic_prop_lem_14 h12.symm

private theorem schemes_curves_prop_of_scheme_lem_336 (B : SchemesCurvesNs402.{u})
    (hres : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p],
      SchemesCurvesNs48 k Y p (B k Y p))
    (h_step_hyp_29918 : SchemeStruct36 B)
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u}) (p : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
    (s : SchemesCurvesNs174 Y) (hc : IsSchemePropPred2 B k Y p s) :
    SchemesCurvesNs48 k Y p s := by
  obtain ⟨W, q, g, h_step_hyp_50912, h_step_hyp_22992, h_step_hyp_16708, h_step_hyp_10340, h_eq_hyp_5016, hgsurj, hgq⟩ :=
    surj_scheme_exists_lem_2 Y p
  have := h_step_hyp_50912
  have := h_step_hyp_22992
  have := h_step_hyp_16708
  have := h_step_hyp_10340
  have := h_eq_hyp_5016
  have := hgsurj
  have : AlgebraicGeometry.Flat g := inferInstance
  have hsurj : ∀ y : ↥Y, ∃ w, g w = y := fun y => hgsurj.surj y
  have h1 : SchemesCurvesNs138 g (B k W q) s := hc W q g hgq hsurj
  have h2 : SchemesCurvesNs138 g (B k W q) (B k Y p) := h_step_hyp_29918 k Y W p q g hgq hsurj
  exact SchemesCurvesNs48.core_arithmetic_prop_lem_14 k Y p (h2.core_arithmetic_prop_lem_28 h1 (SchemesCurvesNs174.closed_scheme_lt_lem _)) (hres k Y p)

private theorem schemes_curves_prop_of_scheme_lem_444 (B : SchemesCurvesNs402.{u})
    (hres : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p],
      SchemesCurvesNs48 k Y p (B k Y p))
    (h_step_hyp_29918 : SchemeStruct36 B) (R : SchemeStruct64.{u})
    (h_step_hyp_45306 : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
      [AlgebraicGeometry.IsReduced Y], IsSchemePropPred2 B k Y p (R k Y p))
    (h_step_hyp_5002 : SchemeStruct80 R)
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType f] [AlgebraicGeometry.QuasiCompact f]
    [AlgebraicGeometry.IsReduced X] :
    SchemesCurvesNs48 k X f (R k X f) := by
  have h_step_hyp_30252 : ∀ i : X.affineCover.I₀,
      AlgebraicGeometry.IsOpenImmersion (X.affineCover.f i) := fun _ => inferInstance
  have hA : ∀ i : X.affineCover.I₀,
      AlgebraicGeometry.IsAffine (X.affineCover.X i) := fun _ => inferInstance
  have h_step_hyp_24732 : ∀ i : X.affineCover.I₀,
      AlgebraicGeometry.IsReduced (X.affineCover.X i) := by
    intro i
    have := h_step_hyp_30252 i
    exact inferInstance
  have h_step_hyp_53594 : ∀ i : X.affineCover.I₀,
      AlgebraicGeometry.LocallyOfFiniteType (X.affineCover.f i ≫ f) := by
    intro i
    have := h_step_hyp_30252 i
    exact inferInstance
  have h_ne_zero_hyp_1238 : ∀ i : X.affineCover.I₀,
      AlgebraicGeometry.QuasiCompact (X.affineCover.f i ≫ f) := by
    intro i
    have := hA i
    have : CompactSpace ↥(X.affineCover.X i) := inferInstance
    exact schemes_curves_prop_of_scheme_lem_338 (X.affineCover.f i ≫ f)
  have h_step_hyp_57186 : ∀ i : X.affineCover.I₀,
      AlgebraicGeometry.SmoothOfRelativeDimension 0 (X.affineCover.f i) := by
    intro i
    have := h_step_hyp_30252 i
    exact inferInstance
  have d : SchemesCurvesNs564 k f (R k X f) := by
    refine
      { cover := X.affineCover
        seq := fun i =>
          haveI := h_step_hyp_53594 i
          haveI := h_ne_zero_hyp_1238 i
          haveI := h_step_hyp_24732 i
          R k (X.affineCover.X i) (X.affineCover.f i ≫ f)
        isPullback := ?_
        finiteType := h_step_hyp_53594
        prop_fld_546 := ?_ }
    · intro i
      have := h_step_hyp_53594 i
      have := h_ne_zero_hyp_1238 i
      have := h_step_hyp_24732 i
      have := h_step_hyp_57186 i
      exact h_step_hyp_5002 k X (X.affineCover.X i) f (X.affineCover.f i ≫ f)
        (X.affineCover.f i) 0 rfl
    · intro i
      have := hA i
      have := h_step_hyp_53594 i
      have := h_ne_zero_hyp_1238 i
      have := h_step_hyp_24732 i
      exact schemes_curves_prop_of_scheme_lem_336 B hres h_step_hyp_29918 k (X.affineCover.X i)
        (X.affineCover.f i ≫ f)
        (R k (X.affineCover.X i) (X.affineCover.f i ≫ f))
        (h_step_hyp_45306 k (X.affineCover.X i) (X.affineCover.f i ≫ f))
  refine ⟨d.schemes_curves_prop_lem_1600, d.schemes_curves_eq_lem_1274, d.schemes_curves_dvd_lem_16, ?_,
    d.schemes_curves_prop_lem_1028, d.schemes_curves_prop_lem_798⟩
  exact d.schemes_curves_prop_lem_840

theorem schemes_curves_prop_of_scheme_lem_432 (B : SchemesCurvesNs402.{u})
    (hres : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p],
      SchemesCurvesNs48 k Y p (B k Y p))
    (h_step_hyp_29918 : SchemeStruct36 B) (hopen : SchemeStruct90 B)
    (h_step_hyp_18522 : SchemeStruct76 B) (hsmooth : SchemeStruct68 B) :
    IsSchemesCurvesExistsPred40.{u} := by
  have prop_fld_860 : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
      [AlgebraicGeometry.IsAffine Y] (i : ℕ),
      i < (B k Y p).length → (B k Y p).center i ≠ ⊤ := by
    intro k _ _ Y p _ _ _ _ i hi
    exact SchemesCurvesNs402.schemes_curves_ne_of_scheme_lem_2 B hopen k Y p i hi
  have H := schemes_curves_prop_of_scheme_lem_678 B prop_fld_860 h_step_hyp_29918
  obtain ⟨R, h_step_hyp_45306⟩ : ∃ R : SchemeStruct64.{u},
      ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
        (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
        [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y],
        IsSchemePropPred2 B k Y p (R k Y p) :=
    ⟨fun k _ _ Y p _ _ _ => (H k Y p).choose,
      fun k _ _ Y p _ _ _ => (H k Y p).choose_spec.2⟩
  have h_step_hyp_5002 : SchemeStruct80 R :=
    schemes_curves_prop_of_scheme_lem_176 B hsmooth R h_step_hyp_45306
  refine ⟨R, ?_, h_step_hyp_5002, schemes_curves_eq_lem_2850 B hopen h_step_hyp_18522 R h_step_hyp_45306⟩
  refine (scheme_iff_lem_30 R).mpr ?_
  intro k _ _ X f _ _ _
  exact schemes_curves_prop_of_scheme_lem_444 B hres h_step_hyp_29918 R h_step_hyp_45306 h_step_hyp_5002 k X f

theorem schemes_curves_prop_of_scheme_lem_766 (A : IdealSchemeStruct58.{u})
    (h_eq_hyp_2418 : ClosedSchemeStruct14.{u}) (h_step_hyp_31298 : IdealStruct58.{u})
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) (hAlg : SchemesCurvesNs956 A) (hw : SchemeStruct58 A)
    (hex : IsSchemesCurvesPropPred68 A h_eq_hyp_2418 h_step_hyp_31298 polynomial_rings_eq_of_mvpoly_poly_lem_560) (hcmp : ClosedSchemeStruct4.{u})
    (h_step_hyp_45892 : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p],
      SchemesCurvesNs48 k Y p (schemesCurvesDef_98 A h_eq_hyp_2418 h_step_hyp_31298 polynomial_rings_eq_of_mvpoly_poly_lem_560 hex k Y p)) :
    IsSchemesCurvesExistsPred40.{u} :=
  schemes_curves_prop_of_scheme_lem_432
    (schemesCurvesDef_98 A h_eq_hyp_2418 h_step_hyp_31298 polynomial_rings_eq_of_mvpoly_poly_lem_560 hex) h_step_hyp_45892
    (schemes_curves_prop_lem_1434 A hAlg hw h_eq_hyp_2418 h_step_hyp_31298 polynomial_rings_eq_of_mvpoly_poly_lem_560 hex hcmp)
    (schemes_curves_prop_lem_988 A hAlg hw h_eq_hyp_2418 h_step_hyp_31298 polynomial_rings_eq_of_mvpoly_poly_lem_560 hex hcmp)
    (schemes_curves_prop_lem_936 A hAlg hw h_eq_hyp_2418 h_step_hyp_31298 polynomial_rings_eq_of_mvpoly_poly_lem_560 hex hcmp)
    (schemes_curves_prop_lem_584 A hAlg hw h_eq_hyp_2418 h_step_hyp_31298 polynomial_rings_eq_of_mvpoly_poly_lem_560 hex hcmp)

end SchemesCurvesNs936

end
