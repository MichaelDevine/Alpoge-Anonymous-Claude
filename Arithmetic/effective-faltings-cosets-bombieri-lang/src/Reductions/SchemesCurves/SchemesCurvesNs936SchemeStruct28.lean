import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme222
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs408
import Reductions.SchemesCurves.SchemesCurvesNs936ClosedSchemeStruct14
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart26
import Reductions.SchemesCurves.SchemesCurvesNs936ClosedSchemeStruct6
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart45
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesFinite
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs562
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme252
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs892
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs374

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

structure SchemeStruct28 {k : Type u} [Field k] [CharZero k] {Y V : Scheme.{u}}
    {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)} {polynomial_rings_eq_lem_934 : V ⟶ Spec (CommRingCat.of k)}
    {G : SchemesCurvesNs736 k Y polynomial_rings_eq_lem_6492} (P : SchemesCurvesNs562 G) (H : SchemesCurvesNs736 k V polynomial_rings_eq_lem_934)
    (u : V ⟶ Y) (r : ℕ) (y : ↥V) extends SchemesCurvesNs892 G H u y where
  threshold : ℕ
  presentation : ∀ N : ℕ, threshold ≤ N →
    ∃ σ : schemeDef_56 ⟶ schemeDef_222 k (ULift.{u, 0} (Fin (P.dim + N + 1))),
      AlgebraicGeometry.IsClosedImmersion σ ∧
      σ ≫ schemesCurvesDef_584 k (ULift.{u, 0} (Fin (P.dim + N + 1))) = idealSchemeDef_48 ∧
      SchemesCurvesNs408 (schemesCurvesDef_584 k (ULift.{u, 0} (Fin (P.dim + N + 1)))) σ
        (P.val_fld_4398 + (N - r) + 1)
  core_arithmetic_le_lem_6176 : r ≤ threshold

theorem schemes_curves_prop_of_scheme_lem_574 (hS : ClosedSchemeStruct6.{u})
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) (k : Type u) [Field k] [CharZero k] (Y V : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsAffine V]
    (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)) (polynomial_rings_eq_lem_934 : V ⟶ Spec (CommRingCat.of k))
    (G : SchemesCurvesNs736 k Y polynomial_rings_eq_lem_6492) (P : SchemesCurvesNs562 G) (H : SchemesCurvesNs736 k V polynomial_rings_eq_lem_934)
    (u : V ⟶ Y) (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension r u]
    (hu : u ≫ polynomial_rings_eq_lem_6492 = polynomial_rings_eq_lem_934) (y : ↥V) :
    Nonempty (SchemeStruct28 P H u r y) := by
  classical
  obtain ⟨V₀, h_step_hyp_36866, h_step_hyp_40864, A', h_step_hyp_15860, h_step_hyp_59146, h_step_hyp_56908, h_step_hyp_1272, h_step_hyp_43348, gg, h_eq_hyp_1360, hgp, combinatoricsGraphDef_306, h_step_hyp_33284,
      h_step_hyp_31996, N₀, h_step_hyp_12742, hpres⟩ :=
    hS k Y V G.schemeDef_56 polynomial_rings_eq_lem_6492 polynomial_rings_eq_lem_934 G.idealSchemeDef_48 G.emb G.comp_eq P.dim P.val_fld_4398 P.toAffine
      P.val_fld_4614 P.val_fld_1810 r u hu y
  have := h_step_hyp_59146
  have := h_step_hyp_56908
  have := h_step_hyp_1272
  have := h_step_hyp_43348
  have := h_eq_hyp_1360
  have := h_step_hyp_33284
  obtain ⟨σ₀, h_step_hyp_44298, h_step_hyp_24428, h_step_hyp_39056⟩ := hpres N₀ le_rfl
  have := h_step_hyp_44298
  have h_closed_hyp_106 : AlgebraicGeometry.IsClosedImmersion H.emb := H.closed_fld
  have hind := H.emb.isClosedEmbedding.toIsEmbedding.toIsInducing
  obtain ⟨Ω, h_step_hyp_61992, h_step_hyp_61724⟩ := hind.isOpen_iff.mp V₀.isOpen
  have h_mem_hyp_2760 : H.emb.base y ∈ Ω := by
    have h0 : y ∈ ⇑H.emb.base ⁻¹' Ω := by rw [h_step_hyp_61724]; exact h_step_hyp_36866
    exact h0
  obtain ⟨h_step_hyp_30304, h_mem_hyp_2680, hyU, h_step_hyp_7120⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp (isBasis_basicOpen H.schemeDef_56)
      (U := (⟨Ω, h_step_hyp_61992⟩ : H.schemeDef_56.Opens)) (x := H.emb.base y) h_mem_hyp_2760
  obtain ⟨func, rfl⟩ := h_mem_hyp_2680
  have h_mem_hyp_1954 : y ∈ (H.emb ⁻¹ᵁ H.schemeDef_56.basicOpen func) := hyU
  have hsub : (H.emb ⁻¹ᵁ H.schemeDef_56.basicOpen func) ≤ V₀ := by
    intro x hx
    have hx1 : H.emb.base x ∈ H.schemeDef_56.basicOpen func := hx
    have hx2 : x ∈ ⇑H.emb.base ⁻¹' Ω := h_step_hyp_7120 hx1
    rw [h_step_hyp_61724] at hx2
    exact hx2
  obtain ⟨L, hL⟩ : ∃ L : Γ(schemeDef_222 k (ULift.{u, 0} (Fin (P.dim + N₀))), ⊤),
      (ConcreteCategory.hom (Scheme.Hom.appTop (combinatoricsGraphDef_306 ≫ σ₀))) L
        = (ConcreteCategory.hom (Scheme.Hom.appTop (V₀.ι ≫ H.emb))) func :=
    ⟨_, scheme_eq_of_closed_lem_8 k (P.dim + N₀) (combinatoricsGraphDef_306 ≫ σ₀) _⟩
  obtain ⟨h_step_hyp_38946, hopen⟩ : ∃ h_step_hyp_38946 : Γ(A', ⊤),
      combinatoricsGraphDef_306 ⁻¹ᵁ (A'.basicOpen h_step_hyp_38946) = V₀.ι ⁻¹ᵁ (H.emb ⁻¹ᵁ H.schemeDef_56.basicOpen func) := by
    refine ⟨(ConcreteCategory.hom (Scheme.Hom.appTop σ₀)) L, ?_⟩
    have eA : A'.basicOpen ((ConcreteCategory.hom (Scheme.Hom.appTop σ₀)) L)
        = σ₀ ⁻¹ᵁ ((schemeDef_222 k (ULift.{u, 0} (Fin (P.dim + N₀)))).basicOpen L) :=
      (Scheme.preimage_basicOpen σ₀ L).symm
    have e1 : combinatoricsGraphDef_306 ⁻¹ᵁ
          (σ₀ ⁻¹ᵁ ((schemeDef_222 k (ULift.{u, 0} (Fin (P.dim + N₀)))).basicOpen L))
        = (combinatoricsGraphDef_306 ≫ σ₀) ⁻¹ᵁ
          ((schemeDef_222 k (ULift.{u, 0} (Fin (P.dim + N₀)))).basicOpen L) := rfl
    have eB : (combinatoricsGraphDef_306 ≫ σ₀) ⁻¹ᵁ
          ((schemeDef_222 k (ULift.{u, 0} (Fin (P.dim + N₀)))).basicOpen L)
        = (↑V₀ : Scheme.{u}).basicOpen
            ((ConcreteCategory.hom (Scheme.Hom.appTop (combinatoricsGraphDef_306 ≫ σ₀))) L) :=
      Scheme.preimage_basicOpen _ _
    have e2 : V₀.ι ⁻¹ᵁ (H.emb ⁻¹ᵁ H.schemeDef_56.basicOpen func)
        = (V₀.ι ≫ H.emb) ⁻¹ᵁ (H.schemeDef_56.basicOpen func) := rfl
    have polynomialRingsDef_244 : (V₀.ι ≫ H.emb) ⁻¹ᵁ (H.schemeDef_56.basicOpen func)
        = (↑V₀ : Scheme.{u}).basicOpen
            ((ConcreteCategory.hom (Scheme.Hom.appTop (V₀.ι ≫ H.emb))) func) :=
      Scheme.preimage_basicOpen _ _
    rw [eA, e1, eB, hL, e2, polynomialRingsDef_244]
  obtain ⟨θ, hθ⟩ : ∃ θ : (H.emb ⁻¹ᵁ H.schemeDef_56.basicOpen func).toScheme ≅
      (combinatoricsGraphDef_306 ⁻¹ᵁ A'.basicOpen h_step_hyp_38946).toScheme,
      θ.hom ≫ ((combinatoricsGraphDef_306 ⁻¹ᵁ A'.basicOpen h_step_hyp_38946).ι ≫ V₀.ι)
        = (H.emb ⁻¹ᵁ H.schemeDef_56.basicOpen func).ι := by
    have hrange : Set.range ⇑(H.emb ⁻¹ᵁ H.schemeDef_56.basicOpen func).ι.base
        = Set.range ⇑((combinatoricsGraphDef_306 ⁻¹ᵁ A'.basicOpen h_step_hyp_38946).ι ≫ V₀.ι).base := by
      have hcomp : Set.range ⇑((combinatoricsGraphDef_306 ⁻¹ᵁ A'.basicOpen h_step_hyp_38946).ι ≫ V₀.ι).base
          = ⇑V₀.ι.base '' Set.range ⇑(combinatoricsGraphDef_306 ⁻¹ᵁ A'.basicOpen h_step_hyp_38946).ι.base := by
        simp [Set.range_comp]
      rw [hcomp, hopen, Scheme.Opens.range_ι, Scheme.Opens.range_ι]
      have h4 : (↑(V₀.ι ⁻¹ᵁ (H.emb ⁻¹ᵁ H.schemeDef_56.basicOpen func)) : Set ↥V₀.toScheme)
          = ⇑V₀.ι.base ⁻¹' (↑(H.emb ⁻¹ᵁ H.schemeDef_56.basicOpen func) : Set ↥V) := rfl
      rw [h4, Set.image_preimage_eq_inter_range, Scheme.Opens.range_ι]
      exact (Set.inter_eq_self_of_subset_left (fun x hx => hsub hx)).symm
    exact ⟨AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq _ _ hrange,
      AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hrange⟩
  have h_step_hyp_27092 : (θ.hom ≫ (combinatoricsGraphDef_306 ⁻¹ᵁ A'.basicOpen h_step_hyp_38946).ι) ≫ V₀.ι
      = (H.emb ⁻¹ᵁ H.schemeDef_56.basicOpen func).ι := by
    rw [Category.assoc]; exact hθ
  have h_step_hyp_7074 : CategoryTheory.IsPullback
      (AlgebraicGeometry.morphismRestrict combinatoricsGraphDef_306 (A'.basicOpen h_step_hyp_38946))
      ((combinatoricsGraphDef_306 ⁻¹ᵁ A'.basicOpen h_step_hyp_38946).ι ≫ (V₀.ι ≫ u)) ((A'.basicOpen h_step_hyp_38946).ι ≫ gg) G.emb :=
    (AlgebraicGeometry.isPullback_morphismRestrict combinatoricsGraphDef_306 (A'.basicOpen h_step_hyp_38946)).paste_vert h_step_hyp_31996
  have hcomm : CategoryTheory.CommSq θ.hom
      ((H.emb ⁻¹ᵁ H.schemeDef_56.basicOpen func).ι ≫ u)
      ((combinatoricsGraphDef_306 ⁻¹ᵁ A'.basicOpen h_step_hyp_38946).ι ≫ (V₀.ι ≫ u)) (𝟙 Y) := by
    constructor
    rw [Category.comp_id, ← Category.assoc, ← Category.assoc, h_step_hyp_27092]
  have hiso : CategoryTheory.IsPullback θ.hom
      ((H.emb ⁻¹ᵁ H.schemeDef_56.basicOpen func).ι ≫ u)
      ((combinatoricsGraphDef_306 ⁻¹ᵁ A'.basicOpen h_step_hyp_38946).ι ≫ (V₀.ι ≫ u)) (𝟙 Y) :=
    CategoryTheory.IsPullback.of_horiz_isIso hcomm
  have h_card_le_hyp_212 : CategoryTheory.IsPullback
      (θ.hom ≫ AlgebraicGeometry.morphismRestrict combinatoricsGraphDef_306 (A'.basicOpen h_step_hyp_38946))
      ((H.emb ⁻¹ᵁ H.schemeDef_56.basicOpen func).ι ≫ u)
      ((A'.basicOpen h_step_hyp_38946).ι ≫ gg) G.emb := by
    have h5 := hiso.paste_horiz h_step_hyp_7074
    rwa [Category.id_comp] at h5
  have h_step_hyp_46442 : AlgebraicGeometry.IsAffine (A'.basicOpen h_step_hyp_38946).toScheme :=
    (AlgebraicGeometry.isAffineOpen_top A').basicOpen h_step_hyp_38946
  refine ⟨{
    func := func
    mem_domain := h_mem_hyp_1954
    schemeDef_56 := (A'.basicOpen h_step_hyp_38946).toScheme
    idealSchemeDef_48 := (A'.basicOpen h_step_hyp_38946).ι ≫ h_step_hyp_15860
    val_fld_3576 := h_step_hyp_46442
    val_fld_2460 := by infer_instance
    val_fld_3324 := by infer_instance
    val_fld_5944 := by infer_instance
    val_fld_3492 := (A'.basicOpen h_step_hyp_38946).ι ≫ gg
    val_fld_310 := by infer_instance
    comp_eq := by rw [Category.assoc, hgp]
    core_arithmetic_eq_lem_19028 := θ.hom ≫ AlgebraicGeometry.morphismRestrict combinatoricsGraphDef_306 (A'.basicOpen h_step_hyp_38946)
    closed_fld_14 := by
      have : AlgebraicGeometry.IsClosedImmersion
          (AlgebraicGeometry.morphismRestrict combinatoricsGraphDef_306 (A'.basicOpen h_step_hyp_38946)) := by infer_instance
      infer_instance
    isPullback := h_card_le_hyp_212
    threshold := N₀
    core_arithmetic_le_lem_6176 := h_step_hyp_12742
    presentation := by
      intro N hN
      obtain ⟨σ, h_step_hyp_61682, h_step_hyp_34996, h_step_hyp_9660⟩ := hpres N hN
      have := h_step_hyp_61682
      refine ⟨schemeClosedSchemeDef_4 k (P.dim + N) σ h_step_hyp_38946 ≫
          (schemesCurvesDef_128 (schemesCurvesDef_370.{u} (P.dim + N) 1)
            (Spec (CommRingCat.of k))).hom, by infer_instance, ?_, ?_⟩
      · rw [Category.assoc, schemes_curves_eq_lem_3318]
        exact schemes_curves_eq_of_closed_scheme_lem_10 k (P.dim + N) σ h_step_hyp_38946 h_step_hyp_15860 h_step_hyp_34996
      · exact schemes_curves_prop_of_closed_scheme_lem_46 polynomial_rings_eq_of_mvpoly_poly_lem_560 k (P.dim + N)
          (P.val_fld_4398 + (N - r)) σ h_step_hyp_38946 h_step_hyp_9660 }⟩

end SchemesCurvesNs936

end
