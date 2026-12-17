import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeMod
import Reductions.Scheme.SchemeFinsetComap
import Reductions.Scheme.SchemeSheafList50
import Reductions.Scheme.SchemeSheafFinsetEq3
import Reductions.Scheme.SchemeMod6
import Reductions.Scheme.SchemeMod11
import Reductions.Scheme.SchemeSheafList16
import Reductions.Scheme.SchemeDefs3
import Reductions.Scheme.SchemeSheafLocalRing
import Reductions.Scheme.SchemeDefs2
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafListDefs7

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

structure SchemeStruct4 {k : Type u} [Field k] [CharZero k] {Y V : Scheme.{u}}
    {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)} {aux_sym_1632 : V ⟶ Spec (CommRingCat.of k)}
    {G : AuxNs5119 k Y aux_sym_9633} (P : AuxNs3935 G) (H : AuxNs5119 k V aux_sym_1632)
    (u : V ⟶ Y) (r : ℕ) (y : ↥V) extends AuxNs6239 G H u y where
  threshold : ℕ
  presentation : ∀ N : ℕ, threshold ≤ N →
    ∃ σ : aux_sym_2645 ⟶ schemeDef_223 k (ULift.{u, 0} (Fin (P.dim + N + 1))),
      AlgebraicGeometry.IsClosedImmersion σ ∧
      σ ≫ schemeDef_189 k (ULift.{u, 0} (Fin (P.dim + N + 1))) = aux_sym_4708 ∧
      AuxNs2902 (schemeDef_189 k (ULift.{u, 0} (Fin (P.dim + N + 1)))) σ
        (P.fld_1943 + (N - r) + 1)
  aux_sym_10032 : r ≤ threshold

theorem nonempty_of_scheme_lem_7 (hS : schemeDef_139.{u})
    (aux_sym_4595 : auxDef_9415.{u}) (k : Type u) [Field k] [CharZero k] (Y V : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsAffine V]
    (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)) (aux_sym_1632 : V ⟶ Spec (CommRingCat.of k))
    (G : AuxNs5119 k Y aux_sym_9633) (P : AuxNs3935 G) (H : AuxNs5119 k V aux_sym_1632)
    (u : V ⟶ Y) (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension r u]
    (hu : u ≫ aux_sym_9633 = aux_sym_1632) (y : ↥V) :
    Nonempty (SchemeStruct4 P H u r y) := by
  classical
  obtain ⟨V₀, h_step_32542, h_step_36096, A', h_step_13996, h_step_52334, h_step_50369, h_step_1085, h_step_38284, gg, h_step_7896, hgp, aux_sym_4775, h_step_29324,
      h_step_28214, N₀, h_step_11259, hpres⟩ :=
    hS k Y V G.aux_sym_2645 aux_sym_9633 aux_sym_1632 G.aux_sym_4708 G.emb G.comp_eq P.dim P.fld_1943 P.toAffine
      P.fld_2025 P.h_step_14464 r u hu y
  have := h_step_52334
  have := h_step_50369
  have := h_step_1085
  have := h_step_38284
  have := h_step_7896
  have := h_step_29324
  obtain ⟨σ₀, h_step_39141, h_step_21642, h_step_34517⟩ := hpres N₀ le_rfl
  have := h_step_39141
  have h_step_46030 : AlgebraicGeometry.IsClosedImmersion H.emb := H.fld_441
  have hind := H.emb.isClosedEmbedding.toIsEmbedding.toIsInducing
  obtain ⟨Ω, h_step_54887, h_step_54621⟩ := hind.isOpen_iff.mp V₀.isOpen
  have h_step_35791 : H.emb.base y ∈ Ω := by
    have h0 : y ∈ ⇑H.emb.base ⁻¹' Ω := by rw [h_step_54621]; exact h_step_32542
    exact h0
  obtain ⟨h_step_26749, h_step_34530, hyU, h_step_6233⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp (isBasis_basicOpen H.aux_sym_2645)
      (U := (⟨Ω, h_step_54887⟩ : H.aux_sym_2645.Opens)) (x := H.emb.base y) h_step_35791
  obtain ⟨func, rfl⟩ := h_step_34530
  have h_step_24888 : y ∈ (H.emb ⁻¹ᵁ H.aux_sym_2645.basicOpen func) := hyU
  have hsub : (H.emb ⁻¹ᵁ H.aux_sym_2645.basicOpen func) ≤ V₀ := by
    intro x hx
    have hx1 : H.emb.base x ∈ H.aux_sym_2645.basicOpen func := hx
    have hx2 : x ∈ ⇑H.emb.base ⁻¹' Ω := h_step_6233 hx1
    rw [h_step_54621] at hx2
    exact hx2
  obtain ⟨L, hL⟩ : ∃ L : Γ(schemeDef_223 k (ULift.{u, 0} (Fin (P.dim + N₀))), ⊤),
      (ConcreteCategory.hom (Scheme.Hom.appTop (aux_sym_4775 ≫ σ₀))) L
        = (ConcreteCategory.hom (Scheme.Hom.appTop (V₀.ι ≫ H.emb))) func :=
    ⟨_, scheme_eq_lem_44 k (P.dim + N₀) (aux_sym_4775 ≫ σ₀) _⟩
  obtain ⟨h_step_34409, hopen⟩ : ∃ h_step_34409 : Γ(A', ⊤),
      aux_sym_4775 ⁻¹ᵁ (A'.basicOpen h_step_34409) = V₀.ι ⁻¹ᵁ (H.emb ⁻¹ᵁ H.aux_sym_2645.basicOpen func) := by
    refine ⟨(ConcreteCategory.hom (Scheme.Hom.appTop σ₀)) L, ?_⟩
    have eA : A'.basicOpen ((ConcreteCategory.hom (Scheme.Hom.appTop σ₀)) L)
        = σ₀ ⁻¹ᵁ ((schemeDef_223 k (ULift.{u, 0} (Fin (P.dim + N₀)))).basicOpen L) :=
      (Scheme.preimage_basicOpen σ₀ L).symm
    have e1 : aux_sym_4775 ⁻¹ᵁ
          (σ₀ ⁻¹ᵁ ((schemeDef_223 k (ULift.{u, 0} (Fin (P.dim + N₀)))).basicOpen L))
        = (aux_sym_4775 ≫ σ₀) ⁻¹ᵁ
          ((schemeDef_223 k (ULift.{u, 0} (Fin (P.dim + N₀)))).basicOpen L) := rfl
    have eB : (aux_sym_4775 ≫ σ₀) ⁻¹ᵁ
          ((schemeDef_223 k (ULift.{u, 0} (Fin (P.dim + N₀)))).basicOpen L)
        = (↑V₀ : Scheme.{u}).basicOpen
            ((ConcreteCategory.hom (Scheme.Hom.appTop (aux_sym_4775 ≫ σ₀))) L) :=
      Scheme.preimage_basicOpen _ _
    have e2 : V₀.ι ⁻¹ᵁ (H.emb ⁻¹ᵁ H.aux_sym_2645.basicOpen func)
        = (V₀.ι ≫ H.emb) ⁻¹ᵁ (H.aux_sym_2645.basicOpen func) := rfl
    have aux_sym_2158 : (V₀.ι ≫ H.emb) ⁻¹ᵁ (H.aux_sym_2645.basicOpen func)
        = (↑V₀ : Scheme.{u}).basicOpen
            ((ConcreteCategory.hom (Scheme.Hom.appTop (V₀.ι ≫ H.emb))) func) :=
      Scheme.preimage_basicOpen _ _
    rw [eA, e1, eB, hL, e2, aux_sym_2158]
  obtain ⟨θ, hθ⟩ : ∃ θ : (H.emb ⁻¹ᵁ H.aux_sym_2645.basicOpen func).toScheme ≅
      (aux_sym_4775 ⁻¹ᵁ A'.basicOpen h_step_34409).toScheme,
      θ.hom ≫ ((aux_sym_4775 ⁻¹ᵁ A'.basicOpen h_step_34409).ι ≫ V₀.ι)
        = (H.emb ⁻¹ᵁ H.aux_sym_2645.basicOpen func).ι := by
    have hrange : Set.range ⇑(H.emb ⁻¹ᵁ H.aux_sym_2645.basicOpen func).ι.base
        = Set.range ⇑((aux_sym_4775 ⁻¹ᵁ A'.basicOpen h_step_34409).ι ≫ V₀.ι).base := by
      have hcomp : Set.range ⇑((aux_sym_4775 ⁻¹ᵁ A'.basicOpen h_step_34409).ι ≫ V₀.ι).base
          = ⇑V₀.ι.base '' Set.range ⇑(aux_sym_4775 ⁻¹ᵁ A'.basicOpen h_step_34409).ι.base := by
        simp [Set.range_comp]
      rw [hcomp, hopen, Scheme.Opens.range_ι, Scheme.Opens.range_ι]
      have h4 : (↑(V₀.ι ⁻¹ᵁ (H.emb ⁻¹ᵁ H.aux_sym_2645.basicOpen func)) : Set ↥V₀.toScheme)
          = ⇑V₀.ι.base ⁻¹' (↑(H.emb ⁻¹ᵁ H.aux_sym_2645.basicOpen func) : Set ↥V) := rfl
      rw [h4, Set.image_preimage_eq_inter_range, Scheme.Opens.range_ι]
      exact (Set.inter_eq_self_of_subset_left (fun x hx => hsub hx)).symm
    exact ⟨AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq _ _ hrange,
      AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hrange⟩
  have h_step_23956 : (θ.hom ≫ (aux_sym_4775 ⁻¹ᵁ A'.basicOpen h_step_34409).ι) ≫ V₀.ι
      = (H.emb ⁻¹ᵁ H.aux_sym_2645.basicOpen func).ι := by
    rw [Category.assoc]; exact hθ
  have h_step_6197 : CategoryTheory.IsPullback
      (AlgebraicGeometry.morphismRestrict aux_sym_4775 (A'.basicOpen h_step_34409))
      ((aux_sym_4775 ⁻¹ᵁ A'.basicOpen h_step_34409).ι ≫ (V₀.ι ≫ u)) ((A'.basicOpen h_step_34409).ι ≫ gg) G.emb :=
    (AlgebraicGeometry.isPullback_morphismRestrict aux_sym_4775 (A'.basicOpen h_step_34409)).paste_vert h_step_28214
  have hcomm : CategoryTheory.CommSq θ.hom
      ((H.emb ⁻¹ᵁ H.aux_sym_2645.basicOpen func).ι ≫ u)
      ((aux_sym_4775 ⁻¹ᵁ A'.basicOpen h_step_34409).ι ≫ (V₀.ι ≫ u)) (𝟙 Y) := by
    constructor
    rw [Category.comp_id, ← Category.assoc, ← Category.assoc, h_step_23956]
  have hiso : CategoryTheory.IsPullback θ.hom
      ((H.emb ⁻¹ᵁ H.aux_sym_2645.basicOpen func).ι ≫ u)
      ((aux_sym_4775 ⁻¹ᵁ A'.basicOpen h_step_34409).ι ≫ (V₀.ι ≫ u)) (𝟙 Y) :=
    CategoryTheory.IsPullback.of_horiz_isIso hcomm
  have h_step_26588 : CategoryTheory.IsPullback
      (θ.hom ≫ AlgebraicGeometry.morphismRestrict aux_sym_4775 (A'.basicOpen h_step_34409))
      ((H.emb ⁻¹ᵁ H.aux_sym_2645.basicOpen func).ι ≫ u)
      ((A'.basicOpen h_step_34409).ι ≫ gg) G.emb := by
    have h5 := hiso.paste_horiz h_step_6197
    rwa [Category.id_comp] at h5
  have h_step_41018 : AlgebraicGeometry.IsAffine (A'.basicOpen h_step_34409).toScheme :=
    (AlgebraicGeometry.isAffineOpen_top A').basicOpen h_step_34409
  refine ⟨{
    func := func
    mem_domain := h_step_24888
    aux_sym_2645 := (A'.basicOpen h_step_34409).toScheme
    aux_sym_4708 := (A'.basicOpen h_step_34409).ι ≫ h_step_13996
    fld_1579 := h_step_41018
    fld_1095 := by infer_instance
    fld_1483 := by infer_instance
    fld_2624 := by infer_instance
    fld_1552 := (A'.basicOpen h_step_34409).ι ≫ gg
    fld_145 := by infer_instance
    comp_eq := by rw [Category.assoc, hgp]
    aux_sym_8220 := θ.hom ≫ AlgebraicGeometry.morphismRestrict aux_sym_4775 (A'.basicOpen h_step_34409)
    fld_2474 := by
      have : AlgebraicGeometry.IsClosedImmersion
          (AlgebraicGeometry.morphismRestrict aux_sym_4775 (A'.basicOpen h_step_34409)) := by infer_instance
      infer_instance
    isPullback := h_step_26588
    threshold := N₀
    aux_sym_10032 := h_step_11259
    presentation := by
      intro N hN
      obtain ⟨σ, h_step_54581, h_step_30859, h_step_8492⟩ := hpres N hN
      have := h_step_54581
      refine ⟨schemeDef_240 k (P.dim + N) σ h_step_34409 ≫
          (schemeDef_40 (auxDef_5605.{u} (P.dim + N) 1)
            (Spec (CommRingCat.of k))).hom, by infer_instance, ?_, ?_⟩
      · rw [Category.assoc, scheme_lem_88]
        exact of_scheme_lem_197 k (P.dim + N) σ h_step_34409 h_step_13996 h_step_30859
      · exact scheme_lem_55 aux_sym_4595 k (P.dim + N)
          (P.fld_1943 + (N - r)) σ h_step_34409 h_step_8492 }⟩

end AuxNs6572

end
