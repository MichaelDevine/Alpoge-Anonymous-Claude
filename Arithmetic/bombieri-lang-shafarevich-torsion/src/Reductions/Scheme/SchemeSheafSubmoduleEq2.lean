import Mathlib
import Reductions.Scheme.SchemeSheafIdeal4
import Reductions.Scheme.SchemeSheafIdealEq16
import Reductions.Scheme.SchemeSheafIdeal16
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeSheafIdeal13
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafMvpolyEq4
import Reductions.Scheme.SchemeSheafSubmoduleSurjective
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheaf2
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafListEq

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace AuxNs6572

private theorem ideal_eq_of_ring_hom_lem_5 {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (hφ : Function.Bijective φ) (I J : Ideal R) :
    Ideal.map φ (I ⊓ J) = Ideal.map φ I ⊓ Ideal.map φ J := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap]
    refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
    · exact Ideal.mem_map_of_mem φ (Submodule.mem_inf.mp hx).1
    · exact Ideal.mem_map_of_mem φ (Submodule.mem_inf.mp hx).2
  · intro y hy
    obtain ⟨x, rfl⟩ := hφ.2 y
    obtain ⟨a, ha, hax⟩ :=
      (Ideal.mem_map_iff_of_surjective φ hφ.2).mp (Submodule.mem_inf.mp hy).1
    obtain ⟨b, hb, hbx⟩ :=
      (Ideal.mem_map_iff_of_surjective φ hφ.2).mp (Submodule.mem_inf.mp hy).2
    have h_step_4818 : a = x := hφ.1 hax
    have h_step_22186 : b = x := hφ.1 hbx
    refine Ideal.mem_map_of_mem φ (Submodule.mem_inf.mpr ⟨?_, ?_⟩)
    · rwa [h_step_4818] at ha
    · rwa [h_step_22186] at hb

private theorem scheme_bijective_lem_2 {A B : Scheme.{u}} (f : A ⟶ B)
    [IsOpenImmersion f] (S : A.Opens) (e : S ≤ f ⁻¹ᵁ (f ''ᵁ S)) :
    Function.Bijective (CommRingCat.Hom.hom (Scheme.Hom.appLE f (f ''ᵁ S) S e)) := by
  have : IsIso (Scheme.Hom.appLE f (f ''ᵁ S) S e) := by
    rw [← Scheme.Hom.appIso_hom' f S]
    infer_instance
  exact ConcreteCategory.bijective_of_isIso _

theorem eq_of_scheme_sheaf_lem_273 {Y : Scheme.{u}} (A B : Y.IdealSheafData) (U : Y.Opens) :
    schemeSheafComapDef_13 (A ⊓ B) U = schemeSheafComapDef_13 A U ⊓ schemeSheafComapDef_13 B U := by
  simp only [comap_eq_of_scheme_sheaf_lem_196]
  refine Scheme.IdealSheafData.ext ?_
  funext V
  have h_step_32797 : IsAffineOpen (U.ι ''ᵁ V.1) := V.2.image_of_isOpenImmersion U.ι
  have hpre : U.ι ⁻¹ᵁ (U.ι ''ᵁ V.1) = V.1 := U.ι.preimage_image_eq V.1
  have e : V.1 ≤ U.ι ⁻¹ᵁ (U.ι ''ᵁ V.1) := hpre.ge
  have hbij := scheme_bijective_lem_2 U.ι V.1 e
  simp only [Scheme.IdealSheafData.ideal_inf, Pi.inf_apply]
  rw [Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 (A ⊓ B) U.ι ⟨_, h_step_32797⟩ V e,
    Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 A U.ι ⟨_, h_step_32797⟩ V e,
    Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 B U.ι ⟨_, h_step_32797⟩ V e]
  simp only [Scheme.IdealSheafData.ideal_inf, Pi.inf_apply]
  exact ideal_eq_of_ring_hom_lem_5 _ hbij _ _

theorem comap_eq_of_scheme_sheaf_lem_125 {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (U : Y.Opens) (h_step_3418 : IsClosed (U : Set Y))
    (aux_sym_5944 : (Z.support : Set Y) ⊆ (U : Set Y)) :
    schemeSheafDef_75 U.ι (Z.comap U.ι) = Z := by
  have hmem : ∀ x : ↥Z.subscheme, x ∈ (Z.subschemeι ⁻¹ᵁ U) := by
    intro x
    have hx : Z.subschemeι.base x ∈ (Z.support : Set Y) := by
      rw [← Scheme.IdealSheafData.range_subschemeι]
      exact Set.mem_range_self x
    exact aux_sym_5944 hx
  have key : ∀ y : ↥Z.subscheme,
      y ∈ Set.range ⇑(Scheme.Opens.ι (Z.subschemeι ⁻¹ᵁ U)).base := by
    intro y
    rw [Scheme.Opens.range_ι]
    exact hmem y
  obtain ⟨e, he⟩ : ∃ e : Z.subscheme ⟶ (Z.subschemeι ⁻¹ᵁ U).toScheme,
      e ≫ Scheme.Opens.ι (Z.subschemeι ⁻¹ᵁ U) = 𝟙 Z.subscheme := by
    refine ⟨IsOpenImmersion.lift (Scheme.Opens.ι (Z.subschemeι ⁻¹ᵁ U)) (𝟙 Z.subscheme)
      (fun y _ => key y), ?_⟩
    exact IsOpenImmersion.lift_fac ..
  have h2 : Scheme.Opens.ι (Z.subschemeι ⁻¹ᵁ U) ≫ e = 𝟙 (Z.subschemeι ⁻¹ᵁ U).toScheme := by
    rw [← cancel_mono (Scheme.Opens.ι (Z.subschemeι ⁻¹ᵁ U)), Category.assoc, he,
      Category.comp_id, Category.id_comp]
  have : IsIso (Scheme.Opens.ι (Z.subschemeι ⁻¹ᵁ U)) := ⟨⟨e, h2, he⟩⟩
  rw [scheme_eq_of_sheaf_lem, ← scheme_comap_of_sheaf_lem_12 Z U,
    eq_of_scheme_lem_370 (Scheme.Opens.ι (Z.subschemeι ⁻¹ᵁ U) ≫ Z.subschemeι) Z.subschemeι
      (Scheme.Opens.ι (Z.subschemeι ⁻¹ᵁ U)) rfl,
    Scheme.IdealSheafData.ker_subschemeι]

private theorem eq_of_scheme_lem_353 {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C) :
    ⇑(a ≫ b).base = ⇑b.base ∘ ⇑a.base := by
  funext x
  simp

private theorem of_scheme_lem_467 {S Y : Scheme.{u}} (f : S ⟶ Y)
    [IsClosedImmersion f] (U : S.Opens) (hU : IsClosed (U : Set S)) :
    Topology.IsClosedEmbedding ⇑(U.ι ≫ f).base := by
  have h_step_53236 : Topology.IsClosedEmbedding ⇑U.ι.base := by
    refine ⟨U.ι.isOpenEmbedding.toIsEmbedding, ?_⟩
    rw [Scheme.Opens.range_ι]
    exact hU
  rw [eq_of_scheme_lem_353]
  exact (Scheme.Hom.isClosedEmbedding f).comp h_step_53236

theorem scheme_eq_lem_25 {S Y : Scheme.{u}} (f : S ⟶ Y) [IsClosedImmersion f]
    (U : S.Opens) (hU : IsClosed (U : Set S)) :
    ((Scheme.Hom.ker (U.ι ≫ f)).support : Set Y) = ⇑f.base '' (U : Set S) := by
  have hce : Topology.IsClosedEmbedding ⇑(U.ι ≫ f).base :=
    of_scheme_lem_467 f U hU
  have : QuasiCompact (U.ι ≫ f) := by
    constructor
    intro V _ hV
    exact hce.isCompact_preimage hV
  have hrange : Set.range ⇑(U.ι ≫ f).base = ⇑f.base '' (U : Set S) := by
    rw [eq_of_scheme_lem_353, Set.range_comp, Scheme.Opens.range_ι]
  have hclosed : IsClosed (⇑f.base '' (U : Set S)) := by
    rw [← hrange]
    exact hce.isClosed_range
  have aux_sym_446 : closure (Set.range ⇑(U.ι ≫ f).base) = ⇑f.base '' (U : Set S) := by
    rw [hrange]
    exact hclosed.closure_eq
  rw [Scheme.Hom.support_ker]
  exact aux_sym_446

private theorem eq_of_scheme_lem_198 {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C) :
    Set.range ⇑(a ≫ b).base = ⇑b.base '' Set.range ⇑a.base := by
  rw [eq_of_scheme_lem_353, Set.range_comp]

private theorem of_scheme_lem_228 {A B : Scheme.{u}} (g : A ⟶ B)
    (hg : Topology.IsClosedEmbedding ⇑g.base) : QuasiCompact g := by
  constructor
  intro V _ hV
  exact hg.isCompact_preimage hV

private theorem scheme_eq_lem_32 {S Y : Scheme.{u}} (f : S ⟶ Y) (U : S.Opens)
    (W : Y.Opens) (hW : (f ⁻¹ᵁ W : S.Opens) ≤ U) :
    Set.range ⇑(Scheme.Opens.ι ((U.ι ≫ f) ⁻¹ᵁ W) ≫ U.ι).base
      = Set.range ⇑(Scheme.Opens.ι (f ⁻¹ᵁ W)).base := by
  have h2 : (((U.ι ≫ f) ⁻¹ᵁ W : U.toScheme.Opens) : Set U.toScheme)
      = ⇑U.ι.base ⁻¹' ((f ⁻¹ᵁ W : S.Opens) : Set S) := rfl
  rw [eq_of_scheme_lem_198, Scheme.Opens.range_ι, Scheme.Opens.range_ι, h2,
    Set.image_preimage_eq_inter_range, Scheme.Opens.range_ι]
  refine Set.inter_eq_left.mpr ?_
  intro x hx
  exact hW hx

theorem scheme_eq_lem_7 {S Y : Scheme.{u}} (f : S ⟶ Y) [IsClosedImmersion f]
    (U : S.Opens) (hU : IsClosed (U : Set S)) (W : Y.Opens)
    (hW : (f ⁻¹ᵁ W : S.Opens) ≤ U) :
    schemeSheafComapDef_13 (Scheme.Hom.ker (U.ι ≫ f)) W = schemeSheafComapDef_13 (Scheme.Hom.ker f) W := by
  have h_step_29766 : Topology.IsClosedEmbedding ⇑f.base := Scheme.Hom.isClosedEmbedding f
  have h_step_50860 : IsClosedImmersion U.ι :=
    AlgebraicGeometry.Scheme.Opens.of_scheme_lem_499 U hU
  have h_step_23004 : QuasiCompact f := of_scheme_lem_228 f h_step_29766
  have h_step_30862 : QuasiCompact (U.ι ≫ f) := by
    refine of_scheme_lem_228 _ ?_
    rw [eq_of_scheme_lem_353]
    exact h_step_29766.comp (Scheme.Hom.isClosedEmbedding U.ι)
  have hrange : Set.range ⇑(Scheme.Opens.ι (f ⁻¹ᵁ W)).base
      = Set.range ⇑(Scheme.Opens.ι ((U.ι ≫ f) ⁻¹ᵁ W) ≫ U.ι).base :=
    (scheme_eq_lem_32 f U W hW).symm
  have hfac : ∀ e : (f ⁻¹ᵁ W).toScheme ⟶ ((U.ι ≫ f) ⁻¹ᵁ W).toScheme,
      e ≫ Scheme.Opens.ι ((U.ι ≫ f) ⁻¹ᵁ W) ≫ U.ι = Scheme.Opens.ι (f ⁻¹ᵁ W) →
      e ≫ ((U.ι ≫ f) ∣_ W) = f ∣_ W := by
    intro e he
    have aux_sym_7719 : (e ≫ Scheme.Opens.ι ((U.ι ≫ f) ⁻¹ᵁ W)) ≫ U.ι = Scheme.Opens.ι (f ⁻¹ᵁ W) := by
      rw [Category.assoc]
      exact he
    rw [← cancel_mono (Scheme.Opens.ι W), Category.assoc, morphismRestrict_ι,
      morphismRestrict_ι, ← Category.assoc, ← Category.assoc, aux_sym_7719]
  have key : (IsOpenImmersion.isoOfRangeEq (Scheme.Opens.ι (f ⁻¹ᵁ W))
      (Scheme.Opens.ι ((U.ι ≫ f) ⁻¹ᵁ W) ≫ U.ι) hrange).hom ≫ ((U.ι ≫ f) ∣_ W) = f ∣_ W :=
    hfac _ (IsOpenImmersion.isoOfRangeEq_hom_fac ..)
  rw [comap_eq_of_scheme_sheaf_lem_196, comap_eq_of_scheme_sheaf_lem_196, scheme_comap_eq_lem_5 (U.ι ≫ f) W,
    scheme_comap_eq_lem_5 f W]
  exact (eq_of_scheme_lem_370 (f ∣_ W) ((U.ι ≫ f) ∣_ W)
    (IsOpenImmersion.isoOfRangeEq (Scheme.Opens.ι (f ⁻¹ᵁ W))
      (Scheme.Opens.ι ((U.ι ≫ f) ⁻¹ᵁ W) ≫ U.ι) hrange).hom key).symm

theorem eq_of_scheme_sheaf_lem_224 {Y Y₁ : Scheme.{u}} [IsLocallyNoetherian Y₁]
    (f : Y₁ ⟶ Y) (Z : Y.IdealSheafData) (W : Y.Opens) (A B : Y.IdealSheafData)
    (h : schemeSheafComapDef_13 A W = schemeSheafComapDef_13 B W) :
    schemeSheafComapDef_13 (schemeSheafDef_9 f Z A) (f ⁻¹ᵁ W)
      = schemeSheafComapDef_13 (schemeSheafDef_9 f Z B) (f ⁻¹ᵁ W) := by
  have hcomp : Scheme.Opens.ι (f ⁻¹ᵁ W) ≫ f = (f ∣_ W) ≫ Scheme.Opens.ι W :=
    (morphismRestrict_ι f W).symm
  have hA : schemeSheafComapDef_13 (schemeSheafDef_9 f Z A) (f ⁻¹ᵁ W)
      = schemeSheafDef_9 (f ∣_ W) (schemeSheafComapDef_13 Z W) (schemeSheafComapDef_13 A W) := by
    rw [eq_of_scheme_sheaf_lem_172 f Z A (f ⁻¹ᵁ W), hcomp,
      eq_of_scheme_sheaf_lem_79 W (f ∣_ W) Z A]
  have hB : schemeSheafComapDef_13 (schemeSheafDef_9 f Z B) (f ⁻¹ᵁ W)
      = schemeSheafDef_9 (f ∣_ W) (schemeSheafComapDef_13 Z W) (schemeSheafComapDef_13 B W) := by
    rw [eq_of_scheme_sheaf_lem_172 f Z B (f ⁻¹ᵁ W), hcomp,
      eq_of_scheme_sheaf_lem_79 W (f ∣_ W) Z B]
  rw [hA, hB, h]

private theorem scheme_eq_of_sheaf_lem_2 {S Y S₁ Y₁ : Scheme.{u}}
    [IsLocallyNoetherian Y₁]
    (ι : S ⟶ Y) [IsClosedImmersion ι] (ι₁ : S₁ ⟶ Y₁) [IsClosedImmersion ι₁]
    (g : S₁ ⟶ S) (f : Y₁ ⟶ Y) (hsq : ι₁ ≫ f = g ≫ ι)
    (Z : Y.IdealSheafData) (U : S.Opens) (hU : IsClosed (U : Set S))
    (hU₁ : IsClosed ((g ⁻¹ᵁ U : S₁.Opens) : Set S₁))
    (aux_sym_5181 : Scheme.Hom.ker ι₁ = schemeSheafDef_9 f Z (Scheme.Hom.ker ι))
    (W₁ W₂ : Y.Opens) (hcov : ∀ y : Y, y ∈ W₁ ∨ y ∈ W₂)
    (h₁ : (ι ⁻¹ᵁ W₁ : S.Opens) ≤ U)
    (h₂ : ∀ x : S, x ∈ U → ι.base x ∉ W₂) :
    Scheme.Hom.ker ((g ⁻¹ᵁ U).ι ≫ ι₁)
      = schemeSheafDef_9 f Z (Scheme.Hom.ker (U.ι ≫ ι)) := by
  have hbase : ∀ x : S₁, f.base (ι₁.base x) = ι.base (g.base x) := by
    intro x
    have h_step_23650 : (ι₁ ≫ f).base x = f.base (ι₁.base x) := by simp
    have h_step_269 : (g ≫ ι).base x = ι.base (g.base x) := by simp
    rw [← h_step_23650, ← h_step_269, hsq]
  have h_step_43045 : (ι₁ ⁻¹ᵁ (f ⁻¹ᵁ W₁) : S₁.Opens) ≤ (g ⁻¹ᵁ U : S₁.Opens) := by
    intro x hx
    have hx' : f.base (ι₁.base x) ∈ W₁ := hx
    rw [hbase x] at hx'
    have hmem : g.base x ∈ (ι ⁻¹ᵁ W₁ : S.Opens) := hx'
    exact h₁ hmem
  refine eq_of_scheme_sheaf_lem_46 _ _
    (fun b : Bool => cond b (f ⁻¹ᵁ W₁) (f ⁻¹ᵁ W₂)) ?_ ?_
  · rw [eq_top_iff]
    intro y _
    refine TopologicalSpace.Opens.mem_iSup.mpr ?_
    rcases hcov (f.base y) with hy | hy
    · exact ⟨true, hy⟩
    · exact ⟨false, hy⟩
  · intro b
    cases b with
    | false =>
      show schemeSheafComapDef_13 (Scheme.Hom.ker ((g ⁻¹ᵁ U).ι ≫ ι₁)) (f ⁻¹ᵁ W₂)
        = schemeSheafComapDef_13 (schemeSheafDef_9 f Z (Scheme.Hom.ker (U.ι ≫ ι))) (f ⁻¹ᵁ W₂)
      have t1 : schemeSheafComapDef_13 (Scheme.Hom.ker ((g ⁻¹ᵁ U).ι ≫ ι₁)) (f ⁻¹ᵁ W₂) = ⊤ := by
        refine (iff_of_scheme_sheaf_lem_37 _ _).mpr ?_
        intro y hy hmem
        have h_step_25680 : y ∈ ((Scheme.Hom.ker ((g ⁻¹ᵁ U).ι ≫ ι₁)).support : Set ↥Y₁) := hmem
        rw [scheme_eq_lem_25 ι₁ (g ⁻¹ᵁ U) hU₁] at h_step_25680
        obtain ⟨x, hxU, rfl⟩ := h_step_25680
        have h_step_10222 : g.base x ∈ U := hxU
        have hfy : f.base (ι₁.base x) ∈ W₂ := hy
        rw [hbase x] at hfy
        exact h₂ (g.base x) h_step_10222 hfy
      have t2 : schemeSheafComapDef_13 (Scheme.Hom.ker (U.ι ≫ ι)) W₂ = ⊤ := by
        refine (iff_of_scheme_sheaf_lem_37 _ _).mpr ?_
        intro y hy hmem
        have h_step_25680 : y ∈ ((Scheme.Hom.ker (U.ι ≫ ι)).support : Set ↥Y) := hmem
        rw [scheme_eq_lem_25 ι U hU] at h_step_25680
        obtain ⟨x, hxU, rfl⟩ := h_step_25680
        have h_step_10222 : x ∈ U := hxU
        exact h₂ x h_step_10222 hy
      have aux_sym_9222 : schemeSheafComapDef_13 (Scheme.Hom.ker (U.ι ≫ ι)) W₂
          = schemeSheafComapDef_13 (⊤ : Y.IdealSheafData) W₂ := by
        rw [t2]
        exact (Scheme.IdealSheafData.comap_top ..).symm
      have htop : schemeSheafDef_9 f Z (⊤ : Y.IdealSheafData) = (⊤ : Y₁.IdealSheafData) := by
        refine le_antisymm le_top ?_
        have hle := comap_le_of_scheme_sheaf_lem_13 f Z (⊤ : Y.IdealSheafData)
        rwa [Scheme.IdealSheafData.comap_top] at hle
      rw [t1, eq_of_scheme_sheaf_lem_224 f Z W₂ _ _ aux_sym_9222, htop]
      exact (Scheme.IdealSheafData.comap_top ..).symm
    | true =>
      show schemeSheafComapDef_13 (Scheme.Hom.ker ((g ⁻¹ᵁ U).ι ≫ ι₁)) (f ⁻¹ᵁ W₁)
        = schemeSheafComapDef_13 (schemeSheafDef_9 f Z (Scheme.Hom.ker (U.ι ≫ ι))) (f ⁻¹ᵁ W₁)
      have e1 := scheme_eq_lem_7 ι₁ (g ⁻¹ᵁ U) hU₁ (f ⁻¹ᵁ W₁) h_step_43045
      have e2 := scheme_eq_lem_7 ι U hU W₁ h₁
      rw [e1, aux_sym_5181, eq_of_scheme_sheaf_lem_224 f Z W₁ _ _ e2]

theorem scheme_eq_of_sheaf_lem_3 {S Y S₁ Y₁ : Scheme.{u}} [IsLocallyNoetherian Y₁]
    (ι : S ⟶ Y) [IsClosedImmersion ι] (ι₁ : S₁ ⟶ Y₁) [IsClosedImmersion ι₁]
    (g : S₁ ⟶ S) (f : Y₁ ⟶ Y) (hsq : ι₁ ≫ f = g ≫ ι)
    (Z : Y.IdealSheafData) (U : S.Opens) (hU : IsClosed (U : Set S))
    (aux_sym_5181 : Scheme.Hom.ker ι₁ = schemeSheafDef_9 f Z (Scheme.Hom.ker ι)) :
    Scheme.Hom.ker ((g ⁻¹ᵁ U).ι ≫ ι₁)
      = schemeSheafDef_9 f Z (Scheme.Hom.ker (U.ι ≫ ι)) := by
  have h_step_16728 : Topology.IsClosedEmbedding ⇑ι.base := Scheme.Hom.isClosedEmbedding ι
  have hinj : Function.Injective ⇑ι.base := h_step_16728.toIsEmbedding.injective
  have h_step_39968 : IsClosed ((U : Set S)ᶜ) := isClosed_compl_iff.mpr U.isOpen
  have h_step_38328 : IsClosed (⇑ι.base '' (U : Set S)) := h_step_16728.isClosedMap _ hU
  have h_step_47658 : IsClosed (⇑ι.base '' ((U : Set S)ᶜ)) := h_step_16728.isClosedMap _ h_step_39968
  have hU₁ : IsClosed ((g ⁻¹ᵁ U : S₁.Opens) : Set S₁) :=
    isOpen_compl_iff.mp (g ⁻¹ᵁ (⟨(U : Set S)ᶜ, hU.isOpen_compl⟩ : S.Opens)).isOpen
  refine scheme_eq_of_sheaf_lem_2 ι ι₁ g f hsq Z U hU hU₁ aux_sym_5181
    ⟨(⇑ι.base '' ((U : Set S)ᶜ))ᶜ, h_step_47658.isOpen_compl⟩
    ⟨(⇑ι.base '' (U : Set S))ᶜ, h_step_38328.isOpen_compl⟩ ?_ ?_ ?_
  · intro y
    by_cases hy : y ∈ ⇑ι.base '' (U : Set S)
    · left
      obtain ⟨x, hxU, rfl⟩ := hy
      show ι.base x ∈ (⇑ι.base '' ((U : Set S)ᶜ))ᶜ
      rintro ⟨x', h_step_4344, hx'⟩
      have hx'U : x' ∈ (U : Set S) := by
        rw [hinj hx']
        exact hxU
      exact absurd hx'U h_step_4344
    · right
      show y ∈ (⇑ι.base '' (U : Set S))ᶜ
      exact hy
  · intro x hx
    have hx' : ι.base x ∈ (⇑ι.base '' ((U : Set S)ᶜ))ᶜ := hx
    by_contra hxU
    exact absurd (show ι.base x ∈ ⇑ι.base '' ((U : Set S)ᶜ) from ⟨x, hxU, rfl⟩) hx'
  · intro x hxU hmem
    have h_step_25680 : ι.base x ∈ (⇑ι.base '' (U : Set S))ᶜ := hmem
    exact absurd (show ι.base x ∈ ⇑ι.base '' (U : Set S) from ⟨x, hxU, rfl⟩) h_step_25680

theorem eq_of_sheaf_lem_3 {Y Y₁ : Scheme.{u}} (f : Y₁ ⟶ Y)
    (Z : Y.IdealSheafData) (W : Y.Opens) :
    schemeSheafComapDef_13 (schemeSheafComapDef_21 f Z) (f ⁻¹ᵁ W)
      = schemeSheafComapDef_21 (f ∣_ W) (schemeSheafComapDef_13 Z W) := by
  show (Z.comap f).comap (Scheme.Opens.ι (f ⁻¹ᵁ W))
      = (Z.comap (Scheme.Opens.ι W)).comap (f ∣_ W)
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
    morphismRestrict_ι]

theorem eq_of_scheme_sheaf_lem_96 {Y Y₁ : Scheme.{u}} [IsLocallyNoetherian Y₁]
    (f : Y₁ ⟶ Y) (Z D : Y.IdealSheafData) (W : Y.Opens) :
    schemeSheafComapDef_13 (schemeSheafDef_9 f Z D) (f ⁻¹ᵁ W)
      = schemeSheafDef_9 (f ∣_ W) (schemeSheafComapDef_13 Z W) (schemeSheafComapDef_13 D W) := by
  have hcomp : Scheme.Opens.ι (f ⁻¹ᵁ W) ≫ f = (f ∣_ W) ≫ Scheme.Opens.ι W :=
    (morphismRestrict_ι f W).symm
  rw [eq_of_scheme_sheaf_lem_172 f Z D (f ⁻¹ᵁ W), hcomp,
    eq_of_scheme_sheaf_lem_79 W (f ∣_ W) Z D]

end AuxNs6572
