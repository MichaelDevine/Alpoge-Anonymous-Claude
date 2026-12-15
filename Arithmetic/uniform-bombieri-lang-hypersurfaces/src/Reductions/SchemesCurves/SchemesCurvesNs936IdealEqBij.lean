import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq184
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppSchemePart5
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme84
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart31
import Reductions.SchemesCurves.SchemesCurvesNs936Surj8
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.OpensClosedScheme38
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEqIdeal

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemesCurvesNs936

private theorem ideal_eq_of_bij_lem_4 {R S : Type u} [CommRing R] [CommRing S]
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
    have h_eq_hyp_808 : a = x := hφ.1 hax
    have h_step_hyp_25058 : b = x := hφ.1 hbx
    refine Ideal.mem_map_of_mem φ (Submodule.mem_inf.mpr ⟨?_, ?_⟩)
    · rwa [h_eq_hyp_808] at ha
    · rwa [h_step_hyp_25058] at hb

private theorem bij_scheme_prop_lem_2 {A B : Scheme.{u}} (f : A ⟶ B)
    [IsOpenImmersion f] (S : A.Opens) (e : S ≤ f ⁻¹ᵁ (f ''ᵁ S)) :
    Function.Bijective (CommRingCat.Hom.hom (Scheme.Hom.appLE f (f ''ᵁ S) S e)) := by
  have : IsIso (Scheme.Hom.appLE f (f ''ᵁ S) S e) := by
    rw [← Scheme.Hom.appIso_hom' f S]
    infer_instance
  exact ConcreteCategory.bijective_of_isIso _

theorem schemes_curves_eq_of_ideal_scheme_lem_790 {Y : Scheme.{u}} (A B : Y.IdealSheafData) (U : Y.Opens) :
    idealSchemeIdealDef_4 (A ⊓ B) U = idealSchemeIdealDef_4 A U ⊓ idealSchemeIdealDef_4 B U := by
  simp only [schemes_curves_eq_of_ideal_scheme_lem_962]
  refine Scheme.IdealSheafData.ext ?_
  funext V
  have h_step_hyp_37136 : IsAffineOpen (U.ι ''ᵁ V.1) := V.2.image_of_isOpenImmersion U.ι
  have hpre : U.ι ⁻¹ᵁ (U.ι ''ᵁ V.1) = V.1 := U.ι.preimage_image_eq V.1
  have e : V.1 ≤ U.ι ⁻¹ᵁ (U.ι ''ᵁ V.1) := hpre.ge
  have hbij := bij_scheme_prop_lem_2 U.ι V.1 e
  simp only [Scheme.IdealSheafData.ideal_inf, Pi.inf_apply]
  rw [Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 (A ⊓ B) U.ι ⟨_, h_step_hyp_37136⟩ V e,
    Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 A U.ι ⟨_, h_step_hyp_37136⟩ V e,
    Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 B U.ι ⟨_, h_step_hyp_37136⟩ V e]
  simp only [Scheme.IdealSheafData.ideal_inf, Pi.inf_apply]
  exact ideal_eq_of_bij_lem_4 _ hbij _ _

theorem schemes_curves_eq_of_ideal_closed_lem_20 {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (U : Y.Opens) (h_closed_hyp_8 : IsClosed (U : Set Y))
    (IsConvexMeasureExistsPred82 : (Z.support : Set Y) ⊆ (U : Set Y)) :
    idealSchemeIdealDef_14 U.ι (Z.comap U.ι) = Z := by
  have hmem : ∀ x : ↥Z.subscheme, x ∈ (Z.subschemeι ⁻¹ᵁ U) := by
    intro x
    have hx : Z.subschemeι.base x ∈ (Z.support : Set Y) := by
      rw [← Scheme.IdealSheafData.range_subschemeι]
      exact Set.mem_range_self x
    exact IsConvexMeasureExistsPred82 hx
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
  rw [scheme_eq_of_ideal_lem_4, ← scheme_eq_of_ideal_lem_26 Z U,
    schemes_curves_eq_of_scheme_lem_814 (Scheme.Opens.ι (Z.subschemeι ⁻¹ᵁ U) ≫ Z.subschemeι) Z.subschemeι
      (Scheme.Opens.ι (Z.subschemeι ⁻¹ᵁ U)) rfl,
    Scheme.IdealSheafData.ker_subschemeι]

private theorem schemes_curves_eq_of_scheme_lem_780 {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C) :
    ⇑(a ≫ b).base = ⇑b.base ∘ ⇑a.base := by
  funext x
  simp

private theorem closed_prop_of_scheme_lem_32 {S Y : Scheme.{u}} (f : S ⟶ Y)
    [IsClosedImmersion f] (U : S.Opens) (hU : IsClosed (U : Set S)) :
    Topology.IsClosedEmbedding ⇑(U.ι ≫ f).base := by
  have h_closed_hyp_128 : Topology.IsClosedEmbedding ⇑U.ι.base := by
    refine ⟨U.ι.isOpenEmbedding.toIsEmbedding, ?_⟩
    rw [Scheme.Opens.range_ι]
    exact hU
  rw [schemes_curves_eq_of_scheme_lem_780]
  exact (Scheme.Hom.isClosedEmbedding f).comp h_closed_hyp_128

theorem supp_scheme_eq_of_closed_lem_2 {S Y : Scheme.{u}} (f : S ⟶ Y) [IsClosedImmersion f]
    (U : S.Opens) (hU : IsClosed (U : Set S)) :
    ((Scheme.Hom.ker (U.ι ≫ f)).support : Set Y) = ⇑f.base '' (U : Set S) := by
  have hce : Topology.IsClosedEmbedding ⇑(U.ι ≫ f).base :=
    closed_prop_of_scheme_lem_32 f U hU
  have : QuasiCompact (U.ι ≫ f) := by
    constructor
    intro V _ hV
    exact hce.isCompact_preimage hV
  have hrange : Set.range ⇑(U.ι ≫ f).base = ⇑f.base '' (U : Set S) := by
    rw [schemes_curves_eq_of_scheme_lem_780, Set.range_comp, Scheme.Opens.range_ι]
  have hclosed : IsClosed (⇑f.base '' (U : Set S)) := by
    rw [← hrange]
    exact hce.isClosed_range
  have polynomial_rings_eq_lem_148 : closure (Set.range ⇑(U.ι ≫ f).base) = ⇑f.base '' (U : Set S) := by
    rw [hrange]
    exact hclosed.closure_eq
  rw [Scheme.Hom.support_ker]
  exact polynomial_rings_eq_lem_148

private theorem schemes_curves_eq_of_scheme_lem_420 {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C) :
    Set.range ⇑(a ≫ b).base = ⇑b.base '' Set.range ⇑a.base := by
  rw [schemes_curves_eq_of_scheme_lem_780, Set.range_comp]

private theorem schemes_curves_prop_of_closed_scheme_lem_40 {A B : Scheme.{u}} (g : A ⟶ B)
    (hg : Topology.IsClosedEmbedding ⇑g.base) : QuasiCompact g := by
  constructor
  intro V _ hV
  exact hg.isCompact_preimage hV

private theorem scheme_eq_lem_134 {S Y : Scheme.{u}} (f : S ⟶ Y) (U : S.Opens)
    (W : Y.Opens) (hW : (f ⁻¹ᵁ W : S.Opens) ≤ U) :
    Set.range ⇑(Scheme.Opens.ι ((U.ι ≫ f) ⁻¹ᵁ W) ≫ U.ι).base
      = Set.range ⇑(Scheme.Opens.ι (f ⁻¹ᵁ W)).base := by
  have h2 : (((U.ι ≫ f) ⁻¹ᵁ W : U.toScheme.Opens) : Set U.toScheme)
      = ⇑U.ι.base ⁻¹' ((f ⁻¹ᵁ W : S.Opens) : Set S) := rfl
  rw [schemes_curves_eq_of_scheme_lem_420, Scheme.Opens.range_ι, Scheme.Opens.range_ι, h2,
    Set.image_preimage_eq_inter_range, Scheme.Opens.range_ι]
  refine Set.inter_eq_left.mpr ?_
  intro x hx
  exact hW hx

theorem scheme_eq_of_closed_lem_2 {S Y : Scheme.{u}} (f : S ⟶ Y) [IsClosedImmersion f]
    (U : S.Opens) (hU : IsClosed (U : Set S)) (W : Y.Opens)
    (hW : (f ⁻¹ᵁ W : S.Opens) ≤ U) :
    idealSchemeIdealDef_4 (Scheme.Hom.ker (U.ι ≫ f)) W = idealSchemeIdealDef_4 (Scheme.Hom.ker f) W := by
  have h_closed_hyp_78 : Topology.IsClosedEmbedding ⇑f.base := Scheme.Hom.isClosedEmbedding f
  have h_closed_hyp_122 : IsClosedImmersion U.ι :=
    AlgebraicGeometry.Scheme.Opens.closed_prop_of_scheme_lem_38 U hU
  have h_step_hyp_26016 : QuasiCompact f := schemes_curves_prop_of_closed_scheme_lem_40 f h_closed_hyp_78
  have h_step_hyp_35002 : QuasiCompact (U.ι ≫ f) := by
    refine schemes_curves_prop_of_closed_scheme_lem_40 _ ?_
    rw [schemes_curves_eq_of_scheme_lem_780]
    exact h_closed_hyp_78.comp (Scheme.Hom.isClosedEmbedding U.ι)
  have hrange : Set.range ⇑(Scheme.Opens.ι (f ⁻¹ᵁ W)).base
      = Set.range ⇑(Scheme.Opens.ι ((U.ι ≫ f) ⁻¹ᵁ W) ≫ U.ι).base :=
    (scheme_eq_lem_134 f U W hW).symm
  have hfac : ∀ e : (f ⁻¹ᵁ W).toScheme ⟶ ((U.ι ≫ f) ⁻¹ᵁ W).toScheme,
      e ≫ Scheme.Opens.ι ((U.ι ≫ f) ⁻¹ᵁ W) ≫ U.ι = Scheme.Opens.ι (f ⁻¹ᵁ W) →
      e ≫ ((U.ι ≫ f) ∣_ W) = f ∣_ W := by
    intro e he
    have matrix_linear_eq_zero_lem_1192 : (e ≫ Scheme.Opens.ι ((U.ι ≫ f) ⁻¹ᵁ W)) ≫ U.ι = Scheme.Opens.ι (f ⁻¹ᵁ W) := by
      rw [Category.assoc]
      exact he
    rw [← cancel_mono (Scheme.Opens.ι W), Category.assoc, morphismRestrict_ι,
      morphismRestrict_ι, ← Category.assoc, ← Category.assoc, matrix_linear_eq_zero_lem_1192]
  have key : (IsOpenImmersion.isoOfRangeEq (Scheme.Opens.ι (f ⁻¹ᵁ W))
      (Scheme.Opens.ι ((U.ι ≫ f) ⁻¹ᵁ W) ≫ U.ι) hrange).hom ≫ ((U.ι ≫ f) ∣_ W) = f ∣_ W :=
    hfac _ (IsOpenImmersion.isoOfRangeEq_hom_fac ..)
  rw [schemes_curves_eq_of_ideal_scheme_lem_962, schemes_curves_eq_of_ideal_scheme_lem_962, scheme_dvd_lem (U.ι ≫ f) W,
    scheme_dvd_lem f W]
  exact (schemes_curves_eq_of_scheme_lem_814 (f ∣_ W) ((U.ι ≫ f) ∣_ W)
    (IsOpenImmersion.isoOfRangeEq (Scheme.Opens.ι (f ⁻¹ᵁ W))
      (Scheme.Opens.ι ((U.ι ≫ f) ⁻¹ᵁ W) ≫ U.ι) hrange).hom key).symm

theorem schemes_curves_eq_of_ideal_scheme_lem_656 {Y Y₁ : Scheme.{u}} [IsLocallyNoetherian Y₁]
    (f : Y₁ ⟶ Y) (Z : Y.IdealSheafData) (W : Y.Opens) (A B : Y.IdealSheafData)
    (h : idealSchemeIdealDef_4 A W = idealSchemeIdealDef_4 B W) :
    idealSchemeIdealDef_4 (idealIdealSchemeDef_4 f Z A) (f ⁻¹ᵁ W)
      = idealSchemeIdealDef_4 (idealIdealSchemeDef_4 f Z B) (f ⁻¹ᵁ W) := by
  have hcomp : Scheme.Opens.ι (f ⁻¹ᵁ W) ≫ f = (f ∣_ W) ≫ Scheme.Opens.ι W :=
    (morphismRestrict_ι f W).symm
  have hA : idealSchemeIdealDef_4 (idealIdealSchemeDef_4 f Z A) (f ⁻¹ᵁ W)
      = idealIdealSchemeDef_4 (f ∣_ W) (idealSchemeIdealDef_4 Z W) (idealSchemeIdealDef_4 A W) := by
    rw [schemes_curves_eq_of_ideal_scheme_lem_514 f Z A (f ⁻¹ᵁ W), hcomp,
      schemes_curves_eq_of_ideal_scheme_lem_238 W (f ∣_ W) Z A]
  have hB : idealSchemeIdealDef_4 (idealIdealSchemeDef_4 f Z B) (f ⁻¹ᵁ W)
      = idealIdealSchemeDef_4 (f ∣_ W) (idealSchemeIdealDef_4 Z W) (idealSchemeIdealDef_4 B W) := by
    rw [schemes_curves_eq_of_ideal_scheme_lem_514 f Z B (f ⁻¹ᵁ W), hcomp,
      schemes_curves_eq_of_ideal_scheme_lem_238 W (f ∣_ W) Z B]
  rw [hA, hB, h]

private theorem schemes_curves_prop_of_ideal_closed_lem_14 {S Y S₁ Y₁ : Scheme.{u}}
    [IsLocallyNoetherian Y₁]
    (ι : S ⟶ Y) [IsClosedImmersion ι] (ι₁ : S₁ ⟶ Y₁) [IsClosedImmersion ι₁]
    (g : S₁ ⟶ S) (f : Y₁ ⟶ Y) (hsq : ι₁ ≫ f = g ≫ ι)
    (Z : Y.IdealSheafData) (U : S.Opens) (hU : IsClosed (U : Set S))
    (hU₁ : IsClosed ((g ⁻¹ᵁ U : S₁.Opens) : Set S₁))
    (det_exists_lem_30 : Scheme.Hom.ker ι₁ = idealIdealSchemeDef_4 f Z (Scheme.Hom.ker ι))
    (W₁ W₂ : Y.Opens) (hcov : ∀ y : Y, y ∈ W₁ ∨ y ∈ W₂)
    (h₁ : (ι ⁻¹ᵁ W₁ : S.Opens) ≤ U)
    (h₂ : ∀ x : S, x ∈ U → ι.base x ∉ W₂) :
    Scheme.Hom.ker ((g ⁻¹ᵁ U).ι ≫ ι₁)
      = idealIdealSchemeDef_4 f Z (Scheme.Hom.ker (U.ι ≫ ι)) := by
  have hbase : ∀ x : S₁, f.base (ι₁.base x) = ι.base (g.base x) := by
    intro x
    have h_step_hyp_26740 : (ι₁ ≫ f).base x = f.base (ι₁.base x) := by simp
    have h_log_height_hyp : (g ≫ ι).base x = ι.base (g.base x) := by simp
    rw [← h_step_hyp_26740, ← h_log_height_hyp, hsq]
  have h_le_hyp_11982 : (ι₁ ⁻¹ᵁ (f ⁻¹ᵁ W₁) : S₁.Opens) ≤ (g ⁻¹ᵁ U : S₁.Opens) := by
    intro x hx
    have hx' : f.base (ι₁.base x) ∈ W₁ := hx
    rw [hbase x] at hx'
    have hmem : g.base x ∈ (ι ⁻¹ᵁ W₁ : S.Opens) := hx'
    exact h₁ hmem
  refine schemes_curves_eq_of_ideal_scheme_lem_136 _ _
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
      show idealSchemeIdealDef_4 (Scheme.Hom.ker ((g ⁻¹ᵁ U).ι ≫ ι₁)) (f ⁻¹ᵁ W₂)
        = idealSchemeIdealDef_4 (idealIdealSchemeDef_4 f Z (Scheme.Hom.ker (U.ι ≫ ι))) (f ⁻¹ᵁ W₂)
      have t1 : idealSchemeIdealDef_4 (Scheme.Hom.ker ((g ⁻¹ᵁ U).ι ≫ ι₁)) (f ⁻¹ᵁ W₂) = ⊤ := by
        refine (supp_mem_of_ideal_scheme_lem_16 _ _).mpr ?_
        intro y hy hmem
        have h_mem_hyp_2002 : y ∈ ((Scheme.Hom.ker ((g ⁻¹ᵁ U).ι ≫ ι₁)).support : Set ↥Y₁) := hmem
        rw [supp_scheme_eq_of_closed_lem_2 ι₁ (g ⁻¹ᵁ U) hU₁] at h_mem_hyp_2002
        obtain ⟨x, hxU, rfl⟩ := h_mem_hyp_2002
        have h_eq_hyp_1782 : g.base x ∈ U := hxU
        have hfy : f.base (ι₁.base x) ∈ W₂ := hy
        rw [hbase x] at hfy
        exact h₂ (g.base x) h_eq_hyp_1782 hfy
      have t2 : idealSchemeIdealDef_4 (Scheme.Hom.ker (U.ι ≫ ι)) W₂ = ⊤ := by
        refine (supp_mem_of_ideal_scheme_lem_16 _ _).mpr ?_
        intro y hy hmem
        have h_mem_hyp_2002 : y ∈ ((Scheme.Hom.ker (U.ι ≫ ι)).support : Set ↥Y) := hmem
        rw [supp_scheme_eq_of_closed_lem_2 ι U hU] at h_mem_hyp_2002
        obtain ⟨x, hxU, rfl⟩ := h_mem_hyp_2002
        have h_eq_hyp_1782 : x ∈ U := hxU
        exact h₂ x h_eq_hyp_1782 hy
      have matrix_linear_le_lem_2088 : idealSchemeIdealDef_4 (Scheme.Hom.ker (U.ι ≫ ι)) W₂
          = idealSchemeIdealDef_4 (⊤ : Y.IdealSheafData) W₂ := by
        rw [t2]
        exact (Scheme.IdealSheafData.comap_top ..).symm
      have htop : idealIdealSchemeDef_4 f Z (⊤ : Y.IdealSheafData) = (⊤ : Y₁.IdealSheafData) := by
        refine le_antisymm le_top ?_
        have hle := schemes_curves_le_of_ideal_scheme_lem_132 f Z (⊤ : Y.IdealSheafData)
        rwa [Scheme.IdealSheafData.comap_top] at hle
      rw [t1, schemes_curves_eq_of_ideal_scheme_lem_656 f Z W₂ _ _ matrix_linear_le_lem_2088, htop]
      exact (Scheme.IdealSheafData.comap_top ..).symm
    | true =>
      show idealSchemeIdealDef_4 (Scheme.Hom.ker ((g ⁻¹ᵁ U).ι ≫ ι₁)) (f ⁻¹ᵁ W₁)
        = idealSchemeIdealDef_4 (idealIdealSchemeDef_4 f Z (Scheme.Hom.ker (U.ι ≫ ι))) (f ⁻¹ᵁ W₁)
      have e1 := scheme_eq_of_closed_lem_2 ι₁ (g ⁻¹ᵁ U) hU₁ (f ⁻¹ᵁ W₁) h_le_hyp_11982
      have e2 := scheme_eq_of_closed_lem_2 ι U hU W₁ h₁
      rw [e1, det_exists_lem_30, schemes_curves_eq_of_ideal_scheme_lem_656 f Z W₁ _ _ e2]

theorem scheme_eq_of_ideal_closed_lem {S Y S₁ Y₁ : Scheme.{u}} [IsLocallyNoetherian Y₁]
    (ι : S ⟶ Y) [IsClosedImmersion ι] (ι₁ : S₁ ⟶ Y₁) [IsClosedImmersion ι₁]
    (g : S₁ ⟶ S) (f : Y₁ ⟶ Y) (hsq : ι₁ ≫ f = g ≫ ι)
    (Z : Y.IdealSheafData) (U : S.Opens) (hU : IsClosed (U : Set S))
    (det_exists_lem_30 : Scheme.Hom.ker ι₁ = idealIdealSchemeDef_4 f Z (Scheme.Hom.ker ι)) :
    Scheme.Hom.ker ((g ⁻¹ᵁ U).ι ≫ ι₁)
      = idealIdealSchemeDef_4 f Z (Scheme.Hom.ker (U.ι ≫ ι)) := by
  have h_closed_hyp_48 : Topology.IsClosedEmbedding ⇑ι.base := Scheme.Hom.isClosedEmbedding ι
  have hinj : Function.Injective ⇑ι.base := h_closed_hyp_48.toIsEmbedding.injective
  have h_closed_hyp_96 : IsClosed ((U : Set S)ᶜ) := isClosed_compl_iff.mpr U.isOpen
  have h_closed_hyp_88 : IsClosed (⇑ι.base '' (U : Set S)) := h_closed_hyp_48.isClosedMap _ hU
  have h_closed_hyp_116 : IsClosed (⇑ι.base '' ((U : Set S)ᶜ)) := h_closed_hyp_48.isClosedMap _ h_closed_hyp_96
  have hU₁ : IsClosed ((g ⁻¹ᵁ U : S₁.Opens) : Set S₁) :=
    isOpen_compl_iff.mp (g ⁻¹ᵁ (⟨(U : Set S)ᶜ, hU.isOpen_compl⟩ : S.Opens)).isOpen
  refine schemes_curves_prop_of_ideal_closed_lem_14 ι ι₁ g f hsq Z U hU hU₁ det_exists_lem_30
    ⟨(⇑ι.base '' ((U : Set S)ᶜ))ᶜ, h_closed_hyp_116.isOpen_compl⟩
    ⟨(⇑ι.base '' (U : Set S))ᶜ, h_closed_hyp_88.isOpen_compl⟩ ?_ ?_ ?_
  · intro y
    by_cases hy : y ∈ ⇑ι.base '' (U : Set S)
    · left
      obtain ⟨x, hxU, rfl⟩ := hy
      show ι.base x ∈ (⇑ι.base '' ((U : Set S)ᶜ))ᶜ
      rintro ⟨x', h_step_hyp_4934, hx'⟩
      have hx'U : x' ∈ (U : Set S) := by
        rw [hinj hx']
        exact hxU
      exact absurd hx'U h_step_hyp_4934
    · right
      show y ∈ (⇑ι.base '' (U : Set S))ᶜ
      exact hy
  · intro x hx
    have hx' : ι.base x ∈ (⇑ι.base '' ((U : Set S)ᶜ))ᶜ := hx
    by_contra hxU
    exact absurd (show ι.base x ∈ ⇑ι.base '' ((U : Set S)ᶜ) from ⟨x, hxU, rfl⟩) hx'
  · intro x hxU hmem
    have h_mem_hyp_2002 : ι.base x ∈ (⇑ι.base '' (U : Set S))ᶜ := hmem
    exact absurd (show ι.base x ∈ ⇑ι.base '' (U : Set S) from ⟨x, hxU, rfl⟩) h_mem_hyp_2002

theorem schemes_curves_dvd_of_ideal_scheme_lem_2 {Y Y₁ : Scheme.{u}} (f : Y₁ ⟶ Y)
    (Z : Y.IdealSheafData) (W : Y.Opens) :
    idealSchemeIdealDef_4 (idealIdealSchemeDef_24 f Z) (f ⁻¹ᵁ W)
      = idealIdealSchemeDef_24 (f ∣_ W) (idealSchemeIdealDef_4 Z W) := by
  show (Z.comap f).comap (Scheme.Opens.ι (f ⁻¹ᵁ W))
      = (Z.comap (Scheme.Opens.ι W)).comap (f ∣_ W)
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
    morphismRestrict_ι]

theorem schemes_curves_dvd_of_ideal_scheme_lem_4 {Y Y₁ : Scheme.{u}} [IsLocallyNoetherian Y₁]
    (f : Y₁ ⟶ Y) (Z D : Y.IdealSheafData) (W : Y.Opens) :
    idealSchemeIdealDef_4 (idealIdealSchemeDef_4 f Z D) (f ⁻¹ᵁ W)
      = idealIdealSchemeDef_4 (f ∣_ W) (idealSchemeIdealDef_4 Z W) (idealSchemeIdealDef_4 D W) := by
  have hcomp : Scheme.Opens.ι (f ⁻¹ᵁ W) ≫ f = (f ∣_ W) ≫ Scheme.Opens.ι W :=
    (morphismRestrict_ι f W).symm
  rw [schemes_curves_eq_of_ideal_scheme_lem_514 f Z D (f ⁻¹ᵁ W), hcomp,
    schemes_curves_eq_of_ideal_scheme_lem_238 W (f ∣_ W) Z D]

end SchemesCurvesNs936
