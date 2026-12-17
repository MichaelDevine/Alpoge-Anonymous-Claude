import Mathlib
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeSheafIdeal4
import Reductions.Scheme.SchemeSheafIdealEq7
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeEq3
import Reductions.Scheme.SchemeSheafIdeal13
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafList50
import Reductions.Scheme.SchemeSheaf2
import Reductions.Scheme.SchemeIUnionEq
import Reductions.Scheme.SchemeSheafRingHom20
import Reductions.Scheme.SchemeSheafRingHom2
import Reductions.Scheme.SchemeSheafListDefs7
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

private theorem of_scheme_lem_492 {A B : Scheme.{u}} (f : A ⟶ B)
    [AlgebraicGeometry.IsClosedImmersion f]
    (h : TopologicalSpace.NoetherianSpace ↥B) : TopologicalSpace.NoetherianSpace ↥A := by
  have := h
  exact (Scheme.Hom.isClosedEmbedding f).toIsEmbedding.toIsInducing.noetherianSpace

private theorem of_scheme_lem_38 {A B : Scheme.{u}} (f : A ⟶ B)
    [AlgebraicGeometry.IsOpenImmersion f]
    (h : TopologicalSpace.NoetherianSpace ↥B) : TopologicalSpace.NoetherianSpace ↥A := by
  have := h
  exact f.isOpenEmbedding.toIsEmbedding.toIsInducing.noetherianSpace

private theorem eq_of_scheme_lem_371 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    Set.range ⇑(f ≫ g).base = ⇑g.base '' Set.range ⇑f.base := by
  ext x
  simp [Set.range_comp]

private theorem of_scheme_sheaf_lem_53 {X X₁ : Scheme.{u}}
    (π : X₁ ⟶ X) (Z D : X.IdealSheafData) (h : TopologicalSpace.NoetherianSpace ↥X₁) :
    AlgebraicGeometry.QuasiCompact (schemeSheafComapDef_18 π Z D) := by
  have := of_scheme_lem_38 (Scheme.Opens.ι (schemeSheafComapDef_24 π Z D))
    (of_scheme_lem_492 (D.comap π).subschemeι h)
  infer_instance

private theorem eq_of_scheme_lem_56 {A B T : Scheme.{u}} (f : A ⟶ T) (g : B ⟶ T)
    (e : A ≅ B) (h : e.hom ≫ g = f) : Scheme.Hom.ker f = Scheme.Hom.ker g := by
  have : CategoryTheory.IsIso e.hom := ⟨⟨e.inv, e.hom_inv_id, e.inv_hom_id⟩⟩
  exact eq_of_scheme_lem_370 f g e.hom h

private theorem scheme_comap_eq_lem_3 {A X : Scheme.{u}} (a : A ⟶ X)
    (U : X.Opens) (V : A.Opens)
    (hle : ((a ⁻¹ᵁ U : A.Opens) : Set ↥A) ⊆ ((V : A.Opens) : Set ↥A))
    [AlgebraicGeometry.QuasiCompact a]
    [AlgebraicGeometry.QuasiCompact (Scheme.Opens.ι V ≫ a)] :
    (Scheme.Hom.ker (Scheme.Opens.ι V ≫ a)).comap (Scheme.Opens.ι U)
      = (Scheme.Hom.ker a).comap (Scheme.Opens.ι U) := by
  have h_step_10472 : ((Scheme.Opens.ι V ⁻¹ᵁ (a ⁻¹ᵁ U) : (V.toScheme).Opens) :
        Set ↥(V.toScheme))
      = ⇑(Scheme.Opens.ι V).base ⁻¹' ((a ⁻¹ᵁ U : A.Opens) : Set ↥A) := rfl
  have h_step_47399 : Set.range ⇑(Scheme.Opens.ι V).base = ((V : A.Opens) : Set ↥A) :=
    Scheme.Opens.range_ι V
  have hrange : Set.range
        ⇑(Scheme.Opens.ι (Scheme.Opens.ι V ⁻¹ᵁ (a ⁻¹ᵁ U)) ≫ Scheme.Opens.ι V).base
      = Set.range ⇑(Scheme.Opens.ι (a ⁻¹ᵁ U)).base := by
    rw [eq_of_scheme_lem_371, Scheme.Opens.range_ι, Scheme.Opens.range_ι, h_step_10472,
      Set.image_preimage_eq_inter_range, h_step_47399, Set.inter_eq_self_of_subset_left hle]
  have hfac := IsOpenImmersion.isoOfRangeEq_hom_fac
      (Scheme.Opens.ι (Scheme.Opens.ι V ⁻¹ᵁ (a ⁻¹ᵁ U)) ≫ Scheme.Opens.ι V)
      (Scheme.Opens.ι (a ⁻¹ᵁ U)) hrange
  have h1 : ((Scheme.Opens.ι V ≫ a) ∣_ U) ≫ Scheme.Opens.ι U
      = Scheme.Opens.ι (Scheme.Opens.ι V ⁻¹ᵁ (a ⁻¹ᵁ U)) ≫ (Scheme.Opens.ι V ≫ a) :=
    morphismRestrict_ι (Scheme.Opens.ι V ≫ a) U
  have hcomm : (IsOpenImmersion.isoOfRangeEq
        (Scheme.Opens.ι (Scheme.Opens.ι V ⁻¹ᵁ (a ⁻¹ᵁ U)) ≫ Scheme.Opens.ι V)
        (Scheme.Opens.ι (a ⁻¹ᵁ U)) hrange).hom ≫ (a ∣_ U)
      = (Scheme.Opens.ι V ≫ a) ∣_ U := by
    refine (cancel_mono (Scheme.Opens.ι U)).mp ?_
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, hfac]
    exact (Category.assoc _ _ _).trans h1.symm
  rw [scheme_comap_eq_lem_5 (Scheme.Opens.ι V ≫ a) U,
    scheme_comap_eq_lem_5 a U]
  exact eq_of_scheme_lem_56 _ _ _ hcomm

private theorem eq_of_scheme_sheaf_lem_28 {X : Scheme.{u}} {J J' : X.IdealSheafData} (h : J = J')
    {T : Scheme.{u}} (f : T ⟶ X)
    (he : ∃ e : J'.subscheme ≅ T, e.hom ≫ f = J'.subschemeι) :
    ∃ e : J.subscheme ≅ T, e.hom ≫ f = J.subschemeι := by
  subst h
  exact he

private theorem aux_mem_lem_1196 {A B : Type u} [TopologicalSpace A]
    [TopologicalSpace B] (f : A → B) (hf : Topology.IsOpenEmbedding f)
    (aux_sym_446 : IsClosed (Set.range f)) {T : Set A} (hT : T ∈ irreducibleComponents A) :
    f '' T ∈ irreducibleComponents B := by
  have h_step_4537 : IsIrreducible T := hT.1
  have hmax : ∀ ⦃D : Set B⦄, IsIrreducible D → f '' T ≤ D → D ≤ f '' T := by
    intro D hD h_step_16537
    have h_step_21353 : D ⊆ Set.range f := by
      by_contra hcon
      obtain ⟨z, h_step_11302, hz⟩ := Set.not_subset.mp hcon
      obtain ⟨a0, ha0⟩ := h_step_4537.1
      have hw : (D ∩ Set.range f).Nonempty := ⟨f a0, h_step_16537 ⟨a0, ha0, rfl⟩, ⟨a0, rfl⟩⟩
      obtain ⟨y, -, hy1, hy2⟩ :=
        hD.2 (Set.range f) (Set.range f)ᶜ hf.isOpen_range aux_sym_446.isOpen_compl hw ⟨z, h_step_11302, hz⟩
      exact hy2 hy1
    have hpre : IsIrreducible (f ⁻¹' D) := by
      constructor
      · obtain ⟨b, hb⟩ := hD.1
        obtain ⟨a, rfl⟩ := h_step_21353 hb
        exact ⟨a, hb⟩
      · intro O₁ O₂ h_step_26234 h_step_28282 h₁ h₂
        obtain ⟨x₁, h_step_44510, h_step_34782⟩ := h₁
        obtain ⟨x₂, h_step_29122, h_step_37674⟩ := h₂
        obtain ⟨y, h_step_27721, hy1, hy2⟩ :=
          hD.2 (f '' O₁) (f '' O₂) (hf.isOpenMap _ h_step_26234) (hf.isOpenMap _ h_step_28282)
            ⟨f x₁, h_step_44510, ⟨x₁, h_step_34782, rfl⟩⟩ ⟨f x₂, h_step_29122, ⟨x₂, h_step_37674, rfl⟩⟩
        obtain ⟨a₁, ha₁, h_step_251⟩ := hy1
        obtain ⟨a₂, ha₂, h_step_46887⟩ := hy2
        refine ⟨a₂, ?_, ?_, ha₂⟩
        · show f a₂ ∈ D
          rw [h_step_46887]
          exact h_step_27721
        · have h_step_12015 : a₂ = a₁ := hf.injective (h_step_46887.trans h_step_251.symm)
          rw [h_step_12015]
          exact ha₁
    have h_step_24761 : T ≤ f ⁻¹' D := fun x hx => h_step_16537 ⟨x, hx, rfl⟩
    intro y hy
    obtain ⟨a, rfl⟩ := h_step_21353 hy
    exact ⟨a, hT.2 hpre h_step_24761 hy, rfl⟩
  exact ⟨h_step_4537.image f hf.continuous.continuousOn, hmax⟩

private def schemeDef_260 (A F G : Scheme.{u}) : (A ⨿ (F ⨿ G)) ⟶ ((A ⨿ G) ⨿ F) :=
  coprod.desc (coprod.inl ≫ coprod.inl) (coprod.desc coprod.inr (coprod.inr ≫ coprod.inl))

private def schemeDef_30 (A F G : Scheme.{u}) : ((A ⨿ G) ⨿ F) ⟶ (A ⨿ (F ⨿ G)) :=
  coprod.desc (coprod.desc coprod.inl (coprod.inr ≫ coprod.inr)) (coprod.inl ≫ coprod.inr)

private theorem of_scheme_lem_124 (A F G : Scheme.{u}) :
    CategoryTheory.IsIso (schemeDef_260 A F G) := by
  refine ⟨⟨schemeDef_30 A F G, ?_, ?_⟩⟩
  · refine coprod.hom_ext ?_ (coprod.hom_ext ?_ ?_) <;>
      simp only [schemeDef_260, schemeDef_30, Category.assoc, coprod.inl_desc,
        coprod.inr_desc, coprod.inl_desc_assoc, coprod.inr_desc_assoc, Category.comp_id]
  · refine coprod.hom_ext (coprod.hom_ext ?_ ?_) ?_ <;>
      simp only [schemeDef_260, schemeDef_30, Category.assoc, coprod.inl_desc,
        coprod.inr_desc, coprod.inl_desc_assoc, coprod.inr_desc_assoc, Category.comp_id]

private theorem of_scheme_sheaf_lem_104 {A B F G : Scheme.{u}} (a : A ⟶ B) (g : G ⟶ B)
    (K : B.IdealSheafData) (J : (B ⨿ F).IdealSheafData)
    (hinl : J.comap (coprod.inl : B ⟶ B ⨿ F) = K)
    (hinr : J.comap (coprod.inr : F ⟶ B ⨿ F) = ⊤)
    (h : AuxNs5124 (coprod.desc a g) K) :
    AuxNs5124 (coprod.desc (a ≫ (coprod.inl : B ⟶ B ⨿ F))
      (coprod.desc (coprod.inr : F ⟶ B ⨿ F) (g ≫ (coprod.inl : B ⟶ B ⨿ F)))) J := by
  have aux_sym_5060 : AuxNs5124 (coprod.map (coprod.desc a g) (𝟙 F)) J := by
    refine AuxNs5124.of_scheme_sheaf_lem ?_ ?_
    · rw [hinl]
      exact h
    · rw [hinr]
      exact sheaf_of_scheme_lem_7 _
  have := of_scheme_lem_124 A F G
  have hfac : schemeDef_260 A F G ≫ coprod.map (coprod.desc a g) (𝟙 F)
      = coprod.desc (a ≫ (coprod.inl : B ⟶ B ⨿ F))
        (coprod.desc (coprod.inr : F ⟶ B ⨿ F) (g ≫ (coprod.inl : B ⟶ B ⨿ F))) := by
    refine coprod.hom_ext ?_ (coprod.hom_ext ?_ ?_) <;>
      simp only [schemeDef_260, Category.assoc, coprod.inl_desc, coprod.inr_desc,
        coprod.inl_desc_assoc, coprod.inr_desc_assoc, coprod.inl_map, coprod.inr_map,
        Category.id_comp]
  exact of_scheme_sheaf_lem_48 _ _ (schemeDef_260 A F G) hfac _ aux_sym_5060

namespace AuxNs2614

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
  (S : AuxNs2614 k Y aux_sym_9633)

theorem aux_lem_19875 (i : ℕ) :
    S.schemeSheafDef_64 (i + 1) =
      schemeSheafDef_9 (S.aux_sym_771 i) (S.sheafDef_18 i) (S.schemeSheafDef_64 i) :=
  S.aux_lem_19058 i

theorem aux_eq_lem_14329 (j : ℕ) : S.auxDef_6486 j = (S.schemeSheafDef_64 j).subschemeι := rfl

theorem aux_lem_21143 (j : ℕ)
    (h : TopologicalSpace.NoetherianSpace ↥(S.aux_sym_217 j)) :
    TopologicalSpace.NoetherianSpace ↥(S.schemeDef_270 j) :=
  of_scheme_lem_492 (S.auxDef_6486 j) h

def auxDef_3318 (i : ℕ) (h : IsOpen (S.iUnionDef_7 i)) : (S.schemeDef_270 i).Opens :=
  ⟨S.iUnionDef_7 i, h⟩

theorem aux_lem_13284 (i : ℕ) (h : IsOpen (S.iUnionDef_7 i)) :
    ((S.auxDef_3318 i h : (S.schemeDef_270 i).Opens) : Set ↥(S.schemeDef_270 i)) =
      S.iUnionDef_7 i := rfl

theorem aux_iff_lem_1199 (i : ℕ) (h : IsOpen (S.iUnionDef_7 i)) (x : ↥(S.schemeDef_270 i)) :
    x ∈ S.auxDef_3318 i h ↔ x ∈ S.iUnionDef_7 i := Iff.rfl

theorem aux_subset_lem_91 (i : ℕ) :
    ⇑(S.auxDef_6486 i).base '' (S.iUnionDef_7 i) ⊆
      ((S.sheafDef_18 i).support : Set ↥(S.aux_sym_217 i)) := by
  rintro y ⟨x, hx, rfl⟩
  obtain ⟨C, hC, hxC⟩ := Set.mem_sUnion.mp hx
  exact ((S.aux_iff_lem_1941 i C).mp hC).2 (Set.mem_image_of_mem _ hxC)

theorem aux_subset_lem_62 (i : ℕ) (_hi : i < S.aux_sym_272)
    (hN : TopologicalSpace.NoetherianSpace ↥(S.schemeDef_270 i))
    (hN' : TopologicalSpace.NoetherianSpace ↥(S.aux_sym_217 (i + 1)))
    (hopen : IsOpen (S.iUnionDef_7 i)) :
    Set.range ⇑(S.auxDef_9120 i).base ⊆
      ((S.auxDef_12812 i : (S.schemeDef_270 i).Opens) : Set ↥(S.schemeDef_270 i)) := by
  have := hN
  have hqc : AlgebraicGeometry.QuasiCompact
      (schemeSheafComapDef_18 (S.aux_sym_771 i) (S.sheafDef_18 i) (S.schemeSheafDef_64 i)) :=
    of_scheme_sheaf_lem_53 _ _ _ hN'
  have h_step_16728 : Topology.IsClosedEmbedding ⇑(S.auxDef_6486 i).base :=
    Scheme.Hom.isClosedEmbedding (S.auxDef_6486 i)
  have h_step_41278 : ((S.auxDef_12812 i : (S.schemeDef_270 i).Opens) : Set ↥(S.schemeDef_270 i))
      = (S.iUnionDef_7 i)ᶜ := by
    rw [S.aux_lem_20183 i, S.aux_eq_lem_3259 i]
  have h_step_49452 : IsClosed (⇑(S.auxDef_6486 i).base ''
      ((S.auxDef_12812 i : (S.schemeDef_270 i).Opens) : Set ↥(S.schemeDef_270 i))) := by
    refine h_step_16728.isClosedMap _ ?_
    rw [h_step_41278]
    exact hopen.isClosed_compl
  have hsub : (((S.schemeSheafDef_64 i).support : Set ↥(S.aux_sym_217 i)) \
        ((S.sheafDef_18 i).support : Set ↥(S.aux_sym_217 i)))
      ⊆ ⇑(S.auxDef_6486 i).base ''
        ((S.auxDef_12812 i : (S.schemeDef_270 i).Opens) : Set ↥(S.schemeDef_270 i)) := by
    rintro w ⟨hw, hw'⟩
    have aux_sym_5848 : w ∈ Set.range ⇑(S.auxDef_6486 i).base := by
      rw [Scheme.IdealSheafData.range_subschemeι (S.schemeSheafDef_64 i)]
      exact hw
    obtain ⟨z, rfl⟩ := aux_sym_5848
    refine ⟨z, ?_, rfl⟩
    rw [h_step_41278]
    intro hz
    exact hw' (S.aux_subset_lem_91 i ⟨z, hz, rfl⟩)
  have aux_sym_446 : closure (⇑(S.aux_sym_771 i).base ⁻¹'
        (((S.schemeSheafDef_64 i).support : Set ↥(S.aux_sym_217 i)) \
          ((S.sheafDef_18 i).support : Set ↥(S.aux_sym_217 i))))
      ⊆ ⇑(S.aux_sym_771 i).base ⁻¹' (⇑(S.auxDef_6486 i).base ''
        ((S.auxDef_12812 i : (S.schemeDef_270 i).Opens) : Set ↥(S.schemeDef_270 i))) :=
    closure_minimal (Set.preimage_mono hsub)
      (h_step_49452.preimage (S.aux_sym_771 i).base.hom.continuous)
  rintro _ ⟨x, rfl⟩
  have h1 : ⇑(S.auxDef_6486 (i + 1)).base x ∈
      ((S.schemeSheafDef_64 (i + 1)).support : Set ↥(S.aux_sym_217 (i + 1))) := by
    rw [← Scheme.IdealSheafData.range_subschemeι (S.schemeSheafDef_64 (i + 1))]
    exact Set.mem_range_self x
  rw [S.aux_lem_19058 i, of_scheme_sheaf_lem_252] at h1
  have h2 := aux_sym_446 h1
  have he : ⇑(S.auxDef_6486 i).base (⇑(S.auxDef_9120 i).base x)
      = ⇑(S.aux_sym_771 i).base (⇑(S.auxDef_6486 (i + 1)).base x) := by
    have h := congrArg (fun m : S.schemeDef_270 (i + 1) ⟶ S.aux_sym_217 i => ⇑m.base x) (S.aux_eq_lem_12530 i)
    simpa using h
  have h3 : ⇑(S.auxDef_6486 i).base (⇑(S.auxDef_9120 i).base x) ∈
      ⇑(S.auxDef_6486 i).base ''
        ((S.auxDef_12812 i : (S.schemeDef_270 i).Opens) : Set ↥(S.schemeDef_270 i)) := by
    rw [he]
    exact h2
  obtain ⟨z, hz, hzeq⟩ := h3
  have h_step_45611 : z = ⇑(S.auxDef_9120 i).base x := h_step_16728.injective hzeq
  rw [← h_step_45611]
  exact hz

theorem scheme_eq_lem_53 (i : ℕ)
    [AlgebraicGeometry.IsReduced (S.schemeDef_270 i)]
    (hN : TopologicalSpace.NoetherianSpace ↥(S.schemeDef_270 i))
    (hopen : IsOpen (S.iUnionDef_7 i)) :
    ∃ e : S.schemeDef_137 i ≅ Scheme.Opens.toScheme (S.auxDef_3318 i hopen),
      e.hom ≫ Scheme.Opens.ι (S.auxDef_3318 i hopen) = S.auxDef_10336 i := by
  have := hN
  have hC : IsClosed ((S.auxDef_3318 i hopen : (S.schemeDef_270 i).Opens) :
      Set ↥(S.schemeDef_270 i)) := S.aux_lem_21719 i
  have h_step_21403 : S.schemeSheafDef_60 i
      = Scheme.IdealSheafData.vanishingIdeal
          (⟨((S.auxDef_3318 i hopen : (S.schemeDef_270 i).Opens) : Set ↥(S.schemeDef_270 i)), hC⟩ :
            TopologicalSpace.Closeds ↥(S.schemeDef_270 i)) := by
    rw [S.scheme_sheaf_eq_lem_20 i]
    congr 1
    exact TopologicalSpace.Closeds.ext (S.aux_eq_lem_3259 i)
  exact eq_of_scheme_sheaf_lem_28 h_step_21403 _
    (scheme_sheaf_exists_lem (S.auxDef_3318 i hopen) hC)

private theorem aux_lem_27200 (i : ℕ)
    [AlgebraicGeometry.IsReduced (S.schemeDef_270 i)]
    (hN : TopologicalSpace.NoetherianSpace ↥(S.schemeDef_270 i))
    (hopen : IsOpen (S.iUnionDef_7 i))
    (hf : Set.range ⇑(S.auxDef_9120 i).base ⊆ Set.range ⇑(S.auxDef_12812 i).ι.base)
    (h_step_2030 : AuxNs5124 (IsOpenImmersion.lift (S.auxDef_12812 i).ι (S.auxDef_9120 i) hf)
      ((S.sheafComapDef_4 i).comap (S.auxDef_12812 i).ι)) :
    AuxNs5124 (coprod.desc (S.auxDef_9120 i) (S.auxDef_10336 i)) (S.schemeSheafComapDef_16 i) := by
  have := hN
  have h_step_41278 : ((S.auxDef_12812 i : (S.schemeDef_270 i).Opens) : Set ↥(S.schemeDef_270 i))
      = (S.iUnionDef_7 i)ᶜ := by
    rw [S.aux_lem_20183 i, S.aux_eq_lem_3259 i]
  have h_step_5666 : ((S.auxDef_3318 i hopen : (S.schemeDef_270 i).Opens) : Set ↥(S.schemeDef_270 i))
      = S.iUnionDef_7 i := rfl
  have hcompl : IsCompl (S.auxDef_12812 i) (S.auxDef_3318 i hopen) := by
    constructor
    · rw [disjoint_iff]
      refine TopologicalSpace.Opens.ext ?_
      rw [TopologicalSpace.Opens.coe_inf, h_step_41278, h_step_5666, TopologicalSpace.Opens.coe_bot]
      exact Set.compl_inter_self _
    · rw [codisjoint_iff]
      refine TopologicalSpace.Opens.ext ?_
      rw [TopologicalSpace.Opens.coe_sup, h_step_41278, h_step_5666, TopologicalSpace.Opens.coe_top]
      exact Set.compl_union_self _
  obtain ⟨e', aux_sym_7719⟩ := S.scheme_eq_lem_53 i hN hopen
  have hg : Set.range ⇑(S.auxDef_10336 i).base ⊆ Set.range ⇑(S.auxDef_3318 i hopen).ι.base := by
    rw [← aux_sym_7719]
    rintro _ ⟨z, rfl⟩
    exact ⟨⇑e'.hom.base z, by simp⟩
  have h_step_17232 : IsOpenImmersion.lift (S.auxDef_3318 i hopen).ι (S.auxDef_10336 i) hg = e'.hom := by
    refine (cancel_mono (S.auxDef_3318 i hopen).ι).mp ?_
    rw [IsOpenImmersion.lift_fac, aux_sym_7719]
  have : CategoryTheory.IsIso
      (IsOpenImmersion.lift (S.auxDef_3318 i hopen).ι (S.auxDef_10336 i) hg) := by
    rw [h_step_17232]
    infer_instance
  have h_step_38269 : TopologicalSpace.NoetherianSpace ↥((S.auxDef_12812 i).toScheme) :=
    of_scheme_lem_38 (S.auxDef_12812 i).ι hN
  have h_step_48412 : TopologicalSpace.NoetherianSpace
      ↥(((S.sheafComapDef_4 i).comap (S.auxDef_12812 i).ι).subscheme) :=
    of_scheme_lem_492
      ((S.sheafComapDef_4 i).comap (S.auxDef_12812 i).ι).subschemeι h_step_38269
  have aux_sym_1386 : AlgebraicGeometry.QuasiCompact
      ((S.sheafComapDef_4 i).comap (S.auxDef_12812 i).ι).subschemeι := inferInstance
  have aux_sym_5010 : AlgebraicGeometry.QuasiCompact
      (((S.sheafComapDef_4 i).comap (S.auxDef_12812 i).ι).subschemeι ≫
        (S.auxDef_12812 i).ι) := inferInstance
  have h_step_4137 : (S.schemeSheafComapDef_16 i).comap (S.auxDef_12812 i).ι
      = (S.sheafComapDef_4 i).comap (S.auxDef_12812 i).ι := by
    rw [S.scheme_comap_lem i]
    exact comap_eq_of_scheme_sheaf_lem_60 _ _
  have h_step_820 : (S.schemeSheafComapDef_16 i).comap (S.auxDef_3318 i hopen).ι = ⊤ := by
    rw [S.scheme_comap_lem i]
    refine comap_eq_of_scheme_sheaf_lem_177 _ _ ?_
    intro x hx
    have hx' : ⇑(S.auxDef_3318 i hopen).ι.base x ∈
        ((Scheme.Hom.ker (((S.sheafComapDef_4 i).comap (S.auxDef_12812 i).ι).subschemeι ≫
          (S.auxDef_12812 i).ι)).support : Set ↥(S.schemeDef_270 i)) := hx
    rw [Scheme.Hom.support_ker (((S.sheafComapDef_4 i).comap (S.auxDef_12812 i).ι).subschemeι ≫
      (S.auxDef_12812 i).ι)] at hx'
    have h_step_11231 : Set.range ⇑((((S.sheafComapDef_4 i).comap (S.auxDef_12812 i).ι).subschemeι ≫
        (S.auxDef_12812 i).ι)).base
        ⊆ ((S.auxDef_12812 i : (S.schemeDef_270 i).Opens) : Set ↥(S.schemeDef_270 i)) := by
      rw [← Scheme.Opens.range_ι (S.auxDef_12812 i)]
      rintro _ ⟨z, rfl⟩
      exact ⟨⇑(((S.sheafComapDef_4 i).comap (S.auxDef_12812 i).ι).subschemeι).base z, by simp⟩
    have h_step_821 : IsClosed
        ((S.auxDef_12812 i : (S.schemeDef_270 i).Opens) : Set ↥(S.schemeDef_270 i)) := by
      rw [h_step_41278]
      exact hopen.isClosed_compl
    have hmem := closure_minimal h_step_11231 h_step_821 hx'
    rw [h_step_41278] at hmem
    refine hmem ?_
    have h0 : ⇑(S.auxDef_3318 i hopen).ι.base x ∈
        Set.range ⇑(S.auxDef_3318 i hopen).ι.base := Set.mem_range_self x
    rw [Scheme.Opens.range_ι] at h0
    exact h0
  have h_step_36207 : ∀ b : Bool, AlgebraicGeometry.IsOpenImmersion
      (Bool.rec (motive := fun b : Bool =>
          (cond b (S.auxDef_12812 i).toScheme (S.auxDef_3318 i hopen).toScheme) ⟶ S.schemeDef_270 i)
        (S.auxDef_3318 i hopen).ι (S.auxDef_12812 i).ι b) := by
    intro b
    cases b
    · exact inferInstanceAs
        (AlgebraicGeometry.IsOpenImmersion (S.auxDef_3318 i hopen).ι)
    · exact inferInstanceAs (AlgebraicGeometry.IsOpenImmersion (S.auxDef_12812 i).ι)
  refine AuxNs5124.of_scheme_sheaf_lem_261 _ _
    (fun b : Bool => cond b (S.auxDef_12812 i).toScheme (S.auxDef_3318 i hopen).toScheme)
    (Bool.rec (motive := fun b : Bool =>
        (cond b (S.auxDef_12812 i).toScheme (S.auxDef_3318 i hopen).toScheme) ⟶ S.schemeDef_270 i)
      (S.auxDef_3318 i hopen).ι (S.auxDef_12812 i).ι) ?_ ?_
  · intro x
    by_cases hx : x ∈ S.iUnionDef_7 i
    · refine ⟨false, ?_⟩
      show x ∈ Set.range ⇑(S.auxDef_3318 i hopen).ι.base
      rw [Scheme.Opens.range_ι]
      exact hx
    · refine ⟨true, ?_⟩
      show x ∈ Set.range ⇑(S.auxDef_12812 i).ι.base
      rw [Scheme.Opens.range_ι, h_step_41278]
      exact hx
  · intro b
    cases b
    · show AuxNs5124 (pullback.snd (coprod.desc (S.auxDef_9120 i) (S.auxDef_10336 i))
        (S.auxDef_3318 i hopen).ι) ((S.schemeSheafComapDef_16 i).comap (S.auxDef_3318 i hopen).ι)
      rw [h_step_820]
      obtain ⟨e, he1, _⟩ :=
        scheme_eq_lem_13 (S.auxDef_9120 i) (S.auxDef_10336 i) hcompl hf hg
      have : CategoryTheory.IsIso (pullback.snd (coprod.desc (S.auxDef_9120 i) (S.auxDef_10336 i))
          (S.auxDef_3318 i hopen).ι) := by
        rw [← he1]
        infer_instance
      exact AuxNs5124.sheaf_of_scheme_lem _
    · show AuxNs5124 (pullback.snd (coprod.desc (S.auxDef_9120 i) (S.auxDef_10336 i))
        (S.auxDef_12812 i).ι) ((S.schemeSheafComapDef_16 i).comap (S.auxDef_12812 i).ι)
      rw [h_step_4137]
      obtain ⟨e, he1, _⟩ :=
        scheme_eq_lem_29 (S.auxDef_9120 i) (S.auxDef_10336 i) hcompl hf hg
      exact of_scheme_sheaf_lem_48 _ _ e.hom he1 _ h_step_2030

theorem aux_lem_20554 [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j, j ≤ S.aux_sym_272 → AlgebraicGeometry.IsNoetherian (S.aux_sym_217 j))
    (j : ℕ) (hj : j ≤ S.aux_sym_272) :
    AlgebraicGeometry.IsReduced (S.schemeDef_270 j) := by
  revert hj
  induction j with
  | zero =>
    intro _
    have := S.fld_1424
    have hq : AlgebraicGeometry.QuasiCompact (S.emb ≫ S.aux_sym_5623.isoZero.inv) := inferInstance
    exact scheme_lem_2 (S.emb ≫ S.aux_sym_5623.isoZero.inv)
  | succ n ih =>
    intro hj
    have hn : n < S.aux_sym_272 := Nat.lt_of_succ_le hj
    have : AlgebraicGeometry.IsReduced (S.schemeSheafDef_64 n).subscheme := ih (le_of_lt hn)
    have h_step_46910 : TopologicalSpace.NoetherianSpace ↥(S.aux_sym_217 (n + 1)) := by
      have : AlgebraicGeometry.IsNoetherian (S.aux_sym_217 (n + 1)) := hN (n + 1) hj
      infer_instance
    have : AlgebraicGeometry.QuasiCompact
        (schemeSheafComapDef_18 (S.aux_sym_771 n) (S.sheafDef_18 n) (S.schemeSheafDef_64 n)) :=
      of_scheme_sheaf_lem_53 _ _ _ h_step_46910
    exact of_scheme_sheaf_lem_178 (S.aux_sym_771 n) (S.sheafDef_18 n)
      (S.schemeSheafDef_64 n) (S.aux_sym_5623.aux_lem_28122 n hn)

theorem aux_lem_33520 (i : ℕ)
    (h : AuxNs5124 (coprod.desc (S.auxDef_9120 i) (S.auxDef_10336 i)) (S.schemeSheafComapDef_16 i)) :
    AuxNs5124 (S.aux_sym_275 i) (S.aux_sym_4984 i) := by
  have aux_sym_1386 : AlgebraicGeometry.QuasiCompact (S.schemeSheafComapDef_16 i).subschemeι := inferInstance
  have aux_sym_5010 : AlgebraicGeometry.QuasiCompact ((S.schemeSheafComapDef_16 i).subschemeι ≫
      (coprod.inl : S.schemeDef_270 i ⟶ S.schemeDef_216 i)) := by
    have : AlgebraicGeometry.QuasiCompact
        (coprod.inl : S.schemeDef_270 i ⟶ S.schemeDef_216 i) := h_step_39281 _ _
    infer_instance
  have hinl : (S.aux_sym_4984 i).comap (coprod.inl : S.schemeDef_270 i ⟶ S.schemeDef_216 i)
      = S.schemeSheafComapDef_16 i := by
    rw [S.scheme_lem_67 i, comap_eq_of_scheme_lem_30,
      Scheme.IdealSheafData.ker_subschemeι]
  have hinr : (S.aux_sym_4984 i).comap (coprod.inr : S.schemeDef_44 i ⟶ S.schemeDef_216 i) = ⊤ := by
    rw [S.scheme_lem_67 i]
    exact comap_eq_of_scheme_lem_11 _
  exact of_scheme_sheaf_lem_104 (S.auxDef_9120 i) (S.auxDef_10336 i) (S.schemeSheafComapDef_16 i) (S.aux_sym_4984 i)
    hinl hinr h

private theorem scheme_comap_lem_2 (hres : AuxNs5746.{u})
    (i : ℕ)
    (hi : i < S.aux_sym_272) (h_step_27659 : AlgebraicGeometry.IsNoetherian (S.aux_sym_217 i))
    (h_step_35558 : TopologicalSpace.NoetherianSpace ↥(S.schemeDef_270 i))
    (hopen : IsOpen (S.iUnionDef_7 i))
    (hf : Set.range ⇑(S.auxDef_9120 i).base ⊆ Set.range ⇑(S.auxDef_12812 i).ι.base) :
    AuxNs5124 (IsOpenImmersion.lift (S.auxDef_12812 i).ι (S.auxDef_9120 i) hf)
      ((S.sheafComapDef_4 i).comap (S.auxDef_12812 i).ι) := by
  have := h_step_27659
  have := h_step_35558
  have h_step_41278 : ((S.auxDef_12812 i : (S.schemeDef_270 i).Opens) : Set ↥(S.schemeDef_270 i))
      = (S.iUnionDef_7 i)ᶜ := by
    rw [S.aux_lem_20183 i, S.aux_eq_lem_3259 i]
  have h_step_50342 : IsClosed ((S.auxDef_12812 i : (S.schemeDef_270 i).Opens) :
      Set ↥(S.schemeDef_270 i)) := by
    rw [h_step_41278]
    exact hopen.isClosed_compl
  have h_step_24198 : Set.range ⇑(S.auxDef_12812 i).ι.base
      = ((S.auxDef_12812 i : (S.schemeDef_270 i).Opens) : Set ↥(S.schemeDef_270 i)) :=
    Scheme.Opens.range_ι _
  have h_step_38448 : AlgebraicGeometry.IsClosedImmersion ((S.auxDef_12812 i).ι ≫ S.auxDef_6486 i) := by
    refine AlgebraicGeometry.IsClosedImmersion.of_isPreimmersion _ ?_
    have h_step_8237 : IsClosed (⇑(S.auxDef_6486 i).base ''
        ((S.auxDef_12812 i : (S.schemeDef_270 i).Opens) : Set ↥(S.schemeDef_270 i))) :=
      (Scheme.Hom.isClosedEmbedding (S.auxDef_6486 i)).isClosedMap _ h_step_50342
    have hr : Set.range ⇑((S.auxDef_12812 i).ι ≫ S.auxDef_6486 i).base
        = ⇑(S.auxDef_6486 i).base ''
          ((S.auxDef_12812 i : (S.schemeDef_270 i).Opens) : Set ↥(S.schemeDef_270 i)) := by
      rw [eq_of_scheme_lem_371, h_step_24198]
    have hfin : IsClosed (Set.range ⇑((S.auxDef_12812 i).ι ≫ S.auxDef_6486 i).base) := by
      rw [hr]
      exact h_step_8237
    exact hfin
  have h_step_8741 : ∀ T ∈ irreducibleComponents ↥((S.auxDef_12812 i).toScheme),
      ¬ (⇑((S.auxDef_12812 i).ι ≫ S.auxDef_6486 i).base '' T
        ⊆ ((S.sheafDef_18 i).support : Set ↥(S.aux_sym_217 i))) := by
    intro T hT hsub
    have h_step_27299 : ⇑(S.auxDef_12812 i).ι.base '' T
        ∈ irreducibleComponents ↥(S.schemeDef_270 i) := by
      refine aux_mem_lem_1196 _ (S.auxDef_12812 i).ι.isOpenEmbedding ?_ hT
      rw [h_step_24198]
      exact h_step_50342
    have h_step_5657 : ⇑((S.auxDef_12812 i).ι ≫ S.auxDef_6486 i).base '' T
        = ⇑(S.auxDef_6486 i).base '' (⇑(S.auxDef_12812 i).ι.base '' T) := by
      ext y
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨_, ⟨t, ht, rfl⟩, by simp⟩
      · rintro ⟨z, ⟨t, ht, rfl⟩, rfl⟩
        exact ⟨t, ht, by simp⟩
    rw [h_step_5657] at hsub
    have h_step_7482 : ⇑(S.auxDef_12812 i).ι.base '' T ∈ S.auxDef_7070 i := ⟨h_step_27299, hsub⟩
    obtain ⟨t, ht⟩ := hT.1.1
    have h1 : ⇑(S.auxDef_12812 i).ι.base t ∈ S.iUnionDef_7 i :=
      Set.subset_sUnion_of_mem h_step_7482 ⟨t, ht, rfl⟩
    have h2 : ⇑(S.auxDef_12812 i).ι.base t
        ∈ ((S.auxDef_12812 i : (S.schemeDef_270 i).Opens) : Set ↥(S.schemeDef_270 i)) := by
      rw [← h_step_24198]
      exact Set.mem_range_self t
    rw [h_step_41278] at h2
    exact h2 h1
  have h_step_37796 : AlgebraicGeometry.QuasiCompact (S.auxDef_6486 i) := inferInstance
  have h_step_12684 : AlgebraicGeometry.QuasiCompact ((S.auxDef_12812 i).ι ≫ S.auxDef_6486 i) := inferInstance
  have h_step_30176 : ((S.auxDef_6486 i ⁻¹ᵁ (S.sheafDef_18 i).support.compl :
        (S.schemeDef_270 i).Opens) : Set ↥(S.schemeDef_270 i))
      ⊆ ((S.auxDef_12812 i : (S.schemeDef_270 i).Opens) : Set ↥(S.schemeDef_270 i)) := by
    intro x hx
    have hx' : ⇑(S.auxDef_6486 i).base x
        ∉ ((S.sheafDef_18 i).support : Set ↥(S.aux_sym_217 i)) := hx
    rw [h_step_41278]
    intro hfr
    exact hx' (S.aux_subset_lem_91 i ⟨x, hfr, rfl⟩)
  have h_step_40524 := scheme_comap_eq_lem_3 (S.auxDef_6486 i) (S.sheafDef_18 i).support.compl
    (S.auxDef_12812 i) h_step_30176
  have h_step_15353 : Scheme.Hom.ker (S.auxDef_6486 i) = S.schemeSheafDef_64 i :=
    Scheme.IdealSheafData.ker_subschemeι (S.schemeSheafDef_64 i)
  have hST : schemeSheafDef_9 (S.aux_sym_771 i) (S.sheafDef_18 i)
      (Scheme.Hom.ker ((S.auxDef_12812 i).ι ≫ S.auxDef_6486 i)) = S.schemeSheafDef_64 (i + 1) := by
    rw [S.aux_lem_19058 i]
    refine eq_of_scheme_sheaf_lem_47 (S.aux_sym_771 i) (S.sheafDef_18 i) _ _ ?_
    rw [h_step_40524, h_step_15353]
  have h_step_48534 := hres (S.aux_sym_217 i) (S.aux_sym_217 (i + 1)) ((S.auxDef_12812 i).toScheme)
      ((S.auxDef_12812 i).ι ≫ S.auxDef_6486 i) (S.aux_sym_771 i) (S.sheafDef_18 i)
      (S.aux_sym_5623.aux_lem_28122 i hi) h_step_8741
  rw [hST] at h_step_48534
  obtain ⟨ψ, h_step_632, h_step_42353⟩ := h_step_48534
  have : Mono ((S.auxDef_12812 i).ι ≫ S.auxDef_6486 i) := inferInstance
  have hψ : ψ = IsOpenImmersion.lift (S.auxDef_12812 i).ι (S.auxDef_9120 i) hf := by
    refine (cancel_mono ((S.auxDef_12812 i).ι ≫ S.auxDef_6486 i)).mp ?_
    rw [h_step_632, ← Category.assoc, IsOpenImmersion.lift_fac]
    exact (S.aux_eq_lem_12530 i).symm
  rw [hψ] at h_step_42353
  rw [Scheme.IdealSheafData.comap_comp] at h_step_42353
  exact h_step_42353

end AuxNs2614

def schemeDef_146 (A : schemeSheafListDef_50.{u}) (h_step_13798 : schemeDef_284.{u})
    (h_step_52795 : sheafListDef_8.{u}) (aux_sym_4595 : auxDef_9415.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
    [AlgebraicGeometry.QuasiCompact aux_sym_9633] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (i : ℕ),
    i < (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).aux_sym_272 →
      IsOpen ((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).iUnionDef_7 i)

def schemeDef_29 (A : schemeSheafListDef_50.{u}) (h_step_13798 : schemeDef_284.{u})
    (h_step_52795 : sheafListDef_8.{u}) (aux_sym_4595 : auxDef_9415.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
    [AlgebraicGeometry.QuasiCompact aux_sym_9633] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (i : ℕ),
    i ≤ (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).aux_sym_272 →
      AlgebraicGeometry.IsNoetherian ((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).aux_sym_217 i)

theorem aux_lem_18625 (A : schemeSheafListDef_50.{u})
    (h_step_13798 : schemeDef_284.{u})
    (h_step_52795 : sheafListDef_8.{u}) (aux_sym_4595 : auxDef_9415.{u})
    (hiso : schemeDef_146 A h_step_13798 h_step_52795 aux_sym_4595)
    (h_step_16721 : schemeDef_29 A h_step_13798 h_step_52795 aux_sym_4595)
    (hres : AuxNs5746.{u}) :
    schemeDef_191 A h_step_13798 h_step_52795 aux_sym_4595 := by
  intro k _ _ Y aux_sym_9633 _ _ _ _
  set S := AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633 with h_step_38171
  intro i hi
  have hopen : IsOpen (S.iUnionDef_7 i) := hiso k Y aux_sym_9633 i hi
  have h_step_27659 : ∀ j, j ≤ S.aux_sym_272 → TopologicalSpace.NoetherianSpace ↥(S.aux_sym_217 j) := by
    intro j hj
    have : AlgebraicGeometry.IsNoetherian (S.aux_sym_217 j) := h_step_16721 k Y aux_sym_9633 j hj
    infer_instance
  have h_step_35558 : TopologicalSpace.NoetherianSpace ↥(S.schemeDef_270 i) :=
    S.aux_lem_21143 i (h_step_27659 i (le_of_lt hi))
  have h_step_21885 : AlgebraicGeometry.IsReduced (S.schemeDef_270 i) :=
    S.aux_lem_20554 (fun j hj => h_step_16721 k Y aux_sym_9633 j hj) i (le_of_lt hi)
  have hf : Set.range ⇑(S.auxDef_9120 i).base ⊆ Set.range ⇑(S.auxDef_12812 i).ι.base := by
    rw [Scheme.Opens.range_ι]
    exact S.aux_subset_lem_62 i hi h_step_35558 (h_step_27659 (i + 1) hi) hopen
  have h_step_2030 := S.scheme_comap_lem_2 hres i hi (h_step_16721 k Y aux_sym_9633 i (le_of_lt hi))
    h_step_35558 hopen hf
  rw [S.aux_eq_lem_7515 i]
  exact S.aux_lem_33520 i
    (AuxNs2614.aux_lem_27200 S i h_step_35558 hopen hf h_step_2030)

end AuxNs6572

end
