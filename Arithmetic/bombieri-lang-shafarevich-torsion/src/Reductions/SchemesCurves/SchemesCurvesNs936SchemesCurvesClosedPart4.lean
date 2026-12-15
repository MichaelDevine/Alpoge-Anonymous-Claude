import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq42
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme84
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936ClosedSchemeStruct14
import Reductions.SchemesCurves.OpensClosedScheme38
import Reductions.SchemesCurves.OpensIndexedSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart25
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct58
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs374
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

private theorem schemes_curves_prop_of_closed_scheme_lem_78 {A B : Scheme.{u}} (f : A ⟶ B)
    [AlgebraicGeometry.IsClosedImmersion f]
    (h : TopologicalSpace.NoetherianSpace ↥B) : TopologicalSpace.NoetherianSpace ↥A := by
  have := h
  exact (Scheme.Hom.isClosedEmbedding f).toIsEmbedding.toIsInducing.noetherianSpace

private theorem schemes_curves_prop_of_scheme_lem_60 {A B : Scheme.{u}} (f : A ⟶ B)
    [AlgebraicGeometry.IsOpenImmersion f]
    (h : TopologicalSpace.NoetherianSpace ↥B) : TopologicalSpace.NoetherianSpace ↥A := by
  have := h
  exact f.isOpenEmbedding.toIsEmbedding.toIsInducing.noetherianSpace

private theorem schemes_curves_eq_of_scheme_lem_816 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    Set.range ⇑(f ≫ g).base = ⇑g.base '' Set.range ⇑f.base := by
  ext x
  simp [Set.range_comp]

private theorem schemes_curves_prop_of_ideal_scheme_lem_108 {X X₁ : Scheme.{u}}
    (π : X₁ ⟶ X) (Z D : X.IdealSheafData) (h : TopologicalSpace.NoetherianSpace ↥X₁) :
    AlgebraicGeometry.QuasiCompact (schemeIdealSchemeDef_16 π Z D) := by
  have := schemes_curves_prop_of_scheme_lem_60 (Scheme.Opens.ι (idealSchemeDef_84 π Z D))
    (schemes_curves_prop_of_closed_scheme_lem_78 (D.comap π).subschemeι h)
  infer_instance

private theorem schemes_curves_eq_of_scheme_lem_106 {A B T : Scheme.{u}} (f : A ⟶ T) (g : B ⟶ T)
    (e : A ≅ B) (h : e.hom ≫ g = f) : Scheme.Hom.ker f = Scheme.Hom.ker g := by
  have : CategoryTheory.IsIso e.hom := ⟨⟨e.inv, e.hom_inv_id, e.inv_hom_id⟩⟩
  exact schemes_curves_eq_of_scheme_lem_814 f g e.hom h

private theorem scheme_eq_lem_114 {A X : Scheme.{u}} (a : A ⟶ X)
    (U : X.Opens) (V : A.Opens)
    (hle : ((a ⁻¹ᵁ U : A.Opens) : Set ↥A) ⊆ ((V : A.Opens) : Set ↥A))
    [AlgebraicGeometry.QuasiCompact a]
    [AlgebraicGeometry.QuasiCompact (Scheme.Opens.ι V ≫ a)] :
    (Scheme.Hom.ker (Scheme.Opens.ι V ≫ a)).comap (Scheme.Opens.ι U)
      = (Scheme.Hom.ker a).comap (Scheme.Opens.ι U) := by
  have h_scheme_hyp_8 : ((Scheme.Opens.ι V ⁻¹ᵁ (a ⁻¹ᵁ U) : (V.toScheme).Opens) :
        Set ↥(V.toScheme))
      = ⇑(Scheme.Opens.ι V).base ⁻¹' ((a ⁻¹ᵁ U : A.Opens) : Set ↥A) := rfl
  have h_step_hyp_53546 : Set.range ⇑(Scheme.Opens.ι V).base = ((V : A.Opens) : Set ↥A) :=
    Scheme.Opens.range_ι V
  have hrange : Set.range
        ⇑(Scheme.Opens.ι (Scheme.Opens.ι V ⁻¹ᵁ (a ⁻¹ᵁ U)) ≫ Scheme.Opens.ι V).base
      = Set.range ⇑(Scheme.Opens.ι (a ⁻¹ᵁ U)).base := by
    rw [schemes_curves_eq_of_scheme_lem_816, Scheme.Opens.range_ι, Scheme.Opens.range_ι, h_scheme_hyp_8,
      Set.image_preimage_eq_inter_range, h_step_hyp_53546, Set.inter_eq_self_of_subset_left hle]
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
  rw [scheme_dvd_lem (Scheme.Opens.ι V ≫ a) U,
    scheme_dvd_lem a U]
  exact schemes_curves_eq_of_scheme_lem_106 _ _ _ hcomm

private theorem schemes_curves_eq_of_ideal_scheme_lem_94 {X : Scheme.{u}} {J J' : X.IdealSheafData} (h : J = J')
    {T : Scheme.{u}} (f : T ⟶ X)
    (he : ∃ e : J'.subscheme ≅ T, e.hom ≫ f = J'.subschemeι) :
    ∃ e : J.subscheme ≅ T, e.hom ≫ f = J.subschemeι := by
  subst h
  exact he

private theorem schemes_curves_mem_lem_202 {A B : Type u} [TopologicalSpace A]
    [TopologicalSpace B] (f : A → B) (hf : Topology.IsOpenEmbedding f)
    (polynomial_rings_eq_lem_148 : IsClosed (Set.range f)) {T : Set A} (hT : T ∈ irreducibleComponents A) :
    f '' T ∈ irreducibleComponents B := by
  have h_irred_hyp_10 : IsIrreducible T := hT.1
  have hmax : ∀ ⦃D : Set B⦄, IsIrreducible D → f '' T ≤ D → D ≤ f '' T := by
    intro D hD h_step_hyp_18712
    have h_le_hyp_5952 : D ⊆ Set.range f := by
      by_contra hcon
      obtain ⟨z, h_step_hyp_12788, hz⟩ := Set.not_subset.mp hcon
      obtain ⟨a0, ha0⟩ := h_irred_hyp_10.1
      have hw : (D ∩ Set.range f).Nonempty := ⟨f a0, h_step_hyp_18712 ⟨a0, ha0, rfl⟩, ⟨a0, rfl⟩⟩
      obtain ⟨y, -, hy1, hy2⟩ :=
        hD.2 (Set.range f) (Set.range f)ᶜ hf.isOpen_range polynomial_rings_eq_lem_148.isOpen_compl hw ⟨z, h_step_hyp_12788, hz⟩
      exact hy2 hy1
    have hpre : IsIrreducible (f ⁻¹' D) := by
      constructor
      · obtain ⟨b, hb⟩ := hD.1
        obtain ⟨a, rfl⟩ := h_le_hyp_5952 hb
        exact ⟨a, hb⟩
      · intro O₁ O₂ h_step_hyp_29690 h_step_hyp_32062 h₁ h₂
        obtain ⟨x₁, h_step_hyp_50280, h_step_hyp_39360⟩ := h₁
        obtain ⟨x₂, h_step_hyp_33044, h_mem_hyp_2900⟩ := h₂
        obtain ⟨y, h_mem_hyp_2138, hy1, hy2⟩ :=
          hD.2 (f '' O₁) (f '' O₂) (hf.isOpenMap _ h_step_hyp_29690) (hf.isOpenMap _ h_step_hyp_32062)
            ⟨f x₁, h_step_hyp_50280, ⟨x₁, h_step_hyp_39360, rfl⟩⟩ ⟨f x₂, h_step_hyp_33044, ⟨x₂, h_mem_hyp_2900, rfl⟩⟩
        obtain ⟨a₁, ha₁, h_step_hyp_320⟩ := hy1
        obtain ⟨a₂, ha₂, h_step_hyp_52954⟩ := hy2
        refine ⟨a₂, ?_, ?_, ha₂⟩
        · show f a₂ ∈ D
          rw [h_step_hyp_52954]
          exact h_mem_hyp_2138
        · have h_zmod_eq_hyp_14 : a₂ = a₁ := hf.injective (h_step_hyp_52954.trans h_step_hyp_320.symm)
          rw [h_zmod_eq_hyp_14]
          exact ha₁
    have h_le_hyp_6890 : T ≤ f ⁻¹' D := fun x hx => h_step_hyp_18712 ⟨x, hx, rfl⟩
    intro y hy
    obtain ⟨a, rfl⟩ := h_le_hyp_5952 hy
    exact ⟨a, hT.2 hpre h_le_hyp_6890 hy, rfl⟩
  exact ⟨h_irred_hyp_10.image f hf.continuous.continuousOn, hmax⟩

private def schemeSchemeDef_56 (A F G : Scheme.{u}) : (A ⨿ (F ⨿ G)) ⟶ ((A ⨿ G) ⨿ F) :=
  coprod.desc (coprod.inl ≫ coprod.inl) (coprod.desc coprod.inr (coprod.inr ≫ coprod.inl))

private def schemeSchemeDef_2 (A F G : Scheme.{u}) : ((A ⨿ G) ⨿ F) ⟶ (A ⨿ (F ⨿ G)) :=
  coprod.desc (coprod.desc coprod.inl (coprod.inr ≫ coprod.inr)) (coprod.inl ≫ coprod.inr)

private theorem schemes_curves_prop_of_scheme_lem_196 (A F G : Scheme.{u}) :
    CategoryTheory.IsIso (schemeSchemeDef_56 A F G) := by
  refine ⟨⟨schemeSchemeDef_2 A F G, ?_, ?_⟩⟩
  · refine coprod.hom_ext ?_ (coprod.hom_ext ?_ ?_) <;>
      simp only [schemeSchemeDef_56, schemeSchemeDef_2, Category.assoc, coprod.inl_desc,
        coprod.inr_desc, coprod.inl_desc_assoc, coprod.inr_desc_assoc, Category.comp_id]
  · refine coprod.hom_ext (coprod.hom_ext ?_ ?_) ?_ <;>
      simp only [schemeSchemeDef_56, schemeSchemeDef_2, Category.assoc, coprod.inl_desc,
        coprod.inr_desc, coprod.inl_desc_assoc, coprod.inr_desc_assoc, Category.comp_id]

private theorem schemes_curves_prop_of_ideal_scheme_lem_206 {A B F G : Scheme.{u}} (a : A ⟶ B) (g : G ⟶ B)
    (K : B.IdealSheafData) (J : (B ⨿ F).IdealSheafData)
    (hinl : J.comap (coprod.inl : B ⟶ B ⨿ F) = K)
    (hinr : J.comap (coprod.inr : F ⟶ B ⨿ F) = ⊤)
    (h : SchemesCurvesNs742 (coprod.desc a g) K) :
    SchemesCurvesNs742 (coprod.desc (a ≫ (coprod.inl : B ⟶ B ⨿ F))
      (coprod.desc (coprod.inr : F ⟶ B ⨿ F) (g ≫ (coprod.inl : B ⟶ B ⨿ F)))) J := by
  have mvpoly_poly_coeff_eq_lem_106 : SchemesCurvesNs742 (coprod.map (coprod.desc a g) (𝟙 F)) J := by
    refine SchemesCurvesNs742.schemes_curves_prop_of_ideal_scheme_lem ?_ ?_
    · rw [hinl]
      exact h
    · rw [hinr]
      exact ideal_scheme_eq_lem_68 _
  have := schemes_curves_prop_of_scheme_lem_196 A F G
  have hfac : schemeSchemeDef_56 A F G ≫ coprod.map (coprod.desc a g) (𝟙 F)
      = coprod.desc (a ≫ (coprod.inl : B ⟶ B ⨿ F))
        (coprod.desc (coprod.inr : F ⟶ B ⨿ F) (g ≫ (coprod.inl : B ⟶ B ⨿ F))) := by
    refine coprod.hom_ext ?_ (coprod.hom_ext ?_ ?_) <;>
      simp only [schemeSchemeDef_56, Category.assoc, coprod.inl_desc, coprod.inr_desc,
        coprod.inl_desc_assoc, coprod.inr_desc_assoc, coprod.inl_map, coprod.inr_map,
        Category.id_comp]
  exact schemes_curves_prop_of_ideal_scheme_lem_88 _ _ (schemeSchemeDef_56 A F G) hfac _ mvpoly_poly_coeff_eq_lem_106

namespace SchemesCurvesNs374

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
  (S : SchemesCurvesNs374 k Y polynomial_rings_eq_lem_6492)

theorem schemes_curves_eq_lem_2458 (i : ℕ) :
    S.idealDef_222 (i + 1) =
      idealIdealSchemeDef_4 (S.idealDef_10 i) (S.idealDef_184 i) (S.idealDef_222 i) :=
  S.schemes_curves_eq_lem_2360 i

theorem schemes_curves_eq_lem_3502 (j : ℕ) : S.IsSchemesCurvesLePred14 j = (S.idealDef_222 j).subschemeι := rfl

theorem schemes_curves_prop_lem_1030 (j : ℕ)
    (h : TopologicalSpace.NoetherianSpace ↥(S.artinGaloisDef_40 j)) :
    TopologicalSpace.NoetherianSpace ↥(S.schemeDef_268 j) :=
  schemes_curves_prop_of_closed_scheme_lem_78 (S.IsSchemesCurvesLePred14 j) h

def schemesCurvesDef_212 (i : ℕ) (h : IsOpen (S.schemesCurvesDef_544 i)) : (S.schemeDef_268 i).Opens :=
  ⟨S.schemesCurvesDef_544 i, h⟩

theorem schemes_curves_eq_lem_1638 (i : ℕ) (h : IsOpen (S.schemesCurvesDef_544 i)) :
    ((S.schemesCurvesDef_212 i h : (S.schemeDef_268 i).Opens) : Set ↥(S.schemeDef_268 i)) =
      S.schemesCurvesDef_544 i := rfl

theorem schemes_curves_iff_lem_136 (i : ℕ) (h : IsOpen (S.schemesCurvesDef_544 i)) (x : ↥(S.schemeDef_268 i)) :
    x ∈ S.schemesCurvesDef_212 i h ↔ x ∈ S.schemesCurvesDef_544 i := Iff.rfl

theorem supp_subset_lem_36 (i : ℕ) :
    ⇑(S.IsSchemesCurvesLePred14 i).base '' (S.schemesCurvesDef_544 i) ⊆
      ((S.idealDef_184 i).support : Set ↥(S.artinGaloisDef_40 i)) := by
  rintro y ⟨x, hx, rfl⟩
  obtain ⟨C, hC, hxC⟩ := Set.mem_sUnion.mp hx
  exact ((S.supp_iff_lem_74 i C).mp hC).2 (Set.mem_image_of_mem _ hxC)

theorem schemes_curves_subset_lem_6 (i : ℕ) (_hi : i < S.mvpolyPolySuppDef)
    (hN : TopologicalSpace.NoetherianSpace ↥(S.schemeDef_268 i))
    (hN' : TopologicalSpace.NoetherianSpace ↥(S.artinGaloisDef_40 (i + 1)))
    (hopen : IsOpen (S.schemesCurvesDef_544 i)) :
    Set.range ⇑(S.schemesCurvesDef_570 i).base ⊆
      ((S.schemesCurvesDef_792 i : (S.schemeDef_268 i).Opens) : Set ↥(S.schemeDef_268 i)) := by
  have := hN
  have hqc : AlgebraicGeometry.QuasiCompact
      (schemeIdealSchemeDef_16 (S.idealDef_10 i) (S.idealDef_184 i) (S.idealDef_222 i)) :=
    schemes_curves_prop_of_ideal_scheme_lem_108 _ _ _ hN'
  have h_closed_hyp_48 : Topology.IsClosedEmbedding ⇑(S.IsSchemesCurvesLePred14 i).base :=
    Scheme.Hom.isClosedEmbedding (S.IsSchemesCurvesLePred14 i)
  have h_step_hyp_46714 : ((S.schemesCurvesDef_792 i : (S.schemeDef_268 i).Opens) : Set ↥(S.schemeDef_268 i))
      = (S.schemesCurvesDef_544 i)ᶜ := by
    rw [S.schemes_curves_eq_lem_2500 i, S.schemes_curves_eq_lem_754 i]
  have h_closed_hyp_118 : IsClosed (⇑(S.IsSchemesCurvesLePred14 i).base ''
      ((S.schemesCurvesDef_792 i : (S.schemeDef_268 i).Opens) : Set ↥(S.schemeDef_268 i))) := by
    refine h_closed_hyp_48.isClosedMap _ ?_
    rw [h_step_hyp_46714]
    exact hopen.isClosed_compl
  have hsub : (((S.idealDef_222 i).support : Set ↥(S.artinGaloisDef_40 i)) \
        ((S.idealDef_184 i).support : Set ↥(S.artinGaloisDef_40 i)))
      ⊆ ⇑(S.IsSchemesCurvesLePred14 i).base ''
        ((S.schemesCurvesDef_792 i : (S.schemeDef_268 i).Opens) : Set ↥(S.schemeDef_268 i)) := by
    rintro w ⟨hw, hw'⟩
    have core_arithmetic_exists_lem_718 : w ∈ Set.range ⇑(S.IsSchemesCurvesLePred14 i).base := by
      rw [Scheme.IdealSheafData.range_subschemeι (S.idealDef_222 i)]
      exact hw
    obtain ⟨z, rfl⟩ := core_arithmetic_exists_lem_718
    refine ⟨z, ?_, rfl⟩
    rw [h_step_hyp_46714]
    intro hz
    exact hw' (S.supp_subset_lem_36 i ⟨z, hz, rfl⟩)
  have polynomial_rings_eq_lem_148 : closure (⇑(S.idealDef_10 i).base ⁻¹'
        (((S.idealDef_222 i).support : Set ↥(S.artinGaloisDef_40 i)) \
          ((S.idealDef_184 i).support : Set ↥(S.artinGaloisDef_40 i))))
      ⊆ ⇑(S.idealDef_10 i).base ⁻¹' (⇑(S.IsSchemesCurvesLePred14 i).base ''
        ((S.schemesCurvesDef_792 i : (S.schemeDef_268 i).Opens) : Set ↥(S.schemeDef_268 i))) :=
    closure_minimal (Set.preimage_mono hsub)
      (h_closed_hyp_118.preimage (S.idealDef_10 i).base.hom.continuous)
  rintro _ ⟨x, rfl⟩
  have h1 : ⇑(S.IsSchemesCurvesLePred14 (i + 1)).base x ∈
      ((S.idealDef_222 (i + 1)).support : Set ↥(S.artinGaloisDef_40 (i + 1))) := by
    rw [← Scheme.IdealSheafData.range_subschemeι (S.idealDef_222 (i + 1))]
    exact Set.mem_range_self x
  rw [S.schemes_curves_eq_lem_2360 i, supp_eq_of_ideal_scheme_lem_36] at h1
  have h2 := polynomial_rings_eq_lem_148 h1
  have he : ⇑(S.IsSchemesCurvesLePred14 i).base (⇑(S.schemesCurvesDef_570 i).base x)
      = ⇑(S.idealDef_10 i).base (⇑(S.IsSchemesCurvesLePred14 (i + 1)).base x) := by
    have h := congrArg (fun m : S.schemeDef_268 (i + 1) ⟶ S.artinGaloisDef_40 i => ⇑m.base x) (S.schemes_curves_eq_lem_3074 i)
    simpa using h
  have h3 : ⇑(S.IsSchemesCurvesLePred14 i).base (⇑(S.schemesCurvesDef_570 i).base x) ∈
      ⇑(S.IsSchemesCurvesLePred14 i).base ''
        ((S.schemesCurvesDef_792 i : (S.schemeDef_268 i).Opens) : Set ↥(S.schemeDef_268 i)) := by
    rw [he]
    exact h2
  obtain ⟨z, hz, hzeq⟩ := h3
  have h_eq_hyp_7932 : z = ⇑(S.schemesCurvesDef_570 i).base x := h_closed_hyp_48.injective hzeq
  rw [← h_eq_hyp_7932]
  exact hz

theorem scheme_eq_lem_214 (i : ℕ)
    [AlgebraicGeometry.IsReduced (S.schemeDef_268 i)]
    (hN : TopologicalSpace.NoetherianSpace ↥(S.schemeDef_268 i))
    (hopen : IsOpen (S.schemesCurvesDef_544 i)) :
    ∃ e : S.schemeDef_120 i ≅ Scheme.Opens.toScheme (S.schemesCurvesDef_212 i hopen),
      e.hom ≫ Scheme.Opens.ι (S.schemesCurvesDef_212 i hopen) = S.schemesCurvesDef_642 i := by
  have := hN
  have hC : IsClosed ((S.schemesCurvesDef_212 i hopen : (S.schemeDef_268 i).Opens) :
      Set ↥(S.schemeDef_268 i)) := S.closed_prop_lem_30 i
  have h_step_hyp_24160 : S.idealSchemeDef_72 i
      = Scheme.IdealSheafData.vanishingIdeal
          (⟨((S.schemesCurvesDef_212 i hopen : (S.schemeDef_268 i).Opens) : Set ↥(S.schemeDef_268 i)), hC⟩ :
            TopologicalSpace.Closeds ↥(S.schemeDef_268 i)) := by
    rw [S.ideal_scheme_eq_lem_64 i]
    congr 1
    exact TopologicalSpace.Closeds.ext (S.schemes_curves_eq_lem_754 i)
  exact schemes_curves_eq_of_ideal_scheme_lem_94 h_step_hyp_24160 _
    (ideal_scheme_eq_of_closed_lem_2 (S.schemesCurvesDef_212 i hopen) hC)

private theorem schemes_curves_prop_lem_1352 (i : ℕ)
    [AlgebraicGeometry.IsReduced (S.schemeDef_268 i)]
    (hN : TopologicalSpace.NoetherianSpace ↥(S.schemeDef_268 i))
    (hopen : IsOpen (S.schemesCurvesDef_544 i))
    (hf : Set.range ⇑(S.schemesCurvesDef_570 i).base ⊆ Set.range ⇑(S.schemesCurvesDef_792 i).ι.base)
    (h_eq_hyp_322 : SchemesCurvesNs742 (IsOpenImmersion.lift (S.schemesCurvesDef_792 i).ι (S.schemesCurvesDef_570 i) hf)
      ((S.idealDef_92 i).comap (S.schemesCurvesDef_792 i).ι)) :
    SchemesCurvesNs742 (coprod.desc (S.schemesCurvesDef_570 i) (S.schemesCurvesDef_642 i)) (S.idealSchemeDef_58 i) := by
  have := hN
  have h_step_hyp_46714 : ((S.schemesCurvesDef_792 i : (S.schemeDef_268 i).Opens) : Set ↥(S.schemeDef_268 i))
      = (S.schemesCurvesDef_544 i)ᶜ := by
    rw [S.schemes_curves_eq_lem_2500 i, S.schemes_curves_eq_lem_754 i]
  have h_step_hyp_6488 : ((S.schemesCurvesDef_212 i hopen : (S.schemeDef_268 i).Opens) : Set ↥(S.schemeDef_268 i))
      = S.schemesCurvesDef_544 i := rfl
  have hcompl : IsCompl (S.schemesCurvesDef_792 i) (S.schemesCurvesDef_212 i hopen) := by
    constructor
    · rw [disjoint_iff]
      refine TopologicalSpace.Opens.ext ?_
      rw [TopologicalSpace.Opens.coe_inf, h_step_hyp_46714, h_step_hyp_6488, TopologicalSpace.Opens.coe_bot]
      exact Set.compl_inter_self _
    · rw [codisjoint_iff]
      refine TopologicalSpace.Opens.ext ?_
      rw [TopologicalSpace.Opens.coe_sup, h_step_hyp_46714, h_step_hyp_6488, TopologicalSpace.Opens.coe_top]
      exact Set.compl_union_self _
  obtain ⟨e', matrix_linear_eq_zero_lem_1192⟩ := S.scheme_eq_lem_214 i hN hopen
  have hg : Set.range ⇑(S.schemesCurvesDef_642 i).base ⊆ Set.range ⇑(S.schemesCurvesDef_212 i hopen).ι.base := by
    rw [← matrix_linear_eq_zero_lem_1192]
    rintro _ ⟨z, rfl⟩
    exact ⟨⇑e'.hom.base z, by simp⟩
  have h_step_hyp_19474 : IsOpenImmersion.lift (S.schemesCurvesDef_212 i hopen).ι (S.schemesCurvesDef_642 i) hg = e'.hom := by
    refine (cancel_mono (S.schemesCurvesDef_212 i hopen).ι).mp ?_
    rw [IsOpenImmersion.lift_fac, matrix_linear_eq_zero_lem_1192]
  have : CategoryTheory.IsIso
      (IsOpenImmersion.lift (S.schemesCurvesDef_212 i hopen).ι (S.schemesCurvesDef_642 i) hg) := by
    rw [h_step_hyp_19474]
    infer_instance
  have h_step_hyp_43338 : TopologicalSpace.NoetherianSpace ↥((S.schemesCurvesDef_792 i).toScheme) :=
    schemes_curves_prop_of_scheme_lem_60 (S.schemesCurvesDef_792 i).ι hN
  have h_step_hyp_54662 : TopologicalSpace.NoetherianSpace
      ↥(((S.idealDef_92 i).comap (S.schemesCurvesDef_792 i).ι).subscheme) :=
    schemes_curves_prop_of_closed_scheme_lem_78
      ((S.idealDef_92 i).comap (S.schemesCurvesDef_792 i).ι).subschemeι h_step_hyp_43338
  have polynomial_rings_eq_lem_774 : AlgebraicGeometry.QuasiCompact
      ((S.idealDef_92 i).comap (S.schemesCurvesDef_792 i).ι).subschemeι := inferInstance
  have norm_le_lem_540 : AlgebraicGeometry.QuasiCompact
      (((S.idealDef_92 i).comap (S.schemesCurvesDef_792 i).ι).subschemeι ≫
        (S.schemesCurvesDef_792 i).ι) := inferInstance
  have h_ideal_le_hyp_2 : (S.idealSchemeDef_58 i).comap (S.schemesCurvesDef_792 i).ι
      = (S.idealDef_92 i).comap (S.schemesCurvesDef_792 i).ι := by
    rw [S.scheme_eq_lem_4 i]
    exact schemes_curves_eq_of_ideal_scheme_lem_318 _ _
  have h_le_hyp_210 : (S.idealSchemeDef_58 i).comap (S.schemesCurvesDef_212 i hopen).ι = ⊤ := by
    rw [S.scheme_eq_lem_4 i]
    refine schemes_curves_eq_of_ideal_supp_lem_40 _ _ ?_
    intro x hx
    have hx' : ⇑(S.schemesCurvesDef_212 i hopen).ι.base x ∈
        ((Scheme.Hom.ker (((S.idealDef_92 i).comap (S.schemesCurvesDef_792 i).ι).subschemeι ≫
          (S.schemesCurvesDef_792 i).ι)).support : Set ↥(S.schemeDef_268 i)) := hx
    rw [Scheme.Hom.support_ker (((S.idealDef_92 i).comap (S.schemesCurvesDef_792 i).ι).subschemeι ≫
      (S.schemesCurvesDef_792 i).ι)] at hx'
    have h_step_hyp_12714 : Set.range ⇑((((S.idealDef_92 i).comap (S.schemesCurvesDef_792 i).ι).subschemeι ≫
        (S.schemesCurvesDef_792 i).ι)).base
        ⊆ ((S.schemesCurvesDef_792 i : (S.schemeDef_268 i).Opens) : Set ↥(S.schemeDef_268 i)) := by
      rw [← Scheme.Opens.range_ι (S.schemesCurvesDef_792 i)]
      rintro _ ⟨z, rfl⟩
      exact ⟨⇑(((S.idealDef_92 i).comap (S.schemesCurvesDef_792 i).ι).subschemeι).base z, by simp⟩
    have h_closed_hyp_2 : IsClosed
        ((S.schemesCurvesDef_792 i : (S.schemeDef_268 i).Opens) : Set ↥(S.schemeDef_268 i)) := by
      rw [h_step_hyp_46714]
      exact hopen.isClosed_compl
    have hmem := closure_minimal h_step_hyp_12714 h_closed_hyp_2 hx'
    rw [h_step_hyp_46714] at hmem
    refine hmem ?_
    have h0 : ⇑(S.schemesCurvesDef_212 i hopen).ι.base x ∈
        Set.range ⇑(S.schemesCurvesDef_212 i hopen).ι.base := Set.mem_range_self x
    rw [Scheme.Opens.range_ι] at h0
    exact h0
  have h_step_hyp_40996 : ∀ b : Bool, AlgebraicGeometry.IsOpenImmersion
      (Bool.rec (motive := fun b : Bool =>
          (cond b (S.schemesCurvesDef_792 i).toScheme (S.schemesCurvesDef_212 i hopen).toScheme) ⟶ S.schemeDef_268 i)
        (S.schemesCurvesDef_212 i hopen).ι (S.schemesCurvesDef_792 i).ι b) := by
    intro b
    cases b
    · exact inferInstanceAs
        (AlgebraicGeometry.IsOpenImmersion (S.schemesCurvesDef_212 i hopen).ι)
    · exact inferInstanceAs (AlgebraicGeometry.IsOpenImmersion (S.schemesCurvesDef_792 i).ι)
  refine SchemesCurvesNs742.schemes_curves_prop_of_ideal_scheme_lem_514 _ _
    (fun b : Bool => cond b (S.schemesCurvesDef_792 i).toScheme (S.schemesCurvesDef_212 i hopen).toScheme)
    (Bool.rec (motive := fun b : Bool =>
        (cond b (S.schemesCurvesDef_792 i).toScheme (S.schemesCurvesDef_212 i hopen).toScheme) ⟶ S.schemeDef_268 i)
      (S.schemesCurvesDef_212 i hopen).ι (S.schemesCurvesDef_792 i).ι) ?_ ?_
  · intro x
    by_cases hx : x ∈ S.schemesCurvesDef_544 i
    · refine ⟨false, ?_⟩
      show x ∈ Set.range ⇑(S.schemesCurvesDef_212 i hopen).ι.base
      rw [Scheme.Opens.range_ι]
      exact hx
    · refine ⟨true, ?_⟩
      show x ∈ Set.range ⇑(S.schemesCurvesDef_792 i).ι.base
      rw [Scheme.Opens.range_ι, h_step_hyp_46714]
      exact hx
  · intro b
    cases b
    · show SchemesCurvesNs742 (pullback.snd (coprod.desc (S.schemesCurvesDef_570 i) (S.schemesCurvesDef_642 i))
        (S.schemesCurvesDef_212 i hopen).ι) ((S.idealSchemeDef_58 i).comap (S.schemesCurvesDef_212 i hopen).ι)
      rw [h_le_hyp_210]
      obtain ⟨e, he1, _⟩ :=
        schemes_curves_eq_of_scheme_lem_232 (S.schemesCurvesDef_570 i) (S.schemesCurvesDef_642 i) hcompl hf hg
      have : CategoryTheory.IsIso (pullback.snd (coprod.desc (S.schemesCurvesDef_570 i) (S.schemesCurvesDef_642 i))
          (S.schemesCurvesDef_212 i hopen).ι) := by
        rw [← he1]
        infer_instance
      exact SchemesCurvesNs742.ideal_prop_of_scheme_lem _
    · show SchemesCurvesNs742 (pullback.snd (coprod.desc (S.schemesCurvesDef_570 i) (S.schemesCurvesDef_642 i))
        (S.schemesCurvesDef_792 i).ι) ((S.idealSchemeDef_58 i).comap (S.schemesCurvesDef_792 i).ι)
      rw [h_ideal_le_hyp_2]
      obtain ⟨e, he1, _⟩ :=
        schemes_curves_eq_of_scheme_lem_426 (S.schemesCurvesDef_570 i) (S.schemesCurvesDef_642 i) hcompl hf hg
      exact schemes_curves_prop_of_ideal_scheme_lem_88 _ _ e.hom he1 _ h_eq_hyp_322

theorem schemes_curves_prop_lem_1004 [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j, j ≤ S.mvpolyPolySuppDef → AlgebraicGeometry.IsNoetherian (S.artinGaloisDef_40 j))
    (j : ℕ) (hj : j ≤ S.mvpolyPolySuppDef) :
    AlgebraicGeometry.IsReduced (S.schemeDef_268 j) := by
  revert hj
  induction j with
  | zero =>
    intro _
    have := S.closed_fld_4
    have hq : AlgebraicGeometry.QuasiCompact (S.emb ≫ S.schemesCurvesDef_470.isoZero.inv) := inferInstance
    exact scheme_prop_lem (S.emb ≫ S.schemesCurvesDef_470.isoZero.inv)
  | succ n ih =>
    intro hj
    have hn : n < S.mvpolyPolySuppDef := Nat.lt_of_succ_le hj
    have : AlgebraicGeometry.IsReduced (S.idealDef_222 n).subscheme := ih (le_of_lt hn)
    have h_step_hyp_52980 : TopologicalSpace.NoetherianSpace ↥(S.artinGaloisDef_40 (n + 1)) := by
      have : AlgebraicGeometry.IsNoetherian (S.artinGaloisDef_40 (n + 1)) := hN (n + 1) hj
      infer_instance
    have : AlgebraicGeometry.QuasiCompact
        (schemeIdealSchemeDef_16 (S.idealDef_10 n) (S.idealDef_184 n) (S.idealDef_222 n)) :=
      schemes_curves_prop_of_ideal_scheme_lem_108 _ _ _ h_step_hyp_52980
    exact schemes_curves_prop_of_ideal_scheme_lem_354 (S.idealDef_10 n) (S.idealDef_184 n)
      (S.idealDef_222 n) (S.schemesCurvesDef_470.schemes_curves_prop_lem_1402 n hn)

theorem schemes_curves_prop_lem_1692 (i : ℕ)
    (h : SchemesCurvesNs742 (coprod.desc (S.schemesCurvesDef_570 i) (S.schemesCurvesDef_642 i)) (S.idealSchemeDef_58 i)) :
    SchemesCurvesNs742 (S.schemesCurvesDef_22 i) (S.idealSchemeDef_50 i) := by
  have polynomial_rings_eq_lem_774 : AlgebraicGeometry.QuasiCompact (S.idealSchemeDef_58 i).subschemeι := inferInstance
  have norm_le_lem_540 : AlgebraicGeometry.QuasiCompact ((S.idealSchemeDef_58 i).subschemeι ≫
      (coprod.inl : S.schemeDef_268 i ⟶ S.schemeDef_206 i)) := by
    have : AlgebraicGeometry.QuasiCompact
        (coprod.inl : S.schemeDef_268 i ⟶ S.schemeDef_206 i) := h_step_hyp_44476 _ _
    infer_instance
  have hinl : (S.idealSchemeDef_50 i).comap (coprod.inl : S.schemeDef_268 i ⟶ S.schemeDef_206 i)
      = S.idealSchemeDef_58 i := by
    rw [S.scheme_eq_lem_206 i, schemes_curves_eq_of_scheme_lem_694,
      Scheme.IdealSheafData.ker_subschemeι]
  have hinr : (S.idealSchemeDef_50 i).comap (coprod.inr : S.schemeDef_40 i ⟶ S.schemeDef_206 i) = ⊤ := by
    rw [S.scheme_eq_lem_206 i]
    exact schemes_curves_eq_of_scheme_lem_236 _
  exact schemes_curves_prop_of_ideal_scheme_lem_206 (S.schemesCurvesDef_570 i) (S.schemesCurvesDef_642 i) (S.idealSchemeDef_58 i) (S.idealSchemeDef_50 i)
    hinl hinr h

private theorem schemes_curves_prop_lem_222 (hres : SchemesCurvesNs810.{u})
    (i : ℕ)
    (hi : i < S.mvpolyPolySuppDef) (h_step_hyp_31354 : AlgebraicGeometry.IsNoetherian (S.artinGaloisDef_40 i))
    (h_mem_hyp_2742 : TopologicalSpace.NoetherianSpace ↥(S.schemeDef_268 i))
    (hopen : IsOpen (S.schemesCurvesDef_544 i))
    (hf : Set.range ⇑(S.schemesCurvesDef_570 i).base ⊆ Set.range ⇑(S.schemesCurvesDef_792 i).ι.base) :
    SchemesCurvesNs742 (IsOpenImmersion.lift (S.schemesCurvesDef_792 i).ι (S.schemesCurvesDef_570 i) hf)
      ((S.idealDef_92 i).comap (S.schemesCurvesDef_792 i).ι) := by
  have := h_step_hyp_31354
  have := h_mem_hyp_2742
  have h_step_hyp_46714 : ((S.schemesCurvesDef_792 i : (S.schemeDef_268 i).Opens) : Set ↥(S.schemeDef_268 i))
      = (S.schemesCurvesDef_544 i)ᶜ := by
    rw [S.schemes_curves_eq_lem_2500 i, S.schemes_curves_eq_lem_754 i]
  have h_closed_hyp_120 : IsClosed ((S.schemesCurvesDef_792 i : (S.schemeDef_268 i).Opens) :
      Set ↥(S.schemeDef_268 i)) := by
    rw [h_step_hyp_46714]
    exact hopen.isClosed_compl
  have h_step_hyp_27360 : Set.range ⇑(S.schemesCurvesDef_792 i).ι.base
      = ((S.schemesCurvesDef_792 i : (S.schemeDef_268 i).Opens) : Set ↥(S.schemeDef_268 i)) :=
    Scheme.Opens.range_ι _
  have h_mem_hyp_2968 : AlgebraicGeometry.IsClosedImmersion ((S.schemesCurvesDef_792 i).ι ≫ S.IsSchemesCurvesLePred14 i) := by
    refine AlgebraicGeometry.IsClosedImmersion.of_isPreimmersion _ ?_
    have h_closed_hyp_28 : IsClosed (⇑(S.IsSchemesCurvesLePred14 i).base ''
        ((S.schemesCurvesDef_792 i : (S.schemeDef_268 i).Opens) : Set ↥(S.schemeDef_268 i))) :=
      (Scheme.Hom.isClosedEmbedding (S.IsSchemesCurvesLePred14 i)).isClosedMap _ h_closed_hyp_120
    have hr : Set.range ⇑((S.schemesCurvesDef_792 i).ι ≫ S.IsSchemesCurvesLePred14 i).base
        = ⇑(S.IsSchemesCurvesLePred14 i).base ''
          ((S.schemesCurvesDef_792 i : (S.schemeDef_268 i).Opens) : Set ↥(S.schemeDef_268 i)) := by
      rw [schemes_curves_eq_of_scheme_lem_816, h_step_hyp_27360]
    have hfin : IsClosed (Set.range ⇑((S.schemesCurvesDef_792 i).ι ≫ S.IsSchemesCurvesLePred14 i).base) := by
      rw [hr]
      exact h_closed_hyp_28
    exact hfin
  have h_mem_hyp_718 : ∀ T ∈ irreducibleComponents ↥((S.schemesCurvesDef_792 i).toScheme),
      ¬ (⇑((S.schemesCurvesDef_792 i).ι ≫ S.IsSchemesCurvesLePred14 i).base '' T
        ⊆ ((S.idealDef_184 i).support : Set ↥(S.artinGaloisDef_40 i))) := by
    intro T hT hsub
    have h_poly_hyp_52 : ⇑(S.schemesCurvesDef_792 i).ι.base '' T
        ∈ irreducibleComponents ↥(S.schemeDef_268 i) := by
      refine schemes_curves_mem_lem_202 _ (S.schemesCurvesDef_792 i).ι.isOpenEmbedding ?_ hT
      rw [h_step_hyp_27360]
      exact h_closed_hyp_120
    have h_step_hyp_6472 : ⇑((S.schemesCurvesDef_792 i).ι ≫ S.IsSchemesCurvesLePred14 i).base '' T
        = ⇑(S.IsSchemesCurvesLePred14 i).base '' (⇑(S.schemesCurvesDef_792 i).ι.base '' T) := by
      ext y
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨_, ⟨t, ht, rfl⟩, by simp⟩
      · rintro ⟨z, ⟨t, ht, rfl⟩, rfl⟩
        exact ⟨t, ht, by simp⟩
    rw [h_step_hyp_6472] at hsub
    have h_step_hyp_8490 : ⇑(S.schemesCurvesDef_792 i).ι.base '' T ∈ S.IsSuppAbsIffPred2 i := ⟨h_poly_hyp_52, hsub⟩
    obtain ⟨t, ht⟩ := hT.1.1
    have h1 : ⇑(S.schemesCurvesDef_792 i).ι.base t ∈ S.schemesCurvesDef_544 i :=
      Set.subset_sUnion_of_mem h_step_hyp_8490 ⟨t, ht, rfl⟩
    have h2 : ⇑(S.schemesCurvesDef_792 i).ι.base t
        ∈ ((S.schemesCurvesDef_792 i : (S.schemeDef_268 i).Opens) : Set ↥(S.schemeDef_268 i)) := by
      rw [← h_step_hyp_27360]
      exact Set.mem_range_self t
    rw [h_step_hyp_46714] at h2
    exact h2 h1
  have h_step_hyp_42810 : AlgebraicGeometry.QuasiCompact (S.IsSchemesCurvesLePred14 i) := inferInstance
  have h_ne_zero_hyp_424 : AlgebraicGeometry.QuasiCompact ((S.schemesCurvesDef_792 i).ι ≫ S.IsSchemesCurvesLePred14 i) := inferInstance
  have h_eq_hyp_5208 : ((S.IsSchemesCurvesLePred14 i ⁻¹ᵁ (S.idealDef_184 i).support.compl :
        (S.schemeDef_268 i).Opens) : Set ↥(S.schemeDef_268 i))
      ⊆ ((S.schemesCurvesDef_792 i : (S.schemeDef_268 i).Opens) : Set ↥(S.schemeDef_268 i)) := by
    intro x hx
    have hx' : ⇑(S.IsSchemesCurvesLePred14 i).base x
        ∉ ((S.idealDef_184 i).support : Set ↥(S.artinGaloisDef_40 i)) := hx
    rw [h_step_hyp_46714]
    intro hfr
    exact hx' (S.supp_subset_lem_36 i ⟨x, hfr, rfl⟩)
  have h_supp_eq_hyp_50 := scheme_eq_lem_114 (S.IsSchemesCurvesLePred14 i) (S.idealDef_184 i).support.compl
    (S.schemesCurvesDef_792 i) h_eq_hyp_5208
  have h_scheme_hyp_14 : Scheme.Hom.ker (S.IsSchemesCurvesLePred14 i) = S.idealDef_222 i :=
    Scheme.IdealSheafData.ker_subschemeι (S.idealDef_222 i)
  have hST : idealIdealSchemeDef_4 (S.idealDef_10 i) (S.idealDef_184 i)
      (Scheme.Hom.ker ((S.schemesCurvesDef_792 i).ι ≫ S.IsSchemesCurvesLePred14 i)) = S.idealDef_222 (i + 1) := by
    rw [S.schemes_curves_eq_lem_2360 i]
    refine schemes_curves_eq_of_ideal_supp_lem_10 (S.idealDef_10 i) (S.idealDef_184 i) _ _ ?_
    rw [h_supp_eq_hyp_50, h_scheme_hyp_14]
  have h_scheme_eq_hyp_10 := hres (S.artinGaloisDef_40 i) (S.artinGaloisDef_40 (i + 1)) ((S.schemesCurvesDef_792 i).toScheme)
      ((S.schemesCurvesDef_792 i).ι ≫ S.IsSchemesCurvesLePred14 i) (S.idealDef_10 i) (S.idealDef_184 i)
      (S.schemesCurvesDef_470.schemes_curves_prop_lem_1402 i hi) h_mem_hyp_718
  rw [hST] at h_scheme_eq_hyp_10
  obtain ⟨ψ, h_step_hyp_762, h_step_hyp_47876⟩ := h_scheme_eq_hyp_10
  have : Mono ((S.schemesCurvesDef_792 i).ι ≫ S.IsSchemesCurvesLePred14 i) := inferInstance
  have hψ : ψ = IsOpenImmersion.lift (S.schemesCurvesDef_792 i).ι (S.schemesCurvesDef_570 i) hf := by
    refine (cancel_mono ((S.schemesCurvesDef_792 i).ι ≫ S.IsSchemesCurvesLePred14 i)).mp ?_
    rw [h_step_hyp_762, ← Category.assoc, IsOpenImmersion.lift_fac]
    exact (S.schemes_curves_eq_lem_3074 i).symm
  rw [hψ] at h_step_hyp_47876
  rw [Scheme.IdealSheafData.comap_comp] at h_step_hyp_47876
  exact h_step_hyp_47876

end SchemesCurvesNs374

def IsSchemesCurvesPropPred50 (A : IdealSchemeStruct58.{u}) (h_eq_hyp_2418 : ClosedSchemeStruct14.{u})
    (h_step_hyp_59650 : IdealStruct58.{u}) (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
    [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (i : ℕ),
    i < (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).mvpolyPolySuppDef →
      IsOpen ((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemesCurvesDef_544 i)

def IsSchemesCurvesPropPred8 (A : IdealSchemeStruct58.{u}) (h_eq_hyp_2418 : ClosedSchemeStruct14.{u})
    (h_step_hyp_59650 : IdealStruct58.{u}) (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
    [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (i : ℕ),
    i ≤ (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).mvpolyPolySuppDef →
      AlgebraicGeometry.IsNoetherian ((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).artinGaloisDef_40 i)

theorem schemes_curves_prop_lem_916 (A : IdealSchemeStruct58.{u})
    (h_eq_hyp_2418 : ClosedSchemeStruct14.{u})
    (h_step_hyp_59650 : IdealStruct58.{u}) (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u})
    (hiso : IsSchemesCurvesPropPred50 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560)
    (h_step_hyp_18930 : IsSchemesCurvesPropPred8 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560)
    (hres : SchemesCurvesNs810.{u}) :
    IsSchemesCurvesPropPred68 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 := by
  intro k _ _ Y polynomial_rings_eq_lem_6492 _ _ _ _
  set S := SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492 with h_step_hyp_43226
  intro i hi
  have hopen : IsOpen (S.schemesCurvesDef_544 i) := hiso k Y polynomial_rings_eq_lem_6492 i hi
  have h_step_hyp_31354 : ∀ j, j ≤ S.mvpolyPolySuppDef → TopologicalSpace.NoetherianSpace ↥(S.artinGaloisDef_40 j) := by
    intro j hj
    have : AlgebraicGeometry.IsNoetherian (S.artinGaloisDef_40 j) := h_step_hyp_18930 k Y polynomial_rings_eq_lem_6492 j hj
    infer_instance
  have h_mem_hyp_2742 : TopologicalSpace.NoetherianSpace ↥(S.schemeDef_268 i) :=
    S.schemes_curves_prop_lem_1030 i (h_step_hyp_31354 i (le_of_lt hi))
  have h_step_hyp_24732 : AlgebraicGeometry.IsReduced (S.schemeDef_268 i) :=
    S.schemes_curves_prop_lem_1004 (fun j hj => h_step_hyp_18930 k Y polynomial_rings_eq_lem_6492 j hj) i (le_of_lt hi)
  have hf : Set.range ⇑(S.schemesCurvesDef_570 i).base ⊆ Set.range ⇑(S.schemesCurvesDef_792 i).ι.base := by
    rw [Scheme.Opens.range_ι]
    exact S.schemes_curves_subset_lem_6 i hi h_mem_hyp_2742 (h_step_hyp_31354 (i + 1) hi) hopen
  have h_eq_hyp_322 := S.schemes_curves_prop_lem_222 hres i hi (h_step_hyp_18930 k Y polynomial_rings_eq_lem_6492 i (le_of_lt hi))
    h_mem_hyp_2742 hopen hf
  rw [S.schemes_curves_eq_lem_1852 i]
  exact S.schemes_curves_prop_lem_1692 i
    (SchemesCurvesNs374.schemes_curves_prop_lem_1352 S i h_mem_hyp_2742 hopen hf h_eq_hyp_322)

end SchemesCurvesNs936

end
