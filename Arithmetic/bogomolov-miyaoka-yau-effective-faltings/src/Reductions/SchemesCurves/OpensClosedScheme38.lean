import Mathlib

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Opens

theorem closed_prop_of_scheme_lem_38 {X : Scheme.{u}} (U : X.Opens)
    (hU : IsClosed (U : Set X)) : IsClosedImmersion U.ι :=
  IsClosedImmersion.of_isPreimmersion U.ι (by rw [U.range_ι]; exact hU)

end AlgebraicGeometry.Scheme.Opens

namespace SchemesCurvesNs936

private theorem ideal_scheme_eq_lem_70 {X : Scheme} [IsReduced X]
    (C : X.Opens) (Z : Closeds X) (IsConvexMeasureExistsPred82 : (Z : Set X) = (C : Set X)) :
    ∃ e : (Scheme.IdealSheafData.vanishingIdeal Z).subscheme ≅ C.toScheme,
      e.hom ≫ C.ι = (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι := by
  have h_closed_hyp_86 : IsClosed (C : Set X) := by rw [← IsConvexMeasureExistsPred82]; exact Z.2
  have : IsClosedImmersion C.ι :=
    IsClosedImmersion.of_isPreimmersion C.ι (by rw [C.range_ι]; exact h_closed_hyp_86)
  have h_supp_scheme_eq_hyp_2 : ((Scheme.Hom.ker C.ι).support : Set X) = (Z : Set X) := by
    rw [Scheme.Hom.support_ker, C.range_ι, h_closed_hyp_86.closure_eq]
    exact IsConvexMeasureExistsPred82.symm
  have h_supp_scheme_eq_hyp : (Scheme.Hom.ker C.ι).support = Z := TopologicalSpace.Closeds.ext h_supp_scheme_eq_hyp_2
  have h_mem_hyp_1406 : Scheme.IdealSheafData.vanishingIdeal Z = (Scheme.Hom.ker C.ι).radical := by
    rw [← h_supp_scheme_eq_hyp]
    exact Scheme.IdealSheafData.vanishingIdeal_support
  have hsupp : (Scheme.IdealSheafData.vanishingIdeal Z).support = Z := by
    rw [h_mem_hyp_1406, Scheme.IdealSheafData.support_radical]
    exact h_supp_scheme_eq_hyp
  have hrange :
      Set.range ⇑(Scheme.IdealSheafData.vanishingIdeal Z).subschemeι = (C : Set X) := by
    rw [Scheme.IdealSheafData.range_subschemeι, hsupp]
    exact IsConvexMeasureExistsPred82
  have hle : Scheme.Hom.ker C.ι ≤
      Scheme.Hom.ker (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι := by
    rw [Scheme.IdealSheafData.ker_subschemeι, h_mem_hyp_1406]
    exact Scheme.IdealSheafData.le_radical _
  let φ : (Scheme.IdealSheafData.vanishingIdeal Z).subscheme ⟶ C.toScheme :=
    IsClosedImmersion.lift C.ι (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι hle
  have hφ : φ ≫ C.ι = (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι :=
    IsClosedImmersion.lift_fac _ _ hle
  have h_step_hyp_22866 : ∀ x, ⇑C.ι (⇑φ x) =
      ⇑(Scheme.IdealSheafData.vanishingIdeal Z).subschemeι x := by
    intro x
    rw [← hφ]
    simp
  have hinj : Function.Injective ⇑C.ι := C.ι.isOpenEmbedding.injective
  have hsurj : Function.Surjective ⇑φ := by
    intro y
    have hy : ⇑C.ι y ∈ Set.range ⇑(Scheme.IdealSheafData.vanishingIdeal Z).subschemeι := by
      rw [hrange, ← C.range_ι]
      exact Set.mem_range_self y
    obtain ⟨x, hx⟩ := hy
    refine ⟨x, hinj ?_⟩
    rw [h_step_hyp_22866 x]
    exact hx
  have : IsPreimmersion (φ ≫ C.ι) := by rw [hφ]; infer_instance
  have : IsPreimmersion φ := IsPreimmersion.of_comp φ C.ι
  have : IsClosedImmersion φ :=
    IsClosedImmersion.of_isPreimmersion φ (by rw [hsurj.range_eq]; exact isClosed_univ)
  have det_exists_lem_30 : Scheme.Hom.ker φ = ⊥ := by
    rw [← Scheme.IdealSheafData.support_eq_top_iff]
    refine TopologicalSpace.Closeds.ext ?_
    rw [Scheme.Hom.support_ker, hsurj.range_eq, closure_univ]
    simp
  have : IsIso φ := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr det_exists_lem_30
  exact ⟨asIso φ, hφ⟩

theorem ideal_scheme_eq_of_closed_lem_2
    {X : Scheme} [IsReduced X] (C : X.Opens) (hC : IsClosed (C : Set X)) :
    ∃ e : (Scheme.IdealSheafData.vanishingIdeal
        (⟨(C : Set X), hC⟩ : TopologicalSpace.Closeds X)).subscheme ≅ C.toScheme,
      e.hom ≫ C.ι =
        (Scheme.IdealSheafData.vanishingIdeal
          (⟨(C : Set X), hC⟩ : TopologicalSpace.Closeds X)).subschemeι :=
  ideal_scheme_eq_lem_70 C _ rfl

def closedSchemeClosedDef {X : Scheme} (C : X.Opens) (hC : IsClosed (C : Set X)) : X.Opens :=
  ⟨(C : Set X)ᶜ, hC.isOpen_compl⟩

@[simp]
theorem schemes_curves_eq_of_closed_scheme_lem_28 {X : Scheme} (C : X.Opens) (hC : IsClosed (C : Set X)) :
    ((closedSchemeClosedDef C hC : X.Opens) : Set X) = (C : Set X)ᶜ := rfl

theorem schemes_curves_eq_of_closed_scheme_lem_12 {X : Scheme} (C : X.Opens) (hC : IsClosed (C : Set X)) :
    C ⊔ closedSchemeClosedDef C hC = ⊤ := by
  apply TopologicalSpace.Opens.ext
  rw [TopologicalSpace.Opens.coe_sup, schemes_curves_eq_of_closed_scheme_lem_28, TopologicalSpace.Opens.coe_top]
  exact Set.union_compl_self _

theorem schemes_curves_eq_of_closed_scheme_lem_14 {X : Scheme} (C : X.Opens) (hC : IsClosed (C : Set X)) :
    C ⊓ closedSchemeClosedDef C hC = ⊥ := by
  apply TopologicalSpace.Opens.ext
  rw [TopologicalSpace.Opens.coe_inf, schemes_curves_eq_of_closed_scheme_lem_28, TopologicalSpace.Opens.coe_bot]
  exact Set.inter_compl_self _

private theorem schemes_curves_eq_of_scheme_lem_624 {W Y : Scheme} (hW : IsEmpty ↥W) (f g : W ⟶ Y) : f = g := by
  have := hW
  exact Limits.IsInitial.hom_ext isInitialOfIsEmpty f g

private theorem schemes_curves_prop_of_disjoint_scheme_lem {X : Scheme} (C U : X.Opens)
    (h : Disjoint (C : Set X) (U : Set X)) :
    IsEmpty ↥(Limits.pullback C.ι U.ι) := by
  refine ⟨fun w => ?_⟩
  have h_diff_on_diff_eventually_hyp : ⇑(Limits.pullback.fst C.ι U.ι ≫ C.ι) w
      = ⇑(Limits.pullback.snd C.ι U.ι ≫ U.ι) w :=
    congrArg (fun m : (Limits.pullback C.ι U.ι ⟶ X) => ⇑m w) Limits.pullback.condition
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h_diff_on_diff_eventually_hyp
  have h1 : ⇑C.ι (⇑(Limits.pullback.fst C.ι U.ι) w) ∈ (C : Set X) := by
    rw [← C.range_ι]
    exact Set.mem_range_self _
  have h2 : ⇑U.ι (⇑(Limits.pullback.snd C.ι U.ι) w) ∈ (U : Set X) := by
    rw [← U.range_ι]
    exact Set.mem_range_self _
  rw [← h_diff_on_diff_eventually_hyp] at h2
  exact Set.disjoint_left.mp h h1 h2

private def IsSchemeAbsSchemeExistsPred {X : Scheme} (C U : X.Opens) : Bool → X.Opens
  | true => C
  | false => U

private theorem scheme_exists_lem_20 {X : Scheme} (C U : X.Opens) (hsup : C ⊔ U = ⊤) :
    ∀ x : ↥X, ∃ (b : Bool) (y : ↥(IsSchemeAbsSchemeExistsPred C U b).toScheme), ⇑(IsSchemeAbsSchemeExistsPred C U b).ι y = x := by
  intro x
  have h : ((C : Set X) ∪ (U : Set X)) = (Set.univ : Set X) := by
    have h0 : ((C ⊔ U : X.Opens) : Set X) = ((⊤ : X.Opens) : Set X) := by rw [hsup]
    rw [TopologicalSpace.Opens.coe_sup, TopologicalSpace.Opens.coe_top] at h0
    exact h0
  have hx : x ∈ (C : Set X) ∪ (U : Set X) := by rw [h]; trivial
  rcases hx with hx | hx
  · have hx' : x ∈ Set.range ⇑C.ι := by rw [C.range_ι]; exact hx
    obtain ⟨y, hy⟩ := hx'
    exact ⟨true, y, hy⟩
  · have hx' : x ∈ Set.range ⇑U.ι := by rw [U.range_ι]; exact hx
    obtain ⟨y, hy⟩ := hx'
    exact ⟨false, y, hy⟩

private noncomputable def schemeDef_14 {X : Scheme} (C U : X.Opens) (hsup : C ⊔ U = ⊤) :
    X.OpenCover :=
  Scheme.Cover.mkOfCovers Bool (fun b => (IsSchemeAbsSchemeExistsPred C U b).toScheme)
    (fun b => (IsSchemeAbsSchemeExistsPred C U b).ι) (scheme_exists_lem_20 C U hsup)

private noncomputable def absSchemeDef_4 {X : Scheme} (C U : X.Opens) :
    ∀ b : Bool, (IsSchemeAbsSchemeExistsPred C U b).toScheme ⟶ (C.toScheme ⨿ U.toScheme)
  | true => Limits.coprod.inl
  | false => Limits.coprod.inr

private theorem schemes_curves_eq_of_scheme_lem_288 {X : Scheme} (C U : X.Opens) (hinf : C ⊓ U = ⊥) :
    ∀ b b' : Bool,
      Limits.pullback.fst (IsSchemeAbsSchemeExistsPred C U b).ι (IsSchemeAbsSchemeExistsPred C U b').ι ≫ absSchemeDef_4 C U b
        = Limits.pullback.snd (IsSchemeAbsSchemeExistsPred C U b).ι (IsSchemeAbsSchemeExistsPred C U b').ι ≫ absSchemeDef_4 C U b' := by
  have h0 : ((C ⊓ U : X.Opens) : Set X) = ((⊥ : X.Opens) : Set X) := by rw [hinf]
  rw [TopologicalSpace.Opens.coe_inf, TopologicalSpace.Opens.coe_bot] at h0
  have hdisj : Disjoint (C : Set X) (U : Set X) := Set.disjoint_iff_inter_eq_empty.mpr h0
  intro b b'
  cases b <;> cases b'
  · show Limits.pullback.fst U.ι U.ι ≫ (Limits.coprod.inr : U.toScheme ⟶ _)
      = Limits.pullback.snd U.ι U.ι ≫ (Limits.coprod.inr : U.toScheme ⟶ _)
    have h : Limits.pullback.fst U.ι U.ι = Limits.pullback.snd U.ι U.ι :=
      (cancel_mono U.ι).mp Limits.pullback.condition
    rw [h]
  · show Limits.pullback.fst U.ι C.ι ≫ (Limits.coprod.inr : U.toScheme ⟶ _)
      = Limits.pullback.snd U.ι C.ι ≫ (Limits.coprod.inl : C.toScheme ⟶ _)
    exact schemes_curves_eq_of_scheme_lem_624 (schemes_curves_prop_of_disjoint_scheme_lem U C hdisj.symm) _ _
  · show Limits.pullback.fst C.ι U.ι ≫ (Limits.coprod.inl : C.toScheme ⟶ _)
      = Limits.pullback.snd C.ι U.ι ≫ (Limits.coprod.inr : U.toScheme ⟶ _)
    exact schemes_curves_eq_of_scheme_lem_624 (schemes_curves_prop_of_disjoint_scheme_lem C U hdisj) _ _
  · show Limits.pullback.fst C.ι C.ι ≫ (Limits.coprod.inl : C.toScheme ⟶ _)
      = Limits.pullback.snd C.ι C.ι ≫ (Limits.coprod.inl : C.toScheme ⟶ _)
    have h : Limits.pullback.fst C.ι C.ι = Limits.pullback.snd C.ι C.ι :=
      (cancel_mono C.ι).mp Limits.pullback.condition
    rw [h]

private noncomputable def schemeSchemeDef_10 {X : Scheme} (C U : X.Opens) (hsup : C ⊔ U = ⊤)
    (hinf : C ⊓ U = ⊥) : X ⟶ (C.toScheme ⨿ U.toScheme) :=
  (schemeDef_14 C U hsup).glueMorphisms (absSchemeDef_4 C U) (schemes_curves_eq_of_scheme_lem_288 C U hinf)

theorem schemes_curves_prop_of_scheme_lem_96 {X : Scheme} (C U : X.Opens)
    (hsup : C ⊔ U = ⊤) (hinf : C ⊓ U = ⊥) :
    IsIso (Limits.coprod.desc C.ι U.ι) := by
  have hC : C.ι ≫ schemeSchemeDef_10 C U hsup hinf = Limits.coprod.inl :=
    (schemeDef_14 C U hsup).ι_glueMorphisms (absSchemeDef_4 C U) (schemes_curves_eq_of_scheme_lem_288 C U hinf) true
  have hU : U.ι ≫ schemeSchemeDef_10 C U hsup hinf = Limits.coprod.inr :=
    (schemeDef_14 C U hsup).ι_glueMorphisms (absSchemeDef_4 C U) (schemes_curves_eq_of_scheme_lem_288 C U hinf) false
  refine ⟨⟨schemeSchemeDef_10 C U hsup hinf, ?_, ?_⟩⟩
  · apply Limits.coprod.hom_ext
    · rw [← Category.assoc, Limits.coprod.inl_desc, hC, Category.comp_id]
    · rw [← Category.assoc, Limits.coprod.inr_desc, hU, Category.comp_id]
  · apply (schemeDef_14 C U hsup).hom_ext
    have h_eq_hyp_322 : ∀ b : Bool,
        (IsSchemeAbsSchemeExistsPred C U b).ι ≫ (schemeSchemeDef_10 C U hsup hinf ≫ Limits.coprod.desc C.ι U.ι)
          = (IsSchemeAbsSchemeExistsPred C U b).ι ≫ 𝟙 X := by
      intro b
      cases b
      · show U.ι ≫ (schemeSchemeDef_10 C U hsup hinf ≫ Limits.coprod.desc C.ι U.ι) = U.ι ≫ 𝟙 X
        rw [← Category.assoc, hU, Limits.coprod.inr_desc, Category.comp_id]
      · show C.ι ≫ (schemeSchemeDef_10 C U hsup hinf ≫ Limits.coprod.desc C.ι U.ι) = C.ι ≫ 𝟙 X
        rw [← Category.assoc, hC, Limits.coprod.inl_desc, Category.comp_id]
    exact h_eq_hyp_322

theorem schemes_curves_prop_of_closed_scheme_lem_38 {X : Scheme} (C : X.Opens) (hC : IsClosed (C : Set X)) :
    IsIso (Limits.coprod.desc C.ι (closedSchemeClosedDef C hC).ι) :=
  schemes_curves_prop_of_scheme_lem_96 C (closedSchemeClosedDef C hC) (schemes_curves_eq_of_closed_scheme_lem_12 C hC) (schemes_curves_eq_of_closed_scheme_lem_14 C hC)

theorem scheme_eq_lem_40 {X : Scheme} (C U : X.Opens)
    (hsup : C ⊔ U = ⊤) (hinf : C ⊓ U = ⊥) :
    ∃ e : (C.toScheme ⨿ U.toScheme) ≅ X, e.hom = Limits.coprod.desc C.ι U.ι :=
  ⟨@asIso _ _ _ _ _ (schemes_curves_prop_of_scheme_lem_96 C U hsup hinf), rfl⟩

theorem schemes_curves_prop_of_scheme_lem_374 {X : Scheme} (U V : X.Opens) (h : IsCompl U V) :
    IsIso (Limits.coprod.desc U.ι V.ι) :=
  schemes_curves_prop_of_scheme_lem_96 U V h.sup_eq_top h.inf_eq_bot

theorem scheme_eq_lem_282 {X : Scheme} (U V : X.Opens) (h : IsCompl U V) :
    ∃ e : (U.toScheme ⨿ V.toScheme) ≅ X, e.hom = Limits.coprod.desc U.ι V.ι :=
  scheme_eq_lem_40 U V h.sup_eq_top h.inf_eq_bot

theorem scheme_eq_lem_144 {X : Scheme} (U V : X.Opens) (h : IsCompl U V) :
    ∃ e : X ≅ (U.toScheme ⨿ V.toScheme),
      e.inv = Limits.coprod.desc U.ι V.ι ∧ U.ι ≫ e.hom = Limits.coprod.inl ∧
        V.ι ≫ e.hom = Limits.coprod.inr := by
  obtain ⟨e, he⟩ := scheme_eq_lem_282 U V h
  refine ⟨e.symm, he, ?_, ?_⟩
  · rw [Iso.symm_hom, Iso.comp_inv_eq, he, Limits.coprod.inl_desc]
  · rw [Iso.symm_hom, Iso.comp_inv_eq, he, Limits.coprod.inr_desc]

end SchemesCurvesNs936
