import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme84
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

def idealSuppSchemeDef_4 {Y : Scheme.{u}} (F T : Y.IdealSheafData) : (T.subscheme).Opens :=
  T.subschemeι ⁻¹ᵁ F.support.compl

theorem supp_eq_of_ideal_scheme_lem_18 {Y : Scheme.{u}} (F T : Y.IdealSheafData) :
    ((idealSuppSchemeDef_4 F T : (T.subscheme).Opens) : Set (T.subscheme)) =
      ⇑T.subschemeι.base ⁻¹' ((F.support.compl : Y.Opens) : Set Y) := rfl

def schemeIdealSchemeDef_6 {Y : Scheme.{u}} (F T : Y.IdealSheafData) :
    (idealSuppSchemeDef_4 F T).toScheme ⟶ Y :=
  Scheme.Opens.ι (idealSuppSchemeDef_4 F T) ≫ T.subschemeι

theorem scheme_eq_of_ideal_lem_14 {Y : Scheme.{u}} (F T : Y.IdealSheafData) :
    schemeIdealSchemeDef_6 F T = Scheme.Opens.ι (idealSuppSchemeDef_4 F T) ≫ T.subschemeι := rfl

def matrixLinearDef_12 {Y : Scheme.{u}} (F T : Y.IdealSheafData) : Y.IdealSheafData :=
  (schemeIdealSchemeDef_6 F T).ker

theorem schemes_curves_eq_of_ideal_scheme_lem_290 {Y : Scheme.{u}} (F T : Y.IdealSheafData) :
    matrixLinearDef_12 F T = (schemeIdealSchemeDef_6 F T).ker := rfl

theorem schemes_curves_eq_of_ideal_scheme_lem_998 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) :
    schemeIdealSchemeDef_16 π Z D = schemeIdealSchemeDef_6 (Z.comap π) (D.comap π) := rfl

theorem schemes_curves_eq_of_ideal_scheme_lem_40 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z D : X.IdealSheafData) :
    idealIdealSchemeDef_4 π Z D = matrixLinearDef_12 (Z.comap π) (D.comap π) := rfl

private theorem supp_eq_of_ideal_scheme_lem_16 {Y : Scheme.{u}} (F T : Y.IdealSheafData) :
    Set.range ⇑(schemeIdealSchemeDef_6 F T) = (T.support : Set ↥Y) \ (F.support : Set ↥Y) := by
  ext y
  constructor
  · rintro ⟨p, rfl⟩
    have hp : Scheme.Opens.ι (idealSuppSchemeDef_4 F T) p ∈
        ((idealSuppSchemeDef_4 F T : (T.subscheme).Opens) : Set ↥(T.subscheme)) := by
      rw [← Scheme.Opens.range_ι]
      exact Set.mem_range_self p
    rw [supp_eq_of_ideal_scheme_lem_18] at hp
    show T.subschemeι (Scheme.Opens.ι (idealSuppSchemeDef_4 F T) p) ∈
        (T.support : Set ↥Y) \ (F.support : Set ↥Y)
    refine ⟨?_, hp⟩
    rw [← Scheme.IdealSheafData.range_subschemeι]
    exact Set.mem_range_self _
  · rintro ⟨hy1, hy2⟩
    rw [← Scheme.IdealSheafData.range_subschemeι] at hy1
    obtain ⟨q, rfl⟩ := hy1
    have hq : q ∈ ((idealSuppSchemeDef_4 F T : (T.subscheme).Opens) : Set ↥(T.subscheme)) := by
      rw [supp_eq_of_ideal_scheme_lem_18]
      exact hy2
    rw [← Scheme.Opens.range_ι] at hq
    obtain ⟨p, hp⟩ := hq
    refine ⟨p, ?_⟩
    show T.subschemeι (Scheme.Opens.ι (idealSuppSchemeDef_4 F T) p) = T.subschemeι q
    rw [hp]

theorem schemes_curves_prop_of_ideal_scheme_lem_60 {Y : Scheme.{u}} (F T : Y.IdealSheafData)
    [QuasiCompact (schemeIdealSchemeDef_6 F T)] (V : Y.Opens) :
    QuasiCompact (schemeIdealSchemeDef_6 (idealSchemeIdealDef_4 F V) (idealSchemeIdealDef_4 T V)) := by
  constructor
  intro U hU hUc
  have hV := Scheme.Hom.isEmbedding (f := Scheme.Opens.ι V)
  have hg := Scheme.Hom.isEmbedding
    (f := Scheme.Opens.ι (idealSuppSchemeDef_4 F T) ≫ T.subschemeι)
  have hg' := Scheme.Hom.isEmbedding
    (f := Scheme.Opens.ι (idealSuppSchemeDef_4 (idealSchemeIdealDef_4 F V) (idealSchemeIdealDef_4 T V)) ≫
      (idealSchemeIdealDef_4 T V).subschemeι)
  have h_step_hyp_4568 : Set.range ⇑(schemeIdealSchemeDef_6 (idealSchemeIdealDef_4 F V) (idealSchemeIdealDef_4 T V))
      = ⇑(Scheme.Opens.ι V) ⁻¹' ((T.support : Set ↥Y) \ (F.support : Set ↥Y)) := by
    rw [supp_eq_of_ideal_scheme_lem_16, schemes_curves_eq_of_ideal_scheme_lem_962, schemes_curves_eq_of_ideal_scheme_lem_962, Set.preimage_sdiff]
    ext x
    simp only [Set.mem_sdiff, Set.mem_preimage, SetLike.mem_coe,
      Scheme.IdealSheafData.supp_mem_of_ideal_lem_30]
  have hUo : IsOpen (⇑(Scheme.Opens.ι V) '' U) := by
    obtain ⟨W, hW, hWU⟩ := hV.toIsInducing.isOpen_iff.mp hU
    rw [← hWU, Set.image_preimage_eq_inter_range, Scheme.Opens.range_ι]
    exact hW.inter V.isOpen
  have h_step_hyp_25466 : IsCompact (⇑(Scheme.Opens.ι V) '' U) := hUc.image hV.continuous
  have h_eq_hyp_1326 : IsCompact (⇑(schemeIdealSchemeDef_6 F T) ⁻¹' (⇑(Scheme.Opens.ι V) '' U)) :=
    QuasiCompact.isCompact_preimage _ hUo h_step_hyp_25466
  have h_step_hyp_6472 : IsCompact (⇑(schemeIdealSchemeDef_6 F T) ''
      (⇑(schemeIdealSchemeDef_6 F T) ⁻¹' (⇑(Scheme.Opens.ι V) '' U))) := h_eq_hyp_1326.image hg.continuous
  rw [Set.image_preimage_eq_inter_range, supp_eq_of_ideal_scheme_lem_16] at h_step_hyp_6472
  have h2 : IsCompact (⇑(Scheme.Opens.ι V) '' (U ∩ ⇑(Scheme.Opens.ι V) ⁻¹'
      ((T.support : Set ↥Y) \ (F.support : Set ↥Y)))) := by
    rw [Set.image_inter_preimage]
    exact h_step_hyp_6472
  have h3 := hV.toIsInducing.isCompact_iff.mpr h2
  have h_card_le_hyp_212 : IsCompact (⇑(schemeIdealSchemeDef_6 (idealSchemeIdealDef_4 F V) (idealSchemeIdealDef_4 T V)) ''
      (⇑(schemeIdealSchemeDef_6 (idealSchemeIdealDef_4 F V) (idealSchemeIdealDef_4 T V)) ⁻¹' U)) := by
    rw [Set.image_preimage_eq_inter_range, h_step_hyp_4568]
    exact h3
  exact hg'.toIsInducing.isCompact_iff.mpr h_card_le_hyp_212

private theorem compact_prop_of_scheme_lem_2 {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    {U : Y.Opens} (hU : IsAffineOpen U) {S : Set ↥Y} (hS : S ⊆ (U : Set ↥Y)) :
    IsCompact S := by
  have : IsNoetherianRing Γ(Y, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : NoetherianSpace ↥U := noetherianSpace_of_isAffineOpen U hU
  have h1 : IsCompact ((Subtype.val : ↥U → ↥Y) ⁻¹' S) := NoetherianSpace.isCompact _
  have h2 := h1.image continuous_subtype_val
  have hsub : S ⊆ Set.range (Subtype.val : ↥U → ↥Y) := fun x hx => ⟨⟨x, hS hx⟩, rfl⟩
  rwa [Set.image_preimage_eq_of_subset hsub] at h2

private theorem compact_mem_of_scheme_lem {Y : Scheme.{u}}
    [IsLocallyNoetherian Y] (y : ↥Y) :
    ∃ V : Set ↥Y, IsOpen V ∧ y ∈ V ∧ ∀ S ⊆ V, IsCompact S := by
  have h : (⨆ i : Y.affineOpens, (i : Y.Opens)) = ⊤ := iSup_affineOpens_eq_top Y
  have hy : y ∈ (⨆ i : Y.affineOpens, (i : Y.Opens)) := by
    rw [h]
    trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
  exact ⟨((i : Y.Opens) : Set ↥Y), (i : Y.Opens).isOpen, hi,
    fun S hS => compact_prop_of_scheme_lem_2 i.2 hS⟩

private theorem compact_prop_of_scheme_lem_4 {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    {K S : Set ↥Y} (hK : IsCompact K) (hS : S ⊆ K) : IsCompact S := by
  have key : ∀ y : ↥Y, ∃ V : Set ↥Y, IsOpen V ∧ y ∈ V ∧ ∀ S' ⊆ V, IsCompact S' :=
    fun y => compact_mem_of_scheme_lem y
  choose V hVopen h_step_hyp_35314 hVcomp using key
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover V hVopen
    (fun y _ => Set.mem_iUnion.2 ⟨y, h_step_hyp_35314 y⟩)
  have h_zmod_eq_hyp_14 : S = ⋃ y ∈ (t : Set ↥Y), (S ∩ V y) := by
    refine Set.Subset.antisymm (fun x hx => ?_) (fun x hx => ?_)
    · obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (ht (hS hx))
      exact Set.mem_iUnion₂.2 ⟨y, Finset.mem_coe.2 hy, hx, hxy⟩
    · obtain ⟨y, -, hx1, -⟩ := Set.mem_iUnion₂.1 hx
      exact hx1
  rw [h_zmod_eq_hyp_14]
  exact t.finite_toSet.isCompact_biUnion fun y _ => hVcomp y _ Set.inter_subset_right

theorem schemes_curves_prop_of_ideal_scheme_lem_10 {Y : Scheme.{u}}
    [IsLocallyNoetherian Y] (F T : Y.IdealSheafData) :
    QuasiCompact (schemeIdealSchemeDef_6 F T) := by
  constructor
  intro U _ hUc
  have hg := Scheme.Hom.isEmbedding
    (f := Scheme.Opens.ι (idealSuppSchemeDef_4 F T) ≫ T.subschemeι)
  have h_card_le_hyp_212 : IsCompact (⇑(schemeIdealSchemeDef_6 F T) '' (⇑(schemeIdealSchemeDef_6 F T) ⁻¹' U)) := by
    rw [Set.image_preimage_eq_inter_range, supp_eq_of_ideal_scheme_lem_16]
    exact compact_prop_of_scheme_lem_4 hUc Set.inter_subset_left
  exact hg.toIsInducing.isCompact_iff.mpr h_card_le_hyp_212

theorem schemes_curves_prop_of_ideal_scheme_lem_126 {Y : Scheme.{u}}
    [NoetherianSpace Y] (F T : Y.IdealSheafData) :
    QuasiCompact (schemeIdealSchemeDef_6 F T) := by
  have h_eq_hyp_2418 := Scheme.Hom.isEmbedding
    (f := Scheme.Opens.ι (idealSuppSchemeDef_4 F T) ≫ T.subschemeι)
  have : NoetherianSpace ((idealSuppSchemeDef_4 F T).toScheme) :=
    h_eq_hyp_2418.toIsInducing.noetherianSpace
  exact ⟨fun U _ _ => NoetherianSpace.isCompact _⟩

private theorem ideal_eq_lem_308 {R : CommRingCat.{u}} (I : Ideal R) :
    Ideal.comap (CommRingCat.Hom.hom (𝟙 R)) I = I := by
  ext x
  simp only [Ideal.mem_comap, CommRingCat.hom_id, RingHom.id_apply]

private theorem schemes_curves_eq_of_scheme_lem_706 {A : Scheme.{u}} {R : CommRingCat.{u}}
    {P Q : A.Opens} (e : P = Q) (φ : R ⟶ A.presheaf.obj (Opposite.op Q)) :
    RingHom.ker (CommRingCat.Hom.hom (φ ≫ A.presheaf.map (eqToHom e).op))
      = RingHom.ker φ.hom := by
  subst e
  simp

private theorem schemes_curves_dvd_of_scheme_lem_10 {A B : Scheme.{u}} (m : A ⟶ B) [QuasiCompact m]
    (V : B.Opens) : m.ker.comap V.ι = (m ∣_ V).ker := by
  have : QuasiCompact (m ∣_ V) := inferInstance
  apply Scheme.IdealSheafData.ext
  funext U
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, Scheme.Hom.ker_apply,
    Scheme.Hom.ker_apply, morphismRestrict_app]
  refine Eq.trans ?_ (schemes_curves_eq_of_scheme_lem_706 _ _).symm
  simp
  exact ideal_eq_lem_308 _

private theorem schemes_curves_prop_of_scheme_lem_240 {A C : Scheme.{u}} {f g : A ⟶ C} (h : f = g)
    (hf : QuasiCompact g) : QuasiCompact f := by
  subst h
  exact hf

private theorem schemes_curves_le_of_scheme_lem_36 {A B C : Scheme.{u}} (a : A ⟶ B) (m : B ⟶ C)
    [QuasiCompact m] [QuasiCompact (a ≫ m)] : m.ker ≤ (a ≫ m).ker := by
  rw [Scheme.IdealSheafData.le_def]
  intro U
  rw [Scheme.Hom.ker_apply, Scheme.Hom.ker_apply]
  intro x hx
  rw [RingHom.mem_ker] at hx
  have key : ((a ≫ m).app U.1).hom x = (a.app (m ⁻¹ᵁ U.1)).hom ((m.app U.1).hom x) :=
    congrArg (fun φ => (CommRingCat.Hom.hom φ) x) (Scheme.Hom.comp_app a m U.1)
  refine RingHom.mem_ker.mpr ?_
  rw [key, hx]
  exact map_zero _

private theorem schemes_curves_eq_of_scheme_lem_876 {A B C : Scheme.{u}} (u : A ⟶ C) (v : B ⟶ C)
    (hu : QuasiCompact u) (core_arithmetic_eq_lem_15176 : QuasiCompact v) (a : A ⟶ B) (b : B ⟶ A)
    (ha : a ≫ v = u) (hb : b ≫ u = v) : u.ker = v.ker := by
  have := hu
  have := core_arithmetic_eq_lem_15176
  have h1 : QuasiCompact (a ≫ v) := schemes_curves_prop_of_scheme_lem_240 ha hu
  have h2 : QuasiCompact (b ≫ u) := schemes_curves_prop_of_scheme_lem_240 hb core_arithmetic_eq_lem_15176
  refine le_antisymm ?_ ?_
  · rw [← hb]
    exact schemes_curves_le_of_scheme_lem_36 b u
  · rw [← ha]
    exact schemes_curves_le_of_scheme_lem_36 a v

private theorem schemes_curves_eq_of_scheme_lem_22 {A B : Scheme.{u}} {φ ψ : A ⟶ B} (h : φ = ψ) (x : ↥A) :
    φ x = ψ x := by rw [h]

private theorem supp_iff_of_ideal_scheme_lem_8 {Y : Scheme.{u}} (F T : Y.IdealSheafData)
    (z : ↥(T.subscheme)) :
    z ∈ ((idealSuppSchemeDef_4 F T : (T.subscheme).Opens) : Set ↥(T.subscheme))
      ↔ T.subschemeι z ∉ ((F.support : TopologicalSpace.Closeds ↥Y) : Set ↥Y) := by
  rw [supp_eq_of_ideal_scheme_lem_18]
  exact Iff.rfl

private theorem scheme_exists_of_ideal_lem_14 {Y : Scheme.{u}} (T : Y.IdealSheafData)
    (V : Y.Opens) :
    (∃ p : ((T.comap V.ι).subscheme) ⟶ (T.subschemeι ⁻¹ᵁ V).toScheme,
        p ≫ (T.subschemeι ∣_ V) = (T.comap V.ι).subschemeι) ∧
      (∃ q : (T.subschemeι ⁻¹ᵁ V).toScheme ⟶ ((T.comap V.ι).subscheme),
        q ≫ (T.comap V.ι).subschemeι = T.subschemeι ∣_ V) := by
  have : IsClosedImmersion (T.subschemeι ∣_ V) := inferInstance
  have det_exists_lem_30 : (T.subschemeι ∣_ V).ker = ((T.comap V.ι).subschemeι).ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι, ← schemes_curves_dvd_of_scheme_lem_10,
      Scheme.IdealSheafData.ker_subschemeι]
  refine ⟨⟨IsClosedImmersion.lift (T.subschemeι ∣_ V) ((T.comap V.ι).subschemeι) det_exists_lem_30.le,
      by simp⟩,
    ⟨IsClosedImmersion.lift ((T.comap V.ι).subschemeι) (T.subschemeι ∣_ V) det_exists_lem_30.ge, by simp⟩⟩

private theorem scheme_dvd_of_ideal_lem_2 {Y : Scheme.{u}}
    (F T : Y.IdealSheafData) (V : Y.Opens) :
    ∃ a : (idealSuppSchemeDef_4 (F.comap V.ι) (T.comap V.ι)).toScheme ⟶
        (schemeIdealSchemeDef_6 F T ⁻¹ᵁ V).toScheme,
      a ≫ (schemeIdealSchemeDef_6 F T ∣_ V) = schemeIdealSchemeDef_6 (F.comap V.ι) (T.comap V.ι) := by
  obtain ⟨⟨p, hp⟩, -⟩ := scheme_exists_of_ideal_lem_14 T V
  have h_step_hyp_60940 : (Scheme.Opens.ι (idealSuppSchemeDef_4 (F.comap V.ι) (T.comap V.ι)) ≫ p ≫
        Scheme.Opens.ι (T.subschemeι ⁻¹ᵁ V)) ≫ T.subschemeι
      = schemeIdealSchemeDef_6 (F.comap V.ι) (T.comap V.ι) ≫ V.ι := by
    rw [Category.assoc, Category.assoc, ← morphismRestrict_ι T.subschemeι V,
      ← Category.assoc p, hp, scheme_eq_of_ideal_lem_14 (F.comap V.ι) (T.comap V.ι), Category.assoc]
  have h_step_hyp_59664 : Set.range ⇑(Scheme.Opens.ι (idealSuppSchemeDef_4 (F.comap V.ι) (T.comap V.ι)) ≫ p ≫
        Scheme.Opens.ι (T.subschemeι ⁻¹ᵁ V))
      ⊆ Set.range ⇑(Scheme.Opens.ι (idealSuppSchemeDef_4 F T)) := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι, supp_iff_of_ideal_scheme_lem_8]
    have hx : Scheme.Opens.ι (idealSuppSchemeDef_4 (F.comap V.ι) (T.comap V.ι)) x
        ∈ ((idealSuppSchemeDef_4 (F.comap V.ι) (T.comap V.ι) :
            ((T.comap V.ι).subscheme).Opens) : Set ↥((T.comap V.ι).subscheme)) := by
      rw [← Scheme.Opens.range_ι]
      exact Set.mem_range_self _
    have key : T.subschemeι
          ((Scheme.Opens.ι (idealSuppSchemeDef_4 (F.comap V.ι) (T.comap V.ι)) ≫ p ≫
            Scheme.Opens.ι (T.subschemeι ⁻¹ᵁ V)) x)
        = V.ι (schemeIdealSchemeDef_6 (F.comap V.ι) (T.comap V.ι) x) := schemes_curves_eq_of_scheme_lem_22 h_step_hyp_60940 x
    rw [key]
    intro hcon
    refine (supp_iff_of_ideal_scheme_lem_8 (F.comap V.ι) (T.comap V.ι) _).mp hx ?_
    rw [SetLike.mem_coe, Scheme.IdealSheafData.supp_mem_of_ideal_lem_30]
    exact SetLike.mem_coe.mp hcon
  obtain ⟨c, hc⟩ : ∃ c : (idealSuppSchemeDef_4 (F.comap V.ι) (T.comap V.ι)).toScheme ⟶
      (idealSuppSchemeDef_4 F T).toScheme,
      c ≫ Scheme.Opens.ι (idealSuppSchemeDef_4 F T)
        = Scheme.Opens.ι (idealSuppSchemeDef_4 (F.comap V.ι) (T.comap V.ι)) ≫ p ≫
            Scheme.Opens.ι (T.subschemeι ⁻¹ᵁ V) :=
    ⟨IsOpenImmersion.lift (Scheme.Opens.ι (idealSuppSchemeDef_4 F T))
      (Scheme.Opens.ι (idealSuppSchemeDef_4 (F.comap V.ι) (T.comap V.ι)) ≫ p ≫
        Scheme.Opens.ι (T.subschemeι ⁻¹ᵁ V)) h_step_hyp_59664, by simp⟩
  have hc' : c ≫ schemeIdealSchemeDef_6 F T
      = schemeIdealSchemeDef_6 (F.comap V.ι) (T.comap V.ι) ≫ V.ι := by
    have h0 : (c ≫ Scheme.Opens.ι (idealSuppSchemeDef_4 F T)) ≫ T.subschemeι
        = schemeIdealSchemeDef_6 (F.comap V.ι) (T.comap V.ι) ≫ V.ι := by
      rw [hc]
      exact h_step_hyp_60940
    rw [scheme_eq_of_ideal_lem_14 F T, ← Category.assoc]
    exact h0
  have h_step_hyp_16662 : Set.range ⇑c
      ⊆ Set.range ⇑(Scheme.Opens.ι (schemeIdealSchemeDef_6 F T ⁻¹ᵁ V)) := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    show schemeIdealSchemeDef_6 F T (c x) ∈ ((V : Y.Opens) : Set ↥Y)
    have key : schemeIdealSchemeDef_6 F T (c x)
        = V.ι (schemeIdealSchemeDef_6 (F.comap V.ι) (T.comap V.ι) x) := schemes_curves_eq_of_scheme_lem_22 hc' x
    rw [key, ← Scheme.Opens.range_ι]
    exact Set.mem_range_self _
  obtain ⟨a, ha⟩ : ∃ a : (idealSuppSchemeDef_4 (F.comap V.ι) (T.comap V.ι)).toScheme ⟶
      (schemeIdealSchemeDef_6 F T ⁻¹ᵁ V).toScheme,
      a ≫ Scheme.Opens.ι (schemeIdealSchemeDef_6 F T ⁻¹ᵁ V) = c :=
    ⟨IsOpenImmersion.lift (Scheme.Opens.ι (schemeIdealSchemeDef_6 F T ⁻¹ᵁ V)) c h_step_hyp_16662, by simp⟩
  refine ⟨a, ?_⟩
  rw [← cancel_mono V.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, ha]
  exact hc'

private theorem scheme_dvd_of_ideal_lem_4 {Y : Scheme.{u}}
    (F T : Y.IdealSheafData) (V : Y.Opens) :
    ∃ b : (schemeIdealSchemeDef_6 F T ⁻¹ᵁ V).toScheme ⟶
        (idealSuppSchemeDef_4 (F.comap V.ι) (T.comap V.ι)).toScheme,
      b ≫ schemeIdealSchemeDef_6 (F.comap V.ι) (T.comap V.ι) = schemeIdealSchemeDef_6 F T ∣_ V := by
  obtain ⟨-, ⟨q, hq⟩⟩ := scheme_exists_of_ideal_lem_14 T V
  have h_step_hyp_22330 : Set.range ⇑(Scheme.Opens.ι (schemeIdealSchemeDef_6 F T ⁻¹ᵁ V) ≫
        Scheme.Opens.ι (idealSuppSchemeDef_4 F T))
      ⊆ Set.range ⇑(Scheme.Opens.ι (T.subschemeι ⁻¹ᵁ V)) := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    have hy : Scheme.Opens.ι (schemeIdealSchemeDef_6 F T ⁻¹ᵁ V) y
        ∈ ((schemeIdealSchemeDef_6 F T ⁻¹ᵁ V : ((idealSuppSchemeDef_4 F T).toScheme).Opens) :
            Set ↥((idealSuppSchemeDef_4 F T).toScheme)) := by
      rw [← Scheme.Opens.range_ι]
      exact Set.mem_range_self _
    exact hy
  obtain ⟨w, hw⟩ : ∃ w : (schemeIdealSchemeDef_6 F T ⁻¹ᵁ V).toScheme ⟶
      (T.subschemeι ⁻¹ᵁ V).toScheme,
      w ≫ Scheme.Opens.ι (T.subschemeι ⁻¹ᵁ V)
        = Scheme.Opens.ι (schemeIdealSchemeDef_6 F T ⁻¹ᵁ V) ≫
            Scheme.Opens.ι (idealSuppSchemeDef_4 F T) :=
    ⟨IsOpenImmersion.lift (Scheme.Opens.ι (T.subschemeι ⁻¹ᵁ V))
      (Scheme.Opens.ι (schemeIdealSchemeDef_6 F T ⁻¹ᵁ V) ≫
        Scheme.Opens.ι (idealSuppSchemeDef_4 F T)) h_step_hyp_22330, by simp⟩
  have h_step_hyp_11782 : Set.range ⇑(w ≫ q)
      ⊆ Set.range ⇑(Scheme.Opens.ι (idealSuppSchemeDef_4 (F.comap V.ι) (T.comap V.ι))) := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι, supp_iff_of_ideal_scheme_lem_8, SetLike.mem_coe,
      Scheme.IdealSheafData.supp_mem_of_ideal_lem_30]
    have hy : Scheme.Opens.ι (idealSuppSchemeDef_4 F T)
          (Scheme.Opens.ι (schemeIdealSchemeDef_6 F T ⁻¹ᵁ V) y)
        ∈ ((idealSuppSchemeDef_4 F T : (T.subscheme).Opens) : Set ↥(T.subscheme)) := by
      rw [← Scheme.Opens.range_ι]
      exact Set.mem_range_self _
    have key : V.ι ((T.comap V.ι).subschemeι ((w ≫ q) y))
        = T.subschemeι (Scheme.Opens.ι (idealSuppSchemeDef_4 F T)
            (Scheme.Opens.ι (schemeIdealSchemeDef_6 F T ⁻¹ᵁ V) y)) := by
      have e1 : (T.comap V.ι).subschemeι ((w ≫ q) y) = (T.subschemeι ∣_ V) (w y) :=
        schemes_curves_eq_of_scheme_lem_22 hq (w y)
      have e2 : V.ι ((T.subschemeι ∣_ V) (w y))
          = T.subschemeι (Scheme.Opens.ι (T.subschemeι ⁻¹ᵁ V) (w y)) :=
        schemes_curves_eq_of_scheme_lem_22 (morphismRestrict_ι T.subschemeι V) (w y)
      have matrix_linear_eq_lem_9940 : Scheme.Opens.ι (T.subschemeι ⁻¹ᵁ V) (w y)
          = Scheme.Opens.ι (idealSuppSchemeDef_4 F T)
              (Scheme.Opens.ι (schemeIdealSchemeDef_6 F T ⁻¹ᵁ V) y) :=
        schemes_curves_eq_of_scheme_lem_22 hw y
      rw [e1, e2, matrix_linear_eq_lem_9940]
    rw [key]
    exact (supp_iff_of_ideal_scheme_lem_8 F T _).mp hy
  obtain ⟨b, polynomial_rings_eq_lem_496⟩ : ∃ b : (schemeIdealSchemeDef_6 F T ⁻¹ᵁ V).toScheme ⟶
      (idealSuppSchemeDef_4 (F.comap V.ι) (T.comap V.ι)).toScheme,
      b ≫ Scheme.Opens.ι (idealSuppSchemeDef_4 (F.comap V.ι) (T.comap V.ι)) = w ≫ q :=
    ⟨IsOpenImmersion.lift (Scheme.Opens.ι (idealSuppSchemeDef_4 (F.comap V.ι) (T.comap V.ι)))
      (w ≫ q) h_step_hyp_11782, by simp⟩
  have hb' : (w ≫ q) ≫ ((T.comap V.ι).subschemeι ≫ V.ι)
      = Scheme.Opens.ι (schemeIdealSchemeDef_6 F T ⁻¹ᵁ V) ≫
          (Scheme.Opens.ι (idealSuppSchemeDef_4 F T) ≫ T.subschemeι) := by
    rw [Category.assoc, ← Category.assoc q, hq, morphismRestrict_ι, ← Category.assoc w, hw,
      Category.assoc]
  refine ⟨b, ?_⟩
  rw [← cancel_mono V.ι, scheme_eq_of_ideal_lem_14 (F.comap V.ι) (T.comap V.ι),
    ← Category.assoc b, polynomial_rings_eq_lem_496, Category.assoc, morphismRestrict_ι]
  exact hb'

theorem schemes_curves_eq_of_ideal_scheme_lem_450 {Y : Scheme.{u}} (F T : Y.IdealSheafData)
    [QuasiCompact (schemeIdealSchemeDef_6 F T)] (V : Y.Opens) :
    idealSchemeIdealDef_4 (matrixLinearDef_12 F T) V = matrixLinearDef_12 (idealSchemeIdealDef_4 F V) (idealSchemeIdealDef_4 T V) := by
  have h_eq_hyp_7172 := schemes_curves_prop_of_ideal_scheme_lem_60 F T V
  rw [schemes_curves_eq_of_ideal_scheme_lem_962, schemes_curves_eq_of_ideal_scheme_lem_290, schemes_curves_dvd_of_scheme_lem_10, schemes_curves_eq_of_ideal_scheme_lem_290]
  obtain ⟨a, ha⟩ := scheme_dvd_of_ideal_lem_2 F T V
  obtain ⟨b, hb⟩ := scheme_dvd_of_ideal_lem_4 F T V
  exact schemes_curves_eq_of_scheme_lem_876 _ _ inferInstance h_eq_hyp_7172 b a hb ha

private theorem ideal_iff_of_scheme_lem_6 {Y : Scheme.{u}} (V : Y.affineOpens)
    (t : Γ(Y, V.1)) {x : ↥Y} (hx : x ∈ V.1) :
    x ∈ Y.basicOpen t ↔ t ∉ (V.2.primeIdealOf ⟨x, hx⟩).asIdeal := by
  have h1 : V.2.fromSpec.base (V.2.primeIdealOf ⟨x, hx⟩) = x := V.2.fromSpec_primeIdealOf ⟨x, hx⟩
  have h2 : (V.2.primeIdealOf ⟨x, hx⟩) ∈ V.2.fromSpec ⁻¹ᵁ Y.basicOpen t ↔ x ∈ Y.basicOpen t := by
    constructor
    · intro h
      rw [← h1]
      exact h
    · intro h
      show V.2.fromSpec.base (V.2.primeIdealOf ⟨x, hx⟩) ∈ Y.basicOpen t
      rw [h1]
      exact h
  rw [← h2, V.2.fromSpec_preimage_basicOpen]
  exact PrimeSpectrum.mem_basicOpen t _

private theorem supp_eq_of_ideal_scheme_lem_22 {Y : Scheme.{u}} (F : Y.IdealSheafData)
    (V : Y.affineOpens) (t : Γ(Y, V.1)) (ht : F.ideal V = Ideal.span {t}) :
    F.support.compl ⊓ V.1 = Y.basicOpen t := by
  have key : ∀ (x : ↥Y), x ∈ V.1 → (x ∈ F.support ↔ x ∉ Y.basicOpen t) := by
    intro x hx
    rw [F.mem_support_iff_of_mem hx, ht, Scheme.zeroLocus_span, Scheme.mem_zeroLocus_iff]
    simp only [Set.mem_singleton_iff, forall_eq]
  refine le_antisymm (fun x hx => ?_) (le_inf (fun x hx => ?_) (Y.basicOpen_le t))
  · have hx1 : x ∈ F.support.compl := hx.1
    have hx2 : x ∈ V.1 := hx.2
    by_contra hb
    exact hx1 ((key x hx2).mpr hb)
  · exact fun hs => ((key x (Y.basicOpen_le t hx)).mp hs) hx

private theorem scheme_le_lem_8 {S : Scheme.{u}} (W V' : S.Opens) :
    Scheme.Opens.ι W ''ᵁ (Scheme.Opens.ι W ⁻¹ᵁ V') ≤ V' := by
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  exact inf_le_right

private theorem schemes_curves_iff_of_scheme_lem_8 {S : Scheme.{u}} {A B P : S.Opens} (e : A = B) (hA : A ≤ P)
    (hB : B ≤ P) (z : Γ(S, P)) :
    ((S.presheaf.map (homOfLE hA).op).hom z = 0) ↔
      ((S.presheaf.map (homOfLE hB).op).hom z = 0) := by
  subst e
  rfl

private theorem schemes_curves_eq_zero_of_scheme_lem_10 {S : Scheme.{u}} {P : S.Opens} (hP : IsAffineOpen P)
    (s y : Γ(S, P)) :
    (S.presheaf.map (homOfLE (S.basicOpen_le s)).op).hom y = 0 ↔ ∃ n : ℕ, s ^ n * y = 0 := by
  have := hP.isLocalization_basicOpen s
  have halg : ∀ z : Γ(S, P), algebraMap Γ(S, P) Γ(S, S.basicOpen s) z
      = (S.presheaf.map (homOfLE (S.basicOpen_le s)).op).hom z := fun _ => rfl
  rw [← halg y]
  constructor
  · intro hy
    have h0 : algebraMap Γ(S, P) Γ(S, S.basicOpen s) y
        = algebraMap Γ(S, P) Γ(S, S.basicOpen s) 0 := by
      rw [map_zero]
      exact hy
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers s)
      Γ(S, S.basicOpen s)).mp h0
    obtain ⟨n, hn⟩ := c.2
    refine ⟨n, ?_⟩
    rw [mul_zero] at hc
    rw [← hn] at hc
    exact hc
  · rintro ⟨n, hn⟩
    have hu : IsUnit (algebraMap Γ(S, P) Γ(S, S.basicOpen s) s) :=
      IsLocalization.map_units (M := Submonoid.powers s) Γ(S, S.basicOpen s)
        ⟨s, Submonoid.mem_powers s⟩
    have h2 := congrArg (algebraMap Γ(S, P) Γ(S, S.basicOpen s)) hn
    rw [map_mul, map_pow, map_zero] at h2
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := hu.pow n
    have h4 : (v : Γ(S, S.basicOpen s)) * algebraMap Γ(S, P) Γ(S, S.basicOpen s) y = 0 := by
      rw [core_arithmetic_eq_lem_15176]
      exact h2
    have h5 := congrArg
      (fun z => ((v⁻¹ : (Γ(S, S.basicOpen s))ˣ) : Γ(S, S.basicOpen s)) * z) h4
    simpa using h5

private theorem schemes_curves_eq_of_ideal_scheme_lem_864 {Y : Scheme.{u}} (T : Y.IdealSheafData) (U : Y.affineOpens) :
    RingHom.ker ((T.subschemeι.app U.1)).hom = T.ideal U := by
  have : QuasiCompact T.subschemeι := inferInstance
  rw [← Scheme.Hom.ker_apply, Scheme.IdealSheafData.ker_subschemeι]

theorem schemes_curves_mem_of_ideal_scheme_lem_36 {Y : Scheme.{u}} (F T : Y.IdealSheafData)
    [QuasiCompact (schemeIdealSchemeDef_6 F T)] (V : Y.affineOpens) (t : Γ(Y, V.1))
    (ht : F.ideal V = Ideal.span {t}) (f : Γ(Y, V.1)) :
    f ∈ (matrixLinearDef_12 F T).ideal V ↔ ∃ n : ℕ, t ^ n * f ∈ T.ideal V := by
  have h_step_hyp_63032 : IsAffineOpen (T.subschemeι ⁻¹ᵁ V.1) := V.2.preimage T.subschemeι
  have h_scheme_hyp_30 : Scheme.Opens.ι (idealSuppSchemeDef_4 F T) ''ᵁ
        (Scheme.Opens.ι (idealSuppSchemeDef_4 F T) ⁻¹ᵁ (T.subschemeι ⁻¹ᵁ V.1)) =
      T.subscheme.basicOpen ((T.subschemeι.app V.1).hom t) := by
    have h1 : (T.subschemeι ⁻¹ᵁ F.support.compl) ⊓ (T.subschemeι ⁻¹ᵁ V.1)
        = T.subschemeι ⁻¹ᵁ (F.support.compl ⊓ V.1) := rfl
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    show (T.subschemeι ⁻¹ᵁ F.support.compl) ⊓ (T.subschemeι ⁻¹ᵁ V.1) = _
    rw [h1, supp_eq_of_ideal_scheme_lem_22 F V t ht, Scheme.preimage_basicOpen]
  have h_integral_hyp_50 : ∀ z : Γ(T.subscheme, T.subschemeι ⁻¹ᵁ V.1),
      ((Scheme.Opens.ι (idealSuppSchemeDef_4 F T)).app (T.subschemeι ⁻¹ᵁ V.1)).hom z = 0 ↔
      (T.subscheme.presheaf.map (homOfLE
        (T.subscheme.basicOpen_le ((T.subschemeι.app V.1).hom t))).op).hom z = 0 := by
    intro z
    have e1 : ((Scheme.Opens.ι (idealSuppSchemeDef_4 F T)).app (T.subschemeι ⁻¹ᵁ V.1)).hom z
        = (T.subscheme.presheaf.map (homOfLE
            (scheme_le_lem_8 (idealSuppSchemeDef_4 F T) (T.subschemeι ⁻¹ᵁ V.1))).op).hom z := rfl
    rw [e1]
    exact schemes_curves_iff_of_scheme_lem_8 h_scheme_hyp_30 _ _ z
  have hS : f ∈ (matrixLinearDef_12 F T).ideal V ↔ ((schemeIdealSchemeDef_6 F T).app V.1).hom f = 0 := by
    rw [schemes_curves_eq_of_ideal_scheme_lem_290, Scheme.Hom.ker_apply]
    exact RingHom.mem_ker
  have hT : ∀ a : Γ(Y, V.1), a ∈ T.ideal V ↔ (T.subschemeι.app V.1).hom a = 0 := by
    intro a
    rw [← schemes_curves_eq_of_ideal_scheme_lem_864 T V]
    exact RingHom.mem_ker
  have hmul : ∀ (n : ℕ) (a : Γ(Y, V.1)),
      (T.subschemeι.app V.1).hom (t ^ n * a)
        = ((T.subschemeι.app V.1).hom t) ^ n * ((T.subschemeι.app V.1).hom a) := by
    intro n a
    rw [map_mul, map_pow]
  have main : ((Scheme.Opens.ι (idealSuppSchemeDef_4 F T)).app (T.subschemeι ⁻¹ᵁ V.1)).hom
      ((T.subschemeι.app V.1).hom f) = 0 ↔ ∃ n : ℕ, t ^ n * f ∈ T.ideal V := by
    rw [h_integral_hyp_50 ((T.subschemeι.app V.1).hom f),
      schemes_curves_eq_zero_of_scheme_lem_10 h_step_hyp_63032 ((T.subschemeι.app V.1).hom t)
        ((T.subschemeι.app V.1).hom f)]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, (hT _).mpr ?_⟩
      rw [hmul]
      exact hn
    · rintro ⟨n, hn⟩
      have h := (hT _).mp hn
      rw [hmul] at h
      exact ⟨n, h⟩
  exact hS.trans main

theorem schemes_curves_eq_of_ideal_scheme_lem_194 {Y : Scheme.{u}} (F T : Y.IdealSheafData)
    [QuasiCompact (schemeIdealSchemeDef_6 F T)] (V : Y.affineOpens) (t : Γ(Y, V.1))
    (ht : F.ideal V = Ideal.span {t}) (J : Ideal Γ(Y, V.1))
    (h_eq_hyp_6846 : T.ideal V = Ideal.span {t} * J)
    (matrix_eq_zero_lem_168 : ∀ g : Γ(Y, V.1), t * g ∈ J → g ∈ J) :
    (matrixLinearDef_12 F T).ideal V = J := by
  have hsub : Ideal.span {t} * J ≤ J :=
    Ideal.mul_le.2 (fun r _ s hs => J.mul_mem_left r hs)
  have h_step_hyp_8128 : ∀ (n : ℕ) (g : Γ(Y, V.1)), t ^ n * g ∈ J → g ∈ J := by
    intro n
    induction n with
    | zero =>
        intro g hg
        simpa using hg
    | succ m ih =>
        intro g hg
        refine matrix_eq_zero_lem_168 g (ih (t * g) ?_)
        have hrw : t ^ m * (t * g) = t ^ (m + 1) * g := by ring
        rw [hrw]
        exact hg
  ext f
  rw [schemes_curves_mem_of_ideal_scheme_lem_36 F T V t ht f]
  constructor
  · rintro ⟨n, hn⟩
    rw [h_eq_hyp_6846] at hn
    exact h_step_hyp_8128 n f (hsub hn)
  · intro hf
    refine ⟨1, ?_⟩
    rw [h_eq_hyp_6846, pow_one]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self t) hf

theorem schemes_curves_eq_of_ideal_scheme_lem_32 {Y : Scheme.{u}} (F T : Y.IdealSheafData)
    [QuasiCompact (schemeIdealSchemeDef_6 F T)] (V : Y.affineOpens) (t : Γ(Y, V.1))
    (ht : F.ideal V = Ideal.span {t}) (m : ℕ)
    (hm : Ideal.span {t ^ m} ≤ T.ideal V) :
    (matrixLinearDef_12 F T).ideal V = ⊤ := by
  have htm : t ^ m ∈ T.ideal V := hm (Ideal.mem_span_singleton_self _)
  rw [Ideal.eq_top_iff_one, schemes_curves_mem_of_ideal_scheme_lem_36 F T V t ht 1]
  exact ⟨m, by simpa using htm⟩

theorem schemes_curves_eq_of_ideal_scheme_lem_894 {Y : Scheme.{u}} (F T : Y.IdealSheafData)
    [QuasiCompact (schemeIdealSchemeDef_6 F T)] (V : Y.affineOpens) (t : Γ(Y, V.1))
    (ht : F.ideal V = Ideal.span {t}) (hu : IsUnit t) :
    (matrixLinearDef_12 F T).ideal V = T.ideal V := by
  ext f
  rw [schemes_curves_mem_of_ideal_scheme_lem_36 F T V t ht f]
  constructor
  · rintro ⟨n, hn⟩
    exact ((T.ideal V).unit_mul_mem_iff_mem (hu.pow n)).mp hn
  · intro hf
    exact ⟨0, by simpa using hf⟩

theorem schemes_curves_eq_of_ideal_scheme_lem_256 {X X' X₁ : Scheme.{u}} (π : X₁ ⟶ X) (π' : X₁ ⟶ X')
    (Z D : X.IdealSheafData) (Z' D' : X'.IdealSheafData)
    (IsConvexMeasureExistsPred82 : Z.comap π = Z'.comap π') (hD : D.comap π = D'.comap π') :
    idealIdealSchemeDef_4 π Z D = idealIdealSchemeDef_4 π' Z' D' := by
  rw [schemes_curves_eq_of_ideal_scheme_lem_40 π Z D, schemes_curves_eq_of_ideal_scheme_lem_40 π' Z' D', IsConvexMeasureExistsPred82, hD]

theorem schemes_curves_eq_of_ideal_scheme_lem_238 {X V' : Scheme.{u}} (U : X.Opens) (g : V' ⟶ U.toScheme)
    (Z D : X.IdealSheafData) :
    idealIdealSchemeDef_4 (g ≫ U.ι) Z D = idealIdealSchemeDef_4 g (idealSchemeIdealDef_4 Z U) (idealSchemeIdealDef_4 D U) := by
  refine schemes_curves_eq_of_ideal_scheme_lem_256 (g ≫ U.ι) g Z D (idealSchemeIdealDef_4 Z U)
    (idealSchemeIdealDef_4 D U) ?_ ?_
  · simp [schemes_curves_eq_of_ideal_scheme_lem_962, Scheme.IdealSheafData.comap_comp]
  · simp [schemes_curves_eq_of_ideal_scheme_lem_962, Scheme.IdealSheafData.comap_comp]

theorem schemes_curves_eq_of_ideal_scheme_lem_514 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z D : X.IdealSheafData)
    [QuasiCompact (schemeIdealSchemeDef_16 π Z D)] (V : X₁.Opens) :
    idealSchemeIdealDef_4 (idealIdealSchemeDef_4 π Z D) V = idealIdealSchemeDef_4 (V.ι ≫ π) Z D := by
  have hqc : QuasiCompact (schemeIdealSchemeDef_6 (Z.comap π) (D.comap π)) :=
    (inferInstance : QuasiCompact (schemeIdealSchemeDef_16 π Z D))
  rw [schemes_curves_eq_of_ideal_scheme_lem_40 π Z D, schemes_curves_eq_of_ideal_scheme_lem_40 (V.ι ≫ π) Z D,
    schemes_curves_eq_of_ideal_scheme_lem_450 (Z.comap π) (D.comap π) V, schemes_curves_eq_of_ideal_scheme_lem_962, schemes_curves_eq_of_ideal_scheme_lem_962,
    Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]

private theorem schemes_curves_prop_of_ideal_scheme_lem_540 {Y : Scheme.{u}}
    {F F' T T' : Y.IdealSheafData} (hF : F = F') (hT : T = T')
    (h : QuasiCompact (schemeIdealSchemeDef_6 F T)) :
    QuasiCompact (schemeIdealSchemeDef_6 F' T') := by
  subst hF
  subst hT
  exact h

theorem schemes_curves_prop_of_ideal_scheme_lem_248 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) [QuasiCompact (schemeIdealSchemeDef_16 π Z D)] (V : X₁.Opens) :
    QuasiCompact (schemeIdealSchemeDef_16 (V.ι ≫ π) Z D) := by
  have hqc : QuasiCompact (schemeIdealSchemeDef_6 (Z.comap π) (D.comap π)) :=
    (inferInstance : QuasiCompact (schemeIdealSchemeDef_16 π Z D))
  have h2 : QuasiCompact (schemeIdealSchemeDef_6 (idealSchemeIdealDef_4 (Z.comap π) V)
      (idealSchemeIdealDef_4 (D.comap π) V)) :=
    schemes_curves_prop_of_ideal_scheme_lem_60 (Z.comap π) (D.comap π) V
  have IsConvexMeasureExistsPred82 : idealSchemeIdealDef_4 (Z.comap π) V = Z.comap (V.ι ≫ π) := by
    rw [schemes_curves_eq_of_ideal_scheme_lem_962, Scheme.IdealSheafData.comap_comp]
  have hD : idealSchemeIdealDef_4 (D.comap π) V = D.comap (V.ι ≫ π) := by
    rw [schemes_curves_eq_of_ideal_scheme_lem_962, Scheme.IdealSheafData.comap_comp]
  show QuasiCompact (schemeIdealSchemeDef_6 (Z.comap (V.ι ≫ π)) (D.comap (V.ι ≫ π)))
  exact schemes_curves_prop_of_ideal_scheme_lem_540 IsConvexMeasureExistsPred82 hD h2

theorem schemes_curves_mem_of_ideal_scheme_lem_58 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z D : X.IdealSheafData)
    [QuasiCompact (schemeIdealSchemeDef_16 π Z D)] (V : X₁.affineOpens) (t : Γ(X₁, V.1))
    (ht : (Z.comap π).ideal V = Ideal.span {t}) (f : Γ(X₁, V.1)) :
    f ∈ (idealIdealSchemeDef_4 π Z D).ideal V ↔ ∃ n : ℕ, t ^ n * f ∈ (D.comap π).ideal V := by
  have hqc : QuasiCompact (schemeIdealSchemeDef_6 (Z.comap π) (D.comap π)) :=
    (inferInstance : QuasiCompact (schemeIdealSchemeDef_16 π Z D))
  rw [schemes_curves_eq_of_ideal_scheme_lem_40 π Z D]
  exact schemes_curves_mem_of_ideal_scheme_lem_36 (Z.comap π) (D.comap π) V t ht f

theorem schemes_curves_eq_of_ideal_scheme_lem_652 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) [QuasiCompact (schemeIdealSchemeDef_16 π Z D)]
    (V : X₁.affineOpens) (t : Γ(X₁, V.1))
    (ht : (Z.comap π).ideal V = Ideal.span {t}) (hu : IsUnit t) :
    (idealIdealSchemeDef_4 π Z D).ideal V = (D.comap π).ideal V := by
  have hqc : QuasiCompact (schemeIdealSchemeDef_6 (Z.comap π) (D.comap π)) :=
    (inferInstance : QuasiCompact (schemeIdealSchemeDef_16 π Z D))
  rw [schemes_curves_eq_of_ideal_scheme_lem_40 π Z D]
  exact schemes_curves_eq_of_ideal_scheme_lem_894 (Z.comap π) (D.comap π) V t ht hu

theorem schemes_curves_eq_of_ideal_scheme_lem_778 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) [QuasiCompact (schemeIdealSchemeDef_16 π Z D)]
    (V : X₁.affineOpens) (t : Γ(X₁, V.1))
    (ht : (Z.comap π).ideal V = Ideal.span {t}) (J : Ideal Γ(X₁, V.1))
    (h_sum_hyp_236 : (D.comap π).ideal V = Ideal.span {t} * J)
    (matrix_eq_zero_lem_168 : ∀ g : Γ(X₁, V.1), t * g ∈ J → g ∈ J) :
    (idealIdealSchemeDef_4 π Z D).ideal V = J := by
  have hqc : QuasiCompact (schemeIdealSchemeDef_6 (Z.comap π) (D.comap π)) :=
    (inferInstance : QuasiCompact (schemeIdealSchemeDef_16 π Z D))
  rw [schemes_curves_eq_of_ideal_scheme_lem_40 π Z D]
  exact schemes_curves_eq_of_ideal_scheme_lem_194 (Z.comap π) (D.comap π) V t ht J h_sum_hyp_236 matrix_eq_zero_lem_168

theorem schemes_curves_eq_of_ideal_scheme_lem_428 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) [QuasiCompact (schemeIdealSchemeDef_16 π Z D)]
    (V : X₁.affineOpens) (t : Γ(X₁, V.1))
    (ht : (Z.comap π).ideal V = Ideal.span {t}) (m : ℕ)
    (hm : Ideal.span {t ^ m} ≤ (D.comap π).ideal V) :
    (idealIdealSchemeDef_4 π Z D).ideal V = ⊤ := by
  have hqc : QuasiCompact (schemeIdealSchemeDef_6 (Z.comap π) (D.comap π)) :=
    (inferInstance : QuasiCompact (schemeIdealSchemeDef_16 π Z D))
  rw [schemes_curves_eq_of_ideal_scheme_lem_40 π Z D]
  exact schemes_curves_eq_of_ideal_scheme_lem_32 (Z.comap π) (D.comap π) V t ht m hm

theorem schemes_curves_prop_of_ideal_scheme_lem_108 {X X₁ : Scheme.{u}}
    [NoetherianSpace X₁] (π : X₁ ⟶ X) (Z D : X.IdealSheafData) :
    QuasiCompact (schemeIdealSchemeDef_16 π Z D) := by
  show QuasiCompact (schemeIdealSchemeDef_6 (Z.comap π) (D.comap π))
  exact schemes_curves_prop_of_ideal_scheme_lem_126 (Z.comap π) (D.comap π)

end SchemesCurvesNs936
