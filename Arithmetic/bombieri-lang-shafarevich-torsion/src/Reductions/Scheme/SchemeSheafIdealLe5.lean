import Mathlib
import Reductions.Scheme.SchemePolyIdeal
import Reductions.Scheme.SchemeSheafSubmoduleEq3
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeSheafIdeal12
import Reductions.Scheme.SchemeSheafIdealEq16
import Reductions.Scheme.SchemeSheafIdealEq7
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafPoly
import Reductions.Scheme.SchemeSheafComapEq13
import Reductions.Scheme.SchemeSheafIdealIff4
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

private theorem le_of_sheaf_lem_3 {X : Scheme.{u}} (I J : X.IdealSheafData) :
    I * J ≤ J := by
  rw [Scheme.IdealSheafData.le_def]
  intro V
  rw [Scheme.IdealSheafData.ideal_mul]
  exact Ideal.mul_le_inf.trans inf_le_right

private theorem eq_of_scheme_lem_130 {X : Scheme.{u}} (U : X.Opens) {W : Scheme.{u}}
    {a b : W ⟶ U.toScheme} (h : a ≫ U.ι = b ≫ U.ι) : a = b := by
  have : Mono U.ι := inferInstance
  exact (cancel_mono U.ι).mp h

private theorem eq_of_scheme_lem_513 {X Y : Scheme.{u}} {ι : Type u} (W : ι → X.Opens)
    (hW : ∀ x : ↥X, ∃ i, x ∈ W i) (a b : X ⟶ Y)
    (h : ∀ i, (W i).ι ≫ a = (W i).ι ≫ b) : a = b := by
  refine (Scheme.Cover.mkOfCovers ι (fun i => (W i).toScheme) (fun i => (W i).ι) ?_ ?_).hom_ext
    a b ?_
  · intro x
    obtain ⟨i, hi⟩ := hW x
    have hx : x ∈ Set.range ⇑(W i).ι := by
      rw [Scheme.Opens.range_ι]
      exact hi
    obtain ⟨y, hy⟩ := hx
    exact ⟨i, y, hy⟩
  · intro i
    infer_instance
  · intro i
    exact h i

private theorem scheme_exists_lem {P : Scheme.{u}} {U : P.Opens}
    (hU : IsAffineOpen U) :
    ∃ (R : Type u) (_ : CommRing R), Nonempty (U.toScheme ≅ Spec (CommRingCat.of R)) :=
  ⟨↥Γ(P, U), inferInstance, ⟨hU.isoSpec⟩⟩

theorem comap_eq_of_scheme_sheaf_lem_148 {X U : Scheme.{u}} (f : U ⟶ X) [IsOpenImmersion f]
    (I J : X.IdealSheafData) :
    (I * J).comap f = I.comap f * J.comap f := by
  refine Scheme.IdealSheafData.ext (funext fun V => ?_)
  have hV : IsAffineOpen (f ''ᵁ (V : U.Opens)) := V.2.image_of_isOpenImmersion f
  have he : (V : U.Opens) ≤ f ⁻¹ᵁ (f ''ᵁ (V : U.Opens)) := by
    simp [Scheme.Hom.preimage_image_eq]
  simp only [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
  rw [Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 I f ⟨_, hV⟩ V he,
    Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 J f ⟨_, hV⟩ V he,
    Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 (I * J) f ⟨_, hV⟩ V he]
  simp only [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
  rw [Ideal.map_mul]

theorem ideal_eq_of_scheme_sheaf_lem_12 (R : Type u) [CommRing R]
    (I : (Spec (CommRingCat.of R)).IdealSheafData) :
    ∃ J : Ideal R, schemeSheafIdealDef_3 J = I := by
  refine ⟨Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
    (I.ideal ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of R))⟩), ?_⟩
  have h := (Scheme.IdealSheafData.equivOfIsAffine
      (X := Spec (CommRingCat.of R))).symm_apply_apply I
  rw [Scheme.IdealSheafData.equivOfIsAffine_apply,
    Scheme.IdealSheafData.equivOfIsAffine_symm_apply] at h
  rw [scheme_sheaf_lem_18, Ideal.map_map, ← CommRingCat.hom_comp,
    (Scheme.ΓSpecIso (CommRingCat.of R)).hom_inv_id, CommRingCat.hom_id, Ideal.map_id]
  exact h

theorem comap_eq_of_scheme_sheaf_lem_145 {X Y P : Scheme.{u}} (f : X ⟶ Y) (u v : Y ⟶ P)
    (𝔟 : Y.IdealSheafData) (h_step_43093 : 𝔟.subschemeι ≫ u = 𝔟.subschemeι ≫ v) :
    (𝔟.comap f).subschemeι ≫ f ≫ u = (𝔟.comap f).subschemeι ≫ f ≫ v := by
  obtain ⟨t, ht⟩ : ∃ t : (𝔟.comap f).subscheme ⟶ 𝔟.subscheme,
      (𝔟.comap f).subschemeι ≫ f = t ≫ 𝔟.subschemeι :=
    ⟨(𝔟.comapIso f).hom ≫ Limits.pullback.snd f 𝔟.subschemeι, by
      rw [Category.assoc, ← Limits.pullback.condition, ← Category.assoc,
        Scheme.IdealSheafData.comapIso_hom_fst]⟩
  calc (𝔟.comap f).subschemeι ≫ f ≫ u
      = t ≫ 𝔟.subschemeι ≫ u := by rw [← Category.assoc, ht, Category.assoc]
    _ = t ≫ 𝔟.subschemeι ≫ v := by rw [h_step_43093]
    _ = (𝔟.comap f).subschemeι ≫ f ≫ v := by rw [← Category.assoc, ← ht, Category.assoc]

theorem eq_of_scheme_sheaf_lem_155 {V V₁ P : Scheme.{u}} (f : V₁ ⟶ V) (u v : V ⟶ P)
    (𝔟 : V.IdealSheafData) (h_step_43093 : 𝔟.subschemeι ≫ u = 𝔟.subschemeι ≫ v)
    (e h_step_10040 : V₁.IdealSheafData) (hmul : e * h_step_10040 = 𝔟.comap f) :
    h_step_10040.subschemeι ≫ f ≫ u = h_step_10040.subschemeι ≫ f ≫ v := by
  have hle : 𝔟.comap f ≤ h_step_10040 := by
    rw [← hmul]
    exact le_of_sheaf_lem_3 e h_step_10040
  obtain ⟨t, ht⟩ : ∃ t : h_step_10040.subscheme ⟶ (𝔟.comap f).subscheme,
      t ≫ (𝔟.comap f).subschemeι = h_step_10040.subschemeι :=
    ⟨Scheme.IdealSheafData.inclusion hle, Scheme.IdealSheafData.inclusion_subschemeι hle⟩
  have h3 := comap_eq_of_scheme_sheaf_lem_145 f u v 𝔟 h_step_43093
  calc h_step_10040.subschemeι ≫ f ≫ u
      = (t ≫ (𝔟.comap f).subschemeι) ≫ f ≫ u := by rw [ht]
    _ = t ≫ ((𝔟.comap f).subschemeι ≫ f ≫ u) := by rw [Category.assoc]
    _ = t ≫ ((𝔟.comap f).subschemeι ≫ f ≫ v) := by rw [h3]
    _ = (t ≫ (𝔟.comap f).subschemeι) ≫ f ≫ v := by rw [Category.assoc]
    _ = h_step_10040.subschemeι ≫ f ≫ v := by rw [ht]

theorem eq_of_scheme_sheaf_lem_84 {R : Type u} [CommRing R] {B W : Scheme.{u}}
    (p : B ⟶ Spec (CommRingCat.of R)) (J : (Spec (CommRingCat.of R)).IdealSheafData)
    (hp : AuxNs5124 p J) (ρ ρ' : W ⟶ Spec (CommRingCat.of R)) (𝔞 h_step_10040 : W.IdealSheafData)
    (h_step_43093 : 𝔞.subschemeι ≫ ρ = 𝔞.subschemeι ≫ ρ')
    (aux_sym_3375 : J.comap ρ = J.comap ρ')
    (h_step_47782 : AuxNs5008 (J.comap ρ))
    (hfac : J.comap ρ * h_step_10040 = 𝔞)
    (h h' : W ⟶ B) (hh : h ≫ p = ρ) (hh' : h' ≫ p = ρ') :
    h_step_10040.subschemeι ≫ h = h_step_10040.subschemeι ≫ h' := by
  obtain ⟨I, rfl⟩ := ideal_eq_of_scheme_sheaf_lem_12 R J
  have hq : AuxNs5124 (SchemePolyNs.schemeIdealRingHomDef I) (schemeSheafIdealDef_3 I) := of_ideal_lem_72 I
  obtain ⟨β, hβ⟩ := hq.aux_lem_477 p hp.1
  obtain ⟨α, hα⟩ := hp.aux_lem_477 (SchemePolyNs.schemeIdealRingHomDef I) hq.1
  have hβα : β ≫ α = 𝟙 B := by
    refine hp.aux_eq_lem_64 hp.1 ?_ ?_
    · rw [Category.assoc, hα, hβ]
    · rw [Category.id_comp]
  have key := eq_of_scheme_sheaf_lem_121 I ρ ρ' 𝔞 h_step_10040 (h ≫ β) (h' ≫ β) h_step_43093 aux_sym_3375 h_step_47782 hfac
    (by rw [Category.assoc, hβ, hh]) (by rw [Category.assoc, hβ, hh'])
  have hfin := congrArg (fun m => m ≫ α) key
  simp only [Category.assoc, hβα, Category.comp_id] at hfin
  exact hfin

theorem comap_eq_of_scheme_sheaf_lem_163 {P P₁ V V₁ : Scheme.{u}} (π : P₁ ⟶ P)
    (Z : P.IdealSheafData) (hπ : AuxNs5124 π Z) (ψ ψ' : V ⟶ P)
    (aux_sym_5944 : Z.comap ψ = Z.comap ψ') (ρ : V₁ ⟶ V)
    (h_step_47782 : AuxNs5008 ((Z.comap ψ).comap ρ))
    (ψ₁ h_step_14727 : V₁ ⟶ P₁) (hψ₁ : ψ₁ ≫ π = ρ ≫ ψ) (h_step_35585 : h_step_14727 ≫ π = ρ ≫ ψ')
    (𝔟 : V.IdealSheafData) (h_step_43093 : 𝔟.subschemeι ≫ ψ = 𝔟.subschemeι ≫ ψ')
    (h_step_10040 : V₁.IdealSheafData) (hfac : (Z.comap ψ).comap ρ * h_step_10040 = 𝔟.comap ρ)
    (U : P.Opens) (hU : IsAffineOpen U) (O : V₁.Opens)
    (hO : O ≤ (Opens.map (ρ ≫ ψ).base).obj U)
    (h_step_27837 : O ≤ (Opens.map (ρ ≫ ψ').base).obj U) :
    (h_step_10040.comap O.ι).subschemeι ≫ O.ι ≫ ψ₁ = (h_step_10040.comap O.ι).subschemeι ≫ O.ι ≫ h_step_14727 := by
  obtain ⟨R, hR, ⟨e⟩⟩ := scheme_exists_lem hU
  let _ : CommRing R := hR
  have hres : (ρ ≫ ψ).resLE U O hO ≫ U.ι = O.ι ≫ (ρ ≫ ψ) := by
    rw [Scheme.Hom.resLE_comp_ι]
  have h_step_12445 : (ρ ≫ ψ').resLE U O h_step_27837 ≫ U.ι = O.ι ≫ (ρ ≫ ψ') := by
    rw [Scheme.Hom.resLE_comp_ι]
  have h_step_4737 : AuxNs5124 (Limits.pullback.snd π U.ι ≫ e.hom) ((Z.comap U.ι).comap e.inv) :=
    (hπ.comap_of_scheme_sheaf_lem U.ι).comap_of_scheme_sheaf_lem_47 e
  have h_step_31614 : ∀ (χ : V ⟶ P) (hχ : O ≤ (Opens.map (ρ ≫ χ).base).obj U),
      ((Z.comap U.ι).comap e.inv).comap ((ρ ≫ χ).resLE U O hχ ≫ e.hom)
        = ((Z.comap χ).comap ρ).comap O.ι := by
    intro χ hχ
    simp only [← Scheme.IdealSheafData.comap_comp]
    congr 1
    simp [Scheme.Hom.resLE_comp_ι]
  have h_step_43242 : AuxNs5008 (((Z.comap U.ι).comap e.inv).comap
      ((ρ ≫ ψ).resLE U O hO ≫ e.hom)) := by
    rw [h_step_31614 ψ hO]
    exact h_step_47782.comap_of_scheme_sheaf_lem_82 O.ι
  have h_step_24834 : ((Z.comap U.ι).comap e.inv).comap ((ρ ≫ ψ).resLE U O hO ≫ e.hom)
      = ((Z.comap U.ι).comap e.inv).comap ((ρ ≫ ψ').resLE U O h_step_27837 ≫ e.hom) := by
    rw [h_step_31614 ψ hO, h_step_31614 ψ' h_step_27837, aux_sym_5944]
  have h_step_773 : ((Z.comap U.ι).comap e.inv).comap ((ρ ≫ ψ).resLE U O hO ≫ e.hom)
      * h_step_10040.comap O.ι = (𝔟.comap ρ).comap O.ι := by
    rw [h_step_31614 ψ hO, ← comap_eq_of_scheme_sheaf_lem_148 O.ι, hfac]
  have h_step_28660 : ((𝔟.comap ρ).comap O.ι).subschemeι ≫ ((ρ ≫ ψ).resLE U O hO ≫ e.hom)
      = ((𝔟.comap ρ).comap O.ι).subschemeι ≫ ((ρ ≫ ψ').resLE U O h_step_27837 ≫ e.hom) := by
    have aux_sym_6716 := comap_eq_of_scheme_sheaf_lem_145 ρ ψ ψ' 𝔟 h_step_43093
    have aux_sym_7381 := comap_eq_of_scheme_sheaf_lem_145 O.ι (ρ ≫ ψ) (ρ ≫ ψ') (𝔟.comap ρ) aux_sym_6716
    have step3 : (((𝔟.comap ρ).comap O.ι).subschemeι ≫ (ρ ≫ ψ).resLE U O hO) ≫ U.ι
        = (((𝔟.comap ρ).comap O.ι).subschemeι ≫ (ρ ≫ ψ').resLE U O h_step_27837) ≫ U.ι := by
      rw [Category.assoc, Category.assoc, hres, h_step_12445]
      exact aux_sym_7381
    have step4 := eq_of_scheme_lem_130 U step3
    rw [← Category.assoc, ← Category.assoc, step4]
  have h_step_28198 : (O.ι ≫ ψ₁) ≫ π = (ρ ≫ ψ).resLE U O hO ≫ U.ι := by
    rw [hres, Category.assoc, hψ₁]
  have h_step_14504 : (O.ι ≫ h_step_14727) ≫ π = (ρ ≫ ψ').resLE U O h_step_27837 ≫ U.ι := by
    rw [h_step_12445, Category.assoc, h_step_35585]
  have hh : Limits.pullback.lift (O.ι ≫ ψ₁) ((ρ ≫ ψ).resLE U O hO) h_step_28198
      ≫ (Limits.pullback.snd π U.ι ≫ e.hom) = (ρ ≫ ψ).resLE U O hO ≫ e.hom := by
    rw [← Category.assoc, Limits.pullback.lift_snd]
  have hh' : Limits.pullback.lift (O.ι ≫ h_step_14727) ((ρ ≫ ψ').resLE U O h_step_27837) h_step_14504
      ≫ (Limits.pullback.snd π U.ι ≫ e.hom) = (ρ ≫ ψ').resLE U O h_step_27837 ≫ e.hom := by
    rw [← Category.assoc, Limits.pullback.lift_snd]
  have key := eq_of_scheme_sheaf_lem_84 (R := R)
    (Limits.pullback.snd π U.ι ≫ e.hom) ((Z.comap U.ι).comap e.inv) h_step_4737
    ((ρ ≫ ψ).resLE U O hO ≫ e.hom) ((ρ ≫ ψ').resLE U O h_step_27837 ≫ e.hom)
    ((𝔟.comap ρ).comap O.ι) (h_step_10040.comap O.ι) h_step_28660 h_step_24834 h_step_43242 h_step_773
    (Limits.pullback.lift (O.ι ≫ ψ₁) ((ρ ≫ ψ).resLE U O hO) h_step_28198)
    (Limits.pullback.lift (O.ι ≫ h_step_14727) ((ρ ≫ ψ').resLE U O h_step_27837) h_step_14504) hh hh'
  have hfin := congrArg (fun m => m ≫ Limits.pullback.fst π U.ι) key
  simpa only [Category.assoc, Limits.pullback.lift_fst] using hfin

private theorem comap_eq_of_scheme_sheaf_lem_199 {T : Scheme.{u}} (c : T.IdealSheafData)
    (O : T.Opens) :
    ∃ k : (c.subschemeι ⁻¹ᵁ O).toScheme ⟶ (c.comap O.ι).subscheme,
      k ≫ (c.comap O.ι).subschemeι ≫ O.ι = (c.subschemeι ⁻¹ᵁ O).ι ≫ c.subschemeι := by
  obtain ⟨s, hs⟩ : ∃ s : Limits.pullback O.ι c.subschemeι ⟶ (c.comap O.ι).subscheme,
      s ≫ (c.comap O.ι).subschemeι = Limits.pullback.fst O.ι c.subschemeι :=
    ⟨(c.comapIso O.ι).inv, Scheme.IdealSheafData.comapIso_inv_subschemeι c O.ι⟩
  have hres : c.subschemeι.resLE O (c.subschemeι ⁻¹ᵁ O) le_rfl ≫ O.ι
      = (c.subschemeι ⁻¹ᵁ O).ι ≫ c.subschemeι := Scheme.Hom.resLE_comp_ι _ _
  obtain ⟨k, hk⟩ : ∃ k : (c.subschemeι ⁻¹ᵁ O).toScheme ⟶ Limits.pullback O.ι c.subschemeι,
      k ≫ Limits.pullback.fst O.ι c.subschemeι
        = c.subschemeι.resLE O (c.subschemeι ⁻¹ᵁ O) le_rfl :=
    ⟨Limits.pullback.lift _ _ hres, Limits.pullback.lift_fst _ _ _⟩
  refine ⟨k ≫ s, ?_⟩
  calc (k ≫ s) ≫ (c.comap O.ι).subschemeι ≫ O.ι
      = k ≫ (s ≫ (c.comap O.ι).subschemeι) ≫ O.ι := by simp only [Category.assoc]
    _ = k ≫ Limits.pullback.fst O.ι c.subschemeι ≫ O.ι := by rw [hs]
    _ = (k ≫ Limits.pullback.fst O.ι c.subschemeι) ≫ O.ι := by rw [Category.assoc]
    _ = c.subschemeι.resLE O (c.subschemeι ⁻¹ᵁ O) le_rfl ≫ O.ι := by rw [hk]
    _ = (c.subschemeι ⁻¹ᵁ O).ι ≫ c.subschemeι := hres

private theorem eq_of_scheme_sheaf_lem_349 {T Y : Scheme.{u}} (c : T.IdealSheafData) (O : T.Opens)
    (f' g' : T ⟶ Y)
    (aux_sym_10106 : (c.comap O.ι).subschemeι ≫ O.ι ≫ f' = (c.comap O.ι).subschemeι ≫ O.ι ≫ g') :
    (c.subschemeι ⁻¹ᵁ O).ι ≫ c.subschemeι ≫ f'
      = (c.subschemeι ⁻¹ᵁ O).ι ≫ c.subschemeι ≫ g' := by
  obtain ⟨k, hk⟩ := comap_eq_of_scheme_sheaf_lem_199 c O
  calc (c.subschemeι ⁻¹ᵁ O).ι ≫ c.subschemeι ≫ f'
      = ((c.subschemeι ⁻¹ᵁ O).ι ≫ c.subschemeι) ≫ f' := by rw [Category.assoc]
    _ = (k ≫ (c.comap O.ι).subschemeι ≫ O.ι) ≫ f' := by rw [hk]
    _ = k ≫ ((c.comap O.ι).subschemeι ≫ O.ι ≫ f') := by
        rw [Category.assoc, Category.assoc]
    _ = k ≫ ((c.comap O.ι).subschemeι ≫ O.ι ≫ g') := by rw [aux_sym_10106]
    _ = (k ≫ (c.comap O.ι).subschemeι ≫ O.ι) ≫ g' := by
        rw [Category.assoc, Category.assoc]
    _ = ((c.subschemeι ⁻¹ᵁ O).ι ≫ c.subschemeι) ≫ g' := by rw [hk]
    _ = (c.subschemeι ⁻¹ᵁ O).ι ≫ c.subschemeι ≫ g' := by rw [Category.assoc]

theorem aux_lem_12125 : schemeSheafComapDef_22.{u} := by
  intro X Y S T π Z hπ f g hfg ρ hρ f' g' hf' hg' a h_step_43093 c hc
  have h_step_32319 : c.subschemeι ≫ ρ ≫ f = c.subschemeι ≫ ρ ≫ g :=
    eq_of_scheme_sheaf_lem_155 ρ f g a h_step_43093 ((Z.comap f).comap ρ) c hc
  have main : ∀ x : ↥(c.subscheme), ∃ O : T.Opens, c.subschemeι.base x ∈ O ∧
      (c.subschemeι ⁻¹ᵁ O).ι ≫ c.subschemeι ≫ f'
        = (c.subschemeι ⁻¹ᵁ O).ι ≫ c.subschemeι ≫ g' := by
    intro x
    have aux_sym_2202 : (ρ ≫ f).base (c.subschemeι.base x)
        = (ρ ≫ g).base (c.subschemeι.base x) := by
      have h := congrArg (fun m : c.subscheme ⟶ X => m.base x) h_step_32319
      simpa using h
    obtain ⟨U, hxU, hU⟩ := X.mem_of_scheme_lem_32 ((ρ ≫ f).base (c.subschemeι.base x))
    refine ⟨(Opens.map (ρ ≫ f).base).obj U ⊓ (Opens.map (ρ ≫ g).base).obj U, ⟨hxU, ?_⟩, ?_⟩
    · show (ρ ≫ g).base (c.subschemeι.base x) ∈ U
      rw [← aux_sym_2202]
      exact hxU
    · refine eq_of_scheme_sheaf_lem_349 c _ f' g' ?_
      exact comap_eq_of_scheme_sheaf_lem_163 π Z hπ f g hfg ρ hρ.1 f' g' hf' hg' a h_step_43093
        c hc U hU ((Opens.map (ρ ≫ f).base).obj U ⊓ (Opens.map (ρ ≫ g).base).obj U)
        inf_le_left inf_le_right
  choose aux_sym_6554 h_step_14987 h_step_31364 using main
  refine eq_of_scheme_lem_513 (fun x : ↥(c.subscheme) => c.subschemeι ⁻¹ᵁ (aux_sym_6554 x)) ?_ _ _ h_step_31364
  intro y
  exact ⟨y, h_step_14987 y⟩

end AuxNs6572

end
