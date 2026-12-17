import Mathlib
import Reductions.Scheme.SchemeSheafIdealEq16
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafList28
import Reductions.Scheme.SchemeSheafSubmoduleEq
import Reductions.Scheme.SchemeMvpolyPoly
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafDerivationSubset
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafIdealLe4
import Reductions.Scheme.SchemeSheafSubmoduleMem3
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafList11
import Reductions.Scheme.SchemeSheafRingHomLe
import Reductions.Scheme.SchemeSheafList58
import Reductions.Scheme.SchemeSheafListDefs
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafList4
import Reductions.Scheme.SchemeSheafIdeal17
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u v

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace AuxNs6572

variable {A B C : Scheme.{u}}

def schemeDef_17 (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ)) : B.Opens :=
  ⟨Set.range ⇑(W.ι ≫ γ).base, by
    have := h
    exact IsOpenImmersion.isOpen_range _⟩

theorem iff_of_scheme_lem_24 (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ))
    (b : ↥B) : b ∈ schemeDef_17 γ W h ↔ ∃ w : W.toScheme, (W.ι ≫ γ).base w = b :=
  Iff.rfl

theorem eq_of_scheme_lem_502 (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ)) :
    Set.range ⇑(W.ι ≫ γ).base = Set.range ⇑(schemeDef_17 γ W h).ι.base :=
  (Scheme.Opens.range_ι (schemeDef_17 γ W h)).symm

noncomputable def schemeDef_278 (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ)) :
    W.toScheme ≅ (schemeDef_17 γ W h).toScheme :=
  letI : IsOpenImmersion (W.ι ≫ γ) := h
  IsOpenImmersion.isoOfRangeEq (W.ι ≫ γ) (schemeDef_17 γ W h).ι (eq_of_scheme_lem_502 γ W h)

theorem eq_of_scheme_lem_18 (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ)) :
    (schemeDef_278 γ W h).hom ≫ (schemeDef_17 γ W h).ι = W.ι ≫ γ := by
  have : IsOpenImmersion (W.ι ≫ γ) := h
  have hsub : Set.range ⇑(W.ι ≫ γ).base ⊆ Set.range ⇑(schemeDef_17 γ W h).ι.base := by
    intro x hx
    rw [← eq_of_scheme_lem_502 γ W h]
    exact hx
  exact IsOpenImmersion.lift_fac (schemeDef_17 γ W h).ι (W.ι ≫ γ) hsub

theorem eq_of_scheme_lem_528 (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ)) :
    (schemeDef_278 γ W h).inv ≫ W.ι ≫ γ = (schemeDef_17 γ W h).ι := by
  have : IsOpenImmersion (W.ι ≫ γ) := h
  show (IsOpenImmersion.isoOfRangeEq (W.ι ≫ γ) (schemeDef_17 γ W h).ι
      (eq_of_scheme_lem_502 γ W h)).inv ≫ W.ι ≫ γ = (schemeDef_17 γ W h).ι
  simp

theorem eq_of_scheme_lem_135 (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ))
    (f : B ⟶ C) :
    (schemeDef_278 γ W h).hom ≫ (schemeDef_17 γ W h).ι ≫ f = W.ι ≫ γ ≫ f := by
  rw [← Category.assoc, eq_of_scheme_lem_18, Category.assoc]

theorem eq_of_scheme_lem_163 (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ))
    (f : B ⟶ C) :
    (schemeDef_278 γ W h).inv ≫ W.ι ≫ γ ≫ f = (schemeDef_17 γ W h).ι ≫ f := by
  have key : (schemeDef_278 γ W h).inv ≫ W.ι ≫ γ = (schemeDef_17 γ W h).ι := by
    rw [← eq_of_scheme_lem_18 γ W h, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have h_step_45794 : (schemeDef_278 γ W h).inv ≫ W.ι ≫ γ ≫ f
      = ((schemeDef_278 γ W h).inv ≫ W.ι ≫ γ) ≫ f := by
    simp only [Category.assoc]
  rw [h_step_45794, key]

theorem of_scheme_lem_241 (γ : A ⟶ B) [IsOpenImmersion γ] :
    AuxNs2242.AuxNs6761 γ := by
  intro x
  refine ⟨⊤, ?_, ?_⟩
  · trivial
  · infer_instance

theorem of_scheme_lem_496 {A' : Scheme.{u}} (e : A' ≅ A) (γ : A ⟶ B)
    (h : AuxNs2242.AuxNs6761 γ) :
    AuxNs2242.AuxNs6761 (e.hom ≫ γ) := by
  intro x
  obtain ⟨U, hxU, hU⟩ := h (e.hom.base x)
  have h_step_21345 : IsOpenImmersion (U.ι ≫ γ) := hU
  have h_step_36207 : IsOpenImmersion (U.ι ≫ e.inv) := inferInstance
  refine ⟨schemeDef_17 e.inv U h_step_36207, ?_, ?_⟩
  · have hmem : e.hom.base x ∈ Set.range ⇑U.ι.base := by
      rw [Scheme.Opens.range_ι]
      exact hxU
    obtain ⟨u, hu⟩ := hmem
    refine (iff_of_scheme_lem_24 e.inv U h_step_36207 x).mpr ⟨u, ?_⟩
    have hc : (U.ι ≫ e.inv).base u = e.inv.base (U.ι.base u) := by simp
    have h1 : (e.hom ≫ e.inv).base x = e.inv.base (e.hom.base x) := by simp
    have h2 : (𝟙 A' : A' ⟶ A').base x = x := by simp
    have h0 : (e.hom ≫ e.inv).base x = (𝟙 A' : A' ⟶ A').base x := by rw [e.hom_inv_id]
    rw [hc, hu, ← h1, h0, h2]
  · have h_step_2030 : (schemeDef_17 e.inv U h_step_36207).ι ≫ e.hom ≫ γ
        = (schemeDef_278 e.inv U h_step_36207).inv ≫ U.ι ≫ γ := by
      rw [← eq_of_scheme_lem_528 e.inv U h_step_36207]
      simp
    rw [h_step_2030]
    have : IsOpenImmersion (schemeDef_278 e.inv U h_step_36207).inv := inferInstance
    infer_instance

theorem scheme_mem_lem (γ : A ⟶ B)
    (hγ : AuxNs2242.AuxNs6761 γ) [AlgebraicGeometry.Surjective γ]
    (b : ↥B) :
    ∃ (U : A.Opens) (hU : IsOpenImmersion (U.ι ≫ γ)), b ∈ schemeDef_17 γ U hU := by
  obtain ⟨a, ha⟩ := AlgebraicGeometry.Surjective.surj (f := γ) b
  obtain ⟨U, haU, hU⟩ := hγ a
  have hmem : a ∈ Set.range ⇑U.ι.base := by
    rw [Scheme.Opens.range_ι]
    exact haU
  obtain ⟨w, hw⟩ := hmem
  refine ⟨U, hU, (iff_of_scheme_lem_24 γ U hU b).mpr ⟨w, ?_⟩⟩
  have h1 : (U.ι ≫ γ).base w = γ.base (U.ι.base w) := by simp
  rw [h1, hw, ha]

private theorem le_of_ideal_ring_hom_lem_2 {R S : Type u} [CommRing R] [CommRing S]
    (ψ : R →+* S) (ψ' : S →+* R) (hinv : ∀ x, ψ' (ψ x) = x) {A C : Ideal R}
    (hle : A.map ψ ≤ C.map ψ) : A ≤ C := by
  intro a ha
  have h1 : ψ a ∈ C.map ψ := hle (Ideal.mem_map_of_mem ψ ha)
  have h2 : ψ' (ψ a) ∈ (C.map ψ).map ψ' := Ideal.mem_map_of_mem ψ' h1
  rw [hinv a, Ideal.map_map] at h2
  have h3 : ψ'.comp ψ = RingHom.id R := RingHom.ext hinv
  rw [h3, Ideal.map_id] at h2
  exact h2

private theorem ideal_eq_of_scheme_lem_6 {X : Scheme.{u}} {V : X.Opens}
    (hV : IsAffineOpen V) (S : Set Γ(X, V))
    (hcov : ∀ x : ↥X, x ∈ V → ∃ f ∈ S, x ∈ X.basicOpen f) :
    Ideal.span S = ⊤ := by
  rw [← hV.iSup_basicOpen_eq_self_iff]
  refine le_antisymm (iSup_le fun f => X.basicOpen_le (f : Γ(X, V))) ?_
  intro x hx
  obtain ⟨f, aux_sym_3593, hxf⟩ := hcov x hx
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨f, aux_sym_3593⟩, hxf⟩

private theorem comap_le_of_scheme_sheaf_lem_2 {X : Scheme.{u}} {I J : X.IdealSheafData}
    {V W : X.Opens} (hVW : V ≤ W) (hIJ : I.comap W.ι ≤ J.comap W.ι) :
    I.comap V.ι ≤ J.comap V.ι := by
  have hsub : Set.range ⇑V.ι.base ⊆ Set.range ⇑W.ι.base := by
    rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι]
    exact hVW
  have hfac : IsOpenImmersion.lift W.ι V.ι hsub ≫ W.ι = V.ι :=
    IsOpenImmersion.lift_fac W.ι V.ι hsub
  have h1 : (I.comap W.ι).comap (IsOpenImmersion.lift W.ι V.ι hsub) = I.comap V.ι := by
    rw [← Scheme.IdealSheafData.comap_comp, hfac]
  have h2 : (J.comap W.ι).comap (IsOpenImmersion.lift W.ι V.ι hsub) = J.comap V.ι := by
    rw [← Scheme.IdealSheafData.comap_comp, hfac]
  rw [← h1, ← h2]
  exact Scheme.IdealSheafData.comap_mono _ hIJ

private theorem le_of_scheme_sheaf_lem_44 {X : Scheme.{u}} {I J : X.IdealSheafData}
    (V : X.affineOpens)
    (hc : I.comap (V : X.Opens).ι ≤ J.comap (V : X.Opens).ι) :
    I.ideal V ≤ J.ideal V := by
  have : IsAffine (V : X.Opens).toScheme := V.2
  have h_step_43811 : IsAffineOpen ((V : X.Opens).ι ''ᵁ (⊤ : (V : X.Opens).toScheme.Opens)) := by
    rw [Scheme.Opens.ι_image_top]
    exact V.2
  have e : (⊤ : (V : X.Opens).toScheme.Opens)
      ≤ (V : X.Opens).ι ⁻¹ᵁ ((V : X.Opens).ι ''ᵁ (⊤ : (V : X.Opens).toScheme.Opens)) :=
    fun x hx => ⟨x, hx, rfl⟩
  have hV : V = (⟨(V : X.Opens).ι ''ᵁ (⊤ : (V : X.Opens).toScheme.Opens), h_step_43811⟩ : X.affineOpens) :=
    Subtype.ext (Scheme.Opens.ι_image_top _).symm
  have hI := Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 I (V : X.Opens).ι
      ⟨(V : X.Opens).ι ''ᵁ (⊤ : (V : X.Opens).toScheme.Opens), h_step_43811⟩
      ⟨⊤, isAffineOpen_top (V : X.Opens).toScheme⟩ e
  have aux_sym_5952 := Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 J (V : X.Opens).ι
      ⟨(V : X.Opens).ι ''ᵁ (⊤ : (V : X.Opens).toScheme.Opens), h_step_43811⟩
      ⟨⊤, isAffineOpen_top (V : X.Opens).toScheme⟩ e
  have hle : (I.comap (V : X.Opens).ι).ideal ⟨⊤, isAffineOpen_top (V : X.Opens).toScheme⟩
      ≤ (J.comap (V : X.Opens).ι).ideal ⟨⊤, isAffineOpen_top (V : X.Opens).toScheme⟩ :=
    hc ⟨⊤, isAffineOpen_top (V : X.Opens).toScheme⟩
  rw [hI, aux_sym_5952] at hle
  have happ : ((V : X.Opens).ι).appLE
        ((V : X.Opens).ι ''ᵁ (⊤ : (V : X.Opens).toScheme.Opens))
        (⊤ : (V : X.Opens).toScheme.Opens) e
      = (((V : X.Opens).ι).appIso (⊤ : (V : X.Opens).toScheme.Opens)).hom :=
    (Scheme.Hom.appIso_hom' _ _).symm
  rw [happ] at hle
  rw [hV]
  refine le_of_ideal_ring_hom_lem_2 _
    ((((V : X.Opens).ι).appIso (⊤ : (V : X.Opens).toScheme.Opens)).inv.hom) ?_ hle
  intro x
  have hxx : ((V : X.Opens).ι.appIso (⊤ : (V : X.Opens).toScheme.Opens)).hom ≫
      ((V : X.Opens).ι.appIso (⊤ : (V : X.Opens).toScheme.Opens)).inv = 𝟙 _ :=
    Iso.hom_inv_id _
  have h2 : (((V : X.Opens).ι.appIso (⊤ : (V : X.Opens).toScheme.Opens)).hom ≫
      ((V : X.Opens).ι.appIso (⊤ : (V : X.Opens).toScheme.Opens)).inv).hom x = x := by
    rw [hxx]; simp
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h2
  exact h2

private theorem mem_of_scheme_ideal_lem_2 {X : Scheme.{u}} (V : X.affineOpens)
    (C : Ideal Γ(X, (V : X.Opens))) (f a : Γ(X, (V : X.Opens)))
    (hmem : (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom a ∈
      Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom C) :
    ∃ n : ℕ, f ^ n • a ∈ C := by
  have : IsLocalization.Away f Γ(X, X.basicOpen f) := V.2.isLocalization_basicOpen f
  have halg : (algebraMap Γ(X, (V : X.Opens)) Γ(X, X.basicOpen f))
      = (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom := rfl
  rw [← halg] at hmem
  rw [IsLocalization.mem_map_algebraMap_iff (Submonoid.powers f)] at hmem
  obtain ⟨⟨⟨c, hc⟩, ⟨m, hm⟩⟩, heq⟩ := hmem
  obtain ⟨k, hk⟩ := hm
  have hk' : f ^ k = m := hk
  have heq' : (algebraMap Γ(X, (V : X.Opens)) Γ(X, X.basicOpen f)) (a * m)
      = (algebraMap Γ(X, (V : X.Opens)) Γ(X, X.basicOpen f)) c := by
    simpa using heq
  obtain ⟨d, hd⟩ :=
    (IsLocalization.eq_iff_exists (Submonoid.powers f) Γ(X, X.basicOpen f)).mp heq'
  obtain ⟨j, hj⟩ := d.2
  have hj' : f ^ j = (d : Γ(X, (V : X.Opens))) := hj
  refine ⟨j + k, ?_⟩
  have hmul : f ^ (j + k) * a = (d : Γ(X, (V : X.Opens))) * c := by
    rw [pow_add, hj', hk', mul_assoc, mul_comm m a]
    exact hd
  rw [smul_eq_mul, hmul]
  exact Ideal.mul_mem_left _ _ hc

theorem le_of_sheaf_comap_lem {ι : Type v} (U : ι → B.Opens)
    (hU : ∀ b : ↥B, ∃ i, b ∈ U i) (J K : B.IdealSheafData)
    (h : ∀ i, J.comap (U i).ι ≤ K.comap (U i).ι) : J ≤ K := by
  show ∀ V : B.affineOpens, J.ideal V ≤ K.ideal V
  intro V a ha
  have h_step_24819 : IsAffineOpen (V : B.Opens) := V.2
  have h_step_26873 : Ideal.span {f : Γ(B, (V : B.Opens)) | ∃ i, B.basicOpen f ≤ U i} = ⊤ := by
    refine ideal_eq_of_scheme_lem_6 h_step_24819 _ ?_
    intro x hx
    obtain ⟨i, hi⟩ := hU x
    obtain ⟨f, h_step_48416, hxf⟩ :=
      AlgebraicGeometry.IsAffineOpen.exists_basicOpen_le h_step_24819 (⟨x, hi⟩ : ↥(U i)) hx
    exact ⟨f, ⟨i, h_step_48416⟩, hxf⟩
  refine Submodule.mem_of_span_eq_top_of_smul_pow_mem (K.ideal V) _ h_step_26873 a ?_
  rintro ⟨f, i, h_step_48416⟩
  have hcomap : J.comap (B.basicOpen f).ι ≤ K.comap (B.basicOpen f).ι :=
    comap_le_of_scheme_sheaf_lem_2 h_step_48416 (h i)
  have h_step_30888 : J.ideal (B.affineBasicOpen f) ≤ K.ideal (B.affineBasicOpen f) :=
    le_of_scheme_sheaf_lem_44 (B.affineBasicOpen f) hcomap
  have ha' : (B.presheaf.map (homOfLE (B.basicOpen_le f)).op).hom a
      ∈ J.ideal (B.affineBasicOpen f) := by
    rw [← J.map_ideal_basicOpen V f]
    exact Ideal.mem_map_of_mem _ ha
  have ha'' := h_step_30888 ha'
  rw [← K.map_ideal_basicOpen V f] at ha''
  exact mem_of_scheme_ideal_lem_2 V (K.ideal V) f a ha''

private theorem comap_eq_of_scheme_sheaf_lem_135 {X Y : Scheme.{u}} (e : X ≅ Y) (I : Y.IdealSheafData) :
    (I.comap e.hom).comap e.inv = I := by
  rw [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id, Scheme.IdealSheafData.comap_id]

theorem le_of_sheaf_comap_lem_3 (γ : A ⟶ B)
    (hγ : AuxNs2242.AuxNs6761 γ) [AlgebraicGeometry.Surjective γ]
    (J K : B.IdealSheafData) (h : J.comap γ ≤ K.comap γ) : J ≤ K := by
  refine le_of_sheaf_comap_lem
    (fun p : { U : A.Opens // IsOpenImmersion (U.ι ≫ γ) } => schemeDef_17 γ p.1 p.2) ?_ J K ?_
  · intro b
    obtain ⟨U, hU, hb⟩ := scheme_mem_lem γ hγ b
    exact ⟨⟨U, hU⟩, hb⟩
  · rintro ⟨W, hW⟩
    show J.comap (schemeDef_17 γ W hW).ι ≤ K.comap (schemeDef_17 γ W hW).ι
    have key : ∀ L : B.IdealSheafData,
        (L.comap (schemeDef_17 γ W hW).ι).comap (schemeDef_278 γ W hW).hom
          = (L.comap γ).comap W.ι := by
      intro L
      rw [← Scheme.IdealSheafData.comap_comp, eq_of_scheme_lem_18,
        ← Scheme.IdealSheafData.comap_comp]
    have h1 : (J.comap (schemeDef_17 γ W hW).ι).comap (schemeDef_278 γ W hW).hom
        ≤ (K.comap (schemeDef_17 γ W hW).ι).comap (schemeDef_278 γ W hW).hom := by
      rw [key J, key K]
      exact Scheme.IdealSheafData.comap_mono W.ι h
    have h2 : ((J.comap (schemeDef_17 γ W hW).ι).comap (schemeDef_278 γ W hW).hom).comap
          (schemeDef_278 γ W hW).inv
        ≤ ((K.comap (schemeDef_17 γ W hW).ι).comap (schemeDef_278 γ W hW).hom).comap
          (schemeDef_278 γ W hW).inv :=
      Scheme.IdealSheafData.comap_mono (schemeDef_278 γ W hW).inv h1
    rwa [comap_eq_of_scheme_sheaf_lem_135, comap_eq_of_scheme_sheaf_lem_135] at h2

private theorem of_scheme_lem_444 {X Y : Scheme.{u}} (U : X.Opens) (g : X ⟶ Y)
    (hg : AlgebraicGeometry.Smooth g) : AlgebraicGeometry.Smooth (U.ι ≫ g) := by
  have : AlgebraicGeometry.Smooth g := hg
  infer_instance

private theorem of_scheme_lem_122 {X Y Z : Scheme.{u}} (e : X ≅ Y) (k : Y ⟶ Z)
    (hk : AlgebraicGeometry.Smooth (e.hom ≫ k)) : AlgebraicGeometry.Smooth k := by
  have : AlgebraicGeometry.Smooth (e.hom ≫ k) := hk
  have h2 : AlgebraicGeometry.Smooth (e.inv ≫ e.hom ≫ k) := inferInstance
  rwa [← Category.assoc, e.inv_hom_id, Category.id_comp] at h2

theorem of_scheme_lem_458 {S : Scheme.{u}} (γ : A ⟶ B) (f : B ⟶ S)
    [IsZariskiLocalAtSource (@AlgebraicGeometry.Smooth.{u})]
    [AlgebraicGeometry.Surjective γ]
    (hγ : AuxNs2242.AuxNs6761 γ)
    (h : AlgebraicGeometry.Smooth (γ ≫ f)) : AlgebraicGeometry.Smooth f := by
  choose U hU hmem using fun b : ↥B => scheme_mem_lem γ hγ b
  have htop : (⨆ b : ↥B, schemeDef_17 γ (U b) (hU b)) = ⊤ := by
    refine le_antisymm le_top ?_
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hmem x⟩
  have aux_sym_4595 : ∀ b : ↥B, AlgebraicGeometry.Smooth ((schemeDef_17 γ (U b) (hU b)).ι ≫ f) := by
    intro b
    refine of_scheme_lem_122 (schemeDef_278 γ (U b) (hU b))
      ((schemeDef_17 γ (U b) (hU b)).ι ≫ f) ?_
    rw [eq_of_scheme_lem_135 γ (U b) (hU b) f]
    exact of_scheme_lem_444 (U b) (γ ≫ f) h
  exact IsZariskiLocalAtSource.of_iSup_eq_top _ htop aux_sym_4595

private theorem of_scheme_lem_75 {X Y W : Scheme.{u}} (g : X ⟶ Y)
    (hg : AuxNs2242.AuxNs6761 g) (t : W ⟶ Y) :
    AuxNs2242.AuxNs6761 (Limits.pullback.snd g t) := by
  intro x
  obtain ⟨V, hxV, hV⟩ := hg ((Limits.pullback.fst g t).base x)
  have : IsOpenImmersion (V.ι ≫ g) := hV
  refine ⟨(Limits.pullback.fst g t) ⁻¹ᵁ V, hxV, ?_⟩
  have hsq : CategoryTheory.IsPullback
      (Limits.pullback.fst g t ∣_ V)
      (((Limits.pullback.fst g t) ⁻¹ᵁ V).ι ≫ Limits.pullback.snd g t)
      (V.ι ≫ g) t :=
    (AlgebraicGeometry.isPullback_morphismRestrict (Limits.pullback.fst g t) V).paste_vert
      (CategoryTheory.IsPullback.of_hasPullback g t)
  rw [← hsq.isoPullback_hom_snd]
  infer_instance

theorem of_scheme_sheaf_lem_228 {S : Scheme.{u}} (γ : A ⟶ B) (f : B ⟶ S)
    (Z : B.IdealSheafData)
    [IsZariskiLocalAtSource (@AlgebraicGeometry.Smooth.{u})]
    [AlgebraicGeometry.Surjective γ]
    (hγ : AuxNs2242.AuxNs6761 γ)
    (h : AlgebraicGeometry.Smooth ((Z.comap γ).subschemeι ≫ γ ≫ f)) :
    AlgebraicGeometry.Smooth (Z.subschemeι ≫ f) := by
  have h1 : AlgebraicGeometry.Smooth (Limits.pullback.fst γ Z.subschemeι ≫ γ ≫ f) := by
    refine of_scheme_lem_122 (Z.comapIso γ)
      (Limits.pullback.fst γ Z.subschemeι ≫ γ ≫ f) ?_
    rw [← Category.assoc, Scheme.IdealSheafData.comapIso_hom_fst Z γ]
    exact h
  have h2 : AlgebraicGeometry.Smooth
      (Limits.pullback.snd γ Z.subschemeι ≫ Z.subschemeι ≫ f) := by
    rw [← Category.assoc, ← Limits.pullback.condition, Category.assoc]
    exact h1
  exact of_scheme_lem_458 (Limits.pullback.snd γ Z.subschemeι) (Z.subschemeι ≫ f)
    (of_scheme_lem_75 γ hγ Z.subschemeι) h2

private theorem eq_of_scheme_lem_97 {X Y : Scheme.{u}} {k : Type u} [Field k]
    (q : Y ⟶ Spec (CommRingCat.of k)) (γ : X ⟶ Y) {V W : X.Opens} (hWV : W ≤ V)
    (hW : IsOpenImmersion (W.ι ≫ γ)) {m : ℕ} (c : AuxNs4495 (γ ≫ q) V m) :
    ((schemeDef_278 γ W hW).inv ≫ X.homOfLE hWV ≫ c.map) ≫ schemeDef_107 k m
      = (schemeDef_17 γ W hW).ι ≫ q := by
  have h1 : (X.homOfLE hWV ≫ c.map) ≫ schemeDef_107 k m = W.ι ≫ γ ≫ q := by
    calc (X.homOfLE hWV ≫ c.map) ≫ schemeDef_107 k m
        = X.homOfLE hWV ≫ c.map ≫ schemeDef_107 k m := Category.assoc _ _ _
      _ = X.homOfLE hWV ≫ V.ι ≫ γ ≫ q := by rw [c.fld_2632]
      _ = (X.homOfLE hWV ≫ V.ι) ≫ γ ≫ q := (Category.assoc _ _ _).symm
      _ = W.ι ≫ γ ≫ q := by rw [Scheme.homOfLE_ι]
  calc ((schemeDef_278 γ W hW).inv ≫ X.homOfLE hWV ≫ c.map) ≫ schemeDef_107 k m
      = (schemeDef_278 γ W hW).inv ≫ (X.homOfLE hWV ≫ c.map) ≫ schemeDef_107 k m := by
        simp only [Category.assoc]
    _ = (schemeDef_278 γ W hW).inv ≫ W.ι ≫ γ ≫ q := by rw [h1]
    _ = (schemeDef_17 γ W hW).ι ≫ q := eq_of_scheme_lem_163 γ W hW q

private theorem of_scheme_lem_343 {X Y : Scheme.{u}} {k : Type u} [Field k]
    (q : Y ⟶ Spec (CommRingCat.of k)) (γ : X ⟶ Y) {V W : X.Opens} (hWV : W ≤ V)
    (hW : IsOpenImmersion (W.ι ≫ γ)) {m : ℕ} (c : AuxNs4495 (γ ≫ q) V m) :
    AlgebraicGeometry.Etale ((schemeDef_278 γ W hW).inv ≫ X.homOfLE hWV ≫ c.map) := by
  have : AlgebraicGeometry.Etale c.map := c.fld_2378
  have : IsOpenImmersion (schemeDef_278 γ W hW).inv := inferInstance
  infer_instance

private noncomputable def schemeDef_55 {X Y : Scheme.{u}} {k : Type u} [Field k]
    (q : Y ⟶ Spec (CommRingCat.of k)) (γ : X ⟶ Y) {V W : X.Opens} (hWV : W ≤ V)
    (hW : IsOpenImmersion (W.ι ≫ γ)) {m : ℕ} (c : AuxNs4495 (γ ≫ q) V m) :
    AuxNs4495 q (schemeDef_17 γ W hW) m where
  map := (schemeDef_278 γ W hW).inv ≫ X.homOfLE hWV ≫ c.map
  fld_2632 := eq_of_scheme_lem_97 q γ hWV hW c
  fld_2378 := of_scheme_lem_343 q γ hWV hW c

private theorem comap_eq_of_scheme_finset_lem_5 {X Y : Scheme.{u}} {k : Type u} [Field k]
    (q : Y ⟶ Spec (CommRingCat.of k)) (γ : X ⟶ Y) {V W : X.Opens} (hWV : W ≤ V)
    (hW : IsOpenImmersion (W.ι ≫ γ)) {m : ℕ} (c : AuxNs4495 (γ ≫ q) V m)
    (T : Finset (Fin m)) :
    (schemeDef_55 q γ hWV hW c).finsetDef_119 T
      = ((c.finsetDef_119 T).comap (X.homOfLE hWV)).comap (schemeDef_278 γ W hW).inv := by
  have e1 : ((c.finsetDef_119 T).comap (X.homOfLE hWV)).comap (schemeDef_278 γ W hW).inv
      = (c.finsetDef_119 T).comap ((schemeDef_278 γ W hW).inv ≫ X.homOfLE hWV) := by
    rw [← Scheme.IdealSheafData.comap_comp]
  have e2 : (c.finsetDef_119 T).comap ((schemeDef_278 γ W hW).inv ≫ X.homOfLE hWV)
      = (schemeSheafIdealDef k m T).comap
          (((schemeDef_278 γ W hW).inv ≫ X.homOfLE hWV) ≫ c.map) := by
    rw [AuxNs4495.comap_eq_of_scheme_finset_lem_2, ← Scheme.IdealSheafData.comap_comp]
  have aux_sym_7858 : (schemeSheafIdealDef k m T).comap
        (((schemeDef_278 γ W hW).inv ≫ X.homOfLE hWV) ≫ c.map)
      = (schemeDef_55 q γ hWV hW c).finsetDef_119 T :=
    congrArg (fun g => (schemeSheafIdealDef k m T).comap g)
      (Category.assoc (schemeDef_278 γ W hW).inv (X.homOfLE hWV) c.map)
  exact ((e1.trans e2).trans aux_sym_7858).symm

private theorem comap_eq_of_scheme_sheaf_lem_45 {X Y : Scheme.{u}} (γ : X ⟶ Y) {V W : X.Opens}
    (hWV : W ≤ V) (hW : IsOpenImmersion (W.ι ≫ γ)) (J : Y.IdealSheafData) :
    schemeSheafComapDef_13 J (schemeDef_17 γ W hW)
      = ((schemeSheafComapDef_13 (J.comap γ) V).comap (X.homOfLE hWV)).comap
          (schemeDef_278 γ W hW).inv := by
  have hcomp : (((schemeDef_278 γ W hW).inv ≫ X.homOfLE hWV) ≫ V.ι) ≫ γ
      = (schemeDef_17 γ W hW).ι := by
    calc (((schemeDef_278 γ W hW).inv ≫ X.homOfLE hWV) ≫ V.ι) ≫ γ
        = (schemeDef_278 γ W hW).inv ≫ (X.homOfLE hWV ≫ V.ι) ≫ γ := by
          simp only [Category.assoc]
      _ = (schemeDef_278 γ W hW).inv ≫ W.ι ≫ γ := by rw [Scheme.homOfLE_ι]
      _ = (schemeDef_17 γ W hW).ι := eq_of_scheme_lem_528 γ W hW
  have e1 : (((J.comap γ).comap V.ι).comap (X.homOfLE hWV)).comap (schemeDef_278 γ W hW).inv
      = ((J.comap γ).comap V.ι).comap ((schemeDef_278 γ W hW).inv ≫ X.homOfLE hWV) := by
    rw [← Scheme.IdealSheafData.comap_comp]
  have e2 : ((J.comap γ).comap V.ι).comap ((schemeDef_278 γ W hW).inv ≫ X.homOfLE hWV)
      = (J.comap γ).comap (((schemeDef_278 γ W hW).inv ≫ X.homOfLE hWV) ≫ V.ι) := by
    rw [← Scheme.IdealSheafData.comap_comp]
  have aux_sym_7858 : (J.comap γ).comap (((schemeDef_278 γ W hW).inv ≫ X.homOfLE hWV) ≫ V.ι)
      = J.comap ((((schemeDef_278 γ W hW).inv ≫ X.homOfLE hWV) ≫ V.ι) ≫ γ) := by
    rw [← Scheme.IdealSheafData.comap_comp]
  have aux_sym_755 : J.comap ((((schemeDef_278 γ W hW).inv ≫ X.homOfLE hWV) ≫ V.ι) ≫ γ)
      = J.comap (schemeDef_17 γ W hW).ι := by rw [hcomp]
  show J.comap (schemeDef_17 γ W hW).ι
      = (((J.comap γ).comap V.ι).comap (X.homOfLE hWV)).comap (schemeDef_278 γ W hW).inv
  exact ((e1.trans e2).trans (aux_sym_7858.trans aux_sym_755)).symm

theorem of_scheme_sheaf_lem_275 {k : Type u} [Field k] (p : B ⟶ Spec (CommRingCat.of k))
    (γ : A ⟶ B) [AlgebraicGeometry.Surjective γ]
    (hγ : AuxNs2242.AuxNs6761 γ)
    (Z : B.IdealSheafData) (L : List B.IdealSheafData)
    (h : AuxNs3933 (γ ≫ p) (Z.comap γ) (L.map (fun D => D.comap γ))) :
    AuxNs3933 p Z L := by
  intro x hx
  obtain ⟨a, ha⟩ := AlgebraicGeometry.Surjective.surj (f := γ) x
  have h_step_20675 : a ∈ (Z.comap γ).support := by
    rw [← iff_of_sheaf_lem_11]
    refine le_trans ?_ (comap_le_of_scheme_sheaf_lem_20 γ Z a)
    rw [ha]
    exact (iff_of_sheaf_lem_11 Z x).mpr hx
  obtain ⟨V, h_step_34449, m, c, aux_sym_10778, S, hinj, hnone, hsome, h_step_14523⟩ := h a h_step_20675
  obtain ⟨aux_sym_7338, h_step_32712, h_step_23455⟩ := hγ a
  have h_step_45550 : IsOpenImmersion (aux_sym_7338.ι ≫ γ) := h_step_23455
  have hWV : V ⊓ aux_sym_7338 ≤ V := inf_le_left
  have hWU : V ⊓ aux_sym_7338 ≤ aux_sym_7338 := inf_le_right
  have h_step_24638 : a ∈ V ⊓ aux_sym_7338 := ⟨h_step_34449, h_step_32712⟩
  have h_step_35524 : (V ⊓ aux_sym_7338).ι ≫ γ = A.homOfLE hWU ≫ aux_sym_7338.ι ≫ γ := by
    calc (V ⊓ aux_sym_7338).ι ≫ γ = (A.homOfLE hWU ≫ aux_sym_7338.ι) ≫ γ := by rw [Scheme.homOfLE_ι]
      _ = A.homOfLE hWU ≫ aux_sym_7338.ι ≫ γ := Category.assoc _ _ _
  have hW : IsOpenImmersion ((V ⊓ aux_sym_7338).ι ≫ γ) := by
    rw [h_step_35524]
    infer_instance
  have hmem : a ∈ Set.range ⇑(V ⊓ aux_sym_7338).ι.base := by
    rw [Scheme.Opens.range_ι]
    exact h_step_24638
  obtain ⟨w, hw⟩ := hmem
  have hxP : x ∈ schemeDef_17 γ (V ⊓ aux_sym_7338) hW := by
    refine (iff_of_scheme_lem_24 γ (V ⊓ aux_sym_7338) hW x).mpr ⟨w, ?_⟩
    have hc : ((V ⊓ aux_sym_7338).ι ≫ γ).base w = γ.base ((V ⊓ aux_sym_7338).ι.base w) := by simp
    rw [hc, hw, ha]
  have hlen : (L.map (fun D => D.comap γ)).length = L.length := by simp
  refine ⟨schemeDef_17 γ (V ⊓ aux_sym_7338) hW, hxP, m, schemeDef_55 p γ hWV hW c, aux_sym_10778, S,
    ?_, ?_, ?_, ?_⟩
  · intro i hi j hj t hti aux_sym_3332
    exact hinj i (by rw [hlen]; exact hi) j (by rw [hlen]; exact hj) t hti aux_sym_3332
  · intro i hi hni
    have hi' : i < (L.map (fun D => D.comap γ)).length := by rw [hlen]; exact hi
    have h2 : (L.map (fun D => D.comap γ))[i]'hi' = (L[i]'hi).comap γ := by simp
    have h1 := hnone i hi' hni
    rw [h2] at h1
    rw [comap_eq_of_scheme_sheaf_lem_45 γ hWV hW (L[i]'hi), h1, Scheme.IdealSheafData.comap_top,
      Scheme.IdealSheafData.comap_top]
  · intro i hi t hti
    have hi' : i < (L.map (fun D => D.comap γ)).length := by rw [hlen]; exact hi
    have h2 : (L.map (fun D => D.comap γ))[i]'hi' = (L[i]'hi).comap γ := by simp
    have h1 := hsome i hi' t hti
    rw [h2] at h1
    rw [comap_eq_of_scheme_sheaf_lem_45 γ hWV hW (L[i]'hi), h1, comap_eq_of_scheme_finset_lem_5]
  · rw [comap_eq_of_scheme_sheaf_lem_45 γ hWV hW Z, h_step_14523, comap_eq_of_scheme_finset_lem_5]

private theorem aux_lem_25327 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} [AlgebraicGeometry.Smooth p]
    (t : AuxNs3839 p I m E) :
    ∀ i : ℕ, i ≤ t.length → AlgebraicGeometry.Smooth (t.proj i ≫ p) := by
  intro i
  induction i with
  | zero =>
      intro _
      rw [t.proj_zero]
      infer_instance
  | succ j ih =>
      intro hi
      have hj : j < t.length := hi
      have := ih (le_of_lt hj)
      have he : t.proj (j + 1) ≫ p = t.map j ≫ t.proj j ≫ p := by
        rw [t.aux_sym_4439 j, Category.assoc]
      rw [he]
      exact aux_lem_11688 (t.aux_sym_2162 j hj) (t.fld_1324 j hj)

private theorem le_of_scheme_sheaf_lem_17 {k : Type u} [Field k] {X X' : Scheme.{u}}
    {q : X' ⟶ Spec (CommRingCat.of k)} {g : X' ⟶ X} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} {d : AuxStruct155 X}
    (t : AuxNs3839 q (I.comap g) m (E.map fun A => A.comap g))
    (D : AuxNs3524 g t.auxDef_2183.toAuxStruct71 d.auxDef_203) :
    ∀ (i : ℕ) (hi : i ≤ t.length), t.comapDef_16 D i hi ≫ d.proj i = t.proj i ≫ g := by
  intro i
  induction i with
  | zero =>
      intro hi
      rw [AuxStruct155.aux_eq_lem_45, t.proj_zero]
      exact t.eq_of_comap_lem_4 D
  | succ j ih =>
      intro hi
      have hj : j < t.length := hi
      have h1 : t.comapDef_16 D (j + 1) hi ≫ d.map j = t.map j ≫ t.comapDef_16 D j (le_of_lt hj) :=
        t.le_of_comap_lem_4 D j hj
      have h2 : t.comapDef_16 D j (le_of_lt hj) ≫ d.proj j = t.proj j ≫ g := ih (le_of_lt hj)
      calc t.comapDef_16 D (j + 1) hi ≫ d.proj (j + 1)
          = t.comapDef_16 D (j + 1) hi ≫ d.map j ≫ d.proj j := by rw [AuxStruct155.aux_sym_4439]
        _ = (t.comapDef_16 D (j + 1) hi ≫ d.map j) ≫ d.proj j := (Category.assoc _ _ _).symm
        _ = (t.map j ≫ t.comapDef_16 D j (le_of_lt hj)) ≫ d.proj j := by rw [h1]
        _ = t.map j ≫ t.comapDef_16 D j (le_of_lt hj) ≫ d.proj j := Category.assoc _ _ _
        _ = t.map j ≫ t.proj j ≫ g := by rw [h2]
        _ = (t.map j ≫ t.proj j) ≫ g := (Category.assoc _ _ _).symm
        _ = t.proj (j + 1) ≫ g := by rw [t.aux_sym_4439 j]

private theorem le_of_scheme_sheaf_lem_19 {k : Type u} [Field k] [CharZero k] {X X' : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {g : X' ⟶ X}
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.Flat g] [AlgebraicGeometry.Surjective g]
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} {d : AuxStruct155 X}
    (t : AuxNs3839 (g ≫ p) (I.comap g) m (E.map fun A => A.comap g))
    (D : AuxNs3524 g t.auxDef_2183.toAuxStruct71 d.auxDef_203)
    (hcomp : ∀ (i : ℕ) (hi : i ≤ t.length),
      AuxNs2242.AuxNs6761 (D.comp i (t.le_of_scheme_sheaf_lem_31 hi)))
    (i : ℕ) (hi : i < t.length)
    (hmt : t.ideal i = (d.schemeSheafComapDef_4 I m i).comap (t.comapDef_16 D i (le_of_lt hi))) :
    d.schemeSheafComapDef_4 I m i ≤ d.center i ^ m := by
  have : AlgebraicGeometry.Smooth (t.proj i ≫ g ≫ p) := aux_lem_25327 t i (le_of_lt hi)
  have aux_sym_10764 : t.ideal i ≤ t.center i ^ m :=
    le_of_scheme_sheaf_lem_56 (t.proj i ≫ g ≫ p) (t.center i) (t.ideal i) (t.boundary i)
      (t.aux_sym_2162 i hi) m (t.fld_1330 i hi)
  have : AlgebraicGeometry.Surjective (t.comapDef_16 D i (le_of_lt hi)) :=
    t.surjective_of_comap_lem D i (le_of_lt hi)
  have hc : (d.center i).comap (t.comapDef_16 D i (le_of_lt hi)) = t.center i :=
    (t.comap_eq_lem_13 D i hi).symm
  refine le_of_sheaf_comap_lem_3 (t.comapDef_16 D i (le_of_lt hi)) (hcomp i (le_of_lt hi)) _ _ ?_
  calc (d.schemeSheafComapDef_4 I m i).comap (t.comapDef_16 D i (le_of_lt hi))
      = t.ideal i := hmt.symm
    _ ≤ t.center i ^ m := aux_sym_10764
    _ = ((d.center i).comap (t.comapDef_16 D i (le_of_lt hi))) ^ m := by rw [hc]
    _ = (d.center i ^ m).comap (t.comapDef_16 D i (le_of_lt hi)) :=
        (Scheme.IdealSheafData.comap_eq_of_sheaf_lem_2 (d.center i) (t.comapDef_16 D i (le_of_lt hi)) m).symm

private theorem comap_le_of_scheme_sheaf_lem_6 {k : Type u} [Field k] [CharZero k] {X X' : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {g : X' ⟶ X}
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.Flat g] [AlgebraicGeometry.Surjective g]
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} {d : AuxStruct155 X}
    (t : AuxNs3839 (g ≫ p) (I.comap g) m (E.map fun A => A.comap g))
    (D : AuxNs3524 g t.auxDef_2183.toAuxStruct71 d.auxDef_203)
    (h_step_3918 : ∀ i ≤ d.length, IsLocallyNoetherian (d.obj i))
    (hcomp : ∀ (i : ℕ) (hi : i ≤ t.length),
      AuxNs2242.AuxNs6761 (D.comp i (t.le_of_scheme_sheaf_lem_31 hi))) :
    ∀ (i : ℕ) (hi : i ≤ t.length),
      t.ideal i = (d.schemeSheafComapDef_4 I m i).comap (t.comapDef_16 D i hi) := by
  have hlen : t.length = d.length := t.eq_of_comap_lem_6 D
  intro i
  induction i with
  | zero =>
      intro hi
      have h0 : t.comapDef_16 D 0 hi ≫ d.isoZero.hom = t.isoZero.hom ≫ g := t.eq_of_comap_lem_4 D
      calc t.ideal 0 = (I.comap g).comap t.isoZero.hom := t.aux_sym_3230
        _ = I.comap (t.isoZero.hom ≫ g) := by rw [← Scheme.IdealSheafData.comap_comp]
        _ = I.comap (t.comapDef_16 D 0 hi ≫ d.isoZero.hom) := by rw [h0]
        _ = (I.comap d.isoZero.hom).comap (t.comapDef_16 D 0 hi) := by
              rw [Scheme.IdealSheafData.comap_comp]
        _ = (d.schemeSheafComapDef_4 I m 0).comap (t.comapDef_16 D 0 hi) := by rw [AuxStruct155.comap_eq_of_scheme_sheaf_lem_220]
  | succ j ih =>
      intro hi
      have hj : j < t.length := hi
      have h_step_13601 : t.ideal j = (d.schemeSheafComapDef_4 I m j).comap (t.comapDef_16 D j (le_of_lt hj)) :=
        ih (le_of_lt hj)
      have hle : d.schemeSheafComapDef_4 I m j ≤ d.center j ^ m :=
        le_of_scheme_sheaf_lem_19 t D hcomp j hj h_step_13601
      have h_step_4516 : j < d.length := by rw [← hlen]; exact hj
      have h_step_47631 : j + 1 ≤ d.length := h_step_4516
      have : IsLocallyNoetherian (d.obj (j + 1)) := h_step_3918 (j + 1) h_step_47631
      obtain ⟨B, hB, -⟩ := sheaf_comap_eq_lem_2 (d.map j) (d.center j)
        (d.schemeSheafComapDef_4 I m j) m (d.fld_1324 j h_step_4516) hle
      have h_step_2331 : schemeSheafComapDef_21 (d.map j) (d.center j) ^ m * d.schemeSheafComapDef_4 I m (j + 1)
          = (d.schemeSheafComapDef_4 I m j).comap (d.map j) := d.comap_of_scheme_sheaf_lem_29 I m j ⟨B, hB⟩
      have aux_sym_7610 : t.comapDef_16 D (j + 1) hi ≫ d.map j = t.map j ≫ t.comapDef_16 D j (le_of_lt hj) :=
        t.le_of_comap_lem_4 D j hj
      have h_step_36500 : schemeSheafComapDef_21 (t.map j) (t.center j)
          = (schemeSheafComapDef_21 (d.map j) (d.center j)).comap (t.comapDef_16 D (j + 1) hi) :=
        t.comap_le_lem_6 D j hj
      have key : schemeSheafComapDef_21 (t.map j) (t.center j) ^ m * t.ideal (j + 1)
          = schemeSheafComapDef_21 (t.map j) (t.center j) ^ m *
              (d.schemeSheafComapDef_4 I m (j + 1)).comap (t.comapDef_16 D (j + 1) hi) := by
        calc schemeSheafComapDef_21 (t.map j) (t.center j) ^ m * t.ideal (j + 1)
            = (t.ideal j).comap (t.map j) := t.fld_2193 j hj
          _ = ((d.schemeSheafComapDef_4 I m j).comap (t.comapDef_16 D j (le_of_lt hj))).comap (t.map j) := by
              rw [h_step_13601]
          _ = (d.schemeSheafComapDef_4 I m j).comap (t.map j ≫ t.comapDef_16 D j (le_of_lt hj)) := by
              rw [← Scheme.IdealSheafData.comap_comp]
          _ = (d.schemeSheafComapDef_4 I m j).comap (t.comapDef_16 D (j + 1) hi ≫ d.map j) := by rw [aux_sym_7610]
          _ = ((d.schemeSheafComapDef_4 I m j).comap (d.map j)).comap (t.comapDef_16 D (j + 1) hi) := by
              rw [Scheme.IdealSheafData.comap_comp]
          _ = (schemeSheafComapDef_21 (d.map j) (d.center j) ^ m *
                d.schemeSheafComapDef_4 I m (j + 1)).comap (t.comapDef_16 D (j + 1) hi) := by rw [h_step_2331]
          _ = (schemeSheafComapDef_21 (d.map j) (d.center j) ^ m).comap (t.comapDef_16 D (j + 1) hi) *
                (d.schemeSheafComapDef_4 I m (j + 1)).comap (t.comapDef_16 D (j + 1) hi) :=
              Scheme.IdealSheafData.aux_sym_10190 _ _ _
          _ = ((schemeSheafComapDef_21 (d.map j) (d.center j)).comap (t.comapDef_16 D (j + 1) hi)) ^ m *
                (d.schemeSheafComapDef_4 I m (j + 1)).comap (t.comapDef_16 D (j + 1) hi) := by
              rw [Scheme.IdealSheafData.comap_eq_of_sheaf_lem_2]
          _ = schemeSheafComapDef_21 (t.map j) (t.center j) ^ m *
                (d.schemeSheafComapDef_4 I m (j + 1)).comap (t.comapDef_16 D (j + 1) hi) := by rw [h_step_36500]
      exact eq_of_scheme_sheaf_lem_365
        (of_scheme_sheaf_lem_269 (t.fld_1324 j hj)) m key

private theorem of_scheme_sheaf_lem_189 {k : Type u} [Field k] [CharZero k]
    {X X' : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) (g : X' ⟶ X)
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.Flat g] [AlgebraicGeometry.Surjective g]
    [IsZariskiLocalAtSource (@AlgebraicGeometry.Smooth.{u})]
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) (d : AuxStruct155 X)
    (t : AuxNs3839 (g ≫ p) (I.comap g) m (E.map fun A => A.comap g))
    (D : AuxNs3524 g t.auxDef_2183.toAuxStruct71 d.auxDef_203)
    (h_step_3918 : ∀ i ≤ d.length, IsLocallyNoetherian (d.obj i))
    (h_step_41961 : ∀ i ≤ t.length, IsLocallyNoetherian (t.obj i))
    (hcomp : ∀ (i : ℕ) (hi : i ≤ t.length),
      AuxNs2242.AuxNs6761 (D.comp i (t.le_of_scheme_sheaf_lem_31 hi))) :
    d.AuxNs5738 p I m E := by
  have hlen : t.length = d.length := t.eq_of_comap_lem_6 D
  have h_step_8903 : ∀ (i : ℕ) (hi : i ≤ t.length),
      t.ideal i = (d.schemeSheafComapDef_4 I m i).comap (t.comapDef_16 D i hi) :=
    comap_le_of_scheme_sheaf_lem_6 t D h_step_3918 hcomp
  have hle : ∀ i : ℕ, i < t.length → d.schemeSheafComapDef_4 I m i ≤ d.center i ^ m := by
    intro i hi
    exact le_of_scheme_sheaf_lem_19 t D hcomp i hi (h_step_8903 i (le_of_lt hi))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i aux_sym_8526
    have hi : i < t.length := by rw [hlen]; exact aux_sym_8526
    have h_step_36811 : i + 1 ≤ d.length := aux_sym_8526
    have : IsLocallyNoetherian (d.obj (i + 1)) := h_step_3918 (i + 1) h_step_36811
    obtain ⟨B, hB, -⟩ := sheaf_comap_eq_lem_2 (d.map i) (d.center i)
      (d.schemeSheafComapDef_4 I m i) m (d.fld_1324 i aux_sym_8526) (hle i hi)
    exact ⟨B, hB⟩
  · intro i aux_sym_8526
    have hi : i < t.length := by rw [hlen]; exact aux_sym_8526
    exact subset_of_scheme_sheaf_lem_15 (d.center i) (d.schemeSheafComapDef_4 I m i) m (hle i hi)
  · intro i aux_sym_8526
    have hi : i < t.length := by rw [hlen]; exact aux_sym_8526
    have : AlgebraicGeometry.Surjective (t.comapDef_16 D i (le_of_lt hi)) :=
      t.surjective_of_comap_lem D i (le_of_lt hi)
    refine of_scheme_sheaf_lem_228 (t.comapDef_16 D i (le_of_lt hi)) (d.proj i ≫ p) (d.center i)
      (hcomp i (le_of_lt hi)) ?_
    have hc : (d.center i).comap (t.comapDef_16 D i (le_of_lt hi)) = t.center i :=
      (t.comap_eq_lem_13 D i hi).symm
    have hpr : t.comapDef_16 D i (le_of_lt hi) ≫ d.proj i ≫ p = t.proj i ≫ g ≫ p := by
      rw [← Category.assoc, le_of_scheme_sheaf_lem_17 t D i (le_of_lt hi), Category.assoc]
    rw [hc, hpr]
    exact t.aux_sym_4760 i hi
  · intro i aux_sym_8526
    have hi : i < t.length := by rw [hlen]; exact aux_sym_8526
    have : AlgebraicGeometry.Surjective (t.comapDef_16 D i (le_of_lt hi)) :=
      t.surjective_of_comap_lem D i (le_of_lt hi)
    refine of_scheme_sheaf_lem_275 (d.proj i ≫ p) (t.comapDef_16 D i (le_of_lt hi))
      (hcomp i (le_of_lt hi)) (d.center i) (d.aux_sym_5934 E i) ?_
    have hc : (d.center i).comap (t.comapDef_16 D i (le_of_lt hi)) = t.center i :=
      (t.comap_eq_lem_13 D i hi).symm
    have hb : (d.aux_sym_5934 E i).map (fun A => A.comap (t.comapDef_16 D i (le_of_lt hi))) = t.boundary i :=
      (t.comap_eq_lem_18 D h_step_3918 h_step_41961 i (le_of_lt hi)).symm
    have hpr : t.comapDef_16 D i (le_of_lt hi) ≫ d.proj i ≫ p = t.proj i ≫ g ≫ p := by
      rw [← Category.assoc, le_of_scheme_sheaf_lem_17 t D i (le_of_lt hi), Category.assoc]
    rw [hc, hb, hpr]
    exact t.aux_sym_2162 i hi

theorem aux_lem_28582 (hinv : SchemeSheafListStruct6.{u}) (P : ℕ → Prop)
    (h_step_55668 : ℕ → AuxNs588.{u}) (T : AuxNs6492.{u})
    (h : AuxNs2242.AuxNs327 P T)
    [CharZero T.base]
    [AlgebraicGeometry.Smooth T.aux_sym_535]
    [AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535]
    [AlgebraicGeometry.Smooth (AuxNs3509.auxDef_11962 T h.valid)]
    [AlgebraicGeometry.Surjective (AuxNs3509.auxDef_11962 T h.valid)]
    [IsZariskiLocalAtSource (@AlgebraicGeometry.Smooth.{u})]
    (h_step_34730 : AuxNs2242.AuxNs6761 (AuxNs3509.auxDef_11962 T h.valid))
    (h_step_609 : 1 ≤ AuxNs3509.auxDef_11811 T)
    (d : AuxStruct155 T.scheme)
    (hpb : AuxNs1146 (AuxNs3509.auxDef_11962 T h.valid)
      (AuxNs2242.auxDef_524 hinv h_step_55668 T h.valid).toAuxStruct155.auxDef_203 d.auxDef_203)
    (h_step_3918 : ∀ i ≤ d.length, IsLocallyNoetherian (d.obj i))
    (h_step_41961 : ∀ i ≤ (AuxNs2242.auxDef_524 hinv h_step_55668 T h.valid).length,
      IsLocallyNoetherian ((AuxNs2242.auxDef_524 hinv h_step_55668 T h.valid).obj i))
    (hcomp : ∀ D : AuxNs3524 (AuxNs3509.auxDef_11962 T h.valid)
        (AuxNs2242.auxDef_524 hinv h_step_55668 T h.valid).auxDef_2183.toAuxStruct71 d.auxDef_203,
      ∀ (i : ℕ) (hi : i ≤ (AuxNs2242.auxDef_524 hinv h_step_55668 T h.valid).length),
        AuxNs2242.AuxNs6761
          (D.comp i ((AuxNs2242.auxDef_524 hinv h_step_55668 T h.valid).le_of_scheme_sheaf_lem_31 hi))) :
    d.AuxNs5738 T.aux_sym_535 (AuxNs3509.auxDef_710 T h.valid)
      (AuxNs3509.auxDef_11811 T) T.boundary := by
  have : AlgebraicGeometry.Flat (AuxNs3509.auxDef_11962 T h.valid) := inferInstance
  have D : AuxNs3524 (AuxNs3509.auxDef_11962 T h.valid)
      (AuxNs2242.auxDef_524 hinv h_step_55668 T h.valid).auxDef_2183.toAuxStruct71 d.auxDef_203 :=
    hpb.schemeDef_24
  exact of_scheme_sheaf_lem_189 T.aux_sym_535 (AuxNs3509.auxDef_11962 T h.valid)
    (AuxNs3509.auxDef_710 T h.valid) (AuxNs3509.auxDef_11811 T) T.boundary d
    (AuxNs2242.auxDef_524 hinv h_step_55668 T h.valid) D h_step_3918 h_step_41961 (hcomp D)

end AuxNs6572
