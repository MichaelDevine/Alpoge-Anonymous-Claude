import Mathlib
import Reductions.Scheme.SchemeSheafIdeal11
import Reductions.Scheme.SchemeSheafIdeal27

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

theorem comap_eq_of_scheme_sheaf_lem_214 {X Y : Scheme.{u}} (g : Y ⟶ X) (Z : X.IdealSheafData) :
    ∃ q : (Z.comap g).subscheme ⟶ Z.subscheme,
      q ≫ Z.subschemeι = (Z.comap g).subschemeι ≫ g := by
  have : IsClosedImmersion (Limits.pullback.fst g Z.subschemeι) := inferInstance
  have hle : Scheme.Hom.ker (Limits.pullback.fst g Z.subschemeι) ≤
      Scheme.Hom.ker (Z.comap g).subschemeι :=
    le_of_eq (Scheme.IdealSheafData.ker_subschemeι (Z.comap g)).symm
  refine ⟨IsClosedImmersion.lift (Limits.pullback.fst g Z.subschemeι)
      (Z.comap g).subschemeι hle ≫ Limits.pullback.snd g Z.subschemeι, ?_⟩
  rw [Category.assoc, ← Limits.pullback.condition, ← Category.assoc,
    IsClosedImmersion.lift_fac]

def schemeSheafComapDef_2 {X Y : Scheme.{u}} (g : Y ⟶ X) (Z : X.IdealSheafData) :
    (Z.comap g).subscheme ⟶ Z.subscheme :=
  (comap_eq_of_scheme_sheaf_lem_214 g Z).choose

@[reassoc]
theorem comap_eq_of_scheme_sheaf_lem_107 {X Y : Scheme.{u}} (g : Y ⟶ X) (Z : X.IdealSheafData) :
    schemeSheafComapDef_2 g Z ≫ Z.subschemeι = (Z.comap g).subschemeι ≫ g :=
  (comap_eq_of_scheme_sheaf_lem_214 g Z).choose_spec

private theorem of_scheme_sheaf_lem_201 {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (Z : X.IdealSheafData)
    (e : (Z.comap g).subscheme ≅ Limits.pullback g Z.subschemeι)
    (he : e.hom ≫ Limits.pullback.fst g Z.subschemeι = (Z.comap g).subschemeι)
    (q : (Z.comap g).subscheme ⟶ Z.subscheme)
    (hq : q ≫ Z.subschemeι = (Z.comap g).subschemeι ≫ g) :
    AlgebraicGeometry.Flat q := by
  have hq' : q = e.hom ≫ Limits.pullback.snd g Z.subschemeι := by
    rw [← cancel_mono Z.subschemeι, hq, Category.assoc, ← Limits.pullback.condition,
      ← Category.assoc, he]
  rw [hq']
  infer_instance

theorem of_scheme_sheaf_lem_11 {X Y : Scheme.{u}} (g : Y ⟶ X)
    [AlgebraicGeometry.Flat g] (Z : X.IdealSheafData) :
    AlgebraicGeometry.Flat (schemeSheafComapDef_2 g Z) := by
  refine of_scheme_sheaf_lem_201 g Z (Scheme.IdealSheafData.comapIso ..) ?_ _
    (comap_eq_of_scheme_sheaf_lem_107 g Z)
  exact Scheme.IdealSheafData.comapIso_hom_fst ..

instance h_step_10555 {X Y : Scheme.{u}} (g : Y ⟶ X)
    [AlgebraicGeometry.Flat g] (Z : X.IdealSheafData) :
    AlgebraicGeometry.Flat (schemeSheafComapDef_2 g Z) :=
  of_scheme_sheaf_lem_11 g Z

theorem comap_of_scheme_sheaf_lem_98 {X Y : Scheme.{u}} (g : Y ⟶ X) (Z : X.IdealSheafData)
    (y : (Z.comap g).subscheme) :
    Z.subschemeι.base ((schemeSheafComapDef_2 g Z).base y) =
      g.base ((Z.comap g).subschemeι.base y) := by
  have h := comap_eq_of_scheme_sheaf_lem_107 g Z
  have h2 : (schemeSheafComapDef_2 g Z ≫ Z.subschemeι).base y
      = ((Z.comap g).subschemeι ≫ g).base y := by rw [h]
  simpa using h2

theorem comap_eq_of_scheme_sheaf_lem_47 {X Y : Scheme.{u}} (g : Y ⟶ X)
    [AlgebraicGeometry.Flat g] (Z : X.IdealSheafData)
    (y : (Z.comap g).subscheme) (x : Z.subscheme)
    (hx : x ⤳ (schemeSheafComapDef_2 g Z).base y) :
    ∃ y' : (Z.comap g).subscheme, y' ⤳ y ∧ (schemeSheafComapDef_2 g Z).base y' = x := by
  exact AlgebraicGeometry.Flat.generalizingMap (schemeSheafComapDef_2 g Z) hx

theorem aux_mem_lem_616 {α : Type*} [TopologicalSpace α] {x y z : α}
    (hy : y ∈ connectedComponent x) (h : y ⤳ z) : z ∈ connectedComponent x := by
  have hzy : z ∈ closure ({y} : Set α) := specializes_iff_mem_closure.mp h
  have hpc : _root_.IsPreconnected (closure ({y} : Set α)) :=
    (isPreconnected_singleton : _root_.IsPreconnected ({y} : Set α)).closure
  have hsub : closure ({y} : Set α) ⊆ connectedComponent y :=
    hpc.subset_connectedComponent (subset_closure (Set.mem_singleton y))
  have hz : z ∈ connectedComponent y := hsub hzy
  rwa [← connectedComponent_eq hy] at hz

private theorem eq_of_scheme_sheaf_lem_257 {X : Scheme.{u}} (I J : X.IdealSheafData)
    (V : X.Opens) (hV : IsAffineOpen V) (hIJ : I.comap V.ι = J.comap V.ι) :
    I.ideal ⟨V, hV⟩ = J.ideal ⟨V, hV⟩ := by
  have : IsAffine V.toScheme := hV
  have main : ∀ W : X.affineOpens, (W : X.Opens) = V → I.ideal W = J.ideal W →
      I.ideal ⟨V, hV⟩ = J.ideal ⟨V, hV⟩ := by
    rintro ⟨W, h_step_45073⟩ rfl hW
    exact hW
  refine main ⟨V.ι ''ᵁ (⊤ : V.toScheme.Opens),
    (isAffineOpen_top V.toScheme).image_of_isOpenImmersion V.ι⟩
    (Scheme.Opens.ι_image_top V) ?_
  have h3 : (I.comap V.ι).ideal ⟨⊤, isAffineOpen_top _⟩
      = (J.comap V.ι).ideal ⟨⊤, isAffineOpen_top _⟩ := by rw [hIJ]
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
    Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion] at h3
  have aux_sym_8526 : (CommRingCat.Hom.hom (Scheme.Hom.appIso V.ι (⊤ : V.toScheme.Opens)).inv).comp
      (CommRingCat.Hom.hom (Scheme.Hom.appIso V.ι (⊤ : V.toScheme.Opens)).hom)
      = RingHom.id _ := by
    rw [← CommRingCat.hom_comp, (Scheme.Hom.appIso V.ι (⊤ : V.toScheme.Opens)).hom_inv_id,
      CommRingCat.hom_id]
  have hsurj : Function.Surjective
      ⇑(CommRingCat.Hom.hom (Scheme.Hom.appIso V.ι (⊤ : V.toScheme.Opens)).inv) := fun y =>
    ⟨CommRingCat.Hom.hom (Scheme.Hom.appIso V.ι (⊤ : V.toScheme.Opens)).hom y,
      DFunLike.congr_fun aux_sym_8526 y⟩
  exact Ideal.comap_injective_of_surjective _ hsurj h3

private theorem ideal_eq_of_scheme_lem_7 {X : Scheme.{u}} (W : X.affineOpens)
    (S : Set Γ(X, (W : X.Opens)))
    (hcov : ∀ x ∈ (W : X.Opens), ∃ f ∈ S, x ∈ X.basicOpen f) :
    Ideal.span S = ⊤ := by
  rw [← W.2.iSup_basicOpen_eq_self_iff]
  refine le_antisymm (iSup_le fun f => X.basicOpen_le (f : Γ(X, (W : X.Opens)))) ?_
  rw [SetLike.le_def]
  intro x hx
  obtain ⟨f, aux_sym_3593, hxf⟩ := hcov x hx
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨f, aux_sym_3593⟩, hxf⟩

private theorem mem_of_scheme_sheaf_lem_19 {X : Scheme.{u}}
    (A B : X.IdealSheafData) (W : X.affineOpens)
    (f : Γ(X, (W : X.Opens)))
    (hf : A.ideal (X.affineBasicOpen f) = B.ideal (X.affineBasicOpen f))
    (s : Γ(X, (W : X.Opens))) (hs : s ∈ A.ideal W) :
    ∃ n : ℕ, f ^ n * s ∈ B.ideal W := by
  have := W.2.isLocalization_basicOpen f
  have hA := A.map_ideal_basicOpen W f
  have hB := B.map_ideal_basicOpen W f
  rw [hf, ← hB] at hA
  have halg : (algebraMap Γ(X, (W : X.Opens)) Γ(X, X.basicOpen f))
      = CommRingCat.Hom.hom (X.presheaf.map (homOfLE (X.basicOpen_le f)).op) := rfl
  have hmem : (algebraMap Γ(X, (W : X.Opens)) Γ(X, X.basicOpen f)) s
      ∈ Ideal.map (algebraMap Γ(X, (W : X.Opens)) Γ(X, X.basicOpen f)) (B.ideal W) := by
    rw [halg, ← hA]
    exact Ideal.mem_map_of_mem _ hs
  obtain ⟨⟨y, m⟩, h_step_50446⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers f) Γ(X, X.basicOpen f)).mp hmem
  rw [← map_mul] at h_step_50446
  obtain ⟨c, hc⟩ :=
    (IsLocalization.eq_iff_exists (Submonoid.powers f) Γ(X, X.basicOpen f)).mp h_step_50446
  obtain ⟨n1, hn1⟩ := (Submonoid.mem_powers_iff (m : Γ(X, (W : X.Opens))) f).mp m.2
  obtain ⟨aux_sym_6544, hn2⟩ := (Submonoid.mem_powers_iff (c : Γ(X, (W : X.Opens))) f).mp c.2
  refine ⟨aux_sym_6544 + n1, ?_⟩
  have hrw : f ^ (aux_sym_6544 + n1) * s
      = (c : Γ(X, (W : X.Opens))) * (s * (m : Γ(X, (W : X.Opens)))) := by
    rw [← hn1, ← hn2]; ring
  rw [hrw, hc]
  exact Ideal.mul_mem_left _ _ y.2

private theorem le_of_scheme_sheaf_lem_79 {X : Scheme.{u}} (A B : X.IdealSheafData)
    (W : X.affineOpens)
    (hcov : ∀ x ∈ (W : X.Opens), ∃ f : Γ(X, (W : X.Opens)), x ∈ X.basicOpen f ∧
      A.ideal (X.affineBasicOpen f) = B.ideal (X.affineBasicOpen f)) :
    A.ideal W ≤ B.ideal W := by
  intro s hs
  have h_step_26873 : Ideal.span {f : Γ(X, (W : X.Opens)) |
      A.ideal (X.affineBasicOpen f) = B.ideal (X.affineBasicOpen f)} = ⊤ := by
    refine ideal_eq_of_scheme_lem_7 W _ (fun x hx => ?_)
    obtain ⟨f, hxf, hf⟩ := hcov x hx
    exact ⟨f, hf, hxf⟩
  refine Submodule.mem_of_span_eq_top_of_smul_pow_mem _ _ h_step_26873 s ?_
  rintro ⟨f, hf⟩
  obtain ⟨n, hn⟩ := mem_of_scheme_sheaf_lem_19 A B W f hf s hs
  exact ⟨n, by rwa [smul_eq_mul]⟩

theorem eq_of_scheme_sheaf_lem_178 {X : Scheme.{u}} (I J : X.IdealSheafData)
    (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ schemeSheafComapDef_13 I U = schemeSheafComapDef_13 J U) : I = J := by
  have hloc : ∀ W : X.affineOpens, ∀ x ∈ (W : X.Opens),
      ∃ f : Γ(X, (W : X.Opens)), x ∈ X.basicOpen f ∧
        I.ideal (X.affineBasicOpen f) = J.ideal (X.affineBasicOpen f) := by
    intro W x hx
    obtain ⟨U, hxU, hU⟩ := h x
    have hU' : I.comap U.ι = J.comap U.ι := hU
    obtain ⟨f, hfU, hxf⟩ := W.2.exists_basicOpen_le (⟨x, hxU⟩ : ↥U) hx
    refine ⟨f, hxf, ?_⟩
    have hbo : I.comap (X.basicOpen f).ι = J.comap (X.basicOpen f).ι := by
      rw [← Scheme.homOfLE_ι X hfU, Scheme.IdealSheafData.comap_comp,
        Scheme.IdealSheafData.comap_comp, hU']
    exact eq_of_scheme_sheaf_lem_257 I J (X.basicOpen f) (W.2.basicOpen f) hbo
  refine Scheme.IdealSheafData.ext
    (funext fun W => le_antisymm (le_of_scheme_sheaf_lem_79 I J W (hloc W)) ?_)
  refine le_of_scheme_sheaf_lem_79 J I W (fun x hx => ?_)
  obtain ⟨f, hxf, hf⟩ := hloc W x hx
  exact ⟨f, hxf, hf.symm⟩

theorem mem_of_scheme_sheaf_lem_28 {X Y : Scheme.{u}} (g : Y ⟶ X) (Z : X.IdealSheafData)
    (A : Set X) (W : Z.subscheme.Opens) (W' : (Z.comap g).subscheme.Opens)
    (hW : (W : Set Z.subscheme) = {w | connectedComponent w ⊆ ⇑Z.subschemeι.base ⁻¹' A})
    (hW' : (W' : Set (Z.comap g).subscheme) =
      {w | connectedComponent w ⊆ ⇑(Z.comap g).subschemeι.base ⁻¹' (⇑g.base ⁻¹' A)})
    (y : (Z.comap g).subscheme) (hy : (schemeSheafComapDef_2 g Z).base y ∈ W) : y ∈ W' := by
  have hcont : Continuous ⇑(schemeSheafComapDef_2 g Z).base :=
    (schemeSheafComapDef_2 g Z).base.hom.continuous
  have h_step_4077 : connectedComponent ((schemeSheafComapDef_2 g Z).base y) ⊆ ⇑Z.subschemeι.base ⁻¹' A := by
    have h0 : (schemeSheafComapDef_2 g Z).base y ∈ (W : Set Z.subscheme) := hy
    rw [hW] at h0
    exact h0
  have h_step_5657 : ⇑(schemeSheafComapDef_2 g Z).base '' connectedComponent y ⊆
      connectedComponent ((schemeSheafComapDef_2 g Z).base y) :=
    IsPreconnected.subset_connectedComponent
      (isPreconnected_connectedComponent.image _ hcont.continuousOn)
      ⟨y, mem_connectedComponent, rfl⟩
  have hmem : y ∈ (W' : Set (Z.comap g).subscheme) := by
    rw [hW']
    intro z hz
    have h1 : (schemeSheafComapDef_2 g Z).base z ∈
        connectedComponent ((schemeSheafComapDef_2 g Z).base y) := h_step_5657 ⟨z, hz, rfl⟩
    have h2 : Z.subschemeι.base ((schemeSheafComapDef_2 g Z).base z) ∈ A := h_step_4077 h1
    rw [comap_of_scheme_sheaf_lem_98 g Z z] at h2
    exact h2
  exact hmem

theorem mem_of_scheme_sheaf_lem_4 {X Y : Scheme.{u}} (g : Y ⟶ X)
    [AlgebraicGeometry.Flat g] (Z : X.IdealSheafData)
    (A : Set X) (hA : IsClosed A) (W : Z.subscheme.Opens) (W' : (Z.comap g).subscheme.Opens)
    (hW : (W : Set Z.subscheme) = {w | connectedComponent w ⊆ ⇑Z.subschemeι.base ⁻¹' A})
    (hW' : (W' : Set (Z.comap g).subscheme) =
      {w | connectedComponent w ⊆ ⇑(Z.comap g).subschemeι.base ⁻¹' (⇑g.base ⁻¹' A)})
    (hirr : ∀ w : Z.subscheme, IsIrreducible (connectedComponent w))
    (y : (Z.comap g).subscheme) (hy : y ∈ W') : (schemeSheafComapDef_2 g Z).base y ∈ W := by
  have h_step_1176 : connectedComponent y ⊆
      ⇑(Z.comap g).subschemeι.base ⁻¹' (⇑g.base ⁻¹' A) := by
    have h0 : y ∈ (W' : Set (Z.comap g).subscheme) := hy
    rw [hW'] at h0
    exact h0
  have hcont : Continuous ⇑Z.subschemeι.base := Z.subschemeι.base.hom.continuous
  have hmem : (schemeSheafComapDef_2 g Z).base y ∈ (W : Set Z.subscheme) := by
    rw [hW]
    have hC : IsIrreducible (connectedComponent ((schemeSheafComapDef_2 g Z).base y)) :=
      hirr ((schemeSheafComapDef_2 g Z).base y)
    obtain ⟨η, h_step_37539, h_step_47693⟩ :
        ∃ η, η ∈ connectedComponent ((schemeSheafComapDef_2 g Z).base y) ∧
          ∀ z ∈ connectedComponent ((schemeSheafComapDef_2 g Z).base y), η ⤳ z :=
      ⟨hC.genericPoint, (hC.isGenericPoint_genericPoint isClosed_connectedComponent).mem,
        fun z hz => (hC.isGenericPoint_genericPoint isClosed_connectedComponent).specializes hz⟩
    have h_step_29680 : η ⤳ (schemeSheafComapDef_2 g Z).base y := h_step_47693 _ mem_connectedComponent
    obtain ⟨y', h_step_51238, h_step_50739⟩ := comap_eq_of_scheme_sheaf_lem_47 g Z y η h_step_29680
    have h_step_45502 : y' ∈ connectedComponent y := by
      have h1 : y ∈ connectedComponent y' :=
        aux_mem_lem_616 mem_connectedComponent h_step_51238
      rw [← connectedComponent_eq h1]
      exact mem_connectedComponent
    have h3 : y' ∈ ⇑(Z.comap g).subschemeι.base ⁻¹' (⇑g.base ⁻¹' A) := h_step_1176 h_step_45502
    have h_step_54981 : g.base ((Z.comap g).subschemeι.base y') ∈ A := h3
    have h4 : Z.subschemeι.base η ∈ A := by
      rw [← h_step_50739, comap_of_scheme_sheaf_lem_98 g Z y']
      exact h_step_54981
    intro x hx
    have hx2 : η ⤳ x := h_step_47693 x hx
    have hx3 : Z.subschemeι.base η ⤳ Z.subschemeι.base x := hx2.map hcont
    exact hx3.mem_closed hA h4
  exact hmem

private theorem comap_eq_of_scheme_sheaf_lem_131 {X Y : Scheme.{u}} (g : Y ⟶ X)
    (I : X.IdealSheafData) (U : X.Opens) :
    schemeSheafComapDef_13 (I.comap g) (g ⁻¹ᵁ U) = (schemeSheafComapDef_13 I U).comap (g ∣_ U) := by
  rw [comap_eq_of_scheme_sheaf_lem_196, comap_eq_of_scheme_sheaf_lem_196, ← Scheme.IdealSheafData.comap_comp,
    ← Scheme.IdealSheafData.comap_comp, morphismRestrict_ι]

theorem comap_eq_of_scheme_sheaf_lem_94 {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (Z : X.IdealSheafData) (A : Set X) (hA : IsClosed A)
    (W : Z.subscheme.Opens) (W' : (Z.comap g).subscheme.Opens)
    (hW : (W : Set Z.subscheme) = {w | connectedComponent w ⊆ ⇑Z.subschemeι.base ⁻¹' A})
    (hW' : (W' : Set (Z.comap g).subscheme) =
      {w | connectedComponent w ⊆ ⇑(Z.comap g).subschemeι.base ⁻¹' (⇑g.base ⁻¹' A)})
    (h_step_16388 : IsClosed (W : Set Z.subscheme))
    (h_step_51206 : IsClosed (W' : Set (Z.comap g).subscheme))
    (hirr : ∀ w : Z.subscheme, IsIrreducible (connectedComponent w)) :
    schemeSheafDef_45 (Z.comap g) W' = (schemeSheafDef_45 Z W).comap g := by
  apply eq_of_scheme_sheaf_lem_178
  intro y
  by_cases hy : g.base y ∈ ⇑Z.subschemeι.base '' (W : Set Z.subscheme)
  · obtain ⟨U, hxU, hUW⟩ := le_of_scheme_sheaf_lem_15 Z W (g.base y) hy
    refine ⟨g ⁻¹ᵁ U, hxU, ?_⟩
    have hsub : ((Z.comap g).subschemeι ⁻¹ᵁ (g ⁻¹ᵁ U)) ≤ W' := by
      intro y' hy'
      have h0 : g.base ((Z.comap g).subschemeι.base y') ∈ U := hy'
      have h1 : (schemeSheafComapDef_2 g Z).base y' ∈ (Z.subschemeι ⁻¹ᵁ U) := by
        show Z.subschemeι.base ((schemeSheafComapDef_2 g Z).base y') ∈ U
        rw [comap_of_scheme_sheaf_lem_98 g Z y']
        exact h0
      exact mem_of_scheme_sheaf_lem_28 g Z A W W' hW hW' y' (hUW h1)
    have e1 : schemeSheafComapDef_13 (schemeSheafDef_45 (Z.comap g) W') (g ⁻¹ᵁ U)
        = schemeSheafComapDef_13 (Z.comap g) (g ⁻¹ᵁ U) :=
      eq_of_scheme_sheaf_lem_4 (Z.comap g) W' h_step_51206 (g ⁻¹ᵁ U) hsub
    have e2 : schemeSheafComapDef_13 (schemeSheafDef_45 Z W) U = schemeSheafComapDef_13 Z U :=
      eq_of_scheme_sheaf_lem_4 Z W h_step_16388 U hUW
    rw [e1, comap_eq_of_scheme_sheaf_lem_131 g Z U,
      comap_eq_of_scheme_sheaf_lem_131 g (schemeSheafDef_45 Z W) U, e2]
  · obtain ⟨U, hxU, h_step_20974⟩ := mem_of_scheme_sheaf_lem_31 Z W h_step_16388 (g.base y) hy
    refine ⟨g ⁻¹ᵁ U, hxU, ?_⟩
    have e1 : schemeSheafComapDef_13 (schemeSheafDef_45 (Z.comap g) W') (g ⁻¹ᵁ U) = ⊤ := by
      refine eq_of_scheme_sheaf_lem_324 (Z.comap g) W' h_step_51206 (g ⁻¹ᵁ U) ?_
      intro w' hw'
      have hw : (schemeSheafComapDef_2 g Z).base w' ∈ W :=
        mem_of_scheme_sheaf_lem_4 g Z A hA W W' hW hW' hirr w' hw'
      have h2 := h_step_20974 _ hw
      rw [comap_of_scheme_sheaf_lem_98 g Z w'] at h2
      exact h2
    have e2 : schemeSheafComapDef_13 (schemeSheafDef_45 Z W) U = ⊤ :=
      eq_of_scheme_sheaf_lem_324 Z W h_step_16388 U h_step_20974
    rw [e1, comap_eq_of_scheme_sheaf_lem_131 g (schemeSheafDef_45 Z W) U, e2]
    simp

end AuxNs6572

end
