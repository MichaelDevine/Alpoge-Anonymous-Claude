import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

theorem schemes_curves_eq_of_ideal_scheme_lem_1096 {X Y : Scheme.{u}} (g : Y ⟶ X) (Z : X.IdealSheafData) :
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

def idealSchemeDef_12 {X Y : Scheme.{u}} (g : Y ⟶ X) (Z : X.IdealSheafData) :
    (Z.comap g).subscheme ⟶ Z.subscheme :=
  (schemes_curves_eq_of_ideal_scheme_lem_1096 g Z).choose

@[reassoc]
theorem schemes_curves_eq_of_ideal_scheme_lem_532 {X Y : Scheme.{u}} (g : Y ⟶ X) (Z : X.IdealSheafData) :
    idealSchemeDef_12 g Z ≫ Z.subschemeι = (Z.comap g).subschemeι ≫ g :=
  (schemes_curves_eq_of_ideal_scheme_lem_1096 g Z).choose_spec

private theorem schemes_curves_prop_of_ideal_scheme_lem_410 {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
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

theorem schemes_curves_prop_of_ideal_scheme_lem_18 {X Y : Scheme.{u}} (g : Y ⟶ X)
    [AlgebraicGeometry.Flat g] (Z : X.IdealSheafData) :
    AlgebraicGeometry.Flat (idealSchemeDef_12 g Z) := by
  refine schemes_curves_prop_of_ideal_scheme_lem_410 g Z (Scheme.IdealSheafData.comapIso ..) ?_ _
    (schemes_curves_eq_of_ideal_scheme_lem_532 g Z)
  exact Scheme.IdealSheafData.comapIso_hom_fst ..

instance h_step_hyp_11986 {X Y : Scheme.{u}} (g : Y ⟶ X)
    [AlgebraicGeometry.Flat g] (Z : X.IdealSheafData) :
    AlgebraicGeometry.Flat (idealSchemeDef_12 g Z) :=
  schemes_curves_prop_of_ideal_scheme_lem_18 g Z

theorem schemes_curves_eq_of_ideal_scheme_lem_1010 {X Y : Scheme.{u}} (g : Y ⟶ X) (Z : X.IdealSheafData)
    (y : (Z.comap g).subscheme) :
    Z.subschemeι.base ((idealSchemeDef_12 g Z).base y) =
      g.base ((Z.comap g).subschemeι.base y) := by
  have h := schemes_curves_eq_of_ideal_scheme_lem_532 g Z
  have h2 : (idealSchemeDef_12 g Z ≫ Z.subschemeι).base y
      = ((Z.comap g).subschemeι ≫ g).base y := by rw [h]
  simpa using h2

theorem schemes_curves_eq_of_ideal_scheme_lem_236 {X Y : Scheme.{u}} (g : Y ⟶ X)
    [AlgebraicGeometry.Flat g] (Z : X.IdealSheafData)
    (y : (Z.comap g).subscheme) (x : Z.subscheme)
    (hx : x ⤳ (idealSchemeDef_12 g Z).base y) :
    ∃ y' : (Z.comap g).subscheme, y' ⤳ y ∧ (idealSchemeDef_12 g Z).base y' = x := by
  exact AlgebraicGeometry.Flat.generalizingMap (idealSchemeDef_12 g Z) hx

theorem schemes_curves_mem_lem_112 {α : Type*} [TopologicalSpace α] {x y z : α}
    (hy : y ∈ connectedComponent x) (h : y ⤳ z) : z ∈ connectedComponent x := by
  have hzy : z ∈ closure ({y} : Set α) := specializes_iff_mem_closure.mp h
  have hpc : _root_.IsPreconnected (closure ({y} : Set α)) :=
    (isPreconnected_singleton : _root_.IsPreconnected ({y} : Set α)).closure
  have hsub : closure ({y} : Set α) ⊆ connectedComponent y :=
    hpc.subset_connectedComponent (subset_closure (Set.mem_singleton y))
  have hz : z ∈ connectedComponent y := hsub hzy
  rwa [← connectedComponent_eq hy] at hz

private theorem schemes_curves_eq_of_ideal_scheme_lem_748 {X : Scheme.{u}} (I J : X.IdealSheafData)
    (V : X.Opens) (hV : IsAffineOpen V) (hIJ : I.comap V.ι = J.comap V.ι) :
    I.ideal ⟨V, hV⟩ = J.ideal ⟨V, hV⟩ := by
  have : IsAffine V.toScheme := hV
  have main : ∀ W : X.affineOpens, (W : X.Opens) = V → I.ideal W = J.ideal W →
      I.ideal ⟨V, hV⟩ = J.ideal ⟨V, hV⟩ := by
    rintro ⟨W, h_step_hyp_50912⟩ rfl hW
    exact hW
  refine main ⟨V.ι ''ᵁ (⊤ : V.toScheme.Opens),
    (isAffineOpen_top V.toScheme).image_of_isOpenImmersion V.ι⟩
    (Scheme.Opens.ι_image_top V) ?_
  have h3 : (I.comap V.ι).ideal ⟨⊤, isAffineOpen_top _⟩
      = (J.comap V.ι).ideal ⟨⊤, isAffineOpen_top _⟩ := by rw [hIJ]
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
    Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion] at h3
  have coreArithmeticDef_2274 : (CommRingCat.Hom.hom (Scheme.Hom.appIso V.ι (⊤ : V.toScheme.Opens)).inv).comp
      (CommRingCat.Hom.hom (Scheme.Hom.appIso V.ι (⊤ : V.toScheme.Opens)).hom)
      = RingHom.id _ := by
    rw [← CommRingCat.hom_comp, (Scheme.Hom.appIso V.ι (⊤ : V.toScheme.Opens)).hom_inv_id,
      CommRingCat.hom_id]
  have hsurj : Function.Surjective
      ⇑(CommRingCat.Hom.hom (Scheme.Hom.appIso V.ι (⊤ : V.toScheme.Opens)).inv) := fun y =>
    ⟨CommRingCat.Hom.hom (Scheme.Hom.appIso V.ι (⊤ : V.toScheme.Opens)).hom y,
      DFunLike.congr_fun coreArithmeticDef_2274 y⟩
  exact Ideal.comap_injective_of_surjective _ hsurj h3

private theorem ideal_eq_of_scheme_lem_106 {X : Scheme.{u}} (W : X.affineOpens)
    (S : Set Γ(X, (W : X.Opens)))
    (hcov : ∀ x ∈ (W : X.Opens), ∃ f ∈ S, x ∈ X.basicOpen f) :
    Ideal.span S = ⊤ := by
  rw [← W.2.iSup_basicOpen_eq_self_iff]
  refine le_antisymm (iSup_le fun f => X.basicOpen_le (f : Γ(X, (W : X.Opens)))) ?_
  rw [SetLike.le_def]
  intro x hx
  obtain ⟨f, artin_galois_exists_lem_314, hxf⟩ := hcov x hx
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨f, artin_galois_exists_lem_314⟩, hxf⟩

private theorem schemes_curves_mem_of_ideal_scheme_lem_32 {X : Scheme.{u}}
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
  obtain ⟨⟨y, m⟩, h_step_hyp_56996⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers f) Γ(X, X.basicOpen f)).mp hmem
  rw [← map_mul] at h_step_hyp_56996
  obtain ⟨c, hc⟩ :=
    (IsLocalization.eq_iff_exists (Submonoid.powers f) Γ(X, X.basicOpen f)).mp h_step_hyp_56996
  obtain ⟨n1, hn1⟩ := (Submonoid.mem_powers_iff (m : Γ(X, (W : X.Opens))) f).mp m.2
  obtain ⟨polynomial_rings_not_lem_24, hn2⟩ := (Submonoid.mem_powers_iff (c : Γ(X, (W : X.Opens))) f).mp c.2
  refine ⟨polynomial_rings_not_lem_24 + n1, ?_⟩
  have hrw : f ^ (polynomial_rings_not_lem_24 + n1) * s
      = (c : Γ(X, (W : X.Opens))) * (s * (m : Γ(X, (W : X.Opens)))) := by
    rw [← hn1, ← hn2]; ring
  rw [hrw, hc]
  exact Ideal.mul_mem_left _ _ y.2

private theorem schemes_curves_le_of_ideal_scheme_lem_146 {X : Scheme.{u}} (A B : X.IdealSheafData)
    (W : X.affineOpens)
    (hcov : ∀ x ∈ (W : X.Opens), ∃ f : Γ(X, (W : X.Opens)), x ∈ X.basicOpen f ∧
      A.ideal (X.affineBasicOpen f) = B.ideal (X.affineBasicOpen f)) :
    A.ideal W ≤ B.ideal W := by
  intro s hs
  have h_mem_hyp_2074 : Ideal.span {f : Γ(X, (W : X.Opens)) |
      A.ideal (X.affineBasicOpen f) = B.ideal (X.affineBasicOpen f)} = ⊤ := by
    refine ideal_eq_of_scheme_lem_106 W _ (fun x hx => ?_)
    obtain ⟨f, hxf, hf⟩ := hcov x hx
    exact ⟨f, hf, hxf⟩
  refine Submodule.mem_of_span_eq_top_of_smul_pow_mem _ _ h_mem_hyp_2074 s ?_
  rintro ⟨f, hf⟩
  obtain ⟨n, hn⟩ := schemes_curves_mem_of_ideal_scheme_lem_32 A B W f hf s hs
  exact ⟨n, by rwa [smul_eq_mul]⟩

theorem schemes_curves_eq_of_ideal_scheme_lem_520 {X : Scheme.{u}} (I J : X.IdealSheafData)
    (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ idealSchemeIdealDef_4 I U = idealSchemeIdealDef_4 J U) : I = J := by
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
    exact schemes_curves_eq_of_ideal_scheme_lem_748 I J (X.basicOpen f) (W.2.basicOpen f) hbo
  refine Scheme.IdealSheafData.ext
    (funext fun W => le_antisymm (schemes_curves_le_of_ideal_scheme_lem_146 I J W (hloc W)) ?_)
  refine schemes_curves_le_of_ideal_scheme_lem_146 J I W (fun x hx => ?_)
  obtain ⟨f, hxf, hf⟩ := hloc W x hx
  exact ⟨f, hxf, hf.symm⟩

theorem schemes_curves_mem_of_ideal_abs_lem_2 {X Y : Scheme.{u}} (g : Y ⟶ X) (Z : X.IdealSheafData)
    (A : Set X) (W : Z.subscheme.Opens) (W' : (Z.comap g).subscheme.Opens)
    (hW : (W : Set Z.subscheme) = {w | connectedComponent w ⊆ ⇑Z.subschemeι.base ⁻¹' A})
    (hW' : (W' : Set (Z.comap g).subscheme) =
      {w | connectedComponent w ⊆ ⇑(Z.comap g).subschemeι.base ⁻¹' (⇑g.base ⁻¹' A)})
    (y : (Z.comap g).subscheme) (hy : (idealSchemeDef_12 g Z).base y ∈ W) : y ∈ W' := by
  have hcont : Continuous ⇑(idealSchemeDef_12 g Z).base :=
    (idealSchemeDef_12 g Z).base.hom.continuous
  have h_step_hyp_4652 : connectedComponent ((idealSchemeDef_12 g Z).base y) ⊆ ⇑Z.subschemeι.base ⁻¹' A := by
    have h0 : (idealSchemeDef_12 g Z).base y ∈ (W : Set Z.subscheme) := hy
    rw [hW] at h0
    exact h0
  have h_step_hyp_6472 : ⇑(idealSchemeDef_12 g Z).base '' connectedComponent y ⊆
      connectedComponent ((idealSchemeDef_12 g Z).base y) :=
    IsPreconnected.subset_connectedComponent
      (isPreconnected_connectedComponent.image _ hcont.continuousOn)
      ⟨y, mem_connectedComponent, rfl⟩
  have hmem : y ∈ (W' : Set (Z.comap g).subscheme) := by
    rw [hW']
    intro z hz
    have h1 : (idealSchemeDef_12 g Z).base z ∈
        connectedComponent ((idealSchemeDef_12 g Z).base y) := h_step_hyp_6472 ⟨z, hz, rfl⟩
    have h2 : Z.subschemeι.base ((idealSchemeDef_12 g Z).base z) ∈ A := h_step_hyp_4652 h1
    rw [schemes_curves_eq_of_ideal_scheme_lem_1010 g Z z] at h2
    exact h2
  exact hmem

theorem schemes_curves_prop_of_ideal_closed_lem_4 {X Y : Scheme.{u}} (g : Y ⟶ X)
    [AlgebraicGeometry.Flat g] (Z : X.IdealSheafData)
    (A : Set X) (hA : IsClosed A) (W : Z.subscheme.Opens) (W' : (Z.comap g).subscheme.Opens)
    (hW : (W : Set Z.subscheme) = {w | connectedComponent w ⊆ ⇑Z.subschemeι.base ⁻¹' A})
    (hW' : (W' : Set (Z.comap g).subscheme) =
      {w | connectedComponent w ⊆ ⇑(Z.comap g).subschemeι.base ⁻¹' (⇑g.base ⁻¹' A)})
    (hirr : ∀ w : Z.subscheme, IsIrreducible (connectedComponent w))
    (y : (Z.comap g).subscheme) (hy : y ∈ W') : (idealSchemeDef_12 g Z).base y ∈ W := by
  have h_subset_hyp_2 : connectedComponent y ⊆
      ⇑(Z.comap g).subschemeι.base ⁻¹' (⇑g.base ⁻¹' A) := by
    have h0 : y ∈ (W' : Set (Z.comap g).subscheme) := hy
    rw [hW'] at h0
    exact h0
  have hcont : Continuous ⇑Z.subschemeι.base := Z.subschemeι.base.hom.continuous
  have hmem : (idealSchemeDef_12 g Z).base y ∈ (W : Set Z.subscheme) := by
    rw [hW]
    have hC : IsIrreducible (connectedComponent ((idealSchemeDef_12 g Z).base y)) :=
      hirr ((idealSchemeDef_12 g Z).base y)
    obtain ⟨η, h_mem_hyp_2888, h_step_hyp_53876⟩ :
        ∃ η, η ∈ connectedComponent ((idealSchemeDef_12 g Z).base y) ∧
          ∀ z ∈ connectedComponent ((idealSchemeDef_12 g Z).base y), η ⤳ z :=
      ⟨hC.genericPoint, (hC.isGenericPoint_genericPoint isClosed_connectedComponent).mem,
        fun z hz => (hC.isGenericPoint_genericPoint isClosed_connectedComponent).specializes hz⟩
    have h_step_hyp_33698 : η ⤳ (idealSchemeDef_12 g Z).base y := h_step_hyp_53876 _ mem_connectedComponent
    obtain ⟨y', h_step_hyp_57900, h_step_hyp_57326⟩ := schemes_curves_eq_of_ideal_scheme_lem_236 g Z y η h_step_hyp_33698
    have h_mem_hyp_3516 : y' ∈ connectedComponent y := by
      have h1 : y ∈ connectedComponent y' :=
        schemes_curves_mem_lem_112 mem_connectedComponent h_step_hyp_57900
      rw [← connectedComponent_eq h1]
      exact mem_connectedComponent
    have h3 : y' ∈ ⇑(Z.comap g).subschemeι.base ⁻¹' (⇑g.base ⁻¹' A) := h_subset_hyp_2 h_mem_hyp_3516
    have h_eq_hyp_9622 : g.base ((Z.comap g).subschemeι.base y') ∈ A := h3
    have h4 : Z.subschemeι.base η ∈ A := by
      rw [← h_step_hyp_57326, schemes_curves_eq_of_ideal_scheme_lem_1010 g Z y']
      exact h_eq_hyp_9622
    intro x hx
    have hx2 : η ⤳ x := h_step_hyp_53876 x hx
    have hx3 : Z.subschemeι.base η ⤳ Z.subschemeι.base x := hx2.map hcont
    exact hx3.mem_closed hA h4
  exact hmem

private theorem schemes_curves_dvd_of_ideal_scheme_lem_6 {X Y : Scheme.{u}} (g : Y ⟶ X)
    (I : X.IdealSheafData) (U : X.Opens) :
    idealSchemeIdealDef_4 (I.comap g) (g ⁻¹ᵁ U) = (idealSchemeIdealDef_4 I U).comap (g ∣_ U) := by
  rw [schemes_curves_eq_of_ideal_scheme_lem_962, schemes_curves_eq_of_ideal_scheme_lem_962, ← Scheme.IdealSheafData.comap_comp,
    ← Scheme.IdealSheafData.comap_comp, morphismRestrict_ι]

theorem schemes_curves_prop_of_ideal_closed_lem_28 {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (Z : X.IdealSheafData) (A : Set X) (hA : IsClosed A)
    (W : Z.subscheme.Opens) (W' : (Z.comap g).subscheme.Opens)
    (hW : (W : Set Z.subscheme) = {w | connectedComponent w ⊆ ⇑Z.subschemeι.base ⁻¹' A})
    (hW' : (W' : Set (Z.comap g).subscheme) =
      {w | connectedComponent w ⊆ ⇑(Z.comap g).subschemeι.base ⁻¹' (⇑g.base ⁻¹' A)})
    (h_cont_hyp_88 : IsClosed (W : Set Z.subscheme))
    (h_step_hyp_57862 : IsClosed (W' : Set (Z.comap g).subscheme))
    (hirr : ∀ w : Z.subscheme, IsIrreducible (connectedComponent w)) :
    idealIdealSchemeDef_18 (Z.comap g) W' = (idealIdealSchemeDef_18 Z W).comap g := by
  apply schemes_curves_eq_of_ideal_scheme_lem_520
  intro y
  by_cases hy : g.base y ∈ ⇑Z.subschemeι.base '' (W : Set Z.subscheme)
  · obtain ⟨U, hxU, hUW⟩ := schemes_curves_le_of_ideal_scheme_lem_16 Z W (g.base y) hy
    refine ⟨g ⁻¹ᵁ U, hxU, ?_⟩
    have hsub : ((Z.comap g).subschemeι ⁻¹ᵁ (g ⁻¹ᵁ U)) ≤ W' := by
      intro y' hy'
      have h0 : g.base ((Z.comap g).subschemeι.base y') ∈ U := hy'
      have h1 : (idealSchemeDef_12 g Z).base y' ∈ (Z.subschemeι ⁻¹ᵁ U) := by
        show Z.subschemeι.base ((idealSchemeDef_12 g Z).base y') ∈ U
        rw [schemes_curves_eq_of_ideal_scheme_lem_1010 g Z y']
        exact h0
      exact schemes_curves_mem_of_ideal_abs_lem_2 g Z A W W' hW hW' y' (hUW h1)
    have e1 : idealSchemeIdealDef_4 (idealIdealSchemeDef_18 (Z.comap g) W') (g ⁻¹ᵁ U)
        = idealSchemeIdealDef_4 (Z.comap g) (g ⁻¹ᵁ U) :=
      schemes_curves_eq_of_ideal_closed_lem_2 (Z.comap g) W' h_step_hyp_57862 (g ⁻¹ᵁ U) hsub
    have e2 : idealSchemeIdealDef_4 (idealIdealSchemeDef_18 Z W) U = idealSchemeIdealDef_4 Z U :=
      schemes_curves_eq_of_ideal_closed_lem_2 Z W h_cont_hyp_88 U hUW
    rw [e1, schemes_curves_dvd_of_ideal_scheme_lem_6 g Z U,
      schemes_curves_dvd_of_ideal_scheme_lem_6 g (idealIdealSchemeDef_18 Z W) U, e2]
  · obtain ⟨U, hxU, h_ideal_norm_ideal_hyp_2⟩ := schemes_curves_mem_of_ideal_closed_lem_2 Z W h_cont_hyp_88 (g.base y) hy
    refine ⟨g ⁻¹ᵁ U, hxU, ?_⟩
    have e1 : idealSchemeIdealDef_4 (idealIdealSchemeDef_18 (Z.comap g) W') (g ⁻¹ᵁ U) = ⊤ := by
      refine schemes_curves_eq_of_ideal_closed_lem_28 (Z.comap g) W' h_step_hyp_57862 (g ⁻¹ᵁ U) ?_
      intro w' hw'
      have hw : (idealSchemeDef_12 g Z).base w' ∈ W :=
        schemes_curves_prop_of_ideal_closed_lem_4 g Z A hA W W' hW hW' hirr w' hw'
      have h2 := h_ideal_norm_ideal_hyp_2 _ hw
      rw [schemes_curves_eq_of_ideal_scheme_lem_1010 g Z w'] at h2
      exact h2
    have e2 : idealSchemeIdealDef_4 (idealIdealSchemeDef_18 Z W) U = ⊤ :=
      schemes_curves_eq_of_ideal_closed_lem_28 Z W h_cont_hyp_88 U h_ideal_norm_ideal_hyp_2
    rw [e1, schemes_curves_dvd_of_ideal_scheme_lem_6 g (idealIdealSchemeDef_18 Z W) U, e2]
    simp

end SchemesCurvesNs936

end
