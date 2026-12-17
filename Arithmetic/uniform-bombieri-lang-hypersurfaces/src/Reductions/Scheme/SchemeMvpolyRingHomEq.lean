import Mathlib

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace AuxNs6572

namespace aux_sym_7744

private theorem mvpoly_ring_hom_eq_lem_7 {R S : Type u} [CommRing R] [CommRing S] {n : ℕ}
    (g : MvPolynomial (Fin n) R →+* S) (hg : g.Etale) (f : R →+* S)
    (hf : g.comp MvPolynomial.C = f) :
    ∃ g' : MvPolynomial (ULift.{u} (Fin n)) R →+* S,
      g'.comp MvPolynomial.C = f ∧ g'.Etale := by
  set E : MvPolynomial (ULift.{u} (Fin n)) R ≃+* MvPolynomial (Fin n) R :=
    (MvPolynomial.renameEquiv R (Equiv.ulift : ULift.{u} (Fin n) ≃ Fin n)).toRingEquiv with hE
  refine ⟨g.comp E.toRingHom, ?_, RingHom.Etale.respectsIso.right g E hg⟩
  refine RingHom.ext fun a => ?_
  have h1 : E (MvPolynomial.C a) = MvPolynomial.C a := by
    simp [hE]
  have h2 : g (MvPolynomial.C a) = f a := by rw [← hf]; rfl
  simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, h1, h2]

private theorem scheme_eq_of_ring_hom_lem_3 {R S : CommRingCat.{u}}
    (φ : R ⟶ S) (hφ : RingHom.IsStandardSmooth (CommRingCat.Hom.hom φ)) :
    ∃ (d : ℕ) (g : Spec S ⟶ AffineSpace (ULift.{u} (Fin d)) (Spec R)),
      Etale g ∧
        g ≫ (AffineSpace (ULift.{u} (Fin d)) (Spec R) ↘ Spec R) = Spec.map φ := by
  obtain ⟨n, aux_sym_8744, h_step_29189, h_step_26515⟩ := hφ.exists_etale_mvPolynomial
  obtain ⟨g', h_step_51403, h_step_39599⟩ := mvpoly_ring_hom_eq_lem_7 aux_sym_8744 h_step_26515 _ h_step_29189
  have h_step_50623 : Etale (Spec.map (CommRingCat.ofHom g')) := by
    rw [HasRingHomProperty.Spec_iff (P := @Etale)]
    exact h_step_39599
  have hcomp : CommRingCat.ofHom (MvPolynomial.C :
      ↑R →+* MvPolynomial (ULift.{u} (Fin n)) ↑R) ≫ CommRingCat.ofHom g' = φ :=
    CommRingCat.hom_ext h_step_51403
  refine ⟨n, Spec.map (CommRingCat.ofHom g') ≫
      (AffineSpace.SpecIso (ULift.{u} (Fin n)) R).inv, inferInstance, ?_⟩
  rw [Category.assoc, AffineSpace.SpecIso_inv_over, ← Spec.map_comp]
  exact congrArg Spec.map hcomp

private theorem scheme_eq_lem_38 {X Y : Scheme.{u}} (h : Y ⟶ X) {W : X.Opens}
    {V : Y.Opens} (hW : IsAffineOpen W) (hV : IsAffineOpen V) (e : V ≤ h ⁻¹ᵁ W) :
    hV.isoSpec.hom ≫ Spec.map (h.appLE W V e) ≫ hW.isoSpec.inv = h.resLE W V e := by
  rw [← cancel_mono W.ι, Scheme.Hom.resLE_comp_ι]
  simp only [Category.assoc]
  rw [hW.isoSpec_inv_ι, IsAffineOpen.SpecMap_appLE_fromSpec h hW hV e, ← hV.isoSpec_inv_ι]
  simp

private theorem eq_of_scheme_ring_hom_lem_9 {X Y : Scheme.{u}} (h : Y ⟶ X)
    {W : X.Opens} {V : Y.Opens}
    (hW : IsAffineOpen W) (hV : IsAffineOpen V) (e : V ≤ h ⁻¹ᵁ W)
    (h_step_33362 : RingHom.IsStandardSmooth (CommRingCat.Hom.hom (h.appLE W V e))) :
    ∃ (d : ℕ) (g : V.toScheme ⟶ AffineSpace (ULift.{u} (Fin d)) W.toScheme),
      Etale g ∧
        g ≫ (AffineSpace (ULift.{u} (Fin d)) W.toScheme ↘ W.toScheme) = h.resLE W V e := by
  obtain ⟨d, g₀, h_step_25193, hg₀⟩ :=
    scheme_eq_of_ring_hom_lem_3 (h.appLE W V e) h_step_33362
  have := h_step_25193
  have : IsIso (AffineSpace.map (ULift.{u} (Fin d)) hW.isoSpec.inv) :=
    ⟨⟨AffineSpace.map (ULift.{u} (Fin d)) hW.isoSpec.hom, by
        rw [← AffineSpace.map_comp, Iso.inv_hom_id, AffineSpace.map_id], by
        rw [← AffineSpace.map_comp, Iso.hom_inv_id, AffineSpace.map_id]⟩⟩
  have : Etale hV.isoSpec.hom := inferInstance
  have : Etale (AffineSpace.map (ULift.{u} (Fin d)) hW.isoSpec.inv) := inferInstance
  refine ⟨d, hV.isoSpec.hom ≫ g₀ ≫ AffineSpace.map (ULift.{u} (Fin d)) hW.isoSpec.inv,
    inferInstance, ?_⟩
  rw [Category.assoc, Category.assoc, AffineSpace.map_over, ← Category.assoc g₀, hg₀]
  exact scheme_eq_lem_38 h hW hV e

private theorem of_scheme_lem_201 {X Y : Scheme.{u}} (h : Y ⟶ X) [Smooth h] (W : X.Opens)
    (V : Y.Opens) (e : V ≤ h ⁻¹ᵁ W) : Smooth (h.resLE W V e) := by
  rw [HasRingHomProperty.iff_appLE (P := @Smooth)]
  intro U U' e'
  rw [Scheme.Hom.resLE_appLE]
  exact HasRingHomProperty.appLE @Smooth h ‹Smooth h›
    ⟨W.ι ''ᵁ U.1, U.2.image_of_isOpenImmersion _⟩
    ⟨V.ι ''ᵁ U'.1, U'.2.image_of_isOpenImmersion _⟩ _

private theorem le_of_scheme_lem_11 {X Y : Scheme.{u}} (h : Y ⟶ X) [Smooth h]
    (y : Y) (W₀ : X.Opens) (h_step_44149 : h.base y ∈ W₀) (V₀ : Y.Opens) (h_step_47763 : y ∈ V₀) :
    ∃ (W : X.Opens) (V : Y.Opens) (d : ℕ) (e : V ≤ h ⁻¹ᵁ W),
      IsAffineOpen W ∧ IsAffineOpen V ∧ y ∈ V ∧ W ≤ W₀ ∧ V ≤ V₀ ∧
      ∃ g : V.toScheme ⟶ AffineSpace (ULift.{u} (Fin d)) W.toScheme,
        Etale g ∧
        g ≫ (AffineSpace (ULift.{u} (Fin d)) W.toScheme ↘ W.toScheme) = h.resLE W V e := by
  have e₀ : (V₀ ⊓ h ⁻¹ᵁ W₀ : Y.Opens) ≤ h ⁻¹ᵁ W₀ := inf_le_right
  have hy' : y ∈ (V₀ ⊓ h ⁻¹ᵁ W₀ : Y.Opens) := ⟨h_step_47763, h_step_44149⟩
  have : Smooth (h.resLE W₀ (V₀ ⊓ h ⁻¹ᵁ W₀) e₀) := of_scheme_lem_201 h W₀ _ e₀
  obtain ⟨W', hW', V', hV', h_step_44112, e', h_step_33362⟩ :=
    Smooth.exists_isStandardSmooth (h.resLE W₀ (V₀ ⊓ h ⁻¹ᵁ W₀) e₀) ⟨y, hy'⟩
  have h1 : h.resLE W₀ (V₀ ⊓ h ⁻¹ᵁ W₀) e₀ ≫ W₀.ι = (V₀ ⊓ h ⁻¹ᵁ W₀ : Y.Opens).ι ≫ h := by
    rw [Scheme.Hom.resLE_comp_ι]
  have hb : ∀ z : ↥(V₀ ⊓ h ⁻¹ᵁ W₀ : Y.Opens),
      h.base ((V₀ ⊓ h ⁻¹ᵁ W₀ : Y.Opens).ι.base z)
        = W₀.ι.base ((h.resLE W₀ (V₀ ⊓ h ⁻¹ᵁ W₀) e₀).base z) := by
    intro z
    exact (congrArg (fun m : (V₀ ⊓ h ⁻¹ᵁ W₀ : Y.Opens).toScheme ⟶ X => m.base z) h1).symm
  have h_step_32225 : (W₀.ι ''ᵁ W' : X.Opens) ≤ W₀ := by
    rintro x ⟨z, -, rfl⟩
    exact z.2
  have h_step_29619 : ((V₀ ⊓ h ⁻¹ᵁ W₀ : Y.Opens).ι ''ᵁ V' : Y.Opens) ≤ V₀ := by
    rintro x ⟨z, -, rfl⟩
    exact z.2.1
  have e : ((V₀ ⊓ h ⁻¹ᵁ W₀ : Y.Opens).ι ''ᵁ V' : Y.Opens) ≤ h ⁻¹ᵁ (W₀.ι ''ᵁ W') := by
    rintro x ⟨z, hz, rfl⟩
    exact ⟨(h.resLE W₀ (V₀ ⊓ h ⁻¹ᵁ W₀) e₀).base z, e' hz, (hb z).symm⟩
  have h_step_45073 : IsAffineOpen (W₀.ι ''ᵁ W' : X.Opens) := hW'.image_of_isOpenImmersion W₀.ι
  have h_step_24819 : IsAffineOpen ((V₀ ⊓ h ⁻¹ᵁ W₀ : Y.Opens).ι ''ᵁ V' : Y.Opens) :=
    hV'.image_of_isOpenImmersion _
  have happ : (h.resLE W₀ (V₀ ⊓ h ⁻¹ᵁ W₀) e₀).appLE W' V' e'
      = h.appLE (W₀.ι ''ᵁ W') ((V₀ ⊓ h ⁻¹ᵁ W₀ : Y.Opens).ι ''ᵁ V') e :=
    Scheme.Hom.resLE_appLE h e₀ W' V' e'
  rw [happ] at h_step_33362
  obtain ⟨d, g, hg, h_step_41663⟩ := eq_of_scheme_ring_hom_lem_9 h h_step_45073 h_step_24819 e h_step_33362
  exact ⟨W₀.ι ''ᵁ W', (V₀ ⊓ h ⁻¹ᵁ W₀ : Y.Opens).ι ''ᵁ V', d, e, h_step_45073, h_step_24819,
    ⟨⟨y, hy'⟩, h_step_44112, rfl⟩, h_step_32225, h_step_29619, g, hg, h_step_41663⟩

theorem le_of_scheme_lem_77 {X Y : Scheme.{u}} (h : Y ⟶ X) [Smooth h] (y : Y) :
    ∃ (W : X.Opens) (V : Y.Opens) (d : ℕ) (e : V ≤ h ⁻¹ᵁ W),
      IsAffineOpen W ∧ IsAffineOpen V ∧ y ∈ V ∧
      ∃ g : V.toScheme ⟶ AffineSpace (ULift.{u} (Fin d)) W.toScheme,
        Etale g ∧
        g ≫ (AffineSpace (ULift.{u} (Fin d)) W.toScheme ↘ W.toScheme) = h.resLE W V e := by
  obtain ⟨W, V, d, e, hW, hV, hy, -, -, g, hg, h_step_41663⟩ :=
    le_of_scheme_lem_11 h y ⊤ trivial ⊤ trivial
  exact ⟨W, V, d, e, hW, hV, hy, g, hg, h_step_41663⟩

theorem eq_of_scheme_lem_273 {X Y : Scheme.{u}} (h : Y ⟶ X) [Smooth h] (y : Y) :
    ∃ (W : X.Opens) (V : Y.Opens) (d : ℕ),
      IsAffineOpen W ∧ IsAffineOpen V ∧ y ∈ V ∧
      ∃ g : V.toScheme ⟶ AffineSpace (ULift.{u} (Fin d)) W.toScheme,
        Etale g ∧
        g ≫ (AffineSpace (ULift.{u} (Fin d)) W.toScheme ↘ W.toScheme) ≫ W.ι = V.ι ≫ h := by
  obtain ⟨W, V, d, e, hW, hV, hy, -, -, g, hg, h_step_41663⟩ :=
    le_of_scheme_lem_11 h y ⊤ trivial ⊤ trivial
  refine ⟨W, V, d, hW, hV, hy, g, hg, ?_⟩
  rw [← Category.assoc, h_step_41663, Scheme.Hom.resLE_comp_ι]

theorem le_of_scheme_lem_39 {X Y : Scheme.{u}} (h : Y ⟶ X) [Smooth h]
    (y : Y) (V₀ : Y.Opens) (h_step_47763 : y ∈ V₀) :
    ∃ (W : X.Opens) (V : Y.Opens) (d : ℕ) (e : V ≤ h ⁻¹ᵁ W),
      IsAffineOpen W ∧ IsAffineOpen V ∧ y ∈ V ∧ V ≤ V₀ ∧
      ∃ g : V.toScheme ⟶ AffineSpace (ULift.{u} (Fin d)) W.toScheme,
        Etale g ∧
        g ≫ (AffineSpace (ULift.{u} (Fin d)) W.toScheme ↘ W.toScheme) = h.resLE W V e := by
  obtain ⟨W, V, d, e, hW, hV, hy, -, h_step_29830, g, hg, h_step_41663⟩ :=
    le_of_scheme_lem_11 h y ⊤ trivial V₀ h_step_47763
  exact ⟨W, V, d, e, hW, hV, hy, h_step_29830, g, hg, h_step_41663⟩

theorem le_of_scheme_lem_31 {X Y : Scheme.{u}} (h : Y ⟶ X) [Smooth h]
    (y : Y) (W₀ : X.Opens) (h_step_44149 : h.base y ∈ W₀) (V₀ : Y.Opens) (h_step_47763 : y ∈ V₀) :
    ∃ (W : X.Opens) (V : Y.Opens) (d : ℕ) (e : V ≤ h ⁻¹ᵁ W),
      IsAffineOpen W ∧ IsAffineOpen V ∧ y ∈ V ∧ W ≤ W₀ ∧ V ≤ V₀ ∧
      ∃ g : V.toScheme ⟶ AffineSpace (ULift.{u} (Fin d)) W.toScheme,
        Etale g ∧
        g ≫ (AffineSpace (ULift.{u} (Fin d)) W.toScheme ↘ W.toScheme) = h.resLE W V e :=
  le_of_scheme_lem_11 h y W₀ h_step_44149 V₀ h_step_47763

theorem le_of_scheme_lem_68 {X Y : Scheme.{u}} (h : Y ⟶ X) [Smooth h]
    (y : Y) (W₀ : X.Opens) (h_step_44149 : h.base y ∈ W₀) (V₀ : Y.Opens) (h_step_47763 : y ∈ V₀) :
    ∃ (W : X.Opens) (V : Y.Opens) (d : ℕ),
      IsAffineOpen W ∧ IsAffineOpen V ∧ y ∈ V ∧ W ≤ W₀ ∧ V ≤ V₀ ∧
      ∃ g : V.toScheme ⟶ AffineSpace (ULift.{u} (Fin d)) W.toScheme,
        Etale g ∧
        g ≫ (AffineSpace (ULift.{u} (Fin d)) W.toScheme ↘ W.toScheme) ≫ W.ι = V.ι ≫ h := by
  obtain ⟨W, V, d, e, hW, hV, hy, h_step_698, h_step_29830, g, hg, h_step_41663⟩ :=
    le_of_scheme_lem_11 h y W₀ h_step_44149 V₀ h_step_47763
  refine ⟨W, V, d, hW, hV, hy, h_step_698, h_step_29830, g, hg, ?_⟩
  rw [← Category.assoc, h_step_41663, Scheme.Hom.resLE_comp_ι]

end aux_sym_7744

end AuxNs6572
