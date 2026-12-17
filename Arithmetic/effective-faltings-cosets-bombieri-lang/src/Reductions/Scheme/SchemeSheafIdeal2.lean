import Mathlib
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeSheafIdeal4
import Reductions.Scheme.SchemeSheafIdealEq16
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeMod
import Reductions.Scheme.SchemeFinsetComap
import Reductions.Scheme.SchemeSheafFinset4
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafList50
import Reductions.Scheme.SchemeSheafFinsetEq3
import Reductions.Scheme.SchemeMod7
import Reductions.Scheme.SchemeMod6
import Reductions.Scheme.SchemeMod11
import Reductions.Scheme.SchemeIdealRingHom
import Reductions.Scheme.SchemeSheaf4
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafFinset3
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

noncomputable abbrev schemeDef_38 (k : Type u) [Field k] (M n : ℕ) : Scheme.{u} :=
  schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))

private theorem eq_of_scheme_lem_103 {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (s : ↑(Z.presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (f ≫ g))) s
      = (ConcreteCategory.hom (Scheme.Hom.appTop f))
        ((ConcreteCategory.hom (Scheme.Hom.appTop g)) s) := by
  have h : Scheme.Hom.appTop (f ≫ g) = Scheme.Hom.appTop g ≫ Scheme.Hom.appTop f := by
    simp [Scheme.Hom.appTop]
  rw [h]
  rfl

theorem aux_eq_lem_14285 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (D : (schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).Opens) :
    auxDef_4252 k M n q F D ≫ schemeDef_57 k M q = D.ι ≫ schemeDef_57 k M n := by
  refine AffineSpace.hom_ext ?_ ?_
  · rw [Category.assoc, aux_lem_33539, Category.assoc, aux_lem_33539, aux_lem_29172]
  · intro i
    obtain ⟨a⟩ := i
    show (ConcreteCategory.hom (Scheme.Hom.appTop (auxDef_4252 k M n q F D ≫ schemeDef_57 k M q)))
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} a))
        = (ConcreteCategory.hom (Scheme.Hom.appTop (D.ι ≫ schemeDef_57 k M n)))
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} a))
    rw [eq_of_scheme_lem_103, eq_of_scheme_lem_103, scheme_lem_64, scheme_lem_64,
      scheme_lem_63]

private theorem of_scheme_lem_494 {X Y Z : Scheme.{u}} (f : X ⟶ Y)
    (i : Y ⟶ Z) [IsOpenImmersion i] (h : Smooth (f ≫ i)) : Smooth f := by
  have hsq : f ≫ i = 𝟙 X ≫ (f ≫ i) := by simp
  have hp : IsPullback f (𝟙 X) i (f ≫ i) := by
    refine IsPullback.of_isLimit (c := Limits.PullbackCone.mk f (𝟙 X) hsq) ?_
    refine Limits.PullbackCone.IsLimit.mk _ (fun s => s.snd) (fun s => ?_) (fun s => ?_)
      (fun s m h₁ h₂ => ?_)
    · have hc : s.fst ≫ i = (s.snd ≫ f) ≫ i := by
        rw [Category.assoc]; exact s.condition
      exact ((cancel_mono i).mp hc).symm
    · simp
    · simpa using h₂
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback hp.flip h

private theorem scheme_ring_hom_eq_of_sheaf_lem {Z : Scheme.{u}} (I : Z.IdealSheafData)
    (V : Z.affineOpens) :
    RingHom.ker (Scheme.Hom.app I.subschemeι (V : Z.Opens)).hom = I.ideal V := by
  have hinj : Function.Injective ⇑((I.subschemeObjIso V).inv.hom) := by
    intro a b hab
    have h1 : ((I.subschemeObjIso V).inv ≫ (I.subschemeObjIso V).hom).hom a
        = ((I.subschemeObjIso V).inv ≫ (I.subschemeObjIso V).hom).hom b := by
      simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, hab]
    simpa using h1
  rw [Scheme.IdealSheafData.subschemeι_app]
  ext x
  simp only [CommRingCat.hom_comp, RingHom.mem_ker, RingHom.coe_comp, Function.comp_apply,
    CommRingCat.hom_ofHom]
  rw [← map_zero ((I.subschemeObjIso V).inv.hom), hinj.eq_iff, Ideal.Quotient.eq_zero_iff_mem]

private theorem eq_of_scheme_ideal_lem_7 {Z : Scheme.{u}} [IsAffine Z]
    (J : Ideal Γ(Z, ⊤)) :
    (Scheme.IdealSheafData.ofIdealTop J).ideal ⟨⊤, isAffineOpen_top Z⟩ = J := by
  have h := (Scheme.IdealSheafData.equivOfIsAffine (X := Z)).apply_symm_apply J
  rw [Scheme.IdealSheafData.equivOfIsAffine_symm_apply,
    Scheme.IdealSheafData.equivOfIsAffine_apply] at h
  exact h

private theorem eq_of_scheme_sheaf_lem_283 {Z : Scheme.{u}} [IsAffine Z] {I J : Z.IdealSheafData}
    (h : I.ideal ⟨⊤, isAffineOpen_top Z⟩ = J.ideal ⟨⊤, isAffineOpen_top Z⟩) : I = J := by
  have hI := (Scheme.IdealSheafData.equivOfIsAffine (X := Z)).symm_apply_apply I
  have aux_sym_5952 := (Scheme.IdealSheafData.equivOfIsAffine (X := Z)).symm_apply_apply J
  rw [Scheme.IdealSheafData.equivOfIsAffine_apply,
    Scheme.IdealSheafData.equivOfIsAffine_symm_apply] at hI aux_sym_5952
  rw [← hI, ← aux_sym_5952, h]

private theorem scheme_sheaf_of_ideal_lem {Z : Scheme.{u}} [IsAffine Z] (I J : Ideal Γ(Z, ⊤)) :
    Scheme.IdealSheafData.ofIdealTop (I ⊔ J) =
      Scheme.IdealSheafData.ofIdealTop I ⊔ Scheme.IdealSheafData.ofIdealTop J := by
  refine eq_of_scheme_sheaf_lem_283 ?_
  simp only [Scheme.IdealSheafData.ideal_sup, Pi.sup_apply, eq_of_scheme_ideal_lem_7]

private theorem scheme_sheaf_lem_20 {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    (f : X ⟶ Y) (s : Set Γ(Y, ⊤)) :
    (Scheme.IdealSheafData.ofIdealTop (Ideal.span s)).comap f =
      Scheme.IdealSheafData.ofIdealTop
        (Ideal.span (⇑(CommRingCat.Hom.hom (Scheme.Hom.appTop f)) '' s)) := by
  rw [Scheme.IdealSheafData.comap_eq_of_ideal_lem, Ideal.map_span]

private theorem scheme_sheaf_lem_11 (k : Type u) [Field k] (m : ℕ) :
    schemeSheafIdealDef k m Finset.univ =
      Scheme.IdealSheafData.ofIdealTop
        (Ideal.span (Set.range (fun i : Fin m =>
          AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} i)))) := by
  rw [scheme_sheaf_of_finset_lem, Finset.coe_univ, Set.image_univ]

private theorem scheme_sheaf_lem {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    (f : X ⟶ Y) [IsClosedImmersion f] :
    Scheme.Hom.ker f =
      Scheme.IdealSheafData.ofIdealTop
        (RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.appTop f))) := by
  have : IsIso (Scheme.Hom.toImage f) := inferInstance
  have hc : Scheme.Hom.toImage f ≫ (Scheme.Hom.ker f).subschemeι = f :=
    Scheme.Hom.toImage_imageι f
  have h2 : ∀ z, (CommRingCat.Hom.hom (Scheme.Hom.appTop (inv (Scheme.Hom.toImage f))))
      ((CommRingCat.Hom.hom (Scheme.Hom.appTop (Scheme.Hom.toImage f))) z) = z := by
    intro z
    have hz := (eq_of_scheme_lem_103 (inv (Scheme.Hom.toImage f))
      (Scheme.Hom.toImage f) z).symm
    rw [IsIso.inv_hom_id] at hz
    simpa using hz
  have hinj : Function.Injective
      ⇑(CommRingCat.Hom.hom (Scheme.Hom.appTop (Scheme.Hom.toImage f))) := by
    intro a b hab
    have ha := h2 a
    rw [hab, h2 b] at ha
    exact ha.symm
  have happ : ∀ z, (CommRingCat.Hom.hom (Scheme.Hom.appTop f)) z
      = (CommRingCat.Hom.hom (Scheme.Hom.appTop (Scheme.Hom.toImage f)))
        ((CommRingCat.Hom.hom (Scheme.Hom.appTop ((Scheme.Hom.ker f).subschemeι))) z) := by
    intro z
    conv_lhs => rw [← hc]
    rw [eq_of_scheme_lem_103]
  have h_step_18370 : RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.appTop f)) =
      RingHom.ker (CommRingCat.Hom.hom
        (Scheme.Hom.appTop ((Scheme.Hom.ker f).subschemeι))) := by
    ext z
    simp only [RingHom.mem_ker]
    rw [happ z]
    constructor
    · intro hz
      apply hinj
      rw [hz, map_zero]
    · intro hz
      rw [hz, map_zero]
  refine eq_of_scheme_sheaf_lem_283 ?_
  rw [eq_of_scheme_ideal_lem_7,
    ← scheme_ring_hom_eq_of_sheaf_lem (Scheme.Hom.ker f) ⟨⊤, isAffineOpen_top Y⟩]
  exact h_step_18370.symm

private theorem scheme_finset_eq_lem (k : Type u) [Field k] (c q : ℕ) :
    (schemeSheafIdealDef k (c + q) Finset.univ).comap
        (schemeDef_40 (auxDef_5605.{u} c q) (Spec (CommRingCat.of k))).hom
      = (schemeSheafIdealDef k c Finset.univ).comap (schemeDef_57 k c q)
        ⊔ (schemeSheafIdealDef k q Finset.univ).comap (schemeDef_135 k c q) := by
  have h1 : ∀ i : ULift.{u, 0} (Fin (c + q)),
      (CommRingCat.Hom.hom (Scheme.Hom.appTop
        (schemeDef_40 (auxDef_5605.{u} c q) (Spec (CommRingCat.of k))).hom))
          (AffineSpace.coord (Spec (CommRingCat.of k)) i)
        = AffineSpace.coord (Spec (CommRingCat.of k)) ((auxDef_5605.{u} c q).symm i) := by
    intro i
    simp [schemeDef_40]
  have h2 : ∀ a : Fin c,
      (CommRingCat.Hom.hom (Scheme.Hom.appTop (schemeDef_57 k c q)))
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} a))
        = AffineSpace.coord (Spec (CommRingCat.of k))
            (ULift.up.{u, 0} (Sum.inl a) : ULift.{u, 0} (Fin c ⊕ Fin q)) := by
    intro a
    simp
  have h3 : ∀ b : Fin q,
      (CommRingCat.Hom.hom (Scheme.Hom.appTop (schemeDef_135 k c q)))
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} b))
        = AffineSpace.coord (Spec (CommRingCat.of k))
            (ULift.up.{u, 0} (Sum.inr b) : ULift.{u, 0} (Fin c ⊕ Fin q)) := by
    intro b
    simp
  have h_step_10179 :
      ⇑(CommRingCat.Hom.hom (Scheme.Hom.appTop
          (schemeDef_40 (auxDef_5605.{u} c q) (Spec (CommRingCat.of k))).hom)) ''
        Set.range (fun i : Fin (c + q) =>
          AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} i))
      = (⇑(CommRingCat.Hom.hom (Scheme.Hom.appTop (schemeDef_57 k c q))) ''
          Set.range (fun a : Fin c =>
            AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} a)))
        ∪ (⇑(CommRingCat.Hom.hom (Scheme.Hom.appTop (schemeDef_135 k c q))) ''
          Set.range (fun b : Fin q =>
            AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} b))) := by
    ext x
    simp only [Set.mem_image, Set.mem_range, Set.mem_union]
    constructor
    · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
      rw [h1]
      rcases h_step_49023 : ((auxDef_5605.{u} c q).symm (ULift.up.{u, 0} i)).down with a | b
      · refine Or.inl ⟨_, ⟨a, rfl⟩, ?_⟩
        rw [h2]
        have h_step_12015 : ULift.up.{u, 0} (Sum.inl a : Fin c ⊕ Fin q)
            = (auxDef_5605.{u} c q).symm (ULift.up.{u, 0} i) := by
          rw [← h_step_49023]
        rw [h_step_12015]
      · refine Or.inr ⟨_, ⟨b, rfl⟩, ?_⟩
        rw [h3]
        have h_step_12015 : ULift.up.{u, 0} (Sum.inr b : Fin c ⊕ Fin q)
            = (auxDef_5605.{u} c q).symm (ULift.up.{u, 0} i) := by
          rw [← h_step_49023]
        rw [h_step_12015]
    · rintro (⟨y, ⟨a, rfl⟩, rfl⟩ | ⟨y, ⟨b, rfl⟩, rfl⟩)
      · refine ⟨_, ⟨((auxDef_5605.{u} c q) (ULift.up.{u, 0} (Sum.inl a))).down, rfl⟩, ?_⟩
        rw [h1, h2]
        congr 1
        rw [ULift.up_down, Equiv.symm_apply_apply]
      · refine ⟨_, ⟨((auxDef_5605.{u} c q) (ULift.up.{u, 0} (Sum.inr b))).down, rfl⟩, ?_⟩
        rw [h1, h3]
        congr 1
        rw [ULift.up_down, Equiv.symm_apply_apply]
  rw [scheme_sheaf_lem_11, scheme_sheaf_lem_11,
    scheme_sheaf_lem_11, scheme_sheaf_lem_20, scheme_sheaf_lem_20,
    scheme_sheaf_lem_20, ← scheme_sheaf_of_ideal_lem, ← Ideal.span_union, h_step_10179]

theorem of_scheme_ideal_lem_5 (aux_sym_4595 : auxDef_9415.{u}) (k : Type u) [Field k]
    {A A' : Scheme.{u}} [IsAffine A] [IsAffine A'] (M c n q : ℕ)
    (ρ : A ⟶ schemeDef_223 k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (hρ : AuxNs2902 (schemeDef_189 k (ULift.{u, 0} (Fin M))) ρ c)
    (g : A' ⟶ A)
    (ρ' : A' ⟶ schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))) [IsClosedImmersion ρ']
    (hcomm : ρ' ≫ schemeDef_57 k M n = g ≫ ρ)
    (F : Fin q →
      ↑((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (Δ : ↑((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (aux_sym_5181 : RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.appTop ρ')) =
      Ideal.map (CommRingCat.Hom.hom (Scheme.Hom.appTop (schemeDef_57 k M n)))
          (RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.appTop ρ))) ⊔
        Ideal.span (Set.range F))
    (hD : ρ' ⁻¹ᵁ ((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ) = ⊤)
    (hsmooth : Smooth (auxDef_4252 k M n q F
      ((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ))) :
    AuxNs2902 (schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin n))) ρ' (c + q) := by
  classical
  have h_step_34966 : IsAffine
      (((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ).toScheme) :=
    (isAffineOpen_top (schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n)))).basicOpen Δ
  have h_step_42838 : Scheme.Hom.ker ρ' =
      (Scheme.Hom.ker ρ).comap (schemeDef_57 k M n) ⊔
        Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range F)) := by
    rw [scheme_sheaf_lem ρ', aux_sym_5181, scheme_sheaf_of_ideal_lem,
      scheme_sheaf_lem ρ, Scheme.IdealSheafData.comap_eq_of_ideal_lem]
  have h_step_10328 : (schemeSheafIdealDef k q Finset.univ).comap
        (auxDef_4252 k M n q F ((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ)
          ≫ schemeDef_135 k M q)
      = (Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range F))).comap
          ((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ).ι := by
    have h_step_10179 :
        ⇑(CommRingCat.Hom.hom (Scheme.Hom.appTop
            (auxDef_4252 k M n q F
              ((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ)
              ≫ schemeDef_135 k M q))) ''
          Set.range (fun j : Fin q =>
            AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} j))
        = ⇑(CommRingCat.Hom.hom (Scheme.Hom.appTop
            ((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ).ι)) ''
          Set.range F := by
      rw [← Set.range_comp, ← Set.range_comp]
      refine congrArg Set.range (funext fun j => ?_)
      show (ConcreteCategory.hom (Scheme.Hom.appTop
            (auxDef_4252 k M n q F
              ((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ)
              ≫ schemeDef_135 k M q)))
            (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} j))
          = (ConcreteCategory.hom (Scheme.Hom.appTop
              ((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ).ι)) (F j)
      rw [eq_of_scheme_lem_103, scheme_lem_99, scheme_lem_74]
    rw [scheme_sheaf_lem_11, scheme_sheaf_lem_20,
      scheme_sheaf_lem_20, h_step_10179]
  intro x
  obtain ⟨U₀, hU₀, q₀, h_step_11244, h_step_11723, h_step_8760⟩ := hρ (g.base x)
  have := h_step_11244
  have h_step_35617 : (schemeDef_57 k M n).base (ρ'.base x) ∈ U₀ := by
    have hb : (ρ' ≫ schemeDef_57 k M n).base x = (g ≫ ρ).base x := by rw [hcomm]
    simpa using (hb ▸ hU₀ : _)
  have h_step_8116 : ρ'.base x ∈
      (schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ := by
    have hx : x ∈ ρ' ⁻¹ᵁ ((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ) := by
      rw [hD]; trivial
    exact hx
  set U : (schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).Opens :=
    (schemeDef_57 k M n ⁻¹ᵁ U₀) ⊓
      ((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ) with h_step_6651
  have h_step_53664 : U ≤ (schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ := by
    rw [h_step_6651]; exact inf_le_right
  set G : U.toScheme ⟶ schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin q)) :=
    (schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).homOfLE h_step_53664 ≫
      auxDef_4252 k M n q F ((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ)
    with h_step_15761
  have h_step_28506 : G ≫ schemeDef_57 k M q = U.ι ≫ schemeDef_57 k M n := by
    rw [h_step_15761, Category.assoc, aux_eq_lem_14285, ← Category.assoc, Scheme.homOfLE_ι]
  have hsub : Set.range ⇑G.base ⊆ Set.range ⇑(schemeDef_57 k M q ⁻¹ᵁ U₀).ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro y ⟨z, rfl⟩
    have hz : (G ≫ schemeDef_57 k M q).base z = (U.ι ≫ schemeDef_57 k M n).base z := by rw [h_step_28506]
    have hz' : (schemeDef_57 k M q).base (G.base z) = (schemeDef_57 k M n).base (U.ι.base z) := by
      simpa using hz
    show (schemeDef_57 k M q).base (G.base z) ∈ U₀
    rw [hz']
    have h_step_25586 : U.ι.base z ∈ U := z.2
    exact h_step_25586.1
  set L : U.toScheme ⟶ (schemeDef_57 k M q ⁻¹ᵁ U₀).toScheme :=
    IsOpenImmersion.lift (schemeDef_57 k M q ⁻¹ᵁ U₀).ι G hsub with h_step_47527
  have h_step_55055 : L ≫ (schemeDef_57 k M q ⁻¹ᵁ U₀).ι = G :=
    IsOpenImmersion.lift_fac _ _ hsub
  have h_step_24511 : Smooth G := by
    rw [h_step_15761]
    have := hsmooth
    infer_instance
  have h_step_4422 : Smooth L := by
    refine of_scheme_lem_494 L (schemeDef_57 k M q ⁻¹ᵁ U₀).ι ?_
    rw [h_step_55055]; exact h_step_24511
  set P : (schemeDef_57 k M q ⁻¹ᵁ U₀).toScheme ⟶ schemeDef_223 k (ULift.{u, 0} (Fin c ⊕ Fin q)) :=
    schemeDef_199 k M q c U₀ q₀ with h_step_45036
  have h_step_17054 : Smooth P := aux_lem_28547 aux_sym_4595 k M q c U₀ q₀ h_step_11723
  set aux_sym_7565 : U.toScheme ⟶ schemeDef_223 k (ULift.{u, 0} (Fin (c + q))) :=
    L ≫ P ≫ (schemeDef_40 (auxDef_5605.{u} c q) (Spec (CommRingCat.of k))).hom
    with h_step_8763
  refine ⟨U, ⟨h_step_35617, h_step_8116⟩, aux_sym_7565, ?_, ?_, ?_⟩
  · have := h_step_4422
    have := h_step_17054
    rw [h_step_8763]
    infer_instance
  · rw [h_step_8763, Category.assoc, Category.assoc,
      scheme_lem_88, h_step_45036, aux_lem_28284, ← Category.assoc,
      h_step_55055, h_step_15761, Category.assoc, aux_lem_29172, ← Category.assoc, Scheme.homOfLE_ι]
  · have hA : (schemeSheafIdealDef k c Finset.univ).comap (L ≫ P ≫ schemeDef_57 k c q)
        = (Scheme.Hom.ker ρ).comap (U.ι ≫ schemeDef_57 k M n) := by
      rw [h_step_45036, ← aux_lem_32578 k M q c U₀ q₀ h_step_11723,
        Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp, ← h_step_8760,
        comap_eq_of_scheme_sheaf_lem_196, ← Scheme.IdealSheafData.comap_comp,
        ← Scheme.IdealSheafData.comap_comp, Category.assoc, morphismRestrict_ι,
        ← Category.assoc, h_step_55055, h_step_28506]
    have hB : (schemeSheafIdealDef k q Finset.univ).comap (L ≫ P ≫ schemeDef_135 k c q)
        = (Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range F))).comap U.ι := by
      rw [h_step_45036, aux_lem_17376, ← Category.assoc, h_step_55055, h_step_15761, Category.assoc,
        Scheme.IdealSheafData.comap_comp, h_step_10328, ← Scheme.IdealSheafData.comap_comp,
        Scheme.homOfLE_ι]
    have key : (schemeSheafIdealDef k (c + q) Finset.univ).comap aux_sym_7565
        = (schemeSheafIdealDef k c Finset.univ).comap (L ≫ P ≫ schemeDef_57 k c q)
          ⊔ (schemeSheafIdealDef k q Finset.univ).comap (L ≫ P ≫ schemeDef_135 k c q) := by
      rw [h_step_8763, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp,
        scheme_finset_eq_lem, Scheme.IdealSheafData.comap_sup,
        Scheme.IdealSheafData.comap_sup]
      simp only [← Scheme.IdealSheafData.comap_comp]
    have aux_sym_4295 : schemeSheafComapDef_13 (Scheme.Hom.ker ρ') U
        = (Scheme.Hom.ker ρ).comap (U.ι ≫ schemeDef_57 k M n)
          ⊔ (Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range F))).comap U.ι := by
      rw [comap_eq_of_scheme_sheaf_lem_196, h_step_42838, Scheme.IdealSheafData.comap_sup,
        ← Scheme.IdealSheafData.comap_comp]
    rw [aux_sym_4295, key, hA, hB]

theorem aux_lem_32558 (aux_sym_4595 : auxDef_9415.{u})
    (hgr : schemeIdealRingHomDef_4.{u}) : schemeDef_139.{u} := by
  intro k _ _ X Y A aux_sym_861 aux_sym_9633 aux_sym_2443 _ _ _ _ i _ hi M c ρ _ hρ h_step_43467 r h _ hh y
  obtain ⟨V, hyV, h_step_24819, A', h_step_13996, h_step_52334, h_step_50369, h_step_1085, h_step_38284, g, h_step_7896, h_step_1977, j, h_step_29324,
    h_step_28214, n, q, h_step_41239, σ, h_step_54581, h_step_22427, F, Δ, h_step_28186, h_step_720, h_step_19401⟩ :=
      hgr k X Y A aux_sym_861 aux_sym_9633 aux_sym_2443 i hi M ρ hρ r h hh y
  have := h_step_52334
  have := h_step_54581
  refine ⟨V, hyV, h_step_24819, A', h_step_13996, h_step_52334, h_step_50369, h_step_1085, h_step_38284, g, h_step_7896, h_step_1977, j, h_step_29324, h_step_28214,
    n, by omega, ?_⟩
  intro N hN
  obtain ⟨p, rfl⟩ : ∃ p, N = n + p := ⟨N - n, by omega⟩
  rw [show M + (n + p) = M + n + p from by omega,
    show c + (n + p - r) = c + q + p from by omega]
  have hcc : AuxNs2902 (schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin n)))
      σ (c + q) :=
    of_scheme_ideal_lem_5 aux_sym_4595 k M c n q ρ h_step_43467 g σ h_step_22427 F Δ h_step_28186 h_step_720 h_step_19401
  have h_step_39000 : AuxNs2902 (schemeDef_189 k (ULift.{u, 0} (Fin (M + n))))
      (σ ≫ (schemeDef_40 (auxDef_5605.{u} M n) (Spec (CommRingCat.of k))).hom)
      (c + q) :=
    AuxNs2902.of_scheme_lem_368 hcc
      (schemeDef_40 (auxDef_5605.{u} M n) (Spec (CommRingCat.of k)))
      (schemeDef_189 k (ULift.{u, 0} (Fin (M + n))))
      (scheme_lem_88 k (auxDef_5605.{u} M n))
  have : IsClosedImmersion
      (σ ≫ (schemeDef_40 (auxDef_5605.{u} M n) (Spec (CommRingCat.of k))).hom) :=
    inferInstance
  have h_step_17782 := AuxNs2902.scheme_lem_111 aux_sym_4595 k
      (σ ≫ (schemeDef_40 (auxDef_5605.{u} M n) (Spec (CommRingCat.of k))).hom) p h_step_39000
  refine ⟨(σ ≫ (schemeDef_40 (auxDef_5605.{u} M n) (Spec (CommRingCat.of k))).hom) ≫
      auxDef_13159 k (M + n) p ≫
        (schemeDef_40 (auxDef_5605.{u} (M + n) p) (Spec (CommRingCat.of k))).hom,
    inferInstance, ?_, h_step_17782⟩
  have h_step_9727 : auxDef_13159 k (M + n) p ≫
      (schemeDef_40 (auxDef_5605.{u} (M + n) p) (Spec (CommRingCat.of k))).hom ≫
        schemeDef_189 k (ULift.{u, 0} (Fin (M + n + p)))
      = schemeDef_189 k (ULift.{u, 0} (Fin (M + n))) := by
    rw [scheme_lem_88, aux_lem_6014]
  simp only [Category.assoc]
  rw [h_step_9727, scheme_lem_88, ← aux_lem_33539, ← Category.assoc,
    h_step_22427, Category.assoc, hρ, h_step_1977]

end AuxNs6572

end
