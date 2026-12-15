import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq184
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme222
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs408
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart6
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936ClosedSchemeStruct14
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart26
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme284
import Reductions.SchemesCurves.SchemesCurvesNs936ClosedSchemeStruct6
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart45
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPolyNe
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesIdealPart2
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesTransportPart2
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

noncomputable abbrev schemeDef_34 (k : Type u) [Field k] (M n : ℕ) : Scheme.{u} :=
  schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))

private theorem scheme_eq_lem_70 {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (s : ↑(Z.presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (f ≫ g))) s
      = (ConcreteCategory.hom (Scheme.Hom.appTop f))
        ((ConcreteCategory.hom (Scheme.Hom.appTop g)) s) := by
  have h : Scheme.Hom.appTop (f ≫ g) = Scheme.Hom.appTop g ≫ Scheme.Hom.appTop f := by
    simp [Scheme.Hom.appTop]
  rw [h]
  rfl

theorem schemes_curves_eq_lem_3480 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (D : (schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).Opens) :
    IsMvpolyPolyNeZeroPred22 k M n q F D ≫ schemesCurvesDef_216 k M q = D.ι ≫ schemesCurvesDef_216 k M n := by
  refine AffineSpace.hom_ext ?_ ?_
  · rw [Category.assoc, schemes_curves_eq_lem_4108, Category.assoc, schemes_curves_eq_lem_4108, schemes_curves_eq_lem_3572]
  · intro i
    obtain ⟨a⟩ := i
    show (ConcreteCategory.hom (Scheme.Hom.appTop (IsMvpolyPolyNeZeroPred22 k M n q F D ≫ schemesCurvesDef_216 k M q)))
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} a))
        = (ConcreteCategory.hom (Scheme.Hom.appTop (D.ι ≫ schemesCurvesDef_216 k M n)))
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} a))
    rw [scheme_eq_lem_70, scheme_eq_lem_70, schemes_curves_eq_lem_2366, schemes_curves_eq_lem_2366,
      scheme_eq_lem_192]

private theorem schemes_curves_prop_of_scheme_lem_812 {X Y Z : Scheme.{u}} (f : X ⟶ Y)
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

private theorem scheme_eq_of_ideal_lem {Z : Scheme.{u}} (I : Z.IdealSheafData)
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

private theorem ideal_scheme_eq_lem_24 {Z : Scheme.{u}} [IsAffine Z]
    (J : Ideal Γ(Z, ⊤)) :
    (Scheme.IdealSheafData.ofIdealTop J).ideal ⟨⊤, isAffineOpen_top Z⟩ = J := by
  have h := (Scheme.IdealSheafData.equivOfIsAffine (X := Z)).apply_symm_apply J
  rw [Scheme.IdealSheafData.equivOfIsAffine_symm_apply,
    Scheme.IdealSheafData.equivOfIsAffine_apply] at h
  exact h

private theorem schemes_curves_eq_of_ideal_scheme_lem_814 {Z : Scheme.{u}} [IsAffine Z] {I J : Z.IdealSheafData}
    (h : I.ideal ⟨⊤, isAffineOpen_top Z⟩ = J.ideal ⟨⊤, isAffineOpen_top Z⟩) : I = J := by
  have hI := (Scheme.IdealSheafData.equivOfIsAffine (X := Z)).symm_apply_apply I
  have matrix_eq_zero_lem_168 := (Scheme.IdealSheafData.equivOfIsAffine (X := Z)).symm_apply_apply J
  rw [Scheme.IdealSheafData.equivOfIsAffine_apply,
    Scheme.IdealSheafData.equivOfIsAffine_symm_apply] at hI matrix_eq_zero_lem_168
  rw [← hI, ← matrix_eq_zero_lem_168, h]

private theorem ideal_scheme_eq_lem_34 {Z : Scheme.{u}} [IsAffine Z] (I J : Ideal Γ(Z, ⊤)) :
    Scheme.IdealSheafData.ofIdealTop (I ⊔ J) =
      Scheme.IdealSheafData.ofIdealTop I ⊔ Scheme.IdealSheafData.ofIdealTop J := by
  refine schemes_curves_eq_of_ideal_scheme_lem_814 ?_
  simp only [Scheme.IdealSheafData.ideal_sup, Pi.sup_apply, ideal_scheme_eq_lem_24]

private theorem ideal_scheme_eq_lem_66 {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    (f : X ⟶ Y) (s : Set Γ(Y, ⊤)) :
    (Scheme.IdealSheafData.ofIdealTop (Ideal.span s)).comap f =
      Scheme.IdealSheafData.ofIdealTop
        (Ideal.span (⇑(CommRingCat.Hom.hom (Scheme.Hom.appTop f)) '' s)) := by
  rw [Scheme.IdealSheafData.ideal_eq_lem_30, Ideal.map_span]

private theorem ideal_scheme_eq_lem_40 (k : Type u) [Field k] (m : ℕ) :
    idealDef_246 k m Finset.univ =
      Scheme.IdealSheafData.ofIdealTop
        (Ideal.span (Set.range (fun i : Fin m =>
          AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} i)))) := by
  rw [ideal_scheme_eq_lem_48, Finset.coe_univ, Set.image_univ]

private theorem ideal_scheme_eq_of_closed_lem {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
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
    have hz := (scheme_eq_lem_70 (inv (Scheme.Hom.toImage f))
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
    rw [scheme_eq_lem_70]
  have h_step_hyp_20762 : RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.appTop f)) =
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
  refine schemes_curves_eq_of_ideal_scheme_lem_814 ?_
  rw [ideal_scheme_eq_lem_24,
    ← scheme_eq_of_ideal_lem (Scheme.Hom.ker f) ⟨⊤, isAffineOpen_top Y⟩]
  exact h_step_hyp_20762.symm

private theorem schemes_curves_eq_lem_1140 (k : Type u) [Field k] (c q : ℕ) :
    (idealDef_246 k (c + q) Finset.univ).comap
        (schemesCurvesDef_128 (schemesCurvesDef_370.{u} c q) (Spec (CommRingCat.of k))).hom
      = (idealDef_246 k c Finset.univ).comap (schemesCurvesDef_216 k c q)
        ⊔ (idealDef_246 k q Finset.univ).comap (schemesCurvesDef_436 k c q) := by
  have h1 : ∀ i : ULift.{u, 0} (Fin (c + q)),
      (CommRingCat.Hom.hom (Scheme.Hom.appTop
        (schemesCurvesDef_128 (schemesCurvesDef_370.{u} c q) (Spec (CommRingCat.of k))).hom))
          (AffineSpace.coord (Spec (CommRingCat.of k)) i)
        = AffineSpace.coord (Spec (CommRingCat.of k)) ((schemesCurvesDef_370.{u} c q).symm i) := by
    intro i
    simp [schemesCurvesDef_128]
  have h2 : ∀ a : Fin c,
      (CommRingCat.Hom.hom (Scheme.Hom.appTop (schemesCurvesDef_216 k c q)))
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} a))
        = AffineSpace.coord (Spec (CommRingCat.of k))
            (ULift.up.{u, 0} (Sum.inl a) : ULift.{u, 0} (Fin c ⊕ Fin q)) := by
    intro a
    simp
  have h3 : ∀ b : Fin q,
      (CommRingCat.Hom.hom (Scheme.Hom.appTop (schemesCurvesDef_436 k c q)))
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} b))
        = AffineSpace.coord (Spec (CommRingCat.of k))
            (ULift.up.{u, 0} (Sum.inr b) : ULift.{u, 0} (Fin c ⊕ Fin q)) := by
    intro b
    simp
  have h_closed_hyp_32 :
      ⇑(CommRingCat.Hom.hom (Scheme.Hom.appTop
          (schemesCurvesDef_128 (schemesCurvesDef_370.{u} c q) (Spec (CommRingCat.of k))).hom)) ''
        Set.range (fun i : Fin (c + q) =>
          AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} i))
      = (⇑(CommRingCat.Hom.hom (Scheme.Hom.appTop (schemesCurvesDef_216 k c q))) ''
          Set.range (fun a : Fin c =>
            AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} a)))
        ∪ (⇑(CommRingCat.Hom.hom (Scheme.Hom.appTop (schemesCurvesDef_436 k c q))) ''
          Set.range (fun b : Fin q =>
            AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} b))) := by
    ext x
    simp only [Set.mem_image, Set.mem_range, Set.mem_union]
    constructor
    · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
      rw [h1]
      rcases h_mem_hyp_3830 : ((schemesCurvesDef_370.{u} c q).symm (ULift.up.{u, 0} i)).down with a | b
      · refine Or.inl ⟨_, ⟨a, rfl⟩, ?_⟩
        rw [h2]
        have h_zmod_eq_hyp_14 : ULift.up.{u, 0} (Sum.inl a : Fin c ⊕ Fin q)
            = (schemesCurvesDef_370.{u} c q).symm (ULift.up.{u, 0} i) := by
          rw [← h_mem_hyp_3830]
        rw [h_zmod_eq_hyp_14]
      · refine Or.inr ⟨_, ⟨b, rfl⟩, ?_⟩
        rw [h3]
        have h_zmod_eq_hyp_14 : ULift.up.{u, 0} (Sum.inr b : Fin c ⊕ Fin q)
            = (schemesCurvesDef_370.{u} c q).symm (ULift.up.{u, 0} i) := by
          rw [← h_mem_hyp_3830]
        rw [h_zmod_eq_hyp_14]
    · rintro (⟨y, ⟨a, rfl⟩, rfl⟩ | ⟨y, ⟨b, rfl⟩, rfl⟩)
      · refine ⟨_, ⟨((schemesCurvesDef_370.{u} c q) (ULift.up.{u, 0} (Sum.inl a))).down, rfl⟩, ?_⟩
        rw [h1, h2]
        congr 1
        rw [ULift.up_down, Equiv.symm_apply_apply]
      · refine ⟨_, ⟨((schemesCurvesDef_370.{u} c q) (ULift.up.{u, 0} (Sum.inr b))).down, rfl⟩, ?_⟩
        rw [h1, h3]
        congr 1
        rw [ULift.up_down, Equiv.symm_apply_apply]
  rw [ideal_scheme_eq_lem_40, ideal_scheme_eq_lem_40,
    ideal_scheme_eq_lem_40, ideal_scheme_eq_lem_66, ideal_scheme_eq_lem_66,
    ideal_scheme_eq_lem_66, ← ideal_scheme_eq_lem_34, ← Ideal.span_union, h_closed_hyp_32]

theorem schemes_curves_prop_of_closed_scheme_lem_82 (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) (k : Type u) [Field k]
    {A A' : Scheme.{u}} [IsAffine A] [IsAffine A'] (M c n q : ℕ)
    (ρ : A ⟶ schemeDef_222 k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (hρ : SchemesCurvesNs408 (schemesCurvesDef_584 k (ULift.{u, 0} (Fin M))) ρ c)
    (g : A' ⟶ A)
    (ρ' : A' ⟶ schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))) [IsClosedImmersion ρ']
    (hcomm : ρ' ≫ schemesCurvesDef_216 k M n = g ≫ ρ)
    (F : Fin q →
      ↑((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (Δ : ↑((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (det_exists_lem_30 : RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.appTop ρ')) =
      Ideal.map (CommRingCat.Hom.hom (Scheme.Hom.appTop (schemesCurvesDef_216 k M n)))
          (RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.appTop ρ))) ⊔
        Ideal.span (Set.range F))
    (hD : ρ' ⁻¹ᵁ ((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ) = ⊤)
    (hsmooth : Smooth (IsMvpolyPolyNeZeroPred22 k M n q F
      ((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ))) :
    SchemesCurvesNs408 (schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin n))) ρ' (c + q) := by
  classical
  have h_step_hyp_39594 : IsAffine
      (((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ).toScheme) :=
    (isAffineOpen_top (schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n)))).basicOpen Δ
  have h_step_hyp_48420 : Scheme.Hom.ker ρ' =
      (Scheme.Hom.ker ρ).comap (schemesCurvesDef_216 k M n) ⊔
        Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range F)) := by
    rw [ideal_scheme_eq_of_closed_lem ρ', det_exists_lem_30, ideal_scheme_eq_lem_34,
      ideal_scheme_eq_of_closed_lem ρ, Scheme.IdealSheafData.ideal_eq_lem_30]
  have h_finite_hyp_38 : (idealDef_246 k q Finset.univ).comap
        (IsMvpolyPolyNeZeroPred22 k M n q F ((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ)
          ≫ schemesCurvesDef_436 k M q)
      = (Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range F))).comap
          ((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ).ι := by
    have h_closed_hyp_32 :
        ⇑(CommRingCat.Hom.hom (Scheme.Hom.appTop
            (IsMvpolyPolyNeZeroPred22 k M n q F
              ((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ)
              ≫ schemesCurvesDef_436 k M q))) ''
          Set.range (fun j : Fin q =>
            AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} j))
        = ⇑(CommRingCat.Hom.hom (Scheme.Hom.appTop
            ((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ).ι)) ''
          Set.range F := by
      rw [← Set.range_comp, ← Set.range_comp]
      refine congrArg Set.range (funext fun j => ?_)
      show (ConcreteCategory.hom (Scheme.Hom.appTop
            (IsMvpolyPolyNeZeroPred22 k M n q F
              ((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ)
              ≫ schemesCurvesDef_436 k M q)))
            (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} j))
          = (ConcreteCategory.hom (Scheme.Hom.appTop
              ((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ).ι)) (F j)
      rw [scheme_eq_lem_70, schemes_curves_eq_lem_3614, scheme_eq_lem_240]
    rw [ideal_scheme_eq_lem_40, ideal_scheme_eq_lem_66,
      ideal_scheme_eq_lem_66, h_closed_hyp_32]
  intro x
  obtain ⟨U₀, hU₀, q₀, h_step_hyp_12726, h_step_hyp_13288, h_step_hyp_9958⟩ := hρ (g.base x)
  have := h_step_hyp_12726
  have h_mem_hyp_2744 : (schemesCurvesDef_216 k M n).base (ρ'.base x) ∈ U₀ := by
    have hb : (ρ' ≫ schemesCurvesDef_216 k M n).base x = (g ≫ ρ).base x := by rw [hcomm]
    simpa using (hb ▸ hU₀ : _)
  have h_mem_hyp_668 : ρ'.base x ∈
      (schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ := by
    have hx : x ∈ ρ' ⁻¹ᵁ ((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ) := by
      rw [hD]; trivial
    exact hx
  set U : (schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).Opens :=
    (schemesCurvesDef_216 k M n ⁻¹ᵁ U₀) ⊓
      ((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ) with h_step_hyp_7584
  have h_le_hyp_14798 : U ≤ (schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ := by
    rw [h_step_hyp_7584]; exact inf_le_right
  set G : U.toScheme ⟶ schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin q)) :=
    (schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).homOfLE h_le_hyp_14798 ≫
      IsMvpolyPolyNeZeroPred22 k M n q F ((schemeDef_222 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ)
    with h_step_hyp_17858
  have h_step_hyp_32338 : G ≫ schemesCurvesDef_216 k M q = U.ι ≫ schemesCurvesDef_216 k M n := by
    rw [h_step_hyp_17858, Category.assoc, schemes_curves_eq_lem_3480, ← Category.assoc, Scheme.homOfLE_ι]
  have hsub : Set.range ⇑G.base ⊆ Set.range ⇑(schemesCurvesDef_216 k M q ⁻¹ᵁ U₀).ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro y ⟨z, rfl⟩
    have hz : (G ≫ schemesCurvesDef_216 k M q).base z = (U.ι ≫ schemesCurvesDef_216 k M n).base z := by rw [h_step_hyp_32338]
    have hz' : (schemesCurvesDef_216 k M q).base (G.base z) = (schemesCurvesDef_216 k M n).base (U.ι.base z) := by
      simpa using hz
    show (schemesCurvesDef_216 k M q).base (G.base z) ∈ U₀
    rw [hz']
    have h_mem_hyp_1992 : U.ι.base z ∈ U := z.2
    exact h_mem_hyp_1992.1
  set L : U.toScheme ⟶ (schemesCurvesDef_216 k M q ⁻¹ᵁ U₀).toScheme :=
    IsOpenImmersion.lift (schemesCurvesDef_216 k M q ⁻¹ᵁ U₀).ι G hsub with h_log_abs_hyp_20
  have h_step_hyp_62188 : L ≫ (schemesCurvesDef_216 k M q ⁻¹ᵁ U₀).ι = G :=
    IsOpenImmersion.lift_fac _ _ hsub
  have h_step_hyp_27726 : Smooth G := by
    rw [h_step_hyp_17858]
    have := hsmooth
    infer_instance
  have h_step_hyp_5016 : Smooth L := by
    refine schemes_curves_prop_of_scheme_lem_812 L (schemesCurvesDef_216 k M q ⁻¹ᵁ U₀).ι ?_
    rw [h_step_hyp_62188]; exact h_step_hyp_27726
  set P : (schemesCurvesDef_216 k M q ⁻¹ᵁ U₀).toScheme ⟶ schemeDef_222 k (ULift.{u, 0} (Fin c ⊕ Fin q)) :=
    schemeSchemeDef_40 k M q c U₀ q₀ with h_step_hyp_50862
  have h_step_hyp_19284 : Smooth P := schemes_curves_prop_of_scheme_lem_754 polynomial_rings_eq_of_mvpoly_poly_lem_560 k M q c U₀ q₀ h_step_hyp_13288
  set artin_galois_eq_lem_7100 : U.toScheme ⟶ schemeDef_222 k (ULift.{u, 0} (Fin (c + q))) :=
    L ≫ P ≫ (schemesCurvesDef_128 (schemesCurvesDef_370.{u} c q) (Spec (CommRingCat.of k))).hom
    with h_step_hyp_9964
  refine ⟨U, ⟨h_mem_hyp_2744, h_mem_hyp_668⟩, artin_galois_eq_lem_7100, ?_, ?_, ?_⟩
  · have := h_step_hyp_5016
    have := h_step_hyp_19284
    rw [h_step_hyp_9964]
    infer_instance
  · rw [h_step_hyp_9964, Category.assoc, Category.assoc,
      schemes_curves_eq_lem_3318, h_step_hyp_50862, schemes_curves_eq_of_scheme_lem_1002, ← Category.assoc,
      h_step_hyp_62188, h_step_hyp_17858, Category.assoc, schemes_curves_eq_lem_3572, ← Category.assoc, Scheme.homOfLE_ι]
  · have hA : (idealDef_246 k c Finset.univ).comap (L ≫ P ≫ schemesCurvesDef_216 k c q)
        = (Scheme.Hom.ker ρ).comap (U.ι ≫ schemesCurvesDef_216 k M n) := by
      rw [h_step_hyp_50862, ← schemes_curves_eq_of_scheme_lem_1172 k M q c U₀ q₀ h_step_hyp_13288,
        Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp, ← h_step_hyp_9958,
        schemes_curves_eq_of_ideal_scheme_lem_962, ← Scheme.IdealSheafData.comap_comp,
        ← Scheme.IdealSheafData.comap_comp, Category.assoc, morphismRestrict_ι,
        ← Category.assoc, h_step_hyp_62188, h_step_hyp_32338]
    have hB : (idealDef_246 k q Finset.univ).comap (L ≫ P ≫ schemesCurvesDef_436 k c q)
        = (Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range F))).comap U.ι := by
      rw [h_step_hyp_50862, schemes_curves_eq_of_scheme_lem_632, ← Category.assoc, h_step_hyp_62188, h_step_hyp_17858, Category.assoc,
        Scheme.IdealSheafData.comap_comp, h_finite_hyp_38, ← Scheme.IdealSheafData.comap_comp,
        Scheme.homOfLE_ι]
    have key : (idealDef_246 k (c + q) Finset.univ).comap artin_galois_eq_lem_7100
        = (idealDef_246 k c Finset.univ).comap (L ≫ P ≫ schemesCurvesDef_216 k c q)
          ⊔ (idealDef_246 k q Finset.univ).comap (L ≫ P ≫ schemesCurvesDef_436 k c q) := by
      rw [h_step_hyp_9964, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp,
        schemes_curves_eq_lem_1140, Scheme.IdealSheafData.comap_sup,
        Scheme.IdealSheafData.comap_sup]
      simp only [← Scheme.IdealSheafData.comap_comp]
    have core_arithmetic_eq_of_matrix_lem_356 : idealSchemeIdealDef_4 (Scheme.Hom.ker ρ') U
        = (Scheme.Hom.ker ρ).comap (U.ι ≫ schemesCurvesDef_216 k M n)
          ⊔ (Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range F))).comap U.ι := by
      rw [schemes_curves_eq_of_ideal_scheme_lem_962, h_step_hyp_48420, Scheme.IdealSheafData.comap_sup,
        ← Scheme.IdealSheafData.comap_comp]
    rw [core_arithmetic_eq_of_matrix_lem_356, key, hA, hB]

theorem schemes_curves_prop_lem_1644 (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u})
    (hgr : ClosedSchemeStruct12.{u}) : ClosedSchemeStruct6.{u} := by
  intro k _ _ X Y A mvpolyPolyIdealDef_20 polynomial_rings_eq_lem_6492 polynomial_rings_eq_lem_1446 _ _ _ _ i _ hi M c ρ _ hρ h_mem_hyp_3336 r h _ hh y
  obtain ⟨V, hyV, h_step_hyp_28078, A', h_step_hyp_15860, h_step_hyp_59146, h_step_hyp_56908, h_step_hyp_1272, h_step_hyp_43348, g, h_eq_hyp_1360, h_step_hyp_2310, j, h_step_hyp_33284,
    h_step_hyp_31996, n, q, h_le_hyp_11484, σ, h_step_hyp_61682, h_step_hyp_25358, F, Δ, h_step_hyp_31964, h_step_hyp_874, h_step_hyp_21940⟩ :=
      hgr k X Y A mvpolyPolyIdealDef_20 polynomial_rings_eq_lem_6492 polynomial_rings_eq_lem_1446 i hi M ρ hρ r h hh y
  have := h_step_hyp_59146
  have := h_step_hyp_61682
  refine ⟨V, hyV, h_step_hyp_28078, A', h_step_hyp_15860, h_step_hyp_59146, h_step_hyp_56908, h_step_hyp_1272, h_step_hyp_43348, g, h_eq_hyp_1360, h_step_hyp_2310, j, h_step_hyp_33284, h_step_hyp_31996,
    n, by omega, ?_⟩
  intro N hN
  obtain ⟨p, rfl⟩ : ∃ p, N = n + p := ⟨N - n, by omega⟩
  rw [show M + (n + p) = M + n + p from by omega,
    show c + (n + p - r) = c + q + p from by omega]
  have hcc : SchemesCurvesNs408 (schemesCurvesDef_584 k (ULift.{u, 0} (Fin M ⊕ Fin n)))
      σ (c + q) :=
    schemes_curves_prop_of_closed_scheme_lem_82 polynomial_rings_eq_of_mvpoly_poly_lem_560 k M c n q ρ h_mem_hyp_3336 g σ h_step_hyp_25358 F Δ h_step_hyp_31964 h_step_hyp_874 h_step_hyp_21940
  have h_step_hyp_44146 : SchemesCurvesNs408 (schemesCurvesDef_584 k (ULift.{u, 0} (Fin (M + n))))
      (σ ≫ (schemesCurvesDef_128 (schemesCurvesDef_370.{u} M n) (Spec (CommRingCat.of k))).hom)
      (c + q) :=
    SchemesCurvesNs408.schemes_curves_prop_of_closed_scheme_lem_64 hcc
      (schemesCurvesDef_128 (schemesCurvesDef_370.{u} M n) (Spec (CommRingCat.of k)))
      (schemesCurvesDef_584 k (ULift.{u, 0} (Fin (M + n))))
      (schemes_curves_eq_lem_3318 k (schemesCurvesDef_370.{u} M n))
  have : IsClosedImmersion
      (σ ≫ (schemesCurvesDef_128 (schemesCurvesDef_370.{u} M n) (Spec (CommRingCat.of k))).hom) :=
    inferInstance
  have h_step_hyp_20100 := SchemesCurvesNs408.schemes_curves_prop_of_closed_scheme_lem_84 polynomial_rings_eq_of_mvpoly_poly_lem_560 k
      (σ ≫ (schemesCurvesDef_128 (schemesCurvesDef_370.{u} M n) (Spec (CommRingCat.of k))).hom) p h_step_hyp_44146
  refine ⟨(σ ≫ (schemesCurvesDef_128 (schemesCurvesDef_370.{u} M n) (Spec (CommRingCat.of k))).hom) ≫
      schemesCurvesDef_814 k (M + n) p ≫
        (schemesCurvesDef_128 (schemesCurvesDef_370.{u} (M + n) p) (Spec (CommRingCat.of k))).hom,
    inferInstance, ?_, h_step_hyp_20100⟩
  have h_step_hyp_11072 : schemesCurvesDef_814 k (M + n) p ≫
      (schemesCurvesDef_128 (schemesCurvesDef_370.{u} (M + n) p) (Spec (CommRingCat.of k))).hom ≫
        schemesCurvesDef_584 k (ULift.{u, 0} (Fin (M + n + p)))
      = schemesCurvesDef_584 k (ULift.{u, 0} (Fin (M + n))) := by
    rw [schemes_curves_eq_lem_3318, schemes_curves_eq_lem_706]
  simp only [Category.assoc]
  rw [h_step_hyp_11072, schemes_curves_eq_lem_3318, ← schemes_curves_eq_lem_4108, ← Category.assoc,
    h_step_hyp_25358, Category.assoc, hρ, h_step_hyp_2310]

end SchemesCurvesNs936

end
