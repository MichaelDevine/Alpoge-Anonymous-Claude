import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.MatrixLinear.SchemesCurvesNs936DataMvpolyPoly756

universe u v w

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs700

private theorem schemes_curves_prop_lem_1408 {C : Type w} [Category.{v} C] {Z X Y P Q : C}
    {f : Z ⟶ X} {g : Z ⟶ Y} {inl : X ⟶ P} {inr : Y ⟶ P} (H : IsPushout f g inl inr) (e : P ≅ Q) :
    IsPushout f g (inl ≫ e.hom) (inr ≫ e.hom) := by
  have t : IsPushout (𝟙 X) inl (inl ≫ e.hom) e.hom := IsPushout.of_horiz_isIso ⟨by simp⟩
  have h := H.paste_horiz t
  simpa using h

private theorem schemes_curves_prop_lem_1592 {S R B B' : CommRingCat.{u}} {f : S ⟶ R}
    {f' : S ⟶ B'} {g : R ⟶ B} {g' : B' ⟶ B} (H : IsPushout f f' g g') :
    IsPullback (Spec.map g) (Spec.map g') (Spec.map f) (Spec.map f') :=
  (H.op.map Scheme.Spec).flip

private theorem schemes_curves_prop_lem_964 {R S : CommRingCat.{u}} (f : R ⟶ S)
    (hf : RingHom.IsStandardSmooth (CommRingCat.Hom.hom f)) :
    AlgebraicGeometry.Smooth (Spec.map f) :=
  (AlgebraicGeometry.HasRingHomProperty.Spec_iff
    (P := @AlgebraicGeometry.Smooth)).mpr hf.smooth

theorem schemes_curves_exists_of_scheme_lem_14 {X Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine X] (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] (y : ↥Y) :
    ∃ (V : Y.Opens) (_ : y ∈ V) (_ : AlgebraicGeometry.IsAffineOpen V),
      RingHom.IsStandardSmooth (CommRingCat.Hom.hom ((V.ι ≫ h).appTop)) := by
  obtain ⟨_, _, V₀, h_step_hyp_53970, h_step_hyp_36866, _, _⟩ :=
    AlgebraicGeometry.Smooth.exists_isStandardSmooth h y
  have h_le_hyp_10054 : V₀ ≤ h ⁻¹ᵁ (⊤ : X.Opens) := le_top
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : RingHom.Smooth (CommRingCat.Hom.hom (h.appLE ⊤ V₀ h_le_hyp_10054)) :=
    AlgebraicGeometry.HasRingHomProperty.appLE (@AlgebraicGeometry.Smooth) h inferInstance
      ⟨⊤, AlgebraicGeometry.isAffineOpen_top X⟩ ⟨V₀, h_step_hyp_53970⟩ h_le_hyp_10054
  obtain ⟨s, hs, h_eq_hyp_5802⟩ :=
    (RingHom.locally_iff_isLocalization RingHom.isStandardSmooth_respectsIso _).mp
      (RingHom.smooth_iff_locally_isStandardSmooth.mp polynomial_rings_eq_of_mvpoly_poly_lem_560)
  obtain ⟨t, primeSpectrumIdealPrimeDef, polynomial_rings_le_lem_1006⟩ : ∃ t ∈ s, y ∈ Y.basicOpen t := by
    by_contra hcon
    push Not at hcon
    have h2 : Ideal.span ((ConcreteCategory.hom (Y.presheaf.germ V₀ y h_step_hyp_36866)) ''
          (↑s : Set ↑Γ(Y, V₀)))
        ≤ IsLocalRing.maximalIdeal ↑(Y.presheaf.stalk y) := by
      rw [Ideal.span_le]
      rintro z ⟨u, hu, rfl⟩
      exact (IsLocalRing.mem_maximalIdeal _).mpr
        (fun h_nat_deg_hyp_74 => hcon u (Finset.mem_coe.mp hu) ((Y.mem_basicOpen u y h_step_hyp_36866).mpr h_nat_deg_hyp_74))
    have h1 : (1 : ↑(Y.presheaf.stalk y)) ∈
        Ideal.span ((ConcreteCategory.hom (Y.presheaf.germ V₀ y h_step_hyp_36866)) ''
          (↑s : Set ↑Γ(Y, V₀))) := by
      rw [← Ideal.map_span, hs, Ideal.map_top]
      exact Submodule.mem_top
    exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top ((Ideal.eq_top_iff_one _).mpr (h2 h1))
  have h_val_hyp_138 : Y.basicOpen t ≤ h ⁻¹ᵁ (⊤ : X.Opens) := le_top
  have h_sum_hyp_116 : (⊤ : (Y.basicOpen t).toScheme.Opens) ≤ (Y.basicOpen t).ι ⁻¹ᵁ (Y.basicOpen t) := by
    simp
  have : IsLocalization.Away t ↑Γ(Y, Y.basicOpen t) := h_step_hyp_53970.isLocalization_basicOpen t
  have h_eq_hyp_2234 := h_eq_hyp_5802 t primeSpectrumIdealPrimeDef ↑Γ(Y, Y.basicOpen t)
  have hA : RingHom.IsStandardSmooth
      (CommRingCat.Hom.hom (h.appLE ⊤ (Y.basicOpen t) h_val_hyp_138)) := by
    have h0 : h.appLE ⊤ V₀ h_le_hyp_10054 ≫ Y.presheaf.map (homOfLE (Y.basicOpen_le t)).op
        = h.appLE ⊤ (Y.basicOpen t) h_val_hyp_138 :=
      AlgebraicGeometry.Scheme.Hom.appLE_map h h_le_hyp_10054 (homOfLE (Y.basicOpen_le t)).op
    rw [← h0, CommRingCat.hom_comp]
    exact h_eq_hyp_2234
  refine ⟨Y.basicOpen t, polynomial_rings_le_lem_1006, h_step_hyp_53970.basicOpen t, ?_⟩
  have hfin : ((Y.basicOpen t).ι ≫ h).appTop
      = h.appLE ⊤ (Y.basicOpen t) h_val_hyp_138 ≫
        (Y.basicOpen t).ι.appLE (Y.basicOpen t) ⊤ h_sum_hyp_116 := by
    rw [AlgebraicGeometry.Scheme.Hom.appLE_comp_appLE]
    exact (AlgebraicGeometry.Scheme.Hom.appLE_eq_app ((Y.basicOpen t).ι ≫ h)).symm
  rw [hfin, CommRingCat.hom_comp]
  exact RingHom.isStandardSmooth_respectsIso.1 _
    (asIso ((Y.basicOpen t).ι.appLE (Y.basicOpen t) ⊤ h_sum_hyp_116)).commRingCatIsoToRingEquiv hA

theorem surj_exists_lem_20 {S R B : CommRingCat.{u}} (f : S ⟶ R)
    (hf : Function.Surjective ⇑(CommRingCat.Hom.hom f)) (g : R ⟶ B)
    (hg : RingHom.IsStandardSmooth (CommRingCat.Hom.hom g)) :
    ∃ (B' : CommRingCat.{u}) (f' : S ⟶ B') (g' : B' ⟶ B),
      RingHom.IsStandardSmooth (CommRingCat.Hom.hom f') ∧
        Function.Surjective ⇑(CommRingCat.Hom.hom g') ∧
        CategoryTheory.IsPushout f f' g g' := by
  let _ : Algebra (↑S : Type u) (↑R : Type u) := (CommRingCat.Hom.hom f).toAlgebra
  let _ : Algebra (↑R : Type u) (↑B : Type u) := (CommRingCat.Hom.hom g).toAlgebra
  let _ : Algebra (↑S : Type u) (↑B : Type u) :=
    ((CommRingCat.Hom.hom g).comp (CommRingCat.Hom.hom f)).toAlgebra
  have : IsScalarTower (↑S : Type u) (↑R : Type u) (↑B : Type u) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsStandardSmooth (↑R : Type u) (↑B : Type u) := hg
  obtain ⟨B', h_step_hyp_37828, h_step_hyp_37966, polynomial_rings_iff_lem_218, hss, h_step_hyp_18364, e, he⟩ :=
    MatrixLinearDataNs.matrix_linear_eq_of_surj_lem (↑S : Type u) (↑R : Type u) (↑B : Type u) hf
  have hcoe : ∀ x : (↑R : Type u) ⊗[(↑S : Type u)] B',
      (CommRingCat.Hom.hom (RingEquiv.toCommRingCatIso e.toRingEquiv).hom) x = e x :=
    fun _ => rfl
  have h_step_hyp_49662 : ∀ r : (↑R : Type u),
      (algebraMap (↑R : Type u) (↑B : Type u)) r = (CommRingCat.Hom.hom g) r := fun _ => rfl
  have key := schemes_curves_prop_lem_1408
    (CommRingCat.isPushout_tensorProduct (↑S : Type u) (↑R : Type u) B')
    (RingEquiv.toCommRingCatIso e.toRingEquiv)
  have e1 : CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
      (↑R : Type u) →+* ((↑R : Type u) ⊗[(↑S : Type u)] B')) ≫
      (RingEquiv.toCommRingCatIso e.toRingEquiv).hom = g := by
    apply CommRingCat.hom_ext
    refine RingHom.ext fun r => ?_
    simpa [hcoe, h_step_hyp_49662] using e.commutes r
  have e2 : CommRingCat.ofHom
      ((Algebra.TensorProduct.includeRight : B' →ₐ[(↑S : Type u)]
        ((↑R : Type u) ⊗[(↑S : Type u)] B')).toRingHom) ≫
      (RingEquiv.toCommRingCatIso e.toRingEquiv).hom
      = CommRingCat.ofHom polynomial_rings_iff_lem_218.toRingHom := by
    apply CommRingCat.hom_ext
    refine RingHom.ext fun b => ?_
    simpa [hcoe] using he b
  rw [e1, e2] at key
  exact ⟨CommRingCat.of B', CommRingCat.ofHom (algebraMap (↑S : Type u) B'),
    CommRingCat.ofHom polynomial_rings_iff_lem_218.toRingHom, RingHom.isStandardSmooth_algebraMap.mpr ‹_›, h_step_hyp_18364, key⟩

theorem closed_scheme_exists_lem {X A Y : Scheme.{u}} [AlgebraicGeometry.IsAffine X]
    [AlgebraicGeometry.IsAffine A] (i : X ⟶ A) [AlgebraicGeometry.IsClosedImmersion i]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] (y : ↥Y) :
    ∃ (V : Y.Opens) (_ : y ∈ V) (_ : AlgebraicGeometry.IsAffineOpen V) (A₀ : Scheme.{u})
      (_ : AlgebraicGeometry.IsAffine A₀) (f : A₀ ⟶ A) (_ : AlgebraicGeometry.Smooth f)
      (j : V.toScheme ⟶ A₀) (_ : AlgebraicGeometry.IsClosedImmersion j),
      CategoryTheory.IsPullback j (V.ι ≫ h) f i := by
  obtain ⟨V, hyV, hV, hss⟩ := schemes_curves_exists_of_scheme_lem_14 h y
  have : AlgebraicGeometry.IsAffine V.toScheme := hV
  obtain ⟨B', f', g', hf', hg', hpo⟩ :=
    surj_exists_lem_20 (i.appTop)
      (AlgebraicGeometry.IsClosedImmersion.isAffine_surjective_of_isAffine i).2
      ((V.ι ≫ h).appTop) hss
  have : AlgebraicGeometry.Smooth (Spec.map f') := schemes_curves_prop_lem_964 f' hf'
  have : AlgebraicGeometry.IsClosedImmersion (Spec.map g') :=
    AlgebraicGeometry.IsClosedImmersion.spec_of_surjective _ hg'
  refine ⟨V, hyV, hV, Spec B', inferInstance, Spec.map f' ≫ A.isoSpec.inv, inferInstance,
    V.toScheme.isoSpec.hom ≫ Spec.map g', inferInstance, ?_⟩
  refine (schemes_curves_prop_lem_1592 hpo).flip.of_iso V.toScheme.isoSpec.symm (Iso.refl _)
    X.isoSpec.symm A.isoSpec.symm ?_ ?_ ?_ ?_
  · simp
  · simpa using AlgebraicGeometry.Scheme.isoSpec_inv_naturality (V.ι ≫ h)
  · simp
  · simpa using AlgebraicGeometry.Scheme.isoSpec_inv_naturality i

theorem schemes_curves_prop_of_scheme_lem {P B X A : Scheme.{u}} (pb : P ⟶ B) (polynomialRingsDef_452 : P ⟶ X)
    (b : B ⟶ A) (x : X ⟶ A) (H : CategoryTheory.IsPullback pb polynomialRingsDef_452 b x) (U : A.Opens)
    (hle : pb ⁻¹ᵁ (b ⁻¹ᵁ U) ≤ polynomialRingsDef_452 ⁻¹ᵁ (x ⁻¹ᵁ U)) :
    CategoryTheory.IsPullback
      (AlgebraicGeometry.morphismRestrict pb (b ⁻¹ᵁ U))
      (P.homOfLE hle ≫ AlgebraicGeometry.morphismRestrict polynomialRingsDef_452 (x ⁻¹ᵁ U))
      (AlgebraicGeometry.morphismRestrict b U)
      (AlgebraicGeometry.morphismRestrict x U) := by
  have t := _root_.AlgebraicGeometry.isPullback_morphismRestrict x U
  have s := _root_.AlgebraicGeometry.isPullback_morphismRestrict pb (b ⁻¹ᵁ U)
  have s2 := s.paste_vert H
  have p : (AlgebraicGeometry.morphismRestrict pb (b ⁻¹ᵁ U)) ≫
      (AlgebraicGeometry.morphismRestrict b U) =
      (P.homOfLE hle ≫ AlgebraicGeometry.morphismRestrict polynomialRingsDef_452 (x ⁻¹ᵁ U)) ≫
        (AlgebraicGeometry.morphismRestrict x U) := by
    rw [← cancel_mono U.ι]
    simp [AlgebraicGeometry.morphismRestrict_ι, H.w]
  refine IsPullback.of_bot ?_ p t
  have e1 : (P.homOfLE hle ≫ AlgebraicGeometry.morphismRestrict polynomialRingsDef_452 (x ⁻¹ᵁ U)) ≫ (x ⁻¹ᵁ U).ι
      = (pb ⁻¹ᵁ (b ⁻¹ᵁ U)).ι ≫ polynomialRingsDef_452 := by
    rw [Category.assoc, AlgebraicGeometry.morphismRestrict_ι, ← Category.assoc,
      AlgebraicGeometry.Scheme.homOfLE_ι]
  have e2 : (AlgebraicGeometry.morphismRestrict b U) ≫ U.ι = (b ⁻¹ᵁ U).ι ≫ b :=
    AlgebraicGeometry.morphismRestrict_ι b U
  rw [e1, e2]
  exact s2

end SchemesCurvesNs700

theorem ClosedSchemeStruct16 :
    ∀ (k : Type u) [Field k] (X : Scheme.{u}) [AlgebraicGeometry.IsAffine X]
      (mvpolyPolyIdealDef_20 : X ⟶ Spec (CommRingCat.of k)) (A : Scheme.{u}) [AlgebraicGeometry.IsAffine A]
      (polynomial_rings_eq_lem_1446 : A ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth polynomial_rings_eq_lem_1446]
      [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_1446]
      (polynomialRingsDef_660 : X ⟶ A) [AlgebraicGeometry.IsClosedImmersion polynomialRingsDef_660],
      polynomialRingsDef_660 ≫ polynomial_rings_eq_lem_1446 = mvpolyPolyIdealDef_20 →
      ∀ (Y : Scheme.{u}) (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)) (φ : Y ⟶ X)
        [AlgebraicGeometry.Smooth φ], φ ≫ mvpolyPolyIdealDef_20 = polynomial_rings_eq_lem_6492 → ∀ y : ↥Y,
        ∃ (V : Y.Opens) (_ : y ∈ V) (_ : AlgebraicGeometry.IsAffineOpen V) (g : Γ(A, ⊤))
          (_ : (φ ≫ polynomialRingsDef_660).base y ∈ A.basicOpen g) (B : Scheme.{u})
          (_ : AlgebraicGeometry.IsAffine B) (pB : B ⟶ Spec (CommRingCat.of k))
          (_ : AlgebraicGeometry.Smooth pB) (_ : AlgebraicGeometry.LocallyOfFiniteType pB)
          (q : B ⟶ (A.basicOpen g).toScheme) (_ : AlgebraicGeometry.Smooth q)
          (_ : ∀ a : ↥((A.basicOpen g).toScheme), ∃ b : ↥B, q.base b = a)
          (_ : q ≫ (A.basicOpen g).ι ≫ polynomial_rings_eq_lem_1446 = pB)
          (hasDerivDef_10 : V.toScheme ⟶ B) (_ : AlgebraicGeometry.IsClosedImmersion hasDerivDef_10)
          (ψ : V.toScheme ⟶ (polynomialRingsDef_660 ⁻¹ᵁ A.basicOpen g).toScheme),
          ψ ≫ (polynomialRingsDef_660 ⁻¹ᵁ A.basicOpen g).ι = V.ι ≫ φ ∧
            CategoryTheory.IsPullback hasDerivDef_10 ψ q
              (AlgebraicGeometry.morphismRestrict polynomialRingsDef_660 (A.basicOpen g)) := by
  intro k _ X _ mvpolyPolyIdealDef_20 A _ polynomial_rings_eq_lem_1446 _ _ polynomialRingsDef_660 _ _ Y polynomial_rings_eq_lem_6492 φ _ _ y
  obtain ⟨V, hyV, hV, A₀, hA₀, coreArithmeticDef_1330, hfA, j, hj, Hsq⟩ :=
    SchemesCurvesNs700.closed_scheme_exists_lem polynomialRingsDef_660 φ y
  have : AlgebraicGeometry.IsAffine V.toScheme := hV
  have : AlgebraicGeometry.IsAffine A₀ := hA₀
  have : AlgebraicGeometry.Smooth coreArithmeticDef_1330 := hfA
  have : AlgebraicGeometry.IsClosedImmersion j := hj
  have h_step_hyp_25694 : coreArithmeticDef_1330.base (j.base ⟨y, hyV⟩) = (φ ≫ polynomialRingsDef_660).base y := by
    have hw : (j ≫ coreArithmeticDef_1330).base ⟨y, hyV⟩ = ((V.ι ≫ φ) ≫ polynomialRingsDef_660).base ⟨y, hyV⟩ := by rw [Hsq.w]
    exact hw
  have hmem : (φ ≫ polynomialRingsDef_660).base y ∈ Set.range coreArithmeticDef_1330.base := ⟨j.base ⟨y, hyV⟩, h_step_hyp_25694⟩
  obtain ⟨matrixDef_496, ⟨core_arithmetic_eq_lem_11810, ⟨g, rfl⟩, rfl⟩, hpU, h_step_hyp_29072⟩ :=
    (AlgebraicGeometry.isBasis_basicOpen A).exists_subset_of_mem_open hmem
      coreArithmeticDef_1330.isOpenMap.isOpen_range
  have hle : j ⁻¹ᵁ (coreArithmeticDef_1330 ⁻¹ᵁ A.basicOpen g) ≤ (V.ι ≫ φ) ⁻¹ᵁ (polynomialRingsDef_660 ⁻¹ᵁ A.basicOpen g) := by
    have h_zmod_eq_hyp_14 : (j ≫ coreArithmeticDef_1330) ⁻¹ᵁ A.basicOpen g = ((V.ι ≫ φ) ≫ polynomialRingsDef_660) ⁻¹ᵁ A.basicOpen g := by
      rw [Hsq.w]
    exact le_of_eq h_zmod_eq_hyp_14
  have h_eq_hyp_1678 := SchemesCurvesNs700.schemes_curves_prop_of_scheme_lem j (V.ι ≫ φ) coreArithmeticDef_1330 polynomialRingsDef_660 Hsq
    (A.basicOpen g) hle
  have h_step_hyp_57856 : AlgebraicGeometry.IsAffineOpen (coreArithmeticDef_1330 ⁻¹ᵁ A.basicOpen g) := by
    rw [AlgebraicGeometry.Scheme.preimage_basicOpen]
    exact (AlgebraicGeometry.isAffineOpen_top A₀).basicOpen _
  have : AlgebraicGeometry.IsAffine (coreArithmeticDef_1330 ⁻¹ᵁ A.basicOpen g).toScheme := h_step_hyp_57856
  have h_step_hyp_50912 : AlgebraicGeometry.IsAffineOpen (j ⁻¹ᵁ (coreArithmeticDef_1330 ⁻¹ᵁ A.basicOpen g)) := by
    rw [AlgebraicGeometry.Scheme.preimage_basicOpen, AlgebraicGeometry.Scheme.preimage_basicOpen]
    exact (AlgebraicGeometry.isAffineOpen_top V.toScheme).basicOpen _
  have : AlgebraicGeometry.IsAffine (j ⁻¹ᵁ (coreArithmeticDef_1330 ⁻¹ᵁ A.basicOpen g)).toScheme := h_step_hyp_50912
  set W : V.toScheme.Opens := j ⁻¹ᵁ (coreArithmeticDef_1330 ⁻¹ᵁ A.basicOpen g)
  have hrange : Set.range (W.ι ≫ V.ι).base = Set.range ((W.ι ≫ V.ι).opensRange).ι.base := by
    simp
  obtain ⟨e, h_step_hyp_61006⟩ : ∃ e : W.toScheme ≅ ((W.ι ≫ V.ι).opensRange).toScheme,
      e.hom ≫ ((W.ι ≫ V.ι).opensRange).ι = W.ι ≫ V.ι :=
    ⟨AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq (W.ι ≫ V.ι) _ hrange,
      AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hrange⟩
  have h1 : e.inv ≫ (W.ι ≫ V.ι) = ((W.ι ≫ V.ι).opensRange).ι := by
    rw [Iso.inv_comp_eq]
    exact h_step_hyp_61006.symm
  have h_step_hyp_21732 : AlgebraicGeometry.IsAffineOpen ((W.ι ≫ V.ι).opensRange) :=
    AlgebraicGeometry.isAffineOpen_opensRange (W.ι ≫ V.ι)
  have h_mem_hyp_3384 : y ∈ (W.ι ≫ V.ι).opensRange := by
    show y ∈ Set.range (W.ι ≫ V.ι).base
    refine ⟨⟨⟨y, hyV⟩, ?_⟩, rfl⟩
    show coreArithmeticDef_1330.base (j.base ⟨y, hyV⟩) ∈ A.basicOpen g
    rw [h_step_hyp_25694]
    exact hpU
  have h_step_hyp_15960 : ∀ a : ↥((A.basicOpen g).toScheme),
      ∃ b : ↥((coreArithmeticDef_1330 ⁻¹ᵁ A.basicOpen g).toScheme),
        (AlgebraicGeometry.morphismRestrict coreArithmeticDef_1330 (A.basicOpen g)).base b = a := by
    intro a
    obtain ⟨x, hx⟩ := h_step_hyp_29072 a.2
    have h_step_hyp_59856 : x ∈ coreArithmeticDef_1330 ⁻¹ᵁ A.basicOpen g := by
      show coreArithmeticDef_1330.base x ∈ A.basicOpen g
      rw [hx]
      exact a.2
    refine ⟨⟨x, h_step_hyp_59856⟩, Subtype.ext ?_⟩
    have hb := AlgebraicGeometry.morphismRestrict_base_coe coreArithmeticDef_1330 (A.basicOpen g)
      (⟨x, h_step_hyp_59856⟩ : ↥(coreArithmeticDef_1330 ⁻¹ᵁ A.basicOpen g))
    exact hb.trans hx
  have hψ' : V.toScheme.homOfLE hle ≫
      (AlgebraicGeometry.morphismRestrict (V.ι ≫ φ) (polynomialRingsDef_660 ⁻¹ᵁ A.basicOpen g) ≫
        (polynomialRingsDef_660 ⁻¹ᵁ A.basicOpen g).ι) = W.ι ≫ V.ι ≫ φ := by
    rw [AlgebraicGeometry.morphismRestrict_ι, ← Category.assoc,
      AlgebraicGeometry.Scheme.homOfLE_ι]
  refine ⟨(W.ι ≫ V.ι).opensRange, h_mem_hyp_3384, h_step_hyp_21732, g, hpU, (coreArithmeticDef_1330 ⁻¹ᵁ A.basicOpen g).toScheme,
    inferInstance,
    (AlgebraicGeometry.morphismRestrict coreArithmeticDef_1330 (A.basicOpen g)) ≫ (A.basicOpen g).ι ≫ polynomial_rings_eq_lem_1446,
    inferInstance, inferInstance,
    AlgebraicGeometry.morphismRestrict coreArithmeticDef_1330 (A.basicOpen g), inferInstance, h_step_hyp_15960, rfl,
    e.inv ≫ AlgebraicGeometry.morphismRestrict j (coreArithmeticDef_1330 ⁻¹ᵁ A.basicOpen g), inferInstance,
    e.inv ≫ (V.toScheme.homOfLE hle ≫
      AlgebraicGeometry.morphismRestrict (V.ι ≫ φ) (polynomialRingsDef_660 ⁻¹ᵁ A.basicOpen g)), ?_, ?_⟩
  · rw [← h1]
    simp only [Category.assoc]
    rw [hψ']
  · refine h_eq_hyp_1678.of_iso e (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_ <;> simp

end SchemesCurvesNs936

end
