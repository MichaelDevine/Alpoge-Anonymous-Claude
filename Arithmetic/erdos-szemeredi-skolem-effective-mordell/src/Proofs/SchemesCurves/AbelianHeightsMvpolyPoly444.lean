module

public import Proofs.SchemesCurves.AbelianHeightsDiffOnDiff

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open CategoryTheory AlgebraicGeometry Filter Topology TensorProduct CartesianMonoidalCategory
  MonObj GrpObj

open AbelianVariety (sectionValue specOver)

variable {Y : Scheme.{0}}

private def mvpolyPolyDef_444 (p : Spec (.of ℂ) ⟶ Y) (V : Y.Opens) (h : ⊤ ≤ p ⁻¹ᵁ V) : Γ(Y, V) →+* ℂ :=
  (p.appLE V ⊤ h ≫ (Scheme.ΓSpecIso (.of ℂ)).hom).hom

private lemma schemes_curves_eq_lem_2774 (p : Spec (.of ℂ) ⟶ Y) (V : Y.Opens) (h : ⊤ ≤ p ⁻¹ᵁ V)
    (s : Γ(Y, V)) : sectionValue p V s = mvpolyPolyDef_444 p V h s := by
  simp only [AbelianVariety.sectionValue, h, ↓reduceDIte, mvpolyPolyDef_444, CommRingCat.hom_comp,
    RingHom.comp_apply]

private lemma schemes_curves_eq_of_scheme_lem_626 (p : Spec (.of ℂ) ⟶ Y) {V V' : Y.Opens} (hle : V' ≤ V)
    (h : ⊤ ≤ p ⁻¹ᵁ V') (s : Γ(Y, V)) :
    sectionValue p V' (Y.presheaf.map (homOfLE hle).op s) = sectionValue p V s := by
  have h' : ⊤ ≤ p ⁻¹ᵁ V := h.trans (p.preimage_mono hle)
  rw [schemes_curves_eq_lem_2774 p V' h, schemes_curves_eq_lem_2774 p V h', mvpolyPolyDef_444, mvpolyPolyDef_444,
    ← Scheme.Hom.map_appLE p h (homOfLE hle).op]
  rfl

private lemma schemes_curves_eq_of_scheme_lem_776 {Y' : Scheme.{0}} (p : Spec (.of ℂ) ⟶ Y') (f : Y' ⟶ Y)
    (V : Y.Opens) (h : ⊤ ≤ p ⁻¹ᵁ (f ⁻¹ᵁ V)) (s : Γ(Y, V)) :
    sectionValue p (f ⁻¹ᵁ V) (f.app V s) = sectionValue (p ≫ f) V s := by
  rw [schemes_curves_eq_lem_2774 p (f ⁻¹ᵁ V) h, schemes_curves_eq_lem_2774 (p ≫ f) V h]
  exact (congrArg (fun g => (g ≫ (Scheme.ΓSpecIso (.of ℂ)).hom).hom s)
    (Scheme.Hom.comp_appLE p f V ⊤ h)).symm

private lemma scheme_eq_lem_212 {R : CommRingCat.{0}} (φ : R ⟶ .of ℂ) (x : Γ(Spec R, ⊤)) :
    sectionValue (Spec.map φ) ⊤ x = φ ((Scheme.ΓSpecIso R).hom x) := by
  have h : ⊤ ≤ Spec.map φ ⁻¹ᵁ (⊤ : (Spec R).Opens) := le_rfl
  rw [schemes_curves_eq_lem_2774 _ _ h, mvpolyPolyDef_444]
  change ((Spec.map φ).appLE ⊤ (Spec.map φ ⁻¹ᵁ ⊤) le_rfl ≫ (Scheme.ΓSpecIso (.of ℂ)).hom).hom x = _
  rw [Scheme.Hom.appLE_eq_app]
  exact congrArg (fun g => g.hom x) (Scheme.ΓSpecIso_naturality φ)

private lemma schemes_curves_iff_lem_104 (p : Spec (.of ℂ) ⟶ Y) {V : Y.Opens}
    (h : ⊤ ≤ p ⁻¹ᵁ V) (r : Γ(Y, V)) : ⊤ ≤ p ⁻¹ᵁ Y.basicOpen r ↔ sectionValue p V r ≠ 0 := by
  have e : p ⁻¹ᵁ Y.basicOpen r = (Spec (.of ℂ)).basicOpen (p.appLE V ⊤ h r) := by
    rw [Scheme.basicOpen_appLE, top_inf_eq]
  rw [e, schemes_curves_eq_lem_2774 p V h, mvpolyPolyDef_444, CommRingCat.hom_comp, RingHom.comp_apply]
  constructor
  · intro hx h0
    have hz : p.appLE V ⊤ h r = 0 := by
      apply (Scheme.ΓSpecIso (.of ℂ)).commRingCatIsoToRingEquiv.injective
      rw [map_zero]
      exact h0
    rw [hz, Scheme.basicOpen_zero] at hx
    exact (hx (show (default : Spec (.of ℂ)) ∈ (⊤ : (Spec (.of ℂ)).Opens) from trivial)).elim
  · intro h0
    have hu : IsUnit (p.appLE V ⊤ h r) := by
      have : IsUnit ((Scheme.ΓSpecIso (.of ℂ)).inv ((Scheme.ΓSpecIso (.of ℂ)).hom
          (p.appLE V ⊤ h r))) := (isUnit_iff_ne_zero.mpr h0).map _
      simpa using this
    rw [Scheme.basicOpen_of_isUnit _ hu]

private lemma schemes_curves_eq_lem_1934 (p : Spec (.of ℂ) ⟶ Y) {W : Y.Opens} (hW : IsAffineOpen W)
    (h : ⊤ ≤ p ⁻¹ᵁ W) : Spec.map (CommRingCat.ofHom (mvpolyPolyDef_444 p W h)) ≫ hW.fromSpec = p := by
  have e := IsAffineOpen.SpecMap_appLE_fromSpec p hW (isAffineOpen_top _) h
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at e
  rw [mvpolyPolyDef_444, CommRingCat.ofHom_hom, Spec.map_comp, Category.assoc, e, ← Category.assoc,
    ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.id_comp]

variable {F : Type} [Field F]

private def schemesCurvesDef_418 (A : AbelianVariety F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W) :
    CommRingCat.of F ⟶ Γ(A.toOver.left, W) :=
  Spec.preimage (hW.fromSpec ≫ A.toOver.hom)

private def IsWeightedHomogPrimeTotDegExistsPred (A : AbelianVariety F) {W : A.toOver.left.Opens} (_ : IsAffineOpen W) :
    Type :=
  Γ(A.toOver.left, W)

private instance h_step_hyp_46930 (A : AbelianVariety F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) : CommRing (IsWeightedHomogPrimeTotDegExistsPred A hW) :=
  inferInstanceAs (CommRing Γ(A.toOver.left, W))

private instance h_step_hyp_40450 (A : AbelianVariety F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) : Algebra F (IsWeightedHomogPrimeTotDegExistsPred A hW) :=
  (schemesCurvesDef_418 A hW).hom.toAlgebra

private def artin_galois_eq_lem_7100 (A : AbelianVariety F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W) :
    Spec (.of (IsWeightedHomogPrimeTotDegExistsPred A hW)) ⟶ A.toOver.left :=
  hW.fromSpec

private lemma schemes_curves_eq_lem_690 (A : AbelianVariety F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) :
    artin_galois_eq_lem_7100 A hW ≫ A.toOver.hom = Spec.map (CommRingCat.ofHom (algebraMap F (IsWeightedHomogPrimeTotDegExistsPred A hW))) :=
  (Spec.map_preimage (hW.fromSpec ≫ A.toOver.hom)).symm

private def IsMvpolyPolyMemPred6 (A : AbelianVariety F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W)
    {emb : F →+* ℂ} (p : specOver emb ⟶ A.toOver) (h : ⊤ ≤ p.left ⁻¹ᵁ W) :
    IsWeightedHomogPrimeTotDegExistsPred A hW →+* ℂ :=
  mvpolyPolyDef_444 p.left W h

private lemma schemes_curves_eq_lem_1158 (A : AbelianVariety F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) {emb : F →+* ℂ} (p : specOver emb ⟶ A.toOver) (h : ⊤ ≤ p.left ⁻¹ᵁ W) :
    Spec.map (CommRingCat.ofHom (IsMvpolyPolyMemPred6 A hW p h)) ≫ artin_galois_eq_lem_7100 A hW = p.left :=
  schemes_curves_eq_lem_1934 p.left hW h

private lemma schemes_curves_eq_lem_304 (A : AbelianVariety F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) {emb : F →+* ℂ} (p : specOver emb ⟶ A.toOver) (h : ⊤ ≤ p.left ⁻¹ᵁ W) :
    (IsMvpolyPolyMemPred6 A hW p h).comp (algebraMap F (IsWeightedHomogPrimeTotDegExistsPred A hW)) = emb := by
  have e : Spec.map (CommRingCat.ofHom ((IsMvpolyPolyMemPred6 A hW p h).comp (algebraMap F (IsWeightedHomogPrimeTotDegExistsPred A hW)))) =
      Spec.map (CommRingCat.ofHom emb) := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp, ← schemes_curves_eq_lem_690, ← Category.assoc,
      schemes_curves_eq_lem_1158, Over.w p]
    rfl
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective e)

private abbrev schemesCurvesDef_472 (A : AbelianVariety F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) : Over (Spec (.of F)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F (IsWeightedHomogPrimeTotDegExistsPred A hW ⊗[F] IsWeightedHomogPrimeTotDegExistsPred A hW))))

private lemma schemes_curves_eq_lem_2228 (A : AbelianVariety F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W) :
    (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
      IsWeightedHomogPrimeTotDegExistsPred A hW →+* IsWeightedHomogPrimeTotDegExistsPred A hW ⊗[F] IsWeightedHomogPrimeTotDegExistsPred A hW)) ≫ artin_galois_eq_lem_7100 A hW) ≫ A.toOver.hom =
      Spec.map (CommRingCat.ofHom (algebraMap F (IsWeightedHomogPrimeTotDegExistsPred A hW ⊗[F] IsWeightedHomogPrimeTotDegExistsPred A hW))) := by
  rw [Category.assoc, schemes_curves_eq_lem_690, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap]
  congr 2
  exact RingHom.ext fun x => Algebra.TensorProduct.includeRight.commutes x

private lemma schemes_curves_eq_lem_2032 (A : AbelianVariety F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) :
    (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
      IsWeightedHomogPrimeTotDegExistsPred A hW →ₐ[F] IsWeightedHomogPrimeTotDegExistsPred A hW ⊗[F] IsWeightedHomogPrimeTotDegExistsPred A hW).toRingHom) ≫ artin_galois_eq_lem_7100 A hW) ≫
      A.toOver.hom =
      Spec.map (CommRingCat.ofHom (algebraMap F (IsWeightedHomogPrimeTotDegExistsPred A hW ⊗[F] IsWeightedHomogPrimeTotDegExistsPred A hW))) := by
  rw [Category.assoc, schemes_curves_eq_lem_690, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  exact RingHom.ext fun x => Algebra.TensorProduct.includeRight.commutes x

private def schemesCurvesDef_302 (A : AbelianVariety F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W) :
    schemesCurvesDef_472 A hW ⟶ A.toOver :=
  Over.homMk _ (schemes_curves_eq_lem_2228 A hW)

private def schemesCurvesDef_578 (A : AbelianVariety F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W) :
    schemesCurvesDef_472 A hW ⟶ A.toOver :=
  Over.homMk _ (schemes_curves_eq_lem_2032 A hW)

private def schemesCurvesDef_862 (A : AbelianVariety F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W) :
    schemesCurvesDef_472 A hW ⟶ A.toOver :=
  lift (schemesCurvesDef_578 A hW) (schemesCurvesDef_302 A hW ≫ ι) ≫ μ

private def schemesCurvesDef_30 (A : AbelianVariety F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W)
    {emb : F →+* ℂ} (p : specOver emb ⟶ A.toOver) (h : ⊤ ≤ p.left ⁻¹ᵁ W) :
    letI := emb.toAlgebra
    IsWeightedHomogPrimeTotDegExistsPred A hW →ₐ[F] ℂ :=
  letI := emb.toAlgebra
  { IsMvpolyPolyMemPred6 A hW p h with
    commutes' := fun c => RingHom.congr_fun (schemes_curves_eq_lem_304 A hW p h) c }

private def schemesCurvesDef_628 (A : AbelianVariety F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W)
    {emb : F →+* ℂ} (p : specOver emb ⟶ A.toOver) (hp : ⊤ ≤ p.left ⁻¹ᵁ W)
    (q : specOver emb ⟶ A.toOver) (hq : ⊤ ≤ q.left ⁻¹ᵁ W) :
    IsWeightedHomogPrimeTotDegExistsPred A hW ⊗[F] IsWeightedHomogPrimeTotDegExistsPred A hW →+* ℂ :=
  letI := emb.toAlgebra
  (Algebra.TensorProduct.productMap (schemesCurvesDef_30 A hW p hp) (schemesCurvesDef_30 A hW q hq)).toRingHom

private lemma schemes_curves_eq_lem_2518 (A : AbelianVariety F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W)
    {emb : F →+* ℂ} (p : specOver emb ⟶ A.toOver) (hp : ⊤ ≤ p.left ⁻¹ᵁ W)
    (q : specOver emb ⟶ A.toOver) (hq : ⊤ ≤ q.left ⁻¹ᵁ W) (a c : IsWeightedHomogPrimeTotDegExistsPred A hW) :
    schemesCurvesDef_628 A hW p hp q hq (a ⊗ₜ c) = IsMvpolyPolyMemPred6 A hW p hp a * IsMvpolyPolyMemPred6 A hW q hq c :=
  rfl

private lemma schemes_curves_eq_lem_924 (A : AbelianVariety F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) {emb : F →+* ℂ} (p : specOver emb ⟶ A.toOver) (hp : ⊤ ≤ p.left ⁻¹ᵁ W)
    (q : specOver emb ⟶ A.toOver) (hq : ⊤ ≤ q.left ⁻¹ᵁ W) :
    (schemesCurvesDef_628 A hW p hp q hq).comp (algebraMap F (IsWeightedHomogPrimeTotDegExistsPred A hW ⊗[F] IsWeightedHomogPrimeTotDegExistsPred A hW)) = emb := by
  let := emb.toAlgebra
  exact RingHom.ext fun x =>
    (Algebra.TensorProduct.productMap (schemesCurvesDef_30 A hW p hp) (schemesCurvesDef_30 A hW q hq)).commutes x

private lemma schemes_curves_eq_lem_3740 (A : AbelianVariety F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) {emb : F →+* ℂ} (p : specOver emb ⟶ A.toOver) (hp : ⊤ ≤ p.left ⁻¹ᵁ W)
    (q : specOver emb ⟶ A.toOver) (hq : ⊤ ≤ q.left ⁻¹ᵁ W) :
    Spec.map (CommRingCat.ofHom (schemesCurvesDef_628 A hW p hp q hq)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap F (IsWeightedHomogPrimeTotDegExistsPred A hW ⊗[F] IsWeightedHomogPrimeTotDegExistsPred A hW))) =
      Spec.map (CommRingCat.ofHom emb) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, schemes_curves_eq_lem_924]

private def schemesCurvesDef_780 (A : AbelianVariety F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W)
    {emb : F →+* ℂ} (p : specOver emb ⟶ A.toOver) (hp : ⊤ ≤ p.left ⁻¹ᵁ W)
    (q : specOver emb ⟶ A.toOver) (hq : ⊤ ≤ q.left ⁻¹ᵁ W) : specOver emb ⟶ schemesCurvesDef_472 A hW :=
  Over.homMk (Spec.map (CommRingCat.ofHom (schemesCurvesDef_628 A hW p hp q hq))) (schemes_curves_eq_lem_3740 A hW p hp q hq)

private lemma schemes_curves_eq_lem_3576 (A : AbelianVariety F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) {emb : F →+* ℂ} (p : specOver emb ⟶ A.toOver) (hp : ⊤ ≤ p.left ⁻¹ᵁ W)
    (q : specOver emb ⟶ A.toOver) (hq : ⊤ ≤ q.left ⁻¹ᵁ W) :
    schemesCurvesDef_780 A hW p hp q hq ≫ schemesCurvesDef_302 A hW = p := by
  have e : (schemesCurvesDef_628 A hW p hp q hq).comp Algebra.TensorProduct.includeLeftRingHom =
      IsMvpolyPolyMemPred6 A hW p hp := by
    ext a
    simp [schemesCurvesDef_628, schemesCurvesDef_30]
  ext1
  change Spec.map (CommRingCat.ofHom (schemesCurvesDef_628 A hW p hp q hq)) ≫
    (Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) ≫ artin_galois_eq_lem_7100 A hW) = p.left
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, e, schemes_curves_eq_lem_1158]

private lemma schemes_curves_eq_lem_1052 (A : AbelianVariety F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) {emb : F →+* ℂ} (p : specOver emb ⟶ A.toOver) (hp : ⊤ ≤ p.left ⁻¹ᵁ W)
    (q : specOver emb ⟶ A.toOver) (hq : ⊤ ≤ q.left ⁻¹ᵁ W) :
    schemesCurvesDef_780 A hW p hp q hq ≫ schemesCurvesDef_578 A hW = q := by
  have e : (schemesCurvesDef_628 A hW p hp q hq).comp (Algebra.TensorProduct.includeRight :
      IsWeightedHomogPrimeTotDegExistsPred A hW →ₐ[F] IsWeightedHomogPrimeTotDegExistsPred A hW ⊗[F] IsWeightedHomogPrimeTotDegExistsPred A hW).toRingHom = IsMvpolyPolyMemPred6 A hW q hq := by
    ext c
    simp [schemesCurvesDef_628, schemesCurvesDef_30]
  ext1
  change Spec.map (CommRingCat.ofHom (schemesCurvesDef_628 A hW p hp q hq)) ≫
    (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
      IsWeightedHomogPrimeTotDegExistsPred A hW →ₐ[F] IsWeightedHomogPrimeTotDegExistsPred A hW ⊗[F] IsWeightedHomogPrimeTotDegExistsPred A hW).toRingHom) ≫ artin_galois_eq_lem_7100 A hW) = q.left
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, e, schemes_curves_eq_lem_1158]

private lemma schemes_curves_eq_lem_1082 (A : AbelianVariety F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) {emb : F →+* ℂ} (P Q : A.points_2 emb)
    (hp : ⊤ ≤ (Additive.toMul P).left ⁻¹ᵁ W) (hq : ⊤ ≤ (Additive.toMul Q).left ⁻¹ᵁ W) :
    schemesCurvesDef_780 A hW _ hp _ hq ≫ schemesCurvesDef_862 A hW = Additive.toMul (Q - P) := by
  rw [schemesCurvesDef_862, ← Category.assoc, comp_lift, schemes_curves_eq_lem_1052, ← Category.assoc,
    schemes_curves_eq_lem_3576]
  rfl

private lemma schemes_curves_prop_of_has_deriv_lem (A : AbelianVariety F) {emb : F →+* ℂ}
    {W : A.toOver.left.Opens} (hW : IsAffineOpen W) (P : A.points_2 emb) (polynomial_rings_mem_of_has_deriv_deriv_lem : ℂ → A.points_2 emb)
    (hP : ⊤ ≤ (Additive.toMul P).left ⁻¹ᵁ W)
    (h_mem_hyp_2010 : ∀ᶠ x in 𝓝 (0 : ℂ), ⊤ ≤ (Additive.toMul (polynomial_rings_mem_of_has_deriv_deriv_lem x)).left ⁻¹ᵁ W)
    (matrix_linear_exists_of_mvpoly_poly_lem_80 : ∀ c : Γ(A.toOver.left, W),
      HasDerivAt (fun x => sectionValue (Additive.toMul (polynomial_rings_mem_of_has_deriv_deriv_lem x)).left W c) 0 0)
    {U : A.toOver.left.Opens} (s : Γ(A.toOver.left, U))
    (hU : ⊤ ≤ (Additive.toMul (polynomial_rings_mem_of_has_deriv_deriv_lem 0 - P)).left ⁻¹ᵁ U) :
    HasDerivAt (fun x => sectionValue (Additive.toMul (polynomial_rings_mem_of_has_deriv_deriv_lem x - P)).left U s) 0 0 := by
  classical
  let Φ : IsWeightedHomogPrimeTotDegExistsPred A hW ⊗[F] IsWeightedHomogPrimeTotDegExistsPred A hW → ℂ → ℂ := fun y x =>
    if hq : ⊤ ≤ (Additive.toMul (polynomial_rings_mem_of_has_deriv_deriv_lem x)).left ⁻¹ᵁ W then
      schemesCurvesDef_628 A hW (Additive.toMul P) hP (Additive.toMul (polynomial_rings_mem_of_has_deriv_deriv_lem x)) hq y else 0
  have hΦ : ∀ y, HasDerivAt (Φ y) 0 0 := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul a c =>
      have e : Φ (a ⊗ₜ c) =ᶠ[𝓝 0] fun x => IsMvpolyPolyMemPred6 A hW (Additive.toMul P) hP a *
          sectionValue (Additive.toMul (polynomial_rings_mem_of_has_deriv_deriv_lem x)).left W c := by
        filter_upwards [h_mem_hyp_2010] with x hx
        simp only [Φ, hx, ↓reduceDIte, schemes_curves_eq_lem_2518]
        congr 1
        exact (schemes_curves_eq_lem_2774 _ W hx c).symm
      simpa using
        ((matrix_linear_exists_of_mvpoly_poly_lem_80 c).const_mul (IsMvpolyPolyMemPred6 A hW (Additive.toMul P) hP a)).congr_of_eventuallyEq e
    | add y z hy hz =>
      have e : Φ (y + z) =ᶠ[𝓝 0] fun x => Φ y x + Φ z x := by
        filter_upwards [h_mem_hyp_2010] with x hx
        simp only [Φ, hx, ↓reduceDIte, map_add]
      simpa using (hy.add hz).congr_of_eventuallyEq e
  have polynomial_rings_eq_lem_1442 : ⊤ ≤ (Additive.toMul (polynomial_rings_mem_of_has_deriv_deriv_lem 0)).left ⁻¹ᵁ W := h_mem_hyp_2010.self_of_nhds
  have core_arithmetic_exists_lem_828 := schemes_curves_eq_lem_1082 A hW P (polynomial_rings_mem_of_has_deriv_deriv_lem 0) hP polynomial_rings_eq_lem_1442
  have h_step_hyp_21172 : (schemesCurvesDef_780 A hW _ hP _ polynomial_rings_eq_lem_1442).left.base (default : Spec (.of ℂ)) ∈
      (schemesCurvesDef_862 A hW).left ⁻¹ᵁ U := by
    have := hU (show (default : Spec (.of ℂ)) ∈ (⊤ : (Spec (.of ℂ)).Opens) from trivial)
    rw [← core_arithmetic_exists_lem_828] at this
    exact this
  obtain ⟨r, h_mem_hyp_3644, hr0⟩ := (isAffineOpen_top (Spec (.of (IsWeightedHomogPrimeTotDegExistsPred A hW ⊗[F] IsWeightedHomogPrimeTotDegExistsPred A hW))))
    |>.exists_basicOpen_le (V := (schemesCurvesDef_862 A hW).left ⁻¹ᵁ U) ⟨_, h_step_hyp_21172⟩ trivial
  have zmodDef_48 : ∀ x (hq : ⊤ ≤ (Additive.toMul (polynomial_rings_mem_of_has_deriv_deriv_lem x)).left ⁻¹ᵁ W)
      (y : Γ(Spec (.of (IsWeightedHomogPrimeTotDegExistsPred A hW ⊗[F] IsWeightedHomogPrimeTotDegExistsPred A hW)), ⊤)),
      sectionValue (schemesCurvesDef_780 A hW _ hP _ hq).left ⊤ y =
        Φ ((Scheme.ΓSpecIso _).hom y) x := by
    intro x hq y
    change sectionValue (Spec.map (CommRingCat.ofHom _)) ⊤ y = _
    rw [scheme_eq_lem_212]
    simp only [Φ, hq, ↓reduceDIte]
    rfl
  have hmem : ∀ x (hq : ⊤ ≤ (Additive.toMul (polynomial_rings_mem_of_has_deriv_deriv_lem x)).left ⁻¹ᵁ W),
      (⊤ ≤ (schemesCurvesDef_780 A hW _ hP _ hq).left ⁻¹ᵁ (Spec _).basicOpen r ↔
        Φ ((Scheme.ΓSpecIso _).hom r) x ≠ 0) := by
    intro x hq
    refine (schemes_curves_iff_lem_104 (V := ⊤) (schemesCurvesDef_780 A hW _ hP _ hq).left
      (fun _ _ => trivial) r).trans ?_
    rw [zmodDef_48 x hq]
  have h0 : Φ ((Scheme.ΓSpecIso _).hom r) 0 ≠ 0 := (hmem 0 polynomial_rings_eq_lem_1442).mp fun y _ => by
    rw [Subsingleton.elim (α := Spec (.of ℂ)) y default]
    exact hr0
  have coeff_ne_zero_of_val_lem : ∀ᶠ x in 𝓝 (0 : ℂ), Φ ((Scheme.ΓSpecIso _).hom r) x ≠ 0 :=
    (hΦ _).continuousAt.eventually_ne h0
  obtain ⟨⟨b, m⟩, hb⟩ := IsLocalization.mk'_surjective (Submonoid.powers r)
    ((Spec _).presheaf.map (homOfLE h_mem_hyp_3644).op ((schemesCurvesDef_862 A hW).left.app U s))
  obtain ⟨n, hn⟩ := Submonoid.mem_powers_iff _ _ |>.mp m.2
  have key := IsLocalization.mk'_spec (Γ(Spec (.of (IsWeightedHomogPrimeTotDegExistsPred A hW ⊗[F] IsWeightedHomogPrimeTotDegExistsPred A hW)),
    (Spec _).basicOpen r)) b m
  dsimp only at hb
  rw [hb, ← hn, map_pow] at key
  have e : (fun x => sectionValue (Additive.toMul (polynomial_rings_mem_of_has_deriv_deriv_lem x - P)).left U s) =ᶠ[𝓝 0]
      fun x => Φ ((Scheme.ΓSpecIso _).hom b) x / Φ ((Scheme.ΓSpecIso _).hom r) x ^ n := by
    filter_upwards [h_mem_hyp_2010, coeff_ne_zero_of_val_lem] with x hq hx
    have hm := (hmem x hq).mpr hx
    have hd := schemes_curves_eq_lem_1082 A hW P (polynomial_rings_mem_of_has_deriv_deriv_lem x) hP hq
    have halg : ∀ y, sectionValue (schemesCurvesDef_780 A hW _ hP _ hq).left ((Spec _).basicOpen r)
        (algebraMap Γ(Spec (.of (IsWeightedHomogPrimeTotDegExistsPred A hW ⊗[F] IsWeightedHomogPrimeTotDegExistsPred A hW)), ⊤)
          Γ(Spec (.of (IsWeightedHomogPrimeTotDegExistsPred A hW ⊗[F] IsWeightedHomogPrimeTotDegExistsPred A hW)),
            (Spec (.of (IsWeightedHomogPrimeTotDegExistsPred A hW ⊗[F] IsWeightedHomogPrimeTotDegExistsPred A hW))).basicOpen r) y) =
        Φ ((Scheme.ΓSpecIso _).hom y) x := by
      intro y
      rw [← zmodDef_48 x hq y]
      exact schemes_curves_eq_of_scheme_lem_626 _ (Scheme.basicOpen_le _ r) hm y
    have hs : sectionValue (schemesCurvesDef_780 A hW _ hP _ hq).left ((Spec _).basicOpen r)
        ((Spec _).presheaf.map (homOfLE h_mem_hyp_3644).op ((schemesCurvesDef_862 A hW).left.app U s)) =
        sectionValue (Additive.toMul (polynomial_rings_mem_of_has_deriv_deriv_lem x - P)).left U s := by
      rw [schemes_curves_eq_of_scheme_lem_626 _ h_mem_hyp_3644 hm,
        schemes_curves_eq_of_scheme_lem_776 _ _ _ (hm.trans (Scheme.Hom.preimage_mono _ h_mem_hyp_3644)), ← hd]
      rfl
    have v := congrArg (mvpolyPolyDef_444 (schemesCurvesDef_780 A hW _ hP _ hq).left _ hm) key
    rw [map_mul, map_pow] at v
    simp only [← schemes_curves_eq_lem_2774 _ _ hm] at v
    rw [halg, halg, hs] at v
    rw [eq_div_iff (pow_ne_zero _ hx)]
    exact v
  have hq' : HasDerivAt (fun x => Φ ((Scheme.ΓSpecIso _).hom b) x /
      Φ ((Scheme.ΓSpecIso _).hom r) x ^ n) 0 0 := by
    convert (hΦ _).div ((hΦ _).pow n) (pow_ne_zero n h0) using 1
    simp
  exact hq'.congr_of_eventuallyEq e

theorem schemes_curves_eq_lem_2742 : MatrixDetStruct44 := by
  intro F _ A emb U t u N M hM matrix_linear_eq_lem_5150 hN W _ hW z₀ hz₀ v core_arithmetic_eq_lem_15176
  by_contra hcon
  push Not at hcon
  let v' : Fin A.dim → ℂ := N.mulVec ((M : ℂ)⁻¹ • v)
  let P : A.points_2 emb := A.matrixDef_676 u N M z₀
  let polynomial_rings_mem_of_has_deriv_deriv_lem : ℂ → A.points_2 emb := fun x => A.matrixDef_676 u N M (z₀ + x • v)
  have h_step_hyp_298 : ∀ x, polynomial_rings_mem_of_has_deriv_deriv_lem x - P = u (x • v') := by
    intro x
    change u _ - u _ = u _
    rw [smul_add, Matrix.mulVec_add, map_add, add_sub_cancel_left, smul_comm,
      Matrix.mulVec_smul]
  have hP : ⊤ ≤ (Additive.toMul P).left ⁻¹ᵁ W := hz₀.self_of_nhds
  have h_mem_hyp_2010 : ∀ᶠ x in 𝓝 (0 : ℂ), ⊤ ≤ (Additive.toMul (polynomial_rings_mem_of_has_deriv_deriv_lem x)).left ⁻¹ᵁ W := by
    have hl : Tendsto (fun x : ℂ => z₀ + x • v) (𝓝 0) (𝓝 z₀) := by
      have : Continuous (fun x : ℂ => z₀ + x • v) := by fun_prop
      simpa using this.tendsto 0
    exact hl.eventually hz₀
  let L : (Fin A.dim → ℂ) →L[ℂ] (Fin A.dim → ℂ) :=
    LinearMap.toContinuousLinearMap (Matrix.toLin' N ∘ₗ ((M : ℂ)⁻¹ • LinearMap.id))
  have hL : ∀ z, L z = N.mulVec ((M : ℂ)⁻¹ • z) := fun z => by
    simp [L, Matrix.toLin'_apply, Matrix.mulVec_smul]
  have matrix_linear_exists_of_mvpoly_poly_lem_80 : ∀ c : Γ(A.toOver.left, W),
      HasDerivAt (fun x => sectionValue (Additive.toMul (polynomial_rings_mem_of_has_deriv_deriv_lem x)).left W c) 0 0 := by
    intro c
    obtain ⟨hopen, hdiff⟩ := matrix_linear_eq_lem_5150.coreArithmeticDef_1122 W c
    have h_mem_hyp_3954 : L z₀ ∈ {z | ⊤ ≤ (Additive.toMul (u z)).left ⁻¹ᵁ W} := by
      change ⊤ ≤ (Additive.toMul (u (L z₀))).left ⁻¹ᵁ W
      rw [hL]
      exact hP
    have h_eq_hyp_5104 := (hdiff.differentiableAt (hopen.mem_nhds h_mem_hyp_3954)).comp z₀ L.differentiableAt
    have h_eq_hyp_9734 : (fun z => sectionValue (Additive.toMul (A.matrixDef_676 u N M z)).left W c) =
        (fun z => sectionValue (Additive.toMul (u z)).left W c) ∘ L := by
      funext z
      simp only [Function.comp, hL]
      rfl
    have hg : HasFDerivAt (fun z => sectionValue (Additive.toMul (A.matrixDef_676 u N M z)).left W c)
        (fderiv ℂ (fun z => sectionValue (Additive.toMul (A.matrixDef_676 u N M z)).left W c) z₀)
        z₀ := by
      rw [h_eq_hyp_9734]
      exact h_eq_hyp_5104.hasFDerivAt
    have h_step_hyp_45128 : HasDerivAt (fun x : ℂ => z₀ + x • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add z₀
    have := hg.comp_hasDerivAt_of_eq (0 : ℂ) h_step_hyp_45128 (by simp)
    rw [hcon c] at this
    exact this
  have h_le_hyp_6554 : ⊤ ≤ (Additive.toMul (polynomial_rings_mem_of_has_deriv_deriv_lem 0 - P)).left ⁻¹ᵁ U := by
    rw [h_step_hyp_298, zero_smul]
    exact matrix_linear_eq_lem_5150.zero_mem
  have hi : ∀ i,
      HasDerivAt (fun x : ℂ => sectionValue (Additive.toMul (u (x • v'))).left U (t i)) 0 0 := by
    intro i
    have := schemes_curves_prop_of_has_deriv_lem A hW P polynomial_rings_mem_of_has_deriv_deriv_lem hP h_mem_hyp_2010 matrix_linear_exists_of_mvpoly_poly_lem_80 (t i) h_le_hyp_6554
    simpa only [h_step_hyp_298] using this
  have hs : HasDerivAt (fun x : ℂ => x • v') v' 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const v'
  have hT := matrix_linear_eq_lem_5150.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hs (by simp)
  have abs_sum_le_lem_246 : v' = 0 := by
    funext i
    simpa using (hasDerivAt_pi.mp hT i).unique (hi i)
  have h_exp_le_hyp_16 : (M : ℂ)⁻¹ • v ≠ 0 := smul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr hM.ne')) core_arithmetic_eq_lem_15176
  exact hN (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, h_exp_le_hyp_16, abs_sum_le_lem_246⟩)

end Arithmetic2.AbelianHeights
