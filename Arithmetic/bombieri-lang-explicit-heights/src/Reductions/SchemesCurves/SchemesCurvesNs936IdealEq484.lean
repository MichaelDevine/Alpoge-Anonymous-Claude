import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart76
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesIdealPart6
import Reductions.SchemesCurves.SchemesCurvesNs936CoordArtinGalois50Part2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEq76
import Reductions.SchemesCurves.SchemesCurvesNs936CriterionIdealMem92
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart6
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme52
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

private theorem ideal_eq_lem_484 {R : Type u} [CommRing R] {A : Type u} [CommRing A] [Algebra R A]
    (I : Ideal R) (r : R) :
    algebraMap (R ⧸ I) (A ⧸ Ideal.map (algebraMap R A) I) (Ideal.Quotient.mk I r)
      = Ideal.Quotient.mk (Ideal.map (algebraMap R A) I) (algebraMap R A r) := rfl

private theorem ideal_eq_lem_366 {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    (I : Ideal R) (a : k) :
    algebraMap k (R ⧸ I) a = Ideal.Quotient.mk I (algebraMap k R a) := rfl

private theorem ideal_prop_lem_26 (k : Type u) [CommRing k] {R : Type u} [CommRing R]
    [Algebra k R] (M : Submonoid R) (A : Type u) [CommRing A] [Algebra R A] [IsLocalization M A]
    [Algebra k A] [IsScalarTower k R A] (I : Ideal R)
    (h : Algebra.FormallySmooth k (R ⧸ I)) :
    Algebra.FormallySmooth k (A ⧸ Ideal.map (algebraMap R A) I) := by
  have := h
  have hloc : IsLocalization (Algebra.algebraMapSubmonoid (R ⧸ I) M)
      (A ⧸ Ideal.map (algebraMap R A) I) := inferInstance
  have : Algebra.FormallyEtale (R ⧸ I) (A ⧸ Ideal.map (algebraMap R A) I) :=
    Algebra.FormallyEtale.of_isLocalization (Algebra.algebraMapSubmonoid (R ⧸ I) M)
  have : IsScalarTower k (R ⧸ I) (A ⧸ Ideal.map (algebraMap R A) I) := by
    refine IsScalarTower.of_algebraMap_eq (fun a => ?_)
    rw [ideal_eq_lem_366 I a, ideal_eq_lem_484 I (algebraMap k R a),
      ideal_eq_lem_366 (Ideal.map (algebraMap R A) I) a, IsScalarTower.algebraMap_apply k R A]
  exact Algebra.FormallySmooth.comp k (R ⧸ I) (A ⧸ Ideal.map (algebraMap R A) I)

private theorem ideal_eq_lem_26 {R L M : Type u} [CommRing R] [CommRing L]
    [CommRing M] [Algebra R L] [Algebra R M] (e : L ≃ₐ[R] M) (J : Ideal R) :
    Ideal.map (algebraMap R M) J
      = Ideal.map e.toAlgHom.toRingHom (Ideal.map (algebraMap R L) J) := by
  rw [Ideal.map_map]
  refine congrArg (fun φ : R →+* M => Ideal.map φ J) ?_
  exact RingHom.ext fun r => (e.commutes r).symm

private theorem schemes_curves_eq_of_scheme_lem_864 {X : Scheme.{u}} (U : X.Opens)
    (e : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U) : U.ι.appLE U ⊤ e = U.topIso.inv := by
  rw [Scheme.Opens.ι_appLE U U ⊤ e, Scheme.Opens.topIso_inv]
  refine congrArg (fun h => X.presheaf.map h) ?_
  exact Quiver.Hom.unop_inj (Subsingleton.elim _ _)

private theorem ideal_scheme_eq_lem_24 {Y : Scheme.{u}} (J : Ideal Γ(Y, ⊤))
    (hY : IsAffineOpen (⊤ : Y.Opens)) :
    (Scheme.IdealSheafData.ofIdealTop J).ideal ⟨⊤, hY⟩ = J := by
  rw [Scheme.IdealSheafData.ofIdealTop_ideal]
  have h1 : (homOfLE (le_refl (⊤ : Y.Opens)) : (⊤ : Y.Opens) ⟶ ⊤) = 𝟙 _ := rfl
  rw [h1, op_id, CategoryTheory.Functor.map_id]
  exact Ideal.map_id J

private theorem mvpoly_poly_scheme_eq_lem (k : Type u) [Field k] (m : ℕ) :
    mvpolyPolyDef_404 k m =
      MvPolynomial.eval₂Hom
        (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (schemesCurvesDef_378 k m).appTop).hom)
        (fun i : ULift.{u} (Fin m) => AffineSpace.coord (Spec (CommRingCat.of k)) i) := by
  show ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv ≫
      (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom.appTop).hom = _
  rw [AffineSpace.SpecIso_hom_appTop, ← Category.assoc, Iso.inv_hom_id, Category.id_comp,
    CommRingCat.hom_ofHom]

private theorem mvpoly_poly_eq_lem_1550 (k : Type u) [Field k] (m : ℕ) (i : ULift.{u} (Fin m)) :
    mvpolyPolyDef_404 k m (MvPolynomial.X i) = AffineSpace.coord (Spec (CommRingCat.of k)) i := by
  rw [mvpoly_poly_scheme_eq_lem, MvPolynomial.eval₂Hom_X']

private theorem mvpoly_poly_scheme_eq_lem_20 (k : Type u) [Field k] (m : ℕ) (b : k) :
    mvpolyPolyDef_404 k m (MvPolynomial.C b) =
      (schemesCurvesDef_378 k m).appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom b) := by
  rw [mvpoly_poly_scheme_eq_lem, MvPolynomial.eval₂Hom_C]
  rfl

private def mvpolyPolyDef_1038 (k : Type u) [Field k] (m : ℕ) :
    MvPolynomial (ULift.{u} (Fin m)) k ≃+* Γ(schemeDef_144 k m, ⊤) where
  toFun := mvpolyPolyDef_404 k m
  invFun := fun z =>
    (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).hom.hom
      ((AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).inv.appTop.hom z)
  left_inv := by
    intro x
    have e : (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv ≫
        ((AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom.appTop ≫
          (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).inv.appTop) ≫
        (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).hom = 𝟙 _ := by
      rw [← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop, Category.id_comp,
        Iso.inv_hom_id]
    exact congrArg
      (fun φ : CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k) ⟶
        CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k) => φ.hom x) e
  right_inv := by
    intro z
    have e : (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).inv.appTop ≫
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).hom ≫
          (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv) ≫
        (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom.appTop = 𝟙 _ := by
      rw [Iso.hom_inv_id, Category.id_comp, ← Scheme.Hom.comp_appTop, Iso.hom_inv_id,
        Scheme.Hom.id_appTop]
    exact congrArg
      (fun φ : Γ(schemeDef_144 k m, ⊤) ⟶ Γ(schemeDef_144 k m, ⊤) => φ.hom z) e
  map_mul' := (mvpolyPolyDef_404 k m).map_mul
  map_add' := (mvpolyPolyDef_404 k m).map_add

theorem scheme_eq_lem_290 (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) (a : k) :
    schemeDef_282 k p U a =
      (p.appLE ⊤ U (schemes_curves_le_of_scheme_lem_28 k p U)).hom
        ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom a) := by
  rw [scheme_eq_lem_26]
  rfl

private theorem schemes_curves_eq_of_scheme_lem_848 (k : Type u) [CommRing k] {X W : Scheme.{u}}
    (f : W ⟶ X) (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) :
    p.appLE ⊤ U (schemes_curves_le_of_scheme_lem_28 k p U) ≫ f.app U
      = (f ≫ p).appLE ⊤ (f ⁻¹ᵁ U) (schemes_curves_le_of_scheme_lem_28 k (f ≫ p) (f ⁻¹ᵁ U)) := by
  have hn := f.c.naturality (homOfLE (schemes_curves_le_of_scheme_lem_28 k p U)).op
  show (p.app ⊤ ≫ X.presheaf.map (homOfLE (schemes_curves_le_of_scheme_lem_28 k p U)).op) ≫ f.app U
      = (f ≫ p).app ⊤ ≫ W.presheaf.map (homOfLE (schemes_curves_le_of_scheme_lem_28 k (f ≫ p) (f ⁻¹ᵁ U))).op
  rw [Category.assoc]
  exact congrArg (fun t => p.app ⊤ ≫ t) hn

private theorem schemes_curves_eq_of_scheme_lem_64 (k : Type u) [CommRing k] {X W : Scheme.{u}}
    (f : W ⟶ X) (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) (a : k) :
    (f.app U).hom (schemeDef_282 k p U a)
      = schemeDef_282 k (f ≫ p) (f ⁻¹ᵁ U) a := by
  rw [scheme_eq_lem_290, scheme_eq_lem_290]
  exact congrArg
    (fun φ : Γ(Spec (CommRingCat.of k), ⊤) ⟶ Γ(W, f ⁻¹ᵁ U) =>
      φ.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom a)) (schemes_curves_eq_of_scheme_lem_848 k f p U)

theorem schemes_curves_mem_of_ideal_scheme_lem_30 {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) (g : Γ(X, U))
    (hg : g ∉ (hU.primeIdealOf ⟨x, hx⟩).asIdeal) : x ∈ X.basicOpen g := by
  have h1 : hU.fromSpec.base (hU.primeIdealOf ⟨x, hx⟩) = x := hU.fromSpec_primeIdealOf ⟨x, hx⟩
  have h2 : hU.fromSpec ⁻¹ᵁ (X.basicOpen g) = PrimeSpectrum.basicOpen g :=
    hU.fromSpec_preimage_basicOpen g
  have h3 : hU.primeIdealOf ⟨x, hx⟩ ∈ hU.fromSpec ⁻¹ᵁ (X.basicOpen g) := by
    rw [h2]
    exact (PrimeSpectrum.mem_basicOpen g _).mpr hg
  have h4 : hU.fromSpec.base (hU.primeIdealOf ⟨x, hx⟩) ∈ X.basicOpen g := h3
  rwa [h1] at h4

theorem ideal_le_of_supp_lem {X : Scheme.{u}} (Z : X.IdealSheafData) {U : X.Opens}
    (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) (h_step_hyp_54742 : x ∈ Z.support) :
    Z.ideal ⟨U, hU⟩ ≤ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
  have h : x ∈ X.zeroLocus (↑(Z.ideal ⟨U, hU⟩) : Set Γ(X, U)) :=
    (Scheme.IdealSheafData.mem_support_iff_of_mem (I := Z) (U := ⟨U, hU⟩) hx).mp h_step_hyp_54742
  intro f hf
  by_contra hfp
  have hx' : x ∈ X.basicOpen f := schemes_curves_mem_of_ideal_scheme_lem_30 hU hx f hfp
  rw [Scheme.mem_zeroLocus_iff] at h
  exact h f hf hx'

theorem schemes_curves_eq_of_ideal_scheme_lem_210 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} (hU : IsAffineOpen U) {m : ℕ}
    (c : SchemesCurvesNs632 p U m) (Z : X.IdealSheafData) (S : Finset (Fin m))
    (h : Z.ideal ⟨U, hU⟩ = Ideal.span (c.artinGaloisDef_50 '' (S : Set (Fin m)))) :
    idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S := by
  have : IsAffine U.toScheme := hU
  have hTop : IsAffineOpen (⊤ : U.toScheme.Opens) := isAffineOpen_top U.toScheme
  have e : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U := fun z _ => z.2
  have h_step_hyp_32702 : (U.topIso.inv.hom) '' (c.artinGaloisDef_50 '' (S : Set (Fin m)))
      = (c.map.appTop.hom) ''
        ((fun i : Fin m => AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) ''
          (S : Set (Fin m))) := by
    rw [Set.image_image, Set.image_image]
    refine congrArg (fun g : Fin m → Γ(U.toScheme, ⊤) => g '' (S : Set (Fin m))) ?_
    funext j
    rw [SchemesCurvesNs632.schemes_curves_eq_lem_2450]
    exact Iso.hom_inv_id_apply U.topIso _
  rw [schemes_curves_eq_of_ideal_scheme_lem_962, c.schemes_curves_eq_of_scheme_lem_210, ideal_scheme_eq_lem_48]
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 Z U.ι ⟨U, hU⟩ ⟨⊤, hTop⟩ e,
    Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_418, ideal_scheme_eq_lem_24, h,
    schemes_curves_eq_of_scheme_lem_864, Ideal.map_span, Ideal.map_span]
  exact congrArg Ideal.span h_step_hyp_32702

theorem schemes_curves_eq_of_mvpoly_poly_lem_18 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) {U : X.Opens} (hU : IsAffineOpen U) {m : ℕ}
    (y : ULift.{u} (Fin m) → Γ(X, U))
    (f : MvPolynomial (ULift.{u} (Fin m)) k →+* Γ(X, U))
    (hC : ∀ a : k, f (MvPolynomial.C a) = schemeDef_282 k p U a)
    (hX : ∀ i : ULift.{u} (Fin m), f (MvPolynomial.X i) = y i)
    (hf : f.Etale) :
    AlgebraicGeometry.Etale
      (AffineSpace.homOfVector (U.ι ≫ p) (fun i => U.topIso.inv.hom (y i))) := by
  have : IsAffine U.toScheme := hU
  have h_step_hyp_58974 : RingHom.RespectsIso @RingHom.Etale :=
    (AlgebraicGeometry.HasRingHomProperty.isLocal_ringHomProperty
      (P := @AlgebraicGeometry.Etale)).respectsIso
  have val_fld_1804 : AffineSpace.homOfVector (U.ι ≫ p) (fun i => U.topIso.inv.hom (y i)) ≫
      schemesCurvesDef_378 k m = U.ι ≫ p := by simp
  have e1 : (schemesCurvesDef_378 k m).appTop ≫
      (AffineSpace.homOfVector (U.ι ≫ p) (fun i => U.topIso.inv.hom (y i))).appTop
        = (U.ι ≫ p).appTop := by
    rw [← Scheme.Hom.comp_appTop, val_fld_1804]
  have e2 : p.appLE ⊤ U (schemes_curves_le_of_scheme_lem_28 k p U) ≫ U.topIso.inv = (U.ι ≫ p).appTop :=
    schemes_curves_eq_of_scheme_lem_108 p U (schemes_curves_le_of_scheme_lem_28 k p U)
  have key : ((AffineSpace.homOfVector (U.ι ≫ p)
        (fun i => U.topIso.inv.hom (y i))).appTop.hom).comp (mvpolyPolyDef_404 k m)
      = (U.topIso.inv.hom).comp f := by
    apply MvPolynomial.ringHom_ext
    · intro b
      show (AffineSpace.homOfVector (U.ι ≫ p) (fun i => U.topIso.inv.hom (y i))).appTop.hom
          (mvpolyPolyDef_404 k m (MvPolynomial.C b))
          = U.topIso.inv.hom (f (MvPolynomial.C b))
      rw [mvpoly_poly_scheme_eq_lem_20, hC, scheme_eq_lem_290]
      exact congrArg (fun φ : Γ(Spec (CommRingCat.of k), ⊤) ⟶ Γ(U.toScheme, ⊤) =>
        φ.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom b)) (e1.trans e2.symm)
    · intro i
      show (AffineSpace.homOfVector (U.ι ≫ p) (fun i => U.topIso.inv.hom (y i))).appTop.hom
          (mvpolyPolyDef_404 k m (MvPolynomial.X i))
          = U.topIso.inv.hom (f (MvPolynomial.X i))
      rw [mvpoly_poly_eq_lem_1550, hX]
      exact AffineSpace.homOfVector_appTop_coord (U.ι ≫ p)
        (fun i => U.topIso.inv.hom (y i)) i
  have hA : (AffineSpace.homOfVector (U.ι ≫ p) (fun i => U.topIso.inv.hom (y i))).appTop.hom
      = ((U.topIso.inv.hom).comp f).comp (mvpolyPolyDef_1038 k m).symm.toRingHom := by
    refine RingHom.ext fun z => ?_
    have h1 := DFunLike.congr_fun key ((mvpolyPolyDef_1038 k m).symm z)
    simp only [RingHom.comp_apply] at h1 ⊢
    rw [show mvpolyPolyDef_404 k m ((mvpolyPolyDef_1038 k m).symm z) = z from
      (mvpolyPolyDef_1038 k m).apply_symm_apply z] at h1
    exact h1
  rw [AlgebraicGeometry.HasRingHomProperty.iff_of_isAffine (P := @AlgebraicGeometry.Etale), hA]
  exact h_step_hyp_58974.right _ (mvpolyPolyDef_1038 k m).symm
    (h_step_hyp_58974.left f U.topIso.commRingCatIsoToRingEquiv.symm hf)

theorem schemes_curves_eq_of_mvpoly_poly_lem_46 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) {U : X.Opens} (hU : IsAffineOpen U) {m : ℕ}
    (y : ULift.{u} (Fin m) → Γ(X, U))
    (f : MvPolynomial (ULift.{u} (Fin m)) k →+* Γ(X, U))
    (hC : ∀ a : k, f (MvPolynomial.C a) = schemeDef_282 k p U a)
    (hX : ∀ i : ULift.{u} (Fin m), f (MvPolynomial.X i) = y i)
    (hf : f.Etale) :
    ∃ c : SchemesCurvesNs632 p U m, ∀ j : Fin m, c.artinGaloisDef_50 j = y (ULift.up j) := by
  refine ⟨SchemesCurvesNs632.matrixLinearDef_706 p U (fun i => U.topIso.inv.hom (y i))
      (schemes_curves_eq_of_mvpoly_poly_lem_18 p hU y f hC hX hf), fun j => ?_⟩
  rw [SchemesCurvesNs632.schemes_curves_eq_lem_2450, SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_584, AffineSpace.homOfVector_appTop_coord]
  exact Iso.inv_hom_id_apply U.topIso (y (ULift.up j))

theorem ideal_exists_of_supp_lem {X : Scheme.{u}} {k : Type u} [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (Z : X.IdealSheafData)
    [AlgebraicGeometry.Smooth (Z.subschemeι ≫ p)] (x : X) (hx : x ∈ Z.support) :
    ∃ (U : X.Opens) (hU : IsAffineOpen U) (m : ℕ) (c : SchemesCurvesNs632 p U m) (S : Finset (Fin m)),
      x ∈ U ∧ Z.ideal ⟨U, hU⟩ = Ideal.span (c.artinGaloisDef_50 '' (S : Set (Fin m))) := by
  obtain ⟨U₀, m, h_step_hyp_38870, hU₀, ⟨c⟩⟩ := schemes_curves_exists_of_scheme_lem_12 p x
  let _ : Algebra k Γ(X, U₀) := schemesCurvesDef_540 k p U₀
  have hk : (algebraMap k Γ(X, U₀)) = schemeDef_282 k p U₀ :=
    schemes_curves_eq_of_scheme_lem_832 k p U₀
  let _ : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U₀) := c.algebra
  have : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U₀) := c.mvpoly_poly_prop_lem
  have : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U₀) :=
    c.mvpoly_poly_prop_lem_322 hU₀
  have : IsNoetherianRing Γ(X, U₀) := schemes_curves_prop_lem_690 k p ⟨U₀, hU₀⟩ hk
  have : DecidableEq (ULift.{u} (Fin m)) := Classical.decEq _
  let P : PrimeSpectrum Γ(X, U₀) := hU₀.primeIdealOf ⟨x, h_step_hyp_38870⟩
  have hIq : Z.ideal ⟨U₀, hU₀⟩ ≤ P.asIdeal := ideal_le_of_supp_lem Z hU₀ h_step_hyp_38870 hx
  have : IsNoetherianRing (Localization.AtPrime P.asIdeal) :=
    IsLocalization.isNoetherianRing P.asIdeal.primeCompl
      (Localization.AtPrime P.asIdeal) inferInstance
  have h_step_hyp_28078 : IsAffineOpen (Z.subschemeι ⁻¹ᵁ U₀) := schemes_curves_prop_of_ideal_scheme_lem_30 Z hU₀
  let _ : Algebra k Γ(Z.subscheme, Z.subschemeι ⁻¹ᵁ U₀) :=
    schemesCurvesDef_540 k (Z.subschemeι ≫ p) (Z.subschemeι ⁻¹ᵁ U₀)
  have : Algebra.FormallySmooth k Γ(Z.subscheme, Z.subschemeι ⁻¹ᵁ U₀) :=
    schemes_curves_prop_of_scheme_lem_160 k (Z.subschemeι ≫ p) (Z.subschemeι ⁻¹ᵁ U₀) h_step_hyp_28078
      (schemes_curves_eq_of_scheme_lem_832 k (Z.subschemeι ≫ p) (Z.subschemeι ⁻¹ᵁ U₀))
  have det_exists_lem_30 : RingHom.ker (Z.subschemeι.app U₀).hom = Z.ideal ⟨U₀, hU₀⟩ :=
    Z.ker_subschemeι_app ⟨U₀, hU₀⟩
  have hsurj : Function.Surjective ⇑((Z.subschemeι.app U₀).hom) :=
    Z.subschemeι_app_surjective ⟨U₀, hU₀⟩
  let Φ : Γ(X, U₀) →ₐ[k] Γ(Z.subscheme, Z.subschemeι ⁻¹ᵁ U₀) :=
    { (Z.subschemeι.app U₀).hom with
      commutes' := fun a => schemes_curves_eq_of_scheme_lem_64 k Z.subschemeι p U₀ a }
  have h_surj_hyp_62 : Function.Surjective ⇑Φ := hsurj
  have h_step_hyp_27240 : RingHom.ker (Φ : Γ(X, U₀) →+* Γ(Z.subscheme, Z.subschemeι ⁻¹ᵁ U₀))
      = Z.ideal ⟨U₀, hU₀⟩ := det_exists_lem_30
  have matrix_eq_lem_1888 : Algebra.FormallySmooth k (Γ(X, U₀) ⧸ Z.ideal ⟨U₀, hU₀⟩) := by
    have e1 : (Γ(X, U₀) ⧸ Z.ideal ⟨U₀, hU₀⟩) ≃ₐ[k]
        (Γ(X, U₀) ⧸ RingHom.ker (Φ : Γ(X, U₀) →+* Γ(Z.subscheme, Z.subschemeι ⁻¹ᵁ U₀))) :=
      Ideal.quotientEquivAlgOfEq k h_step_hyp_27240.symm
    have e2 : (Γ(X, U₀) ⧸ RingHom.ker (Φ : Γ(X, U₀) →+* Γ(Z.subscheme, Z.subschemeι ⁻¹ᵁ U₀)))
        ≃ₐ[k] Γ(Z.subscheme, Z.subschemeι ⁻¹ᵁ U₀) :=
      Ideal.quotientKerAlgEquivOfSurjective h_surj_hyp_62
    exact Algebra.FormallySmooth.of_equiv (e1.trans e2).symm
  have : Algebra.FormallySmooth k
      ((Localization.AtPrime P.asIdeal) ⧸
        Ideal.map (algebraMap Γ(X, U₀) (Localization.AtPrime P.asIdeal))
          (Z.ideal ⟨U₀, hU₀⟩)) :=
    ideal_prop_lem_26 k P.asIdeal.primeCompl
      (Localization.AtPrime P.asIdeal) (Z.ideal ⟨U₀, hU₀⟩) matrix_eq_lem_1888
  obtain ⟨g, w, T, hgq, hwI, h_step_hyp_5676, h_step_hyp_10212, hfe⟩ :=
    SchemesCurvesNs228.ideal_exists_lem_58 k (ULift.{u} (Fin m)) Γ(X, U₀)
      (Z.ideal ⟨U₀, hU₀⟩) P.asIdeal (Localization.AtPrime P.asIdeal) hIq
  have hxU : x ∈ X.basicOpen g := schemes_curves_mem_of_ideal_scheme_lem_30 hU₀ h_step_hyp_38870 g hgq
  let _ : Algebra k Γ(X, X.basicOpen g) := schemesCurvesDef_540 k p (X.basicOpen g)
  let _ : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) (Localization.Away g) :=
    RingHom.toAlgebra (MvPolynomial.eval₂Hom
      ((algebraMap Γ(X, U₀) (Localization.Away g)).comp (algebraMap k Γ(X, U₀)))
      (fun j : ULift.{u} (Fin m) => algebraMap Γ(X, U₀) (Localization.Away g) (w j)))
  have : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) (Localization.Away g) := hfe
  let _ : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, X.basicOpen g) :=
    RingHom.toAlgebra (MvPolynomial.eval₂Hom
      ((algebraMap Γ(X, U₀) Γ(X, X.basicOpen g)).comp (algebraMap k Γ(X, U₀)))
      (fun j : ULift.{u} (Fin m) => algebraMap Γ(X, U₀) Γ(X, X.basicOpen g) (w j)))
  have : IsLocalization.Away g Γ(X, X.basicOpen g) := hU₀.isLocalization_basicOpen g
  let e : Localization.Away g ≃ₐ[Γ(X, U₀)] Γ(X, X.basicOpen g) :=
    IsLocalization.algEquiv (Submonoid.powers g) (Localization.Away g) Γ(X, X.basicOpen g)
  have hcomm : (e.toAlgHom.toRingHom).comp
      (MvPolynomial.eval₂Hom
        ((algebraMap Γ(X, U₀) (Localization.Away g)).comp (algebraMap k Γ(X, U₀)))
        (fun j : ULift.{u} (Fin m) => algebraMap Γ(X, U₀) (Localization.Away g) (w j)))
      = MvPolynomial.eval₂Hom
        ((algebraMap Γ(X, U₀) Γ(X, X.basicOpen g)).comp (algebraMap k Γ(X, U₀)))
        (fun j : ULift.{u} (Fin m) => algebraMap Γ(X, U₀) Γ(X, X.basicOpen g) (w j)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C]
      exact e.commutes _
    · intro i
      simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
      exact e.commutes _
  let E : Localization.Away g ≃ₐ[MvPolynomial (ULift.{u} (Fin m)) k] Γ(X, X.basicOpen g) :=
    AlgEquiv.ofRingEquiv (f := e.toRingEquiv)
      (fun z => congrArg
        (fun φ : MvPolynomial (ULift.{u} (Fin m)) k →+* Γ(X, X.basicOpen g) => φ z) hcomm)
  have : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, X.basicOpen g) :=
    Algebra.FormallyEtale.of_equiv E
  have : Algebra.FiniteType k Γ(X, X.basicOpen g) :=
    SchemeStruct38 k p ⟨X.basicOpen g, hU₀.basicOpen g⟩
      (schemes_curves_eq_of_scheme_lem_832 k p (X.basicOpen g))
  have : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, X.basicOpen g) := by
    refine IsScalarTower.of_algebraMap_eq (fun a => ?_)
    have h1 : algebraMap (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, X.basicOpen g)
        (algebraMap k (MvPolynomial (ULift.{u} (Fin m)) k) a)
        = algebraMap Γ(X, U₀) Γ(X, X.basicOpen g) (algebraMap k Γ(X, U₀) a) := by
      rw [MvPolynomial.algebraMap_eq]
      exact MvPolynomial.eval₂Hom_C _ _ a
    rw [h1]
    exact (schemes_curves_eq_of_scheme_lem_506 k p (X.basicOpen_le g) a).symm
  have : Algebra.FiniteType (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, X.basicOpen g) :=
    Algebra.FiniteType.of_restrictScalars_finiteType k
      (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, X.basicOpen g)
  have : Algebra.FinitePresentation (MvPolynomial (ULift.{u} (Fin m)) k)
      Γ(X, X.basicOpen g) := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.Etale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, X.basicOpen g) := by
    constructor <;> infer_instance
  have hC : ∀ a : k, (MvPolynomial.eval₂Hom
      ((algebraMap Γ(X, U₀) Γ(X, X.basicOpen g)).comp (algebraMap k Γ(X, U₀)))
      (fun j : ULift.{u} (Fin m) => algebraMap Γ(X, U₀) Γ(X, X.basicOpen g) (w j)))
        (MvPolynomial.C a) = schemeDef_282 k p (X.basicOpen g) a := by
    intro a
    rw [MvPolynomial.eval₂Hom_C]
    exact schemes_curves_eq_of_scheme_lem_506 k p (X.basicOpen_le g) a
  have hX : ∀ i : ULift.{u} (Fin m), (MvPolynomial.eval₂Hom
      ((algebraMap Γ(X, U₀) Γ(X, X.basicOpen g)).comp (algebraMap k Γ(X, U₀)))
      (fun j : ULift.{u} (Fin m) => algebraMap Γ(X, U₀) Γ(X, X.basicOpen g) (w j)))
        (MvPolynomial.X i) = algebraMap Γ(X, U₀) Γ(X, X.basicOpen g) (w i) :=
    fun i => MvPolynomial.eval₂Hom_X' _ _ i
  have hf : (MvPolynomial.eval₂Hom
      ((algebraMap Γ(X, U₀) Γ(X, X.basicOpen g)).comp (algebraMap k Γ(X, U₀)))
      (fun j : ULift.{u} (Fin m) =>
        algebraMap Γ(X, U₀) Γ(X, X.basicOpen g) (w j))).Etale :=
    ‹Algebra.Etale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, X.basicOpen g)›
  obtain ⟨c', hc'⟩ := schemes_curves_eq_of_mvpoly_poly_lem_46 p (hU₀.basicOpen g)
    (fun i : ULift.{u} (Fin m) => algebraMap Γ(X, U₀) Γ(X, X.basicOpen g) (w i))
    (MvPolynomial.eval₂Hom
      ((algebraMap Γ(X, U₀) Γ(X, X.basicOpen g)).comp (algebraMap k Γ(X, U₀)))
      (fun j : ULift.{u} (Fin m) => algebraMap Γ(X, U₀) Γ(X, X.basicOpen g) (w j)))
    hC hX hf
  refine ⟨X.basicOpen g, hU₀.basicOpen g, m, c', T.image ULift.down, hxU, ?_⟩
  have mvpoly_poly_coeff_eq_lem_106 : Ideal.map (algebraMap Γ(X, U₀) Γ(X, X.basicOpen g)) (Z.ideal ⟨U₀, hU₀⟩)
      = Z.ideal ⟨X.basicOpen g, hU₀.basicOpen g⟩ := Z.map_ideal_basicOpen ⟨U₀, hU₀⟩ g
  have h_not_hyp_46 : Ideal.map (algebraMap Γ(X, U₀) Γ(X, X.basicOpen g))
        (Ideal.span (w '' (↑T : Set (ULift.{u} (Fin m)))))
      = Ideal.map (algebraMap Γ(X, U₀) Γ(X, X.basicOpen g)) (Z.ideal ⟨U₀, hU₀⟩) := by
    rw [ideal_eq_lem_26 e, ideal_eq_lem_26 e, h_step_hyp_5676]
  have h_step_hyp_26786 : ((T.image ULift.down : Finset (Fin m)) : Set (Fin m))
      = ULift.down '' (↑T : Set (ULift.{u} (Fin m))) := Finset.coe_image
  have h_step_hyp_6472 : (fun i : ULift.{u} (Fin m) => algebraMap Γ(X, U₀) Γ(X, X.basicOpen g) (w i))
      = c'.artinGaloisDef_50 ∘ ULift.down := by
    funext i
    show algebraMap Γ(X, U₀) Γ(X, X.basicOpen g) (w i) = c'.artinGaloisDef_50 i.down
    rw [hc' i.down]
  rw [← mvpoly_poly_coeff_eq_lem_106, ← h_not_hyp_46, Ideal.map_span]
  refine congrArg Ideal.span ?_
  rw [Set.image_image, h_step_hyp_26786, ← Set.image_comp]
  exact congrArg (fun h : ULift.{u} (Fin m) → Γ(X, X.basicOpen g) =>
    h '' (↑T : Set (ULift.{u} (Fin m)))) h_step_hyp_6472

theorem schemes_curves_exists_of_ideal_supp_lem_4 {X : Scheme.{u}} {k : Type u} [Field k]
    [CharZero k] (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (Z : X.IdealSheafData) [AlgebraicGeometry.Smooth (Z.subschemeι ≫ p)] (x : X)
    (hx : x ∈ Z.support) :
    ∃ (U : X.Opens) (m : ℕ) (c : SchemesCurvesNs632 p U m) (S : Finset (Fin m)),
      x ∈ U ∧ IsAffineOpen U ∧ idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S := by
  obtain ⟨U, hU, m, c, S, hxU, h_mem_hyp_2074⟩ := ideal_exists_of_supp_lem p Z x hx
  exact ⟨U, m, c, S, hxU, hU, schemes_curves_eq_of_ideal_scheme_lem_210 hU c Z S h_mem_hyp_2074⟩

theorem schemes_curves_prop_of_ideal_scheme_lem_178 {X : Scheme.{u}} {k : Type u} [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (Z : X.IdealSheafData)
    [AlgebraicGeometry.Smooth (Z.subschemeι ≫ p)] :
    SchemesCurvesBaseNs2 p Z [] := by
  unfold SchemesCurvesBaseNs2
  intro x hx
  obtain ⟨U, m, c, S, hxU, hU, hres⟩ := schemes_curves_exists_of_ideal_supp_lem_4 p Z x hx
  refine ⟨U, hxU, m, c, fun _ => none, S, ?_, ?_, ?_, hres⟩
  · intro i hi
    simp at hi
  · intro i hi
    simp at hi
  · intro i hi
    simp at hi

end SchemesCurvesNs936
