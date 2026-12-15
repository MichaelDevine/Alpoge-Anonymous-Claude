import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936CoordArtinGalois50Part2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart6
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

private theorem schemes_curves_eq_of_scheme_lem_1110 {X₁ : Scheme.{u}} {R : CommRingCat.{u}}
    {A B C : (X₁.Opens)ᵒᵖ} (h : R ⟶ X₁.presheaf.obj A) (g₁ : A ⟶ B) (g₂ : B ⟶ C) (g₃ : A ⟶ C) :
    (h ≫ X₁.presheaf.map g₁) ≫ X₁.presheaf.map g₂ = h ≫ X₁.presheaf.map g₃ := by
  rw [Category.assoc, ← Functor.map_comp, Scheme.schemes_curves_eq_of_scheme_lem_1036 X₁ (g₁ ≫ g₂) g₃]

private theorem schemes_curves_eq_of_scheme_lem_552 {X₁ Y₁ : Scheme.{u}} (f : X₁ ⟶ Y₁) (V : X₁.Opens)
    (hV : V ≤ f ⁻¹ᵁ (⊤ : Y₁.Opens)) :
    (V.ι ≫ f).appTop ≫ V.topIso.hom = f.appLE ⊤ V hV := by
  have hR : f.appLE ⊤ V hV = f.app ⊤ ≫ X₁.presheaf.map (homOfLE hV).op := rfl
  simp
  rw [hR]
  exact schemes_curves_eq_of_scheme_lem_1110 _ _ _ _

theorem schemes_curves_eq_of_scheme_lem_108 {X Y : Scheme.{u}} (f : X ⟶ Y) (V : X.Opens)
    (hV : V ≤ f ⁻¹ᵁ (⊤ : Y.Opens)) :
    f.appLE ⊤ V hV ≫ V.topIso.inv = (V.ι ≫ f).appTop := by
  rw [← schemes_curves_eq_of_scheme_lem_552 f V hV, Category.assoc, Iso.hom_inv_id, Category.comp_id]

def mvpolyPolyDef_404 (k : Type u) [Field k] (m : ℕ) :
    MvPolynomial (ULift.{u} (Fin m)) k →+* Γ(schemeDef_144 k m, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv ≫
      (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom.appTop).hom

variable {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
  {U : X.Opens} {m : ℕ}

def SchemesCurvesNs632.artinGaloisDef_50 (c : SchemesCurvesNs632 p U m) (j : Fin m) : Γ(X, U) :=
  U.topIso.hom.hom
    (c.map.appTop.hom
      (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m))))

theorem SchemesCurvesNs632.schemes_curves_eq_lem_2450 (c : SchemesCurvesNs632 p U m) (j : Fin m) :
    c.artinGaloisDef_50 j =
      U.topIso.hom.hom
        (c.map.appTop.hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m)))) :=
  rfl

def SchemesCurvesNs632.idealDef_158 (c : SchemesCurvesNs632 p U m) :
    MvPolynomial (ULift.{u} (Fin m)) k →+* Γ(X, U) :=
  (U.topIso.hom.hom.comp c.map.appTop.hom).comp (mvpolyPolyDef_404 k m)

theorem SchemesCurvesNs632.schemes_curves_eq_lem_3786 (c : SchemesCurvesNs632 p U m) :
    c.idealDef_158 = (U.topIso.hom.hom.comp c.map.appTop.hom).comp (mvpolyPolyDef_404 k m) :=
  rfl

private theorem scheme_eq_lem_350 {A B : Scheme.{u}} (e : A ≅ B) (x : Γ(A, ⊤)) :
    (Scheme.Hom.appTop e.hom).hom ((Scheme.Hom.appTop e.inv).hom x) = x := by
  have h : Scheme.Hom.appTop e.inv ≫ Scheme.Hom.appTop e.hom = 𝟙 Γ(A, ⊤) := by
    rw [← Scheme.Hom.comp_appTop, e.hom_inv_id]
    simp
  have h2 := congrArg (fun f : Γ(A, ⊤) ⟶ Γ(A, ⊤) => CommRingCat.Hom.hom f x) h
  simpa using h2

private theorem mvpoly_poly_scheme_eq_lem_6 (K : Type u) [Field K] (n : ℕ) (j : Fin n) :
    ((AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).inv.appTop).hom
        (AffineSpace.coord (Spec (CommRingCat.of K)) (ULift.up j : ULift.{u} (Fin n)))
      = ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv).hom
          (MvPolynomial.X (ULift.up j : ULift.{u} (Fin n))) := by
  exact AffineSpace.SpecIso_inv_appTop_coord (CommRingCat.of K) (ULift.up j)

private theorem mvpoly_poly_eq_lem_1550 (K : Type u) [Field K] (n : ℕ) (j : Fin n) :
    mvpolyPolyDef_404 K n (MvPolynomial.X (ULift.up j : ULift.{u} (Fin n)))
      = AffineSpace.coord (Spec (CommRingCat.of K)) (ULift.up j : ULift.{u} (Fin n)) := by
  simp only [mvpolyPolyDef_404, CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
  rw [← mvpoly_poly_scheme_eq_lem_6 K n j]
  exact scheme_eq_lem_350 _ _

@[simp] theorem SchemesCurvesNs632.mvpoly_poly_eq_lem_468 (c : SchemesCurvesNs632 p U m) (j : Fin m) :
    c.idealDef_158 (MvPolynomial.X (ULift.up j : ULift.{u} (Fin m))) = c.artinGaloisDef_50 j := by
  rw [SchemesCurvesNs632.schemes_curves_eq_lem_3786, SchemesCurvesNs632.schemes_curves_eq_lem_2450]
  simp only [RingHom.comp_apply, mvpoly_poly_eq_lem_1550]

private theorem mvpoly_poly_eq_lem_1360 (K : Type u) [Field K] (n : ℕ) :
    (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).hom ≫
        Spec.map (CommRingCat.ofHom
          (MvPolynomial.C : K →+* MvPolynomial (ULift.{u} (Fin n)) K)) =
      schemesCurvesDef_378 K n := by
  have h : (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).inv ≫
      schemesCurvesDef_378 K n =
      Spec.map (CommRingCat.ofHom
        (MvPolynomial.C : K →+* MvPolynomial (ULift.{u} (Fin n)) K)) := by
    simp
  rw [← h, Iso.hom_inv_id_assoc]

theorem SchemesCurvesNs632.mvpoly_poly_eq_lem_2264 (c : SchemesCurvesNs632 p U m) :
    c.idealDef_158.comp (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k) =
      schemeDef_282 k p U := by
  have hC : CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k) ≫
        (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv =
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
        (Spec.map (CommRingCat.ofHom
          (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k))).appTop :=
    Scheme.ΓSpecIso_inv_naturality _
  have key : CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k) ≫
        (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv ≫
          (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom.appTop ≫
            c.map.appTop ≫ U.topIso.hom =
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appLE ⊤ U (schemes_curves_le_of_scheme_lem_28 k p U) := by
    rw [← Category.assoc, hC, Category.assoc,
      ← Category.assoc _ _ (c.map.appTop ≫ U.topIso.hom), ← Scheme.Hom.comp_appTop,
      mvpoly_poly_eq_lem_1360 k m, ← Category.assoc _ _ U.topIso.hom,
      ← Scheme.Hom.comp_appTop, c.val_fld_5964, schemes_curves_eq_of_scheme_lem_552 p U (schemes_curves_le_of_scheme_lem_28 k p U)]
  have h := congrArg CommRingCat.Hom.hom key
  exact RingHom.ext fun x => DFunLike.congr_fun h x

theorem SchemesCurvesNs632.mvpoly_poly_eq_lem_2418 (c : SchemesCurvesNs632 p U m) (a : k) :
    c.idealDef_158 (MvPolynomial.C a) = schemeDef_282 k p U a :=
  DFunLike.congr_fun (SchemesCurvesNs632.mvpoly_poly_eq_lem_2264 c) a

theorem SchemesCurvesNs632.schemes_curves_prop_lem_92 (c : SchemesCurvesNs632 p U m) (hU : IsAffineOpen U) :
    c.idealDef_158.Etale := by
  have h_step_hyp_37136 : IsAffine U.toScheme := hU
  have h_step_hyp_35400 : AlgebraicGeometry.Etale c.map := c.val_fld_5402
  have h_step_hyp_8614 : IsAffine (schemeDef_144 k m) := inferInstance
  have h_le_hyp_8330 : IsIso (Scheme.Hom.appTop
      (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom) :=
    inferInstanceAs (IsIso
      ((AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom.app ⊤))
  have h_step_hyp_20896 : RingHom.RespectsIso @RingHom.Etale := RingHom.Etale.respectsIso
  have mvpoly_poly_coeff_eq_lem_106 : RingHom.Etale (Scheme.Hom.appTop c.map).hom :=
    AlgebraicGeometry.HasRingHomProperty.iff_of_isAffine.mp c.val_fld_5402
  exact (h_step_hyp_20896.cancel_left_isIso
      ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv)
      (Scheme.Hom.appTop (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom ≫
        Scheme.Hom.appTop c.map ≫ U.topIso.hom)).mpr
    ((h_step_hyp_20896.cancel_left_isIso
        (Scheme.Hom.appTop (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom)
        (Scheme.Hom.appTop c.map ≫ U.topIso.hom)).mpr
      ((h_step_hyp_20896.cancel_right_isIso (Scheme.Hom.appTop c.map) U.topIso.hom).mpr mvpoly_poly_coeff_eq_lem_106))

@[reducible] def SchemesCurvesNs632.algebra (c : SchemesCurvesNs632 p U m) :
    Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) :=
  c.idealDef_158.toAlgebra

theorem SchemesCurvesNs632.mvpoly_poly_eq_lem_472 (c : SchemesCurvesNs632 p U m) :
    @algebraMap (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) _ _ c.algebra = c.idealDef_158 :=
  rfl

theorem SchemesCurvesNs632.mvpoly_poly_prop_lem_136 (c : SchemesCurvesNs632 p U m) (hU : IsAffineOpen U) :
    @Algebra.Etale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) _ _ c.algebra := by
  have h : c.idealDef_158.Etale := SchemesCurvesNs632.schemes_curves_prop_lem_92 c hU
  exact h

theorem SchemesCurvesNs632.mvpoly_poly_prop_lem_322 (c : SchemesCurvesNs632 p U m) (hU : IsAffineOpen U) :
    @Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) _ _ c.algebra := by
  have h := SchemesCurvesNs632.mvpoly_poly_prop_lem_136 c hU
  exact h.1

theorem SchemesCurvesNs632.mvpoly_poly_prop_lem (c : SchemesCurvesNs632 p U m) :
    @IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U)
      (@Algebra.toSMul k (MvPolynomial (ULift.{u} (Fin m)) k) _ _ _)
      (@Algebra.toSMul (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) _ _ c.algebra)
      (@Algebra.toSMul k Γ(X, U) _ _ (schemesCurvesDef_540 k p U)) := by
  let h_step_hyp_11218 : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := c.algebra
  let h_step_hyp_55718 : Algebra k Γ(X, U) := schemesCurvesDef_540 k p U
  refine IsScalarTower.of_algebraMap_eq fun x => ?_
  exact (SchemesCurvesNs632.mvpoly_poly_eq_lem_2418 c x).symm

private theorem schemes_curves_eq_of_ideal_scheme_lem_530 {X₁ : Scheme.{u}} (V : X₁.Opens)
    {J₁ J₂ : Ideal Γ(X₁, V)}
    (matrix_eq_zero_lem_168 : Ideal.map V.topIso.inv.hom J₁ = Ideal.map V.topIso.inv.hom J₂) : J₁ = J₂ := by
  have coreArithmeticDef_2274 : (V.topIso.hom.hom).comp (V.topIso.inv.hom) = RingHom.id _ := by
    ext x
    exact Iso.inv_hom_id_apply V.topIso x
  have key : ∀ J : Ideal Γ(X₁, V),
      Ideal.map V.topIso.hom.hom (Ideal.map V.topIso.inv.hom J) = J := by
    intro J
    rw [Ideal.map_map, coreArithmeticDef_2274, Ideal.map_id]
  rw [← key J₁, matrix_eq_zero_lem_168, key J₂]

private theorem schemes_curves_eq_of_scheme_lem_296 {X₁ : Scheme.{u}} (V : X₁.Opens)
    (e : (⊤ : (V.toScheme).Opens) ≤ V.ι ⁻¹ᵁ V) :
    V.ι.appLE V ⊤ e = V.topIso.inv := by
  simp
  exact Scheme.schemes_curves_eq_of_scheme_lem_1036 X₁ _ _

theorem SchemesCurvesNs632.ideal_eq_lem_158 (c : SchemesCurvesNs632 p U m) (hU : IsAffineOpen U)
    (I : X.IdealSheafData) (S : Finset (Fin m))
    (h : idealSchemeIdealDef_4 I U = c.mvpolyPolyIdealDef_54 S) :
    I.ideal ⟨U, hU⟩ = Ideal.span (c.artinGaloisDef_50 '' (S : Set (Fin m))) := by
  have h_step_hyp_37136 : IsAffine U.toScheme := hU
  have e : (⊤ : (U.toScheme).Opens) ≤ U.ι ⁻¹ᵁ U := by
    intro x _
    exact x.2
  have hL : (idealSchemeIdealDef_4 I U).ideal ⟨⊤, isAffineOpen_top U.toScheme⟩
      = Ideal.map U.topIso.inv.hom (I.ideal ⟨U, hU⟩) := by
    rw [schemes_curves_eq_of_ideal_scheme_lem_962, ← schemes_curves_eq_of_scheme_lem_296 U e]
    exact Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 I U.ι ⟨U, hU⟩
      ⟨⊤, isAffineOpen_top U.toScheme⟩ e
  have hR : (c.mvpolyPolyIdealDef_54 S).ideal ⟨⊤, isAffineOpen_top U.toScheme⟩
      = Ideal.map U.topIso.inv.hom (Ideal.span (c.artinGaloisDef_50 '' (S : Set (Fin m)))) := by
    rw [SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_210, Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_418,
      ideal_scheme_eq_lem_48, AlgebraicGeometry.Scheme.IdealSheafData.ideal_scheme_eq_lem_24,
      Ideal.map_span, Ideal.map_span, ← Set.image_comp, ← Set.image_comp]
    refine congrArg Ideal.span (Set.image_congr fun j _ => ?_)
    exact (Iso.hom_inv_id_apply U.topIso _).symm
  have hfin : Ideal.map U.topIso.inv.hom (I.ideal ⟨U, hU⟩)
      = Ideal.map U.topIso.inv.hom (Ideal.span (c.artinGaloisDef_50 '' (S : Set (Fin m)))) := by
    rw [← hL, ← hR, h]
  exact schemes_curves_eq_of_ideal_scheme_lem_530 U hfin

theorem SchemesCurvesNs632.schemes_curves_eq_lem_2532 (c : SchemesCurvesNs632 p U m) (j : Fin m) :
    @SchemesCurvesNs228.artinGaloisDef_50 k _ (ULift.{u} (Fin m)) Γ(X, U) _ c.algebra
      (ULift.up j : ULift.{u} (Fin m)) = c.artinGaloisDef_50 j := by
  have h : c.idealDef_158 (MvPolynomial.X (ULift.up j : ULift.{u} (Fin m))) = c.artinGaloisDef_50 j :=
    SchemesCurvesNs632.mvpoly_poly_eq_lem_468 c j
  exact h

end SchemesCurvesNs936
