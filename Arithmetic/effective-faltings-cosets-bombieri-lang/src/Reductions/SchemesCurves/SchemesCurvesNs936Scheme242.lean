import Mathlib

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace SchemesCurvesNs936

variable {X Y : Scheme.{u}} {W : X.Opens} {V : Y.Opens} {n : Type u}

noncomputable def schemeDef_242 (g : V.toScheme ⟶ AffineSpace n W.toScheme) :
    Γ(X, W) →+* Γ(Y, V) :=
  (W.topIso.inv ≫ (g ≫ (AffineSpace n W.toScheme ↘ W.toScheme)).appTop ≫ V.topIso.hom).hom

noncomputable def injDef_62 (g : V.toScheme ⟶ AffineSpace n W.toScheme) (j : n) : Γ(Y, V) :=
  V.topIso.hom.hom (g.appTop.hom (AffineSpace.coord (S := W.toScheme) j))

noncomputable def mvpolyPolySchemeDef (h_step_hyp_16226 : IsAffineOpen W) (g : V.toScheme ⟶ AffineSpace n W.toScheme) :
    MvPolynomial n Γ(X, W) →+* Γ(Y, V) :=
  MvPolynomial.eval₂Hom (schemeDef_242 g) (injDef_62 g)

theorem mvpoly_poly_eq_of_scheme_lem_8 (hW : IsAffineOpen W) (g : V.toScheme ⟶ AffineSpace n W.toScheme) (j : n) :
    mvpolyPolySchemeDef hW g (MvPolynomial.X j) = injDef_62 g j := by
  simp [mvpolyPolySchemeDef]

private theorem schemes_curves_eq_of_scheme_lem_266 {X' Y' : Scheme.{u}} (h : Y' ⟶ X') (W' : X'.Opens)
    (V' : Y'.Opens) (e : V' ≤ h ⁻¹ᵁ W') :
    (h.resLE W' V' e).appTop = W'.topIso.hom ≫ h.appLE W' V' e ≫ V'.topIso.inv := by
  simp

private theorem schemes_curves_eq_of_scheme_lem_1148 {X' Y' : Scheme.{u}} (h : Y' ⟶ X') (W' : X'.Opens) (V' : Y'.Opens)
    (e : V' ≤ h ⁻¹ᵁ W') :
    W'.topIso.inv ≫ (h.resLE W' V' e).appTop ≫ V'.topIso.hom = h.appLE W' V' e := by
  rw [schemes_curves_eq_of_scheme_lem_266]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

theorem mvpoly_poly_eq_of_scheme_lem (hW : IsAffineOpen W) (h : Y ⟶ X) (e : V ≤ h ⁻¹ᵁ W)
    (g : V.toScheme ⟶ AffineSpace n W.toScheme)
    (hg : g ≫ (AffineSpace n W.toScheme ↘ W.toScheme) = h.resLE W V e) :
    (mvpolyPolySchemeDef hW g).comp (MvPolynomial.C : Γ(X, W) →+* MvPolynomial n Γ(X, W)) =
      (h.appLE W V e).hom := by
  have key : schemeDef_242 g = (h.appLE W V e).hom := by
    simp only [schemeDef_242, hg, schemes_curves_eq_of_scheme_lem_1148]
  refine RingHom.ext fun a => ?_
  have h1 : mvpolyPolySchemeDef hW g (MvPolynomial.C a) = schemeDef_242 g a := by simp [mvpolyPolySchemeDef]
  rw [RingHom.comp_apply, h1, key]

theorem mvpoly_poly_eq_of_scheme_lem_6 (hW : IsAffineOpen W) (h : Y ⟶ X) (e : V ≤ h ⁻¹ᵁ W)
    (g : V.toScheme ⟶ AffineSpace n W.toScheme)
    (hg : g ≫ (AffineSpace n W.toScheme ↘ W.toScheme) = h.resLE W V e) (a : Γ(X, W)) :
    mvpolyPolySchemeDef hW g (MvPolynomial.C a) = (h.appLE W V e).hom a :=
  RingHom.congr_fun (mvpoly_poly_eq_of_scheme_lem hW h e g hg) a

@[reducible]
noncomputable def mvpolyPolySchemeDef_4 (hW : IsAffineOpen W)
    (g : V.toScheme ⟶ AffineSpace n W.toScheme) :
    Algebra (MvPolynomial n Γ(X, W)) Γ(Y, V) :=
  (mvpolyPolySchemeDef hW g).toAlgebra

theorem schemes_curves_prop_of_scheme_lem_430 (hW : IsAffineOpen W) (h : Y ⟶ X) (e : V ≤ h ⁻¹ᵁ W)
    (g : V.toScheme ⟶ AffineSpace n W.toScheme)
    (hg : g ≫ (AffineSpace n W.toScheme ↘ W.toScheme) = h.resLE W V e) :
    letI : Algebra Γ(X, W) Γ(Y, V) := (h.appLE W V e).hom.toAlgebra
    letI : Algebra (MvPolynomial n Γ(X, W)) Γ(Y, V) := mvpolyPolySchemeDef_4 hW g
    IsScalarTower Γ(X, W) (MvPolynomial n Γ(X, W)) Γ(Y, V) := by
  let : Algebra Γ(X, W) Γ(Y, V) := (h.appLE W V e).hom.toAlgebra
  let : Algebra (MvPolynomial n Γ(X, W)) Γ(Y, V) := mvpolyPolySchemeDef_4 hW g
  refine IsScalarTower.of_algebraMap_eq fun a => ?_
  show (h.appLE W V e).hom a = mvpolyPolySchemeDef hW g (algebraMap Γ(X, W) (MvPolynomial n Γ(X, W)) a)
  rw [MvPolynomial.algebraMap_eq, mvpoly_poly_eq_of_scheme_lem_6 hW h e g hg]

private theorem schemes_curves_prop_lem_1636 {R S : Type u} [CommRing R] [CommRing S] {f f' : R →+* S}
    (h : f = f') (hf : @Algebra.Etale R S _ _ f.toAlgebra) :
    @Algebra.Etale R S _ _ f'.toAlgebra := by
  subst h
  exact hf

private theorem schemes_curves_prop_lem_452 {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (h : RingHom.Etale f) : @Algebra.Etale R S _ _ f.toAlgebra := h

private theorem schemes_curves_prop_lem_322 {R R' S S' : Type u} [CommRing R] [CommRing R']
    [CommRing S] [CommRing S'] (coreArithmeticDef_1016 : R' ≃+* R) (f : R →+* S) (coreArithmeticDef_1410 : S ≃+* S')
    (hf : @Algebra.Etale R S _ _ f.toAlgebra) :
    @Algebra.Etale R' S' _ _ (((coreArithmeticDef_1410 : S →+* S').comp (f.comp (coreArithmeticDef_1016 : R' →+* R))).toAlgebra) := by
  let : Algebra R S := f.toAlgebra
  have : Algebra.Etale R S := hf
  let : Algebra R' R := (coreArithmeticDef_1016 : R' →+* R).toAlgebra
  let : Algebra R S' := ((coreArithmeticDef_1410 : S →+* S').comp f).toAlgebra
  let : Algebra R' S' := ((coreArithmeticDef_1410 : S →+* S').comp (f.comp (coreArithmeticDef_1016 : R' →+* R))).toAlgebra
  have : IsScalarTower R' R S' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.Etale R' R' := inferInstance
  have : Algebra.Etale R' R :=
    Algebra.Etale.of_equiv (R := R') (A := R') (AlgEquiv.ofRingEquiv (f := coreArithmeticDef_1016) fun _ => rfl)
  have : Algebra.Etale R S' :=
    Algebra.Etale.of_equiv (R := R) (A := S) (AlgEquiv.ofRingEquiv (f := coreArithmeticDef_1410) fun _ => rfl)
  exact Algebra.Etale.comp R' R S'

private theorem schemes_curves_eq_of_scheme_lem_858 {A B C : Scheme.{u}} (f : A ⟶ B) (k : B ⟶ C) (z : Γ(C, ⊤)) :
    (f ≫ k).appTop.hom z = f.appTop.hom (k.appTop.hom z) :=
  congrArg (fun m : Γ(C, ⊤) ⟶ Γ(A, ⊤) => CommRingCat.Hom.hom m z) (Scheme.Hom.comp_appTop f k)

private theorem scheme_eq_lem_334 {R S : CommRingCat.{u}} (u : R ⟶ S) (a : R) :
    (Spec.map u).appTop.hom ((Scheme.ΓSpecIso R).inv.hom a) =
      (Scheme.ΓSpecIso S).inv.hom (u.hom a) :=
  (congrArg (fun m : R ⟶ Γ(Spec S, ⊤) => CommRingCat.Hom.hom m a)
    (Scheme.ΓSpecIso_inv_naturality u)).symm

private theorem scheme_eq_lem_264 (Z : Scheme.{u}) [IsAffine Z] (a : Γ(Z, ⊤)) :
    Z.isoSpec.hom.appTop.hom ((Scheme.ΓSpecIso Γ(Z, ⊤)).inv.hom a) = a := by
  rw [Scheme.isoSpec_hom, Scheme.toSpecΓ_appTop]
  exact congrArg (fun m : Γ(Z, ⊤) ⟶ Γ(Z, ⊤) => CommRingCat.Hom.hom m a)
    (Scheme.ΓSpecIso Γ(Z, ⊤)).inv_hom_id

private noncomputable def schemeSchemeDef_12 {X' : Scheme.{u}} {W' : X'.Opens} (hW : IsAffineOpen W') :
    W'.toScheme ≅ Spec Γ(X', W') :=
  haveI : IsAffine W'.toScheme := hW
  W'.toScheme.isoSpec ≪≫ Scheme.Spec.mapIso W'.topIso.symm.op

private theorem scheme_eq_lem_220 {X' : Scheme.{u}} {W' : X'.Opens}
    (hW : IsAffineOpen W') (a : Γ(X', W')) :
    (schemeSchemeDef_12 hW).hom.appTop.hom ((Scheme.ΓSpecIso Γ(X', W')).inv.hom a) =
      W'.topIso.inv.hom a := by
  have : IsAffine W'.toScheme := hW
  show (W'.toScheme.isoSpec.hom ≫ Spec.map W'.topIso.symm.hom).appTop.hom
      ((Scheme.ΓSpecIso Γ(X', W')).inv.hom a) = W'.topIso.inv.hom a
  rw [schemes_curves_eq_of_scheme_lem_858, scheme_eq_lem_334, scheme_eq_lem_264]
  rfl

private noncomputable def mvpolyPolyDef_140 {X' : Scheme.{u}} {W' : X'.Opens} (hW : IsAffineOpen W')
    (m : Type u) :
    AffineSpace m W'.toScheme ≅ Spec (CommRingCat.of (MvPolynomial m Γ(X', W'))) :=
  (AffineSpace.functor.obj (Opposite.op m)).mapIso (schemeSchemeDef_12 hW) ≪≫
    AffineSpace.SpecIso m Γ(X', W')

private theorem mvpoly_poly_scheme_eq_lem_26 {X' : Scheme.{u}} {W' : X'.Opens} (hW : IsAffineOpen W')
    (m : Type u) (j : m) :
    (mvpolyPolyDef_140 hW m).hom.appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial m Γ(X', W')))).inv.hom
          (MvPolynomial.X j)) =
      AffineSpace.coord W'.toScheme j := by
  have key : (AffineSpace.SpecIso m Γ(X', W')).hom.appTop.hom
      ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial m Γ(X', W')))).inv.hom
        (MvPolynomial.X j)) = AffineSpace.coord (Spec Γ(X', W')) j := by
    rw [← AffineSpace.SpecIso_inv_appTop_coord, ← schemes_curves_eq_of_scheme_lem_858, Iso.hom_inv_id]
    simp
  show ((AffineSpace.map m (schemeSchemeDef_12 hW).hom) ≫
      (AffineSpace.SpecIso m Γ(X', W')).hom).appTop.hom
      ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial m Γ(X', W')))).inv.hom
        (MvPolynomial.X j)) = AffineSpace.coord W'.toScheme j
  rw [schemes_curves_eq_of_scheme_lem_858, key, AffineSpace.map_appTop_coord]

private theorem mvpoly_poly_scheme_eq_lem_8 {X' : Scheme.{u}} {W' : X'.Opens} (hW : IsAffineOpen W')
    (m : Type u) (a : Γ(X', W')) :
    (mvpolyPolyDef_140 hW m).hom.appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial m Γ(X', W')))).inv.hom
          (MvPolynomial.C a)) =
      (AffineSpace m W'.toScheme ↘ W'.toScheme).appTop.hom (W'.topIso.inv.hom a) := by
  have h1 : (Spec.map (CommRingCat.ofHom
        (MvPolynomial.C : Γ(X', W') →+* MvPolynomial m Γ(X', W')))).appTop.hom
        ((Scheme.ΓSpecIso Γ(X', W')).inv.hom a) =
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial m Γ(X', W')))).inv.hom
        (MvPolynomial.C a) :=
    scheme_eq_lem_334 _ a
  have key : (AffineSpace.SpecIso m Γ(X', W')).hom.appTop.hom
      ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial m Γ(X', W')))).inv.hom
        (MvPolynomial.C a)) =
      (AffineSpace m (Spec Γ(X', W')) ↘ Spec Γ(X', W')).appTop.hom
        ((Scheme.ΓSpecIso Γ(X', W')).inv.hom a) := by
    rw [← h1, ← schemes_curves_eq_of_scheme_lem_858, ← AffineSpace.SpecIso_inv_over, ← Category.assoc,
      Iso.hom_inv_id, Category.id_comp]
  show ((AffineSpace.map m (schemeSchemeDef_12 hW).hom) ≫
      (AffineSpace.SpecIso m Γ(X', W')).hom).appTop.hom
      ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial m Γ(X', W')))).inv.hom
        (MvPolynomial.C a)) =
      (AffineSpace m W'.toScheme ↘ W'.toScheme).appTop.hom (W'.topIso.inv.hom a)
  rw [schemes_curves_eq_of_scheme_lem_858, key, ← schemes_curves_eq_of_scheme_lem_858, AffineSpace.map_over, schemes_curves_eq_of_scheme_lem_858,
    scheme_eq_lem_220]

theorem mvpoly_poly_prop_of_scheme_lem (hW : IsAffineOpen W) (hV : IsAffineOpen V)
    (g : V.toScheme ⟶ AffineSpace n W.toScheme) [Etale g] :
    letI : Algebra (MvPolynomial n Γ(X, W)) Γ(Y, V) := mvpolyPolySchemeDef_4 hW g
    Algebra.Etale (MvPolynomial n Γ(X, W)) Γ(Y, V) := by
  let : Algebra (MvPolynomial n Γ(X, W)) Γ(Y, V) := mvpolyPolySchemeDef_4 hW g
  have : IsAffine V.toScheme := hV
  have : IsAffine W.toScheme := hW
  have h_step_hyp_35400 : Etale (g ≫ (mvpolyPolyDef_140 hW n).hom) := inferInstance
  have hr : RingHom.Etale (g ≫ (mvpolyPolyDef_140 hW n).hom).appTop.hom :=
    (HasRingHomProperty.iff_of_isAffine (P := @Etale)).mp h_step_hyp_35400
  have hAlg := schemes_curves_prop_lem_452 _ hr
  have h2 := schemes_curves_prop_lem_322
    (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial n Γ(X, W)))).symm.commRingCatIsoToRingEquiv
    (g ≫ (mvpolyPolyDef_140 hW n).hom).appTop.hom V.topIso.commRingCatIsoToRingEquiv hAlg
  refine schemes_curves_prop_lem_1636 ?_ h2
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun j => ?_)
  · have hC : mvpolyPolySchemeDef hW g (MvPolynomial.C a) = schemeDef_242 g a := by simp [mvpolyPolySchemeDef]
    show V.topIso.hom.hom ((g ≫ (mvpolyPolyDef_140 hW n).hom).appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial n Γ(X, W)))).inv.hom
          (MvPolynomial.C a))) = mvpolyPolySchemeDef hW g (MvPolynomial.C a)
    rw [schemes_curves_eq_of_scheme_lem_858, mvpoly_poly_scheme_eq_lem_8, ← schemes_curves_eq_of_scheme_lem_858, hC]
    rfl
  · show V.topIso.hom.hom ((g ≫ (mvpolyPolyDef_140 hW n).hom).appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial n Γ(X, W)))).inv.hom
          (MvPolynomial.X j))) = mvpolyPolySchemeDef hW g (MvPolynomial.X j)
    rw [schemes_curves_eq_of_scheme_lem_858, mvpoly_poly_scheme_eq_lem_26]
    simp [mvpolyPolySchemeDef, injDef_62]

theorem mvpoly_poly_prop_of_scheme_lem_4 (hW : IsAffineOpen W) (hV : IsAffineOpen V)
    (g : V.toScheme ⟶ AffineSpace n W.toScheme) [Etale g] :
    letI : Algebra (MvPolynomial n Γ(X, W)) Γ(Y, V) := mvpolyPolySchemeDef_4 hW g
    Algebra.FormallyEtale (MvPolynomial n Γ(X, W)) Γ(Y, V) := by
  let : Algebra (MvPolynomial n Γ(X, W)) Γ(Y, V) := mvpolyPolySchemeDef_4 hW g
  have : Algebra.Etale (MvPolynomial n Γ(X, W)) Γ(Y, V) := mvpoly_poly_prop_of_scheme_lem hW hV g
  infer_instance

end SchemesCurvesNs936
