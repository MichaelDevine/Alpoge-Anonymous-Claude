import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme222

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

abbrev mvpolyPolyDef_470 (k : Type u) [Field k] (v : Type u) :
    schemeDef_222 k v ≅ Spec (CommRingCat.of (MvPolynomial v k)) :=
  AffineSpace.SpecIso v (CommRingCat.of k)

def mvpolyPolyDef_880 (k : Type u) [Field k] (v : Type u) :
    MvPolynomial v k →+* Γ(schemeDef_222 k v, ⊤) :=
  ((mvpolyPolyDef_470 k v).hom.appTop).hom.comp
    ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).inv).hom

def mvpolyPolyDef_224 (k : Type u) [Field k] (v : Type u) :
    Γ(schemeDef_222 k v, ⊤) →+* MvPolynomial v k :=
  ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).hom).hom.comp
    ((mvpolyPolyDef_470 k v).inv.appTop).hom

private theorem schemes_curves_eq_of_scheme_lem_28 {X Y : Scheme.{u}} (e : X ≅ Y) (s : Γ(Y, ⊤)) :
    e.inv.appTop (e.hom.appTop s) = s := by
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, e.inv_hom_id]
  simp

private theorem schemes_curves_eq_of_scheme_lem_666 {X Y : Scheme.{u}} (e : X ≅ Y) (s : Γ(X, ⊤)) :
    e.hom.appTop (e.inv.appTop s) = s := by
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, e.hom_inv_id]
  simp

private theorem mvpoly_poly_scheme_eq_lem_14 (k : Type u) [Field k] (v : Type u)
    (p : MvPolynomial v k) :
    mvpolyPolyDef_880 k v p =
      (mvpolyPolyDef_470 k v).hom.appTop
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).inv p) := rfl

private theorem mvpoly_poly_scheme_eq_lem_30 (k : Type u) [Field k] (v : Type u)
    (s : Γ(schemeDef_222 k v, ⊤)) :
    mvpolyPolyDef_224 k v s =
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).hom
        ((mvpolyPolyDef_470 k v).inv.appTop s) := rfl

theorem schemes_curves_prop_lem_150 (k : Type u) [Field k] (v : Type u) :
    Function.LeftInverse ⇑(mvpolyPolyDef_224 k v) ⇑(mvpolyPolyDef_880 k v) := by
  intro p
  rw [mvpoly_poly_scheme_eq_lem_14, mvpoly_poly_scheme_eq_lem_30, schemes_curves_eq_of_scheme_lem_28]
  simp

theorem schemes_curves_prop_lem_548 (k : Type u) [Field k] (v : Type u) :
    Function.RightInverse ⇑(mvpolyPolyDef_224 k v) ⇑(mvpolyPolyDef_880 k v) := by
  intro s
  rw [mvpoly_poly_scheme_eq_lem_30, mvpoly_poly_scheme_eq_lem_14, Iso.hom_inv_id_apply,
    schemes_curves_eq_of_scheme_lem_666]

def mvpolyPolyDef_1104 (k : Type u) [Field k] (v : Type u) :
    MvPolynomial v k ≃+* Γ(schemeDef_222 k v, ⊤) where
  toFun := mvpolyPolyDef_880 k v
  invFun := mvpolyPolyDef_224 k v
  left_inv := schemes_curves_prop_lem_150 k v
  right_inv := schemes_curves_prop_lem_548 k v
  map_mul' := map_mul (mvpolyPolyDef_880 k v)
  map_add' := map_add (mvpolyPolyDef_880 k v)

theorem mvpoly_poly_scheme_eq_lem_32 (k : Type u) [Field k] (v : Type u) (p : MvPolynomial v k) :
    mvpolyPolyDef_1104 k v p =
      (mvpolyPolyDef_470 k v).hom.appTop
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).inv p) := rfl

theorem mvpoly_poly_scheme_eq_lem_38 (k : Type u) [Field k] (v : Type u)
    (s : Γ(schemeDef_222 k v, ⊤)) :
    (mvpolyPolyDef_1104 k v).symm s =
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).hom
        ((mvpolyPolyDef_470 k v).inv.appTop s) := rfl

private theorem mvpoly_poly_scheme_eq_lem_28 (k : Type u) [Field k] (v : Type u) (i : v) :
    (mvpolyPolyDef_470 k v).inv.appTop (AffineSpace.coord (Spec (CommRingCat.of k)) i) =
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).inv (MvPolynomial.X i) := by
  rw [AlgebraicGeometry.AffineSpace.SpecIso_inv_appTop_coord]

@[simp]
theorem mvpoly_poly_eq_lem_1880 (k : Type u) [Field k] (v : Type u) (i : v) :
    mvpolyPolyDef_1104 k v (MvPolynomial.X i) = AffineSpace.coord (Spec (CommRingCat.of k)) i := by
  rw [mvpoly_poly_scheme_eq_lem_32, ← mvpoly_poly_scheme_eq_lem_28 k v i, schemes_curves_eq_of_scheme_lem_666]

@[simp]
theorem mvpoly_poly_eq_lem_1054 (k : Type u) [Field k] (v : Type u) (i : v) :
    (mvpolyPolyDef_1104 k v).symm (AffineSpace.coord (Spec (CommRingCat.of k)) i) =
      MvPolynomial.X i := by
  rw [← mvpoly_poly_eq_lem_1880 k v i, RingEquiv.symm_apply_apply]

theorem mvpoly_poly_scheme_eq_lem_10 (k : Type u) [Field k] (v : Type u) (c : k) :
    mvpolyPolyDef_1104 k v (MvPolynomial.C c) =
      (schemesCurvesDef_584 k v).appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c) := by
  rw [mvpoly_poly_scheme_eq_lem_32]
  have h2 : (CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial v k)) ≫
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).inv =
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
        (Spec.map (CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial v k))).appTop :=
    Scheme.ΓSpecIso_inv_naturality _
  have key : (mvpolyPolyDef_470 k v).inv.appTop
      ((schemesCurvesDef_584 k v).appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)) =
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).inv (MvPolynomial.C c) := by
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop]
    simp
    rw [← CommRingCat.comp_apply, ← h2, CommRingCat.comp_apply]
    simp
  rw [← key, schemes_curves_eq_of_scheme_lem_666]

theorem mvpoly_poly_scheme_eq_lem_24 (k : Type u) [Field k] (v : Type u) (p : MvPolynomial v k) :
    (schemeDef_222 k v).basicOpen (mvpolyPolyDef_1104 k v p) =
      (mvpolyPolyDef_470 k v).hom ⁻¹ᵁ
        (Spec (CommRingCat.of (MvPolynomial v k))).basicOpen
          ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).inv p) := by
  rw [mvpoly_poly_scheme_eq_lem_32, Scheme.preimage_basicOpen]
  rfl

theorem mvpoly_poly_prime_eq_lem_20 (k : Type u) [Field k] (v : Type u)
    (p : MvPolynomial v k) :
    (schemeDef_222 k v).basicOpen (mvpolyPolyDef_1104 k v p) =
      (mvpolyPolyDef_470 k v).hom ⁻¹ᵁ
        (PrimeSpectrum.basicOpen p : Opens (PrimeSpectrum (MvPolynomial v k))) := by
  rw [mvpoly_poly_scheme_eq_lem_24, basicOpen_eq_of_affine]

end SchemesCurvesNs936

end
