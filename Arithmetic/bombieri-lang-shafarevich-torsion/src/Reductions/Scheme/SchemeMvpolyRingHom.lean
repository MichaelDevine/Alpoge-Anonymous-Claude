import Mathlib
import Reductions.Scheme.SchemeMod

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

abbrev schemeMvpolyDef_3 (k : Type u) [Field k] (v : Type u) :
    schemeDef_223 k v ≅ Spec (CommRingCat.of (MvPolynomial v k)) :=
  AffineSpace.SpecIso v (CommRingCat.of k)

def schemeMvpolyRingHomDef_5 (k : Type u) [Field k] (v : Type u) :
    MvPolynomial v k →+* Γ(schemeDef_223 k v, ⊤) :=
  ((schemeMvpolyDef_3 k v).hom.appTop).hom.comp
    ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).inv).hom

def schemeMvpolyRingHomDef (k : Type u) [Field k] (v : Type u) :
    Γ(schemeDef_223 k v, ⊤) →+* MvPolynomial v k :=
  ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).hom).hom.comp
    ((schemeMvpolyDef_3 k v).inv.appTop).hom

private theorem eq_of_scheme_lem_17 {X Y : Scheme.{u}} (e : X ≅ Y) (s : Γ(Y, ⊤)) :
    e.inv.appTop (e.hom.appTop s) = s := by
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, e.inv_hom_id]
  simp

private theorem eq_of_scheme_lem_312 {X Y : Scheme.{u}} (e : X ≅ Y) (s : Γ(X, ⊤)) :
    e.hom.appTop (e.inv.appTop s) = s := by
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, e.hom_inv_id]
  simp

private theorem scheme_mvpoly_lem_10 (k : Type u) [Field k] (v : Type u)
    (p : MvPolynomial v k) :
    schemeMvpolyRingHomDef_5 k v p =
      (schemeMvpolyDef_3 k v).hom.appTop
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).inv p) := rfl

private theorem scheme_mvpoly_lem_25 (k : Type u) [Field k] (v : Type u)
    (s : Γ(schemeDef_223 k v, ⊤)) :
    schemeMvpolyRingHomDef k v s =
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).hom
        ((schemeMvpolyDef_3 k v).inv.appTop s) := rfl

theorem aux_lem_3074 (k : Type u) [Field k] (v : Type u) :
    Function.LeftInverse ⇑(schemeMvpolyRingHomDef k v) ⇑(schemeMvpolyRingHomDef_5 k v) := by
  intro p
  rw [scheme_mvpoly_lem_10, scheme_mvpoly_lem_25, eq_of_scheme_lem_17]
  simp

theorem aux_lem_11710 (k : Type u) [Field k] (v : Type u) :
    Function.RightInverse ⇑(schemeMvpolyRingHomDef k v) ⇑(schemeMvpolyRingHomDef_5 k v) := by
  intro s
  rw [scheme_mvpoly_lem_25, scheme_mvpoly_lem_10, Iso.hom_inv_id_apply,
    eq_of_scheme_lem_312]

def mvpolyRingHomDef_12 (k : Type u) [Field k] (v : Type u) :
    MvPolynomial v k ≃+* Γ(schemeDef_223 k v, ⊤) where
  toFun := schemeMvpolyRingHomDef_5 k v
  invFun := schemeMvpolyRingHomDef k v
  left_inv := aux_lem_3074 k v
  right_inv := aux_lem_11710 k v
  map_mul' := map_mul (schemeMvpolyRingHomDef_5 k v)
  map_add' := map_add (schemeMvpolyRingHomDef_5 k v)

theorem scheme_mvpoly_lem_26 (k : Type u) [Field k] (v : Type u) (p : MvPolynomial v k) :
    mvpolyRingHomDef_12 k v p =
      (schemeMvpolyDef_3 k v).hom.appTop
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).inv p) := rfl

theorem scheme_mvpoly_lem_28 (k : Type u) [Field k] (v : Type u)
    (s : Γ(schemeDef_223 k v, ⊤)) :
    (mvpolyRingHomDef_12 k v).symm s =
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).hom
        ((schemeMvpolyDef_3 k v).inv.appTop s) := rfl

private theorem scheme_mvpoly_lem_24 (k : Type u) [Field k] (v : Type u) (i : v) :
    (schemeMvpolyDef_3 k v).inv.appTop (AffineSpace.coord (Spec (CommRingCat.of k)) i) =
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).inv (MvPolynomial.X i) := by
  rw [AlgebraicGeometry.AffineSpace.SpecIso_inv_appTop_coord]

@[simp]
theorem scheme_mvpoly_eq_lem_10 (k : Type u) [Field k] (v : Type u) (i : v) :
    mvpolyRingHomDef_12 k v (MvPolynomial.X i) = AffineSpace.coord (Spec (CommRingCat.of k)) i := by
  rw [scheme_mvpoly_lem_26, ← scheme_mvpoly_lem_24 k v i, eq_of_scheme_lem_312]

@[simp]
theorem scheme_mvpoly_lem_14 (k : Type u) [Field k] (v : Type u) (i : v) :
    (mvpolyRingHomDef_12 k v).symm (AffineSpace.coord (Spec (CommRingCat.of k)) i) =
      MvPolynomial.X i := by
  rw [← scheme_mvpoly_eq_lem_10 k v i, RingEquiv.symm_apply_apply]

theorem scheme_mvpoly_lem_7 (k : Type u) [Field k] (v : Type u) (c : k) :
    mvpolyRingHomDef_12 k v (MvPolynomial.C c) =
      (schemeDef_189 k v).appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c) := by
  rw [scheme_mvpoly_lem_26]
  have h2 : (CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial v k)) ≫
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).inv =
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
        (Spec.map (CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial v k))).appTop :=
    Scheme.ΓSpecIso_inv_naturality _
  have key : (schemeMvpolyDef_3 k v).inv.appTop
      ((schemeDef_189 k v).appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)) =
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).inv (MvPolynomial.C c) := by
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop]
    simp
    rw [← CommRingCat.comp_apply, ← h2, CommRingCat.comp_apply]
    simp
  rw [← key, eq_of_scheme_lem_312]

theorem scheme_mvpoly_lem_21 (k : Type u) [Field k] (v : Type u) (p : MvPolynomial v k) :
    (schemeDef_223 k v).basicOpen (mvpolyRingHomDef_12 k v p) =
      (schemeMvpolyDef_3 k v).hom ⁻¹ᵁ
        (Spec (CommRingCat.of (MvPolynomial v k))).basicOpen
          ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial v k))).inv p) := by
  rw [scheme_mvpoly_lem_26, Scheme.preimage_basicOpen]
  rfl

theorem mvpoly_lem_254 (k : Type u) [Field k] (v : Type u)
    (p : MvPolynomial v k) :
    (schemeDef_223 k v).basicOpen (mvpolyRingHomDef_12 k v p) =
      (schemeMvpolyDef_3 k v).hom ⁻¹ᵁ
        (PrimeSpectrum.basicOpen p : Opens (PrimeSpectrum (MvPolynomial v k))) := by
  rw [scheme_mvpoly_lem_21, basicOpen_eq_of_affine]

end AuxNs6572

end
