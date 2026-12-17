import Mathlib

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace AuxNs6572

variable {X Y : Scheme.{u}} {W : X.Opens} {V : Y.Opens} {n : Type u}

noncomputable def ringHomDef_153 (g : V.toScheme ⟶ AffineSpace n W.toScheme) :
    Γ(X, W) →+* Γ(Y, V) :=
  (W.topIso.inv ≫ (g ≫ (AffineSpace n W.toScheme ↘ W.toScheme)).appTop ≫ V.topIso.hom).hom

noncomputable def aux_sym_4956 (g : V.toScheme ⟶ AffineSpace n W.toScheme) (j : n) : Γ(Y, V) :=
  V.topIso.hom.hom (g.appTop.hom (AffineSpace.coord (S := W.toScheme) j))

noncomputable def mvpolyRingHomEvalDef_4 (h_step_14297 : IsAffineOpen W) (g : V.toScheme ⟶ AffineSpace n W.toScheme) :
    MvPolynomial n Γ(X, W) →+* Γ(Y, V) :=
  MvPolynomial.eval₂Hom (ringHomDef_153 g) (aux_sym_4956 g)

theorem mvpoly_eq_lem_240 (hW : IsAffineOpen W) (g : V.toScheme ⟶ AffineSpace n W.toScheme) (j : n) :
    mvpolyRingHomEvalDef_4 hW g (MvPolynomial.X j) = aux_sym_4956 g j := by
  simp [mvpolyRingHomEvalDef_4]

private theorem eq_of_scheme_lem_128 {X' Y' : Scheme.{u}} (h : Y' ⟶ X') (W' : X'.Opens)
    (V' : Y'.Opens) (e : V' ≤ h ⁻¹ᵁ W') :
    (h.resLE W' V' e).appTop = W'.topIso.hom ≫ h.appLE W' V' e ≫ V'.topIso.inv := by
  simp

private theorem eq_of_scheme_lem_517 {X' Y' : Scheme.{u}} (h : Y' ⟶ X') (W' : X'.Opens) (V' : Y'.Opens)
    (e : V' ≤ h ⁻¹ᵁ W') :
    W'.topIso.inv ≫ (h.resLE W' V' e).appTop ≫ V'.topIso.hom = h.appLE W' V' e := by
  rw [eq_of_scheme_lem_128]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

theorem mvpoly_ring_hom_lem_10 (hW : IsAffineOpen W) (h : Y ⟶ X) (e : V ≤ h ⁻¹ᵁ W)
    (g : V.toScheme ⟶ AffineSpace n W.toScheme)
    (hg : g ≫ (AffineSpace n W.toScheme ↘ W.toScheme) = h.resLE W V e) :
    (mvpolyRingHomEvalDef_4 hW g).comp (MvPolynomial.C : Γ(X, W) →+* MvPolynomial n Γ(X, W)) =
      (h.appLE W V e).hom := by
  have key : ringHomDef_153 g = (h.appLE W V e).hom := by
    simp only [ringHomDef_153, hg, eq_of_scheme_lem_517]
  refine RingHom.ext fun a => ?_
  have h1 : mvpolyRingHomEvalDef_4 hW g (MvPolynomial.C a) = ringHomDef_153 g a := by simp [mvpolyRingHomEvalDef_4]
  rw [RingHom.comp_apply, h1, key]

theorem mvpoly_eq_lem_180 (hW : IsAffineOpen W) (h : Y ⟶ X) (e : V ≤ h ⁻¹ᵁ W)
    (g : V.toScheme ⟶ AffineSpace n W.toScheme)
    (hg : g ≫ (AffineSpace n W.toScheme ↘ W.toScheme) = h.resLE W V e) (a : Γ(X, W)) :
    mvpolyRingHomEvalDef_4 hW g (MvPolynomial.C a) = (h.appLE W V e).hom a :=
  RingHom.congr_fun (mvpoly_ring_hom_lem_10 hW h e g hg) a

@[reducible]
noncomputable def mvpolyDef_322 (hW : IsAffineOpen W)
    (g : V.toScheme ⟶ AffineSpace n W.toScheme) :
    Algebra (MvPolynomial n Γ(X, W)) Γ(Y, V) :=
  (mvpolyRingHomEvalDef_4 hW g).toAlgebra

theorem aux_lem_15970 (hW : IsAffineOpen W) (h : Y ⟶ X) (e : V ≤ h ⁻¹ᵁ W)
    (g : V.toScheme ⟶ AffineSpace n W.toScheme)
    (hg : g ≫ (AffineSpace n W.toScheme ↘ W.toScheme) = h.resLE W V e) :
    letI : Algebra Γ(X, W) Γ(Y, V) := (h.appLE W V e).hom.toAlgebra
    letI : Algebra (MvPolynomial n Γ(X, W)) Γ(Y, V) := mvpolyDef_322 hW g
    IsScalarTower Γ(X, W) (MvPolynomial n Γ(X, W)) Γ(Y, V) := by
  let : Algebra Γ(X, W) Γ(Y, V) := (h.appLE W V e).hom.toAlgebra
  let : Algebra (MvPolynomial n Γ(X, W)) Γ(Y, V) := mvpolyDef_322 hW g
  refine IsScalarTower.of_algebraMap_eq fun a => ?_
  show (h.appLE W V e).hom a = mvpolyRingHomEvalDef_4 hW g (algebraMap Γ(X, W) (MvPolynomial n Γ(X, W)) a)
  rw [MvPolynomial.algebraMap_eq, mvpoly_eq_lem_180 hW h e g hg]

private theorem of_ring_hom_lem_219 {R S : Type u} [CommRing R] [CommRing S] {f f' : R →+* S}
    (h : f = f') (hf : @Algebra.Etale R S _ _ f.toAlgebra) :
    @Algebra.Etale R S _ _ f'.toAlgebra := by
  subst h
  exact hf

private theorem of_ring_hom_lem_66 {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (h : RingHom.Etale f) : @Algebra.Etale R S _ _ f.toAlgebra := h

private theorem ring_hom_lem_6 {R R' S S' : Type u} [CommRing R] [CommRing R']
    [CommRing S] [CommRing S'] (aux_sym_3783 : R' ≃+* R) (f : R →+* S) (aux_sym_5370 : S ≃+* S')
    (hf : @Algebra.Etale R S _ _ f.toAlgebra) :
    @Algebra.Etale R' S' _ _ (((aux_sym_5370 : S →+* S').comp (f.comp (aux_sym_3783 : R' →+* R))).toAlgebra) := by
  let : Algebra R S := f.toAlgebra
  have : Algebra.Etale R S := hf
  let : Algebra R' R := (aux_sym_3783 : R' →+* R).toAlgebra
  let : Algebra R S' := ((aux_sym_5370 : S →+* S').comp f).toAlgebra
  let : Algebra R' S' := ((aux_sym_5370 : S →+* S').comp (f.comp (aux_sym_3783 : R' →+* R))).toAlgebra
  have : IsScalarTower R' R S' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.Etale R' R' := inferInstance
  have : Algebra.Etale R' R :=
    Algebra.Etale.of_equiv (R := R') (A := R') (AlgEquiv.ofRingEquiv (f := aux_sym_3783) fun _ => rfl)
  have : Algebra.Etale R S' :=
    Algebra.Etale.of_equiv (R := R) (A := S) (AlgEquiv.ofRingEquiv (f := aux_sym_5370) fun _ => rfl)
  exact Algebra.Etale.comp R' R S'

private theorem eq_of_scheme_lem_387 {A B C : Scheme.{u}} (f : A ⟶ B) (k : B ⟶ C) (z : Γ(C, ⊤)) :
    (f ≫ k).appTop.hom z = f.appTop.hom (k.appTop.hom z) :=
  congrArg (fun m : Γ(C, ⊤) ⟶ Γ(A, ⊤) => CommRingCat.Hom.hom m z) (Scheme.Hom.comp_appTop f k)

private theorem scheme_lem_103 {R S : CommRingCat.{u}} (u : R ⟶ S) (a : R) :
    (Spec.map u).appTop.hom ((Scheme.ΓSpecIso R).inv.hom a) =
      (Scheme.ΓSpecIso S).inv.hom (u.hom a) :=
  (congrArg (fun m : R ⟶ Γ(Spec S, ⊤) => CommRingCat.Hom.hom m a)
    (Scheme.ΓSpecIso_inv_naturality u)).symm

private theorem scheme_eq_lem_68 (Z : Scheme.{u}) [IsAffine Z] (a : Γ(Z, ⊤)) :
    Z.isoSpec.hom.appTop.hom ((Scheme.ΓSpecIso Γ(Z, ⊤)).inv.hom a) = a := by
  rw [Scheme.isoSpec_hom, Scheme.toSpecΓ_appTop]
  exact congrArg (fun m : Γ(Z, ⊤) ⟶ Γ(Z, ⊤) => CommRingCat.Hom.hom m a)
    (Scheme.ΓSpecIso Γ(Z, ⊤)).inv_hom_id

private noncomputable def schemeDef_73 {X' : Scheme.{u}} {W' : X'.Opens} (hW : IsAffineOpen W') :
    W'.toScheme ≅ Spec Γ(X', W') :=
  haveI : IsAffine W'.toScheme := hW
  W'.toScheme.isoSpec ≪≫ Scheme.Spec.mapIso W'.topIso.symm.op

private theorem scheme_lem_70 {X' : Scheme.{u}} {W' : X'.Opens}
    (hW : IsAffineOpen W') (a : Γ(X', W')) :
    (schemeDef_73 hW).hom.appTop.hom ((Scheme.ΓSpecIso Γ(X', W')).inv.hom a) =
      W'.topIso.inv.hom a := by
  have : IsAffine W'.toScheme := hW
  show (W'.toScheme.isoSpec.hom ≫ Spec.map W'.topIso.symm.hom).appTop.hom
      ((Scheme.ΓSpecIso Γ(X', W')).inv.hom a) = W'.topIso.inv.hom a
  rw [eq_of_scheme_lem_387, scheme_lem_103, scheme_eq_lem_68]
  rfl

private noncomputable def schemeMvpolyDef {X' : Scheme.{u}} {W' : X'.Opens} (hW : IsAffineOpen W')
    (m : Type u) :
    AffineSpace m W'.toScheme ≅ Spec (CommRingCat.of (MvPolynomial m Γ(X', W'))) :=
  (AffineSpace.functor.obj (Opposite.op m)).mapIso (schemeDef_73 hW) ≪≫
    AffineSpace.SpecIso m Γ(X', W')

private theorem scheme_mvpoly_lem_23 {X' : Scheme.{u}} {W' : X'.Opens} (hW : IsAffineOpen W')
    (m : Type u) (j : m) :
    (schemeMvpolyDef hW m).hom.appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial m Γ(X', W')))).inv.hom
          (MvPolynomial.X j)) =
      AffineSpace.coord W'.toScheme j := by
  have key : (AffineSpace.SpecIso m Γ(X', W')).hom.appTop.hom
      ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial m Γ(X', W')))).inv.hom
        (MvPolynomial.X j)) = AffineSpace.coord (Spec Γ(X', W')) j := by
    rw [← AffineSpace.SpecIso_inv_appTop_coord, ← eq_of_scheme_lem_387, Iso.hom_inv_id]
    simp
  show ((AffineSpace.map m (schemeDef_73 hW).hom) ≫
      (AffineSpace.SpecIso m Γ(X', W')).hom).appTop.hom
      ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial m Γ(X', W')))).inv.hom
        (MvPolynomial.X j)) = AffineSpace.coord W'.toScheme j
  rw [eq_of_scheme_lem_387, key, AffineSpace.map_appTop_coord]

private theorem scheme_mvpoly_lem_6 {X' : Scheme.{u}} {W' : X'.Opens} (hW : IsAffineOpen W')
    (m : Type u) (a : Γ(X', W')) :
    (schemeMvpolyDef hW m).hom.appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial m Γ(X', W')))).inv.hom
          (MvPolynomial.C a)) =
      (AffineSpace m W'.toScheme ↘ W'.toScheme).appTop.hom (W'.topIso.inv.hom a) := by
  have h1 : (Spec.map (CommRingCat.ofHom
        (MvPolynomial.C : Γ(X', W') →+* MvPolynomial m Γ(X', W')))).appTop.hom
        ((Scheme.ΓSpecIso Γ(X', W')).inv.hom a) =
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial m Γ(X', W')))).inv.hom
        (MvPolynomial.C a) :=
    scheme_lem_103 _ a
  have key : (AffineSpace.SpecIso m Γ(X', W')).hom.appTop.hom
      ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial m Γ(X', W')))).inv.hom
        (MvPolynomial.C a)) =
      (AffineSpace m (Spec Γ(X', W')) ↘ Spec Γ(X', W')).appTop.hom
        ((Scheme.ΓSpecIso Γ(X', W')).inv.hom a) := by
    rw [← h1, ← eq_of_scheme_lem_387, ← AffineSpace.SpecIso_inv_over, ← Category.assoc,
      Iso.hom_inv_id, Category.id_comp]
  show ((AffineSpace.map m (schemeDef_73 hW).hom) ≫
      (AffineSpace.SpecIso m Γ(X', W')).hom).appTop.hom
      ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial m Γ(X', W')))).inv.hom
        (MvPolynomial.C a)) =
      (AffineSpace m W'.toScheme ↘ W'.toScheme).appTop.hom (W'.topIso.inv.hom a)
  rw [eq_of_scheme_lem_387, key, ← eq_of_scheme_lem_387, AffineSpace.map_over, eq_of_scheme_lem_387,
    scheme_lem_70]

theorem mvpoly_lem_112 (hW : IsAffineOpen W) (hV : IsAffineOpen V)
    (g : V.toScheme ⟶ AffineSpace n W.toScheme) [Etale g] :
    letI : Algebra (MvPolynomial n Γ(X, W)) Γ(Y, V) := mvpolyDef_322 hW g
    Algebra.Etale (MvPolynomial n Γ(X, W)) Γ(Y, V) := by
  let : Algebra (MvPolynomial n Γ(X, W)) Γ(Y, V) := mvpolyDef_322 hW g
  have : IsAffine V.toScheme := hV
  have : IsAffine W.toScheme := hW
  have h_step_31211 : Etale (g ≫ (schemeMvpolyDef hW n).hom) := inferInstance
  have hr : RingHom.Etale (g ≫ (schemeMvpolyDef hW n).hom).appTop.hom :=
    (HasRingHomProperty.iff_of_isAffine (P := @Etale)).mp h_step_31211
  have hAlg := of_ring_hom_lem_66 _ hr
  have h2 := ring_hom_lem_6
    (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial n Γ(X, W)))).symm.commRingCatIsoToRingEquiv
    (g ≫ (schemeMvpolyDef hW n).hom).appTop.hom V.topIso.commRingCatIsoToRingEquiv hAlg
  refine of_ring_hom_lem_219 ?_ h2
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun j => ?_)
  · have hC : mvpolyRingHomEvalDef_4 hW g (MvPolynomial.C a) = ringHomDef_153 g a := by simp [mvpolyRingHomEvalDef_4]
    show V.topIso.hom.hom ((g ≫ (schemeMvpolyDef hW n).hom).appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial n Γ(X, W)))).inv.hom
          (MvPolynomial.C a))) = mvpolyRingHomEvalDef_4 hW g (MvPolynomial.C a)
    rw [eq_of_scheme_lem_387, scheme_mvpoly_lem_6, ← eq_of_scheme_lem_387, hC]
    rfl
  · show V.topIso.hom.hom ((g ≫ (schemeMvpolyDef hW n).hom).appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial n Γ(X, W)))).inv.hom
          (MvPolynomial.X j))) = mvpolyRingHomEvalDef_4 hW g (MvPolynomial.X j)
    rw [eq_of_scheme_lem_387, scheme_mvpoly_lem_23]
    simp [mvpolyRingHomEvalDef_4, aux_sym_4956]

theorem mvpoly_lem_299 (hW : IsAffineOpen W) (hV : IsAffineOpen V)
    (g : V.toScheme ⟶ AffineSpace n W.toScheme) [Etale g] :
    letI : Algebra (MvPolynomial n Γ(X, W)) Γ(Y, V) := mvpolyDef_322 hW g
    Algebra.FormallyEtale (MvPolynomial n Γ(X, W)) Γ(Y, V) := by
  let : Algebra (MvPolynomial n Γ(X, W)) Γ(Y, V) := mvpolyDef_322 hW g
  have : Algebra.Etale (MvPolynomial n Γ(X, W)) Γ(Y, V) := mvpoly_lem_112 hW hV g
  infer_instance

end AuxNs6572
