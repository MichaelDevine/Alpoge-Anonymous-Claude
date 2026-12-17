import Mathlib
import Reductions.Derivation.DerivationKaehlerMvpoly2
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafKaehlerLe
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafCompact
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

private theorem eq_of_scheme_lem_498 {X₁ : Scheme.{u}} {R : CommRingCat.{u}}
    {A B C : (X₁.Opens)ᵒᵖ} (h : R ⟶ X₁.presheaf.obj A) (g₁ : A ⟶ B) (g₂ : B ⟶ C) (g₃ : A ⟶ C) :
    (h ≫ X₁.presheaf.map g₁) ≫ X₁.presheaf.map g₂ = h ≫ X₁.presheaf.map g₃ := by
  rw [Category.assoc, ← Functor.map_comp, Scheme.eq_of_scheme_lem_463 X₁ (g₁ ≫ g₂) g₃]

private theorem eq_of_scheme_lem_254 {X₁ Y₁ : Scheme.{u}} (f : X₁ ⟶ Y₁) (V : X₁.Opens)
    (hV : V ≤ f ⁻¹ᵁ (⊤ : Y₁.Opens)) :
    (V.ι ≫ f).appTop ≫ V.topIso.hom = f.appLE ⊤ V hV := by
  have hR : f.appLE ⊤ V hV = f.app ⊤ ≫ X₁.presheaf.map (homOfLE hV).op := rfl
  simp
  rw [hR]
  exact eq_of_scheme_lem_498 _ _ _ _

theorem eq_of_scheme_lem_57 {X Y : Scheme.{u}} (f : X ⟶ Y) (V : X.Opens)
    (hV : V ≤ f ⁻¹ᵁ (⊤ : Y.Opens)) :
    f.appLE ⊤ V hV ≫ V.topIso.inv = (V.ι ≫ f).appTop := by
  rw [← eq_of_scheme_lem_254 f V hV, Category.assoc, Iso.hom_inv_id, Category.comp_id]

def schemeMvpolyRingHomDef_2 (k : Type u) [Field k] (m : ℕ) :
    MvPolynomial (ULift.{u} (Fin m)) k →+* Γ(schemeDef_157 k m, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv ≫
      (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom.appTop).hom

variable {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
  {U : X.Opens} {m : ℕ}

def AuxNs4495.aux_sym_271 (c : AuxNs4495 p U m) (j : Fin m) : Γ(X, U) :=
  U.topIso.hom.hom
    (c.map.appTop.hom
      (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m))))

theorem AuxNs4495.aux_lem_19845 (c : AuxNs4495 p U m) (j : Fin m) :
    c.aux_sym_271 j =
      U.topIso.hom.hom
        (c.map.appTop.hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m)))) :=
  rfl

def AuxNs4495.ringHomDef_81 (c : AuxNs4495 p U m) :
    MvPolynomial (ULift.{u} (Fin m)) k →+* Γ(X, U) :=
  (U.topIso.hom.hom.comp c.map.appTop.hom).comp (schemeMvpolyRingHomDef_2 k m)

theorem AuxNs4495.aux_eq_lem_15414 (c : AuxNs4495 p U m) :
    c.ringHomDef_81 = (U.topIso.hom.hom.comp c.map.appTop.hom).comp (schemeMvpolyRingHomDef_2 k m) :=
  rfl

private theorem scheme_eq_lem_96 {A B : Scheme.{u}} (e : A ≅ B) (x : Γ(A, ⊤)) :
    (Scheme.Hom.appTop e.hom).hom ((Scheme.Hom.appTop e.inv).hom x) = x := by
  have h : Scheme.Hom.appTop e.inv ≫ Scheme.Hom.appTop e.hom = 𝟙 Γ(A, ⊤) := by
    rw [← Scheme.Hom.comp_appTop, e.hom_inv_id]
    simp
  have h2 := congrArg (fun f : Γ(A, ⊤) ⟶ Γ(A, ⊤) => CommRingCat.Hom.hom f x) h
  simpa using h2

private theorem scheme_mvpoly_eq_lem_3 (K : Type u) [Field K] (n : ℕ) (j : Fin n) :
    ((AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).inv.appTop).hom
        (AffineSpace.coord (Spec (CommRingCat.of K)) (ULift.up j : ULift.{u} (Fin n)))
      = ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv).hom
          (MvPolynomial.X (ULift.up j : ULift.{u} (Fin n))) := by
  exact AffineSpace.SpecIso_inv_appTop_coord (CommRingCat.of K) (ULift.up j)

private theorem scheme_mvpoly_eq_lem_8 (K : Type u) [Field K] (n : ℕ) (j : Fin n) :
    schemeMvpolyRingHomDef_2 K n (MvPolynomial.X (ULift.up j : ULift.{u} (Fin n)))
      = AffineSpace.coord (Spec (CommRingCat.of K)) (ULift.up j : ULift.{u} (Fin n)) := by
  simp only [schemeMvpolyRingHomDef_2, CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
  rw [← scheme_mvpoly_eq_lem_3 K n j]
  exact scheme_eq_lem_96 _ _

@[simp] theorem AuxNs4495.mvpoly_eq_lem_43 (c : AuxNs4495 p U m) (j : Fin m) :
    c.ringHomDef_81 (MvPolynomial.X (ULift.up j : ULift.{u} (Fin m))) = c.aux_sym_271 j := by
  rw [AuxNs4495.aux_eq_lem_15414, AuxNs4495.aux_lem_19845]
  simp only [RingHom.comp_apply, scheme_mvpoly_eq_lem_8]

private theorem scheme_mvpoly_lem_16 (K : Type u) [Field K] (n : ℕ) :
    (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).hom ≫
        Spec.map (CommRingCat.ofHom
          (MvPolynomial.C : K →+* MvPolynomial (ULift.{u} (Fin n)) K)) =
      schemeDef_107 K n := by
  have h : (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).inv ≫
      schemeDef_107 K n =
      Spec.map (CommRingCat.ofHom
        (MvPolynomial.C : K →+* MvPolynomial (ULift.{u} (Fin n)) K)) := by
    simp
  rw [← h, Iso.hom_inv_id_assoc]

theorem AuxNs4495.mvpoly_ring_hom_lem_17 (c : AuxNs4495 p U m) :
    c.ringHomDef_81.comp (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k) =
      schemeRingHomDef_31 k p U := by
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
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appLE ⊤ U (le_of_scheme_lem_19 k p U) := by
    rw [← Category.assoc, hC, Category.assoc,
      ← Category.assoc _ _ (c.map.appTop ≫ U.topIso.hom), ← Scheme.Hom.comp_appTop,
      scheme_mvpoly_lem_16 k m, ← Category.assoc _ _ U.topIso.hom,
      ← Scheme.Hom.comp_appTop, c.fld_2632, eq_of_scheme_lem_254 p U (le_of_scheme_lem_19 k p U)]
  have h := congrArg CommRingCat.Hom.hom key
  exact RingHom.ext fun x => DFunLike.congr_fun h x

theorem AuxNs4495.mvpoly_eq_lem_214 (c : AuxNs4495 p U m) (a : k) :
    c.ringHomDef_81 (MvPolynomial.C a) = schemeRingHomDef_31 k p U a :=
  DFunLike.congr_fun (AuxNs4495.mvpoly_ring_hom_lem_17 c) a

theorem AuxNs4495.aux_lem_1957 (c : AuxNs4495 p U m) (hU : IsAffineOpen U) :
    c.ringHomDef_81.Etale := by
  have h_step_32797 : IsAffine U.toScheme := hU
  have h_step_31211 : AlgebraicGeometry.Etale c.map := c.fld_2378
  have h_step_7581 : IsAffine (schemeDef_157 k m) := inferInstance
  have h_step_29826 : IsIso (Scheme.Hom.appTop
      (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom) :=
    inferInstanceAs (IsIso
      ((AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom.app ⊤))
  have h_step_18487 : RingHom.RespectsIso @RingHom.Etale := RingHom.Etale.respectsIso
  have aux_sym_5060 : RingHom.Etale (Scheme.Hom.appTop c.map).hom :=
    AlgebraicGeometry.HasRingHomProperty.iff_of_isAffine.mp c.fld_2378
  exact (h_step_18487.cancel_left_isIso
      ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv)
      (Scheme.Hom.appTop (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom ≫
        Scheme.Hom.appTop c.map ≫ U.topIso.hom)).mpr
    ((h_step_18487.cancel_left_isIso
        (Scheme.Hom.appTop (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom)
        (Scheme.Hom.appTop c.map ≫ U.topIso.hom)).mpr
      ((h_step_18487.cancel_right_isIso (Scheme.Hom.appTop c.map) U.topIso.hom).mpr aux_sym_5060))

@[reducible] def AuxNs4495.algebra (c : AuxNs4495 p U m) :
    Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) :=
  c.ringHomDef_81.toAlgebra

theorem AuxNs4495.mvpoly_alg_hom_eq_lem_12 (c : AuxNs4495 p U m) :
    @algebraMap (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) _ _ c.algebra = c.ringHomDef_81 :=
  rfl

theorem AuxNs4495.mvpoly_lem_101 (c : AuxNs4495 p U m) (hU : IsAffineOpen U) :
    @Algebra.Etale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) _ _ c.algebra := by
  have h : c.ringHomDef_81.Etale := AuxNs4495.aux_lem_1957 c hU
  exact h

theorem AuxNs4495.mvpoly_lem_263 (c : AuxNs4495 p U m) (hU : IsAffineOpen U) :
    @Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) _ _ c.algebra := by
  have h := AuxNs4495.mvpoly_lem_101 c hU
  exact h.1

theorem AuxNs4495.aux_lem_406 (c : AuxNs4495 p U m) :
    @IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U)
      (@Algebra.toSMul k (MvPolynomial (ULift.{u} (Fin m)) k) _ _ _)
      (@Algebra.toSMul (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) _ _ c.algebra)
      (@Algebra.toSMul k Γ(X, U) _ _ (schemeDef_172 k p U)) := by
  let h_step_9852 : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := c.algebra
  let h_step_49341 : Algebra k Γ(X, U) := schemeDef_172 k p U
  refine IsScalarTower.of_algebraMap_eq fun x => ?_
  exact (AuxNs4495.mvpoly_eq_lem_214 c x).symm

private theorem eq_of_scheme_ideal_lem_8 {X₁ : Scheme.{u}} (V : X₁.Opens)
    {J₁ J₂ : Ideal Γ(X₁, V)}
    (aux_sym_5952 : Ideal.map V.topIso.inv.hom J₁ = Ideal.map V.topIso.inv.hom J₂) : J₁ = J₂ := by
  have aux_sym_8526 : (V.topIso.hom.hom).comp (V.topIso.inv.hom) = RingHom.id _ := by
    ext x
    exact Iso.inv_hom_id_apply V.topIso x
  have key : ∀ J : Ideal Γ(X₁, V),
      Ideal.map V.topIso.hom.hom (Ideal.map V.topIso.inv.hom J) = J := by
    intro J
    rw [Ideal.map_map, aux_sym_8526, Ideal.map_id]
  rw [← key J₁, aux_sym_5952, key J₂]

private theorem eq_of_scheme_lem_140 {X₁ : Scheme.{u}} (V : X₁.Opens)
    (e : (⊤ : (V.toScheme).Opens) ≤ V.ι ⁻¹ᵁ V) :
    V.ι.appLE V ⊤ e = V.topIso.inv := by
  simp
  exact Scheme.eq_of_scheme_lem_463 X₁ _ _

theorem AuxNs4495.ideal_eq_of_sheaf_finset_lem (c : AuxNs4495 p U m) (hU : IsAffineOpen U)
    (I : X.IdealSheafData) (S : Finset (Fin m))
    (h : schemeSheafComapDef_13 I U = c.finsetDef_119 S) :
    I.ideal ⟨U, hU⟩ = Ideal.span (c.aux_sym_271 '' (S : Set (Fin m))) := by
  have h_step_32797 : IsAffine U.toScheme := hU
  have e : (⊤ : (U.toScheme).Opens) ≤ U.ι ⁻¹ᵁ U := by
    intro x _
    exact x.2
  have hL : (schemeSheafComapDef_13 I U).ideal ⟨⊤, isAffineOpen_top U.toScheme⟩
      = Ideal.map U.topIso.inv.hom (I.ideal ⟨U, hU⟩) := by
    rw [comap_eq_of_scheme_sheaf_lem_196, ← eq_of_scheme_lem_140 U e]
    exact Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 I U.ι ⟨U, hU⟩
      ⟨⊤, isAffineOpen_top U.toScheme⟩ e
  have hR : (c.finsetDef_119 S).ideal ⟨⊤, isAffineOpen_top U.toScheme⟩
      = Ideal.map U.topIso.inv.hom (Ideal.span (c.aux_sym_271 '' (S : Set (Fin m)))) := by
    rw [AuxNs4495.comap_eq_of_scheme_finset_lem_2, Scheme.IdealSheafData.comap_of_sheaf_lem_17,
      scheme_sheaf_of_finset_lem, AlgebraicGeometry.Scheme.IdealSheafData.eq_of_scheme_ideal_lem_7,
      Ideal.map_span, Ideal.map_span, ← Set.image_comp, ← Set.image_comp]
    refine congrArg Ideal.span (Set.image_congr fun j _ => ?_)
    exact (Iso.hom_inv_id_apply U.topIso _).symm
  have hfin : Ideal.map U.topIso.inv.hom (I.ideal ⟨U, hU⟩)
      = Ideal.map U.topIso.inv.hom (Ideal.span (c.aux_sym_271 '' (S : Set (Fin m)))) := by
    rw [← hL, ← hR, h]
  exact eq_of_scheme_ideal_lem_8 U hfin

theorem AuxNs4495.aux_eq_lem_10288 (c : AuxNs4495 p U m) (j : Fin m) :
    @AuxNs1605.aux_sym_271 k _ (ULift.{u} (Fin m)) Γ(X, U) _ c.algebra
      (ULift.up j : ULift.{u} (Fin m)) = c.aux_sym_271 j := by
  have h : c.ringHomDef_81 (MvPolynomial.X (ULift.up j : ULift.{u} (Fin m))) = c.aux_sym_271 j :=
    AuxNs4495.mvpoly_eq_lem_43 c j
  exact h

end AuxNs6572
