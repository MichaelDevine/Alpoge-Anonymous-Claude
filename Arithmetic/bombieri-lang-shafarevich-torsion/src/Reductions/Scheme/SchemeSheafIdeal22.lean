import Mathlib
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafMvpoly5
import Reductions.Scheme.SchemeSheafMvpolyEq10
import Reductions.Scheme.SchemeSheafDerivation
import Reductions.Derivation.DerivationKaehlerMvpoly2
import Reductions.Scheme.SchemeMvpolyMatrixEq
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafMvpolyEq6
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafCompact
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace AuxNs6572

section AuxNs1889

variable {k K : Type u} [Field k] [Field K] {φ : CommRingCat.of k ⟶ CommRingCat.of K}
  {X Y : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of K)}
  {f : Y ⟶ X}

theorem of_scheme_lem_398 (hsq : IsPullback q f (Spec.map φ) p) :
    AlgebraicGeometry.IsAffineHom f := by
  have hφ : AlgebraicGeometry.IsAffineHom (Spec.map φ) := inferInstance
  exact MorphismProperty.of_isPullback (P := @AlgebraicGeometry.IsAffineHom) hsq hφ

theorem of_scheme_lem_382 [AlgebraicGeometry.Smooth p]
    (hsq : IsPullback q f (Spec.map φ) p) :
    AlgebraicGeometry.Smooth q := by
  have hp : AlgebraicGeometry.Smooth p := inferInstance
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @AlgebraicGeometry.Smooth)
    hsq.flip hp

def auxDef_7720 (g : Y ⟶ X) {U : X.Opens} {m : ℕ} (c : AuxNs4495 p U m) :
    ULift.{u} (Fin m) → Γ(↑(g ⁻¹ᵁ U), ⊤) :=
  fun i => (g ⁻¹ᵁ U).topIso.inv.hom ((g.appLE U (g ⁻¹ᵁ U) le_rfl).hom (c.aux_sym_271 i.down))

theorem aux_lem_16668 (g : Y ⟶ X) {U : X.Opens} {m : ℕ} (c : AuxNs4495 p U m)
    (i : ULift.{u} (Fin m)) :
    auxDef_7720 g c i =
      (g ⁻¹ᵁ U).topIso.inv.hom ((g.appLE U (g ⁻¹ᵁ U) le_rfl).hom (c.aux_sym_271 i.down)) :=
  rfl

private theorem eq_of_scheme_lem_282 {Z : Scheme.{u}} {A : (Z.Opens)ᵒᵖ} (g : A ⟶ A) :
    Z.presheaf.map g = 𝟙 _ := by
  obtain rfl : g = 𝟙 A := Subsingleton.elim g (𝟙 A)
  exact Z.presheaf.map_id A

private theorem eq_of_scheme_lem_317 {Z W : Scheme.{u}} (g : Z ⟶ W)
    (e : (⊤ : Z.Opens) ≤ g ⁻¹ᵁ ⊤) : g.appLE ⊤ ⊤ e = g.appTop := by
  have h1 : Z.presheaf.map (homOfLE e).op = 𝟙 Γ(Z, ⊤) := eq_of_scheme_lem_282 _
  calc g.appLE ⊤ ⊤ e = g.app ⊤ ≫ Z.presheaf.map (homOfLE e).op := rfl
    _ = g.appTop := by rw [h1]; exact Category.comp_id _

private theorem eq_of_scheme_lem_391 {Z : Scheme.{u}} (A : Z.Opens)
    (e : (⊤ : A.toScheme.Opens) ≤ A.ι ⁻¹ᵁ A) : A.ι.appLE A ⊤ e = A.topIso.inv := by
  simp
  exact AlgebraicGeometry.Scheme.eq_of_scheme_lem_463 _ _ _

private theorem eq_of_scheme_lem_451 {X₁ X₂ X₃ : Scheme.{u}} (a : X₁ ⟶ X₂) (b : X₂ ⟶ X₃)
    {A : X₃.Opens} {B : X₂.Opens} {C : X₁.Opens} (e₁ : B ≤ b ⁻¹ᵁ A) (e₂ : C ≤ a ⁻¹ᵁ B)
    (e₃ : C ≤ (a ≫ b) ⁻¹ᵁ A) :
    b.appLE A B e₁ ≫ a.appLE B C e₂ = (a ≫ b).appLE A C e₃ := by
  rw [Scheme.Hom.appLE_comp_appLE]

private theorem eq_of_scheme_lem_304 {Z W : Scheme.{u}} (g : Z ⟶ W) {A : W.Opens}
    {B : Z.Opens} (e : B ≤ g ⁻¹ᵁ A) (r : B.toScheme ⟶ A.toScheme) (hr : r ≫ A.ι = B.ι ≫ g)
    (x : Γ(W, A)) :
    r.appTop.hom (A.topIso.inv.hom x) = B.topIso.inv.hom ((g.appLE A B e).hom x) := by
  have eA : (⊤ : A.toScheme.Opens) ≤ A.ι ⁻¹ᵁ A := by intro z _; exact z.2
  have eB : (⊤ : B.toScheme.Opens) ≤ B.ι ⁻¹ᵁ B := by intro z _; exact z.2
  have h_step_20026 : (⊤ : B.toScheme.Opens) ≤ r ⁻¹ᵁ (⊤ : A.toScheme.Opens) := by simp
  have aux_sym_755 : (⊤ : B.toScheme.Opens) ≤ (B.ι ≫ g) ⁻¹ᵁ A := by intro z _; exact e z.2
  have aux_sym_7858 : (⊤ : B.toScheme.Opens) ≤ (r ≫ A.ι) ⁻¹ᵁ A := by rw [hr]; exact aux_sym_755
  have hgen : ∀ m₁ m₂ : B.toScheme ⟶ W, m₁ = m₂ →
      ∀ (k₁ : (⊤ : B.toScheme.Opens) ≤ m₁ ⁻¹ᵁ A) (k₂ : (⊤ : B.toScheme.Opens) ≤ m₂ ⁻¹ᵁ A),
        m₁.appLE A ⊤ k₁ = m₂.appLE A ⊤ k₂ := by
    rintro m₁ m₂ rfl _ _
    rfl
  have key : A.topIso.inv ≫ r.appTop = g.appLE A B e ≫ B.topIso.inv := by
    rw [← eq_of_scheme_lem_391 A eA, ← eq_of_scheme_lem_391 B eB,
      ← eq_of_scheme_lem_317 r h_step_20026, eq_of_scheme_lem_451 r A.ι eA h_step_20026 aux_sym_7858,
      eq_of_scheme_lem_451 B.ι g e eB aux_sym_755]
    exact hgen _ _ hr aux_sym_7858 aux_sym_755
  have h2 := congrArg (fun ψ : Γ(W, A) ⟶ Γ(B.toScheme, ⊤) => ψ.hom x) key
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2
  exact h2

theorem of_scheme_lem_317 (hsq : IsPullback q f (Spec.map φ) p)
    {U : X.Opens} {m : ℕ} (c : AuxNs4495 p U m) :
    AlgebraicGeometry.Etale
      (AffineSpace.homOfVector ((f ⁻¹ᵁ U).ι ≫ q) (auxDef_7720 f c)) := by
  have h_step_41883 : (f ∣_ U) ≫ U.ι = (f ⁻¹ᵁ U).ι ≫ f := morphismRestrict_ι f U
  have aux_sym_10582 : IsPullback (f ∣_ U) (f ⁻¹ᵁ U).ι U.ι f := isPullback_morphismRestrict f U
  have h_step_26451 : IsPullback ((f ⁻¹ᵁ U).ι ≫ q) (f ∣_ U) (Spec.map φ) (U.ι ≫ p) :=
    aux_sym_10582.flip.paste_horiz hsq
  have aux_sym_3171 : AffineSpace.homOfVector ((f ⁻¹ᵁ U).ι ≫ q) (auxDef_7720 f c)
      ≫ schemeDef_107 K m = (f ⁻¹ᵁ U).ι ≫ q := AffineSpace.homOfVector_over _ _
  have hmo : AffineSpace.map (ULift.{u} (Fin m)) (Spec.map φ) ≫ schemeDef_107 k m
      = schemeDef_107 K m ≫ Spec.map φ := by simp
  have aux_sym_3793 : IsPullback (schemeDef_107 K m)
      (AffineSpace.map (ULift.{u} (Fin m)) (Spec.map φ)) (Spec.map φ) (schemeDef_107 k m) :=
    (AffineSpace.isPullback_map (n := ULift.{u} (Fin m)) (Spec.map φ)).flip
  have hL2 : (AffineSpace.homOfVector ((f ⁻¹ᵁ U).ι ≫ q) (auxDef_7720 f c)
        ≫ AffineSpace.map (ULift.{u} (Fin m)) (Spec.map φ)) ≫ schemeDef_107 k m
      = (f ⁻¹ᵁ U).ι ≫ q ≫ Spec.map φ := by
    rw [Category.assoc, hmo, ← Category.assoc, aux_sym_3171, Category.assoc]
  have h_step_2433 : ((f ∣_ U) ≫ c.map) ≫ schemeDef_107 k m = (f ⁻¹ᵁ U).ι ≫ f ≫ p := by
    rw [Category.assoc, c.fld_2632, ← Category.assoc, h_step_41883, Category.assoc]
  have h_step_22939 : AffineSpace.homOfVector ((f ⁻¹ᵁ U).ι ≫ q) (auxDef_7720 f c)
      ≫ AffineSpace.map (ULift.{u} (Fin m)) (Spec.map φ) = (f ∣_ U) ≫ c.map := by
    refine AffineSpace.hom_ext ?_ ?_
    · refine hL2.trans ?_
      rw [hsq.w]
      exact h_step_2433.symm
    · intro i
      have aux_sym_2239 : (AffineSpace.map (ULift.{u} (Fin m)) (Spec.map φ)).appTop.hom
            (AffineSpace.coord (Spec (CommRingCat.of k)) i)
          = AffineSpace.coord (Spec (CommRingCat.of K)) i := by simp
      have h_step_29782 : (AffineSpace.homOfVector ((f ⁻¹ᵁ U).ι ≫ q)
            (auxDef_7720 f c)).appTop.hom
              (AffineSpace.coord (Spec (CommRingCat.of K)) i)
          = auxDef_7720 f c i :=
        AffineSpace.homOfVector_appTop_coord _ _ i
      have hc : c.map.appTop.hom (AffineSpace.coord (Spec (CommRingCat.of k)) i)
          = U.topIso.inv.hom (c.aux_sym_271 i.down) := by
        rw [AuxNs4495.aux_lem_19845]
        exact (CommRingCat.inv_hom_apply ..).symm
      simp only [AlgebraicGeometry.Scheme.Hom.comp_appTop, CommRingCat.hom_comp,
        RingHom.comp_apply]
      rw [aux_sym_2239, h_step_29782, hc, aux_lem_16668]
      exact (eq_of_scheme_lem_304 (A := U) (B := f ⁻¹ᵁ U) f le_rfl (f ∣_ U) h_step_41883
        (c.aux_sym_271 i.down)).symm
  have h_step_23766 : IsPullback
      (AffineSpace.homOfVector ((f ⁻¹ᵁ U).ι ≫ q) (auxDef_7720 f c)
        ≫ schemeDef_107 K m) (f ∣_ U) (Spec.map φ) (c.map ≫ schemeDef_107 k m) := by
    rw [aux_sym_3171, c.fld_2632]
    exact h_step_26451
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Etale) (h_step_23766.of_right h_step_22939 aux_sym_3793).flip c.fld_2378

def AuxNs4495.schemeDef_194 {U : X.Opens} {m : ℕ} (c : AuxNs4495 p U m)
    (hsq : IsPullback q f (Spec.map φ) p) : AuxNs4495 q (f ⁻¹ᵁ U) m :=
  AuxNs4495.auxDef_6349 q (f ⁻¹ᵁ U) (auxDef_7720 f c)
    (of_scheme_lem_317 hsq c)

theorem AuxNs4495.of_scheme_lem_275 {U : X.Opens} {m : ℕ} (c : AuxNs4495 p U m)
    (hsq : IsPullback q f (Spec.map φ) p) :
    (c.schemeDef_194 hsq).map =
      AffineSpace.homOfVector ((f ⁻¹ᵁ U).ι ≫ q) (auxDef_7720 f c) :=
  AuxNs4495.eq_of_scheme_lem_270 q (f ⁻¹ᵁ U) (auxDef_7720 f c)
    (of_scheme_lem_317 hsq c)

private theorem eq_of_scheme_lem_301 {A B : Scheme.{u}} (g : B ⟶ A) {U : A.Opens}
    {V : B.Opens} (hgU : V ≤ g ⁻¹ᵁ U) :
    U.topIso.inv ≫ (g.resLE U V hgU).appTop = g.appLE U V hgU ≫ V.topIso.inv := by
  rw [Scheme.Hom.appTop, Scheme.Hom.resLE_app_top, Iso.inv_hom_id_assoc]

private theorem eq_of_scheme_lem_116 {A B : Scheme.{u}} (g : B ⟶ A) {U : A.Opens}
    {V : B.Opens} (hgU : V ≤ g ⁻¹ᵁ U) (x : Γ(A, U)) :
    (g.resLE U V hgU).appTop.hom (U.topIso.inv.hom x)
      = V.topIso.inv.hom ((g.appLE U V hgU).hom x) := by
  have h := congrArg (fun u : Γ(A, U) ⟶ Γ(V.toScheme, ⊤) => CommRingCat.Hom.hom u x)
    (eq_of_scheme_lem_301 g hgU)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
  exact h

theorem AuxNs4495.scheme_lem_59 {U : X.Opens} {m : ℕ} (c : AuxNs4495 p U m)
    (hsq : IsPullback q f (Spec.map φ) p) :
    (c.schemeDef_194 hsq).map ≫ AffineSpace.map (ULift.{u} (Fin m)) (Spec.map φ) =
      f.resLE U (f ⁻¹ᵁ U) le_rfl ≫ c.map := by
  rw [AuxNs4495.of_scheme_lem_275 c hsq]
  apply AffineSpace.hom_ext
  · simp [hsq.w, AuxNs4495.fld_2632]
  · intro i
    have hc : c.map.appTop.hom (AffineSpace.coord (Spec (CommRingCat.of k)) i)
        = U.topIso.inv.hom (c.aux_sym_271 i.down) := by
      rw [AuxNs4495.aux_lem_19845]
      exact (CommRingCat.inv_hom_apply ..).symm
    have hL : (AffineSpace.homOfVector ((f ⁻¹ᵁ U).ι ≫ q) (auxDef_7720 f c) ≫
          AffineSpace.map (ULift.{u} (Fin m)) (Spec.map φ)).appTop.hom
            (AffineSpace.coord (Spec (CommRingCat.of k)) i)
        = auxDef_7720 f c i := by
      rw [AlgebraicGeometry.Scheme.Hom.comp_appTop]
      simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
      rw [AffineSpace.map_appTop_coord]
      exact AffineSpace.homOfVector_appTop_coord _ _ _
    have hR : (f.resLE U (f ⁻¹ᵁ U) le_rfl ≫ c.map).appTop.hom
            (AffineSpace.coord (Spec (CommRingCat.of k)) i)
        = auxDef_7720 f c i := by
      rw [AlgebraicGeometry.Scheme.Hom.comp_appTop]
      simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
      rw [hc, aux_lem_16668]
      exact eq_of_scheme_lem_116 f le_rfl (c.aux_sym_271 i.down)
    exact hL.trans hR.symm

@[simp] theorem AuxNs4495.eq_of_scheme_lem_446 {U : X.Opens} {m : ℕ} (c : AuxNs4495 p U m)
    (hsq : IsPullback q f (Spec.map φ) p) (j : Fin m) :
    (c.schemeDef_194 hsq).aux_sym_271 j = (f.appLE U (f ⁻¹ᵁ U) le_rfl).hom (c.aux_sym_271 j) := by
  have h1 := AffineSpace.homOfVector_appTop_coord ((f ⁻¹ᵁ U).ι ≫ q) (auxDef_7720 f c)
    (ULift.up j : ULift.{u} (Fin m))
  rw [AuxNs4495.aux_lem_19845, AuxNs4495.of_scheme_lem_275, h1,
    aux_lem_16668 f c (ULift.up j : ULift.{u} (Fin m))]
  exact CommRingCat.hom_inv_apply ..

private theorem eq_of_scheme_lem_330 {Z : Scheme.{u}} {A B C D : (Z.Opens)ᵒᵖ}
    (g₁ : A ⟶ B) (g₂ : B ⟶ C) (g₃ : A ⟶ D) (g₄ : D ⟶ C) (x : Z.presheaf.obj A) :
    (Z.presheaf.map g₂).hom ((Z.presheaf.map g₁).hom x)
      = (Z.presheaf.map g₄).hom ((Z.presheaf.map g₃).hom x) := by
  have h1 : (Z.presheaf.map g₂).hom ((Z.presheaf.map g₁).hom x)
      = (Z.presheaf.map (g₁ ≫ g₂)).hom x := by
    rw [Functor.map_comp]; rfl
  have h2 : (Z.presheaf.map g₄).hom ((Z.presheaf.map g₃).hom x)
      = (Z.presheaf.map (g₃ ≫ g₄)).hom x := by
    rw [Functor.map_comp]; rfl
  rw [h1, h2, AlgebraicGeometry.Scheme.eq_of_scheme_lem_463 Z (g₁ ≫ g₂) (g₃ ≫ g₄)]

private theorem eq_of_scheme_lem_395 {Z W : Scheme.{u}} (g : Z ⟶ W) (A : W.Opens)
    (B C : Z.Opens) (e : B ≤ g ⁻¹ᵁ A) (hCB : C ≤ B) (hCA : C ≤ g ⁻¹ᵁ A) :
    g.appLE A C hCA = g.appLE A B e ≫ Z.presheaf.map (homOfLE hCB).op := by
  have hL : g.appLE A C hCA = g.app A ≫ Z.presheaf.map (homOfLE hCA).op := rfl
  have hR : g.appLE A B e = g.app A ≫ Z.presheaf.map (homOfLE e).op := rfl
  have aux_sym_5060 : Z.presheaf.map ((homOfLE e).op ≫ (homOfLE hCB).op)
      = Z.presheaf.map (homOfLE hCA).op :=
    AlgebraicGeometry.Scheme.eq_of_scheme_lem_463 _ _ _
  rw [hL, hR, Category.assoc, ← Functor.map_comp, aux_sym_5060]

theorem le_of_scheme_lem_20 (hsq : IsPullback q f (Spec.map φ) p)
    {U : X.Opens} {m : ℕ} (c : AuxNs4495 p U m) (y : ↥Y) (hy : f.base y ∈ U) :
    ∃ (V : Y.Opens) (hV : V ≤ f ⁻¹ᵁ U) (c' : AuxNs4495 q V m),
      IsAffineOpen V ∧ y ∈ V ∧
        ∀ j : Fin m, c'.aux_sym_271 j = (f.appLE U V hV).hom (c.aux_sym_271 j) := by
  have h_step_24888 : y ∈ (f ⁻¹ᵁ U : Y.Opens) := hy
  obtain ⟨V, h_step_24819, hyV, h_step_3844⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset h_step_24888
  have hV : V ≤ f ⁻¹ᵁ U := h_step_3844
  refine ⟨V, hV, (c.schemeDef_194 hsq).aux_decl_105 hV, h_step_24819, hyV, fun j => ?_⟩
  have happ : f.appLE U V hV
      = f.appLE U (f ⁻¹ᵁ U) le_rfl ≫ Y.presheaf.map (homOfLE hV).op :=
    eq_of_scheme_lem_395 f U (f ⁻¹ᵁ U) V le_rfl hV hV
  have h2 : (f.appLE U V hV).hom (c.aux_sym_271 j)
      = (Y.presheaf.map (homOfLE hV).op).hom
          ((f.appLE U (f ⁻¹ᵁ U) le_rfl).hom (c.aux_sym_271 j)) := by
    rw [happ]
    simp only [CommRingCat.hom_comp, RingHom.comp_apply]
  rw [AuxNs4495.eq_of_scheme_lem_239 (c.schemeDef_194 hsq) hV j,
    AuxNs4495.eq_of_scheme_lem_446 c hsq j]
  exact h2.symm

private theorem eq_of_scheme_sheaf_lem_41 {Z : Scheme.{u}} {V : Z.Opens}
    (hV : IsAffineOpen V) (D : Z.IdealSheafData) (hD : D.ideal ⟨V, hV⟩ = ⊤) :
    schemeSheafComapDef_13 D V = ⊤ := by
  have : IsAffine V.toScheme := hV
  have e1 : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V := by
    intro z _
    exact z.2
  apply AlgebraicGeometry.Scheme.IdealSheafData.ext_of_isAffine
  rw [comap_eq_of_scheme_sheaf_lem_196,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 D V.ι ⟨V, hV⟩
      ⟨⊤, isAffineOpen_top V.toScheme⟩ e1, hD, Ideal.map_top]
  simp

private theorem eq_of_scheme_sheaf_lem_330 {Z : Scheme.{u}} {V : Z.Opens}
    (hV : IsAffineOpen V) (D : Z.IdealSheafData) (hD : schemeSheafComapDef_13 D V = ⊤) :
    D.ideal ⟨V, hV⟩ = ⊤ := by
  have : IsAffine V.toScheme := hV
  have e1 : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V := by
    intro z _
    exact z.2
  have hD' : D.comap V.ι = ⊤ := by
    rw [← comap_eq_of_scheme_sheaf_lem_196]
    exact hD
  have h1 : Ideal.map (V.ι.appLE V ⊤ e1).hom (D.ideal ⟨V, hV⟩) = ⊤ := by
    rw [← AlgebraicGeometry.Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 D V.ι ⟨V, hV⟩
      ⟨⊤, isAffineOpen_top V.toScheme⟩ e1, hD']
    simp
  rw [eq_of_scheme_lem_391] at h1
  have aux_sym_8526 : (V.topIso.hom.hom).comp (V.topIso.inv.hom) = RingHom.id _ := by
    rw [← CommRingCat.hom_comp, Iso.inv_hom_id, CommRingCat.hom_id]
  have h2 : Ideal.map V.topIso.hom.hom (Ideal.map V.topIso.inv.hom (D.ideal ⟨V, hV⟩))
      = D.ideal ⟨V, hV⟩ := by
    rw [Ideal.map_map, aux_sym_8526, Ideal.map_id]
  rw [h1, Ideal.map_top] at h2
  exact h2.symm

theorem comap_of_scheme_sheaf_lem_48 (hsq : IsPullback q f (Spec.map φ) p)
    (E : List X.IdealSheafData) (y : ↥Y) (hy : AuxNs6368 p E (f.base y)) :
    AuxNs6368 q (E.map fun D => D.comap f) y := by
  obtain ⟨U, hxU, m, c, a, hinj, hnone, hsome⟩ := hy.aux_lem_7012
  obtain ⟨W, hW, hxW, hWU⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset hxU
  obtain ⟨V, hVW, c', h_step_24819, hyV, h_step_40667⟩ :=
    le_of_scheme_lem_20 hsq (c.aux_decl_105 hWU) y hxW
  refine of_scheme_sheaf_lem_128 ⟨V, hyV, m, c', a, ?_, ?_, ?_⟩
  · intro i hi j hj t h1 h2
    simp only [List.length_map] at hi hj
    exact hinj i hi j hj t h1 h2
  · intro i hi hai
    have h_step_36107 : i < E.length := by simpa using hi
    have hgi : (E.map fun D => D.comap f)[i]'hi = (E[i]'h_step_36107).comap f := by simp
    rw [hgi]
    have h1 : schemeSheafComapDef_13 (E[i]'h_step_36107) W = ⊤ :=
      eq_of_scheme_sheaf_lem_278 (E[i]'h_step_36107) hWU (hnone i h_step_36107 hai)
    have h2 : (E[i]'h_step_36107).ideal ⟨W, hW⟩ = ⊤ :=
      eq_of_scheme_sheaf_lem_330 hW (E[i]'h_step_36107) h1
    refine eq_of_scheme_sheaf_lem_41 h_step_24819 ((E[i]'h_step_36107).comap f) ?_
    rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 (E[i]'h_step_36107) f
      ⟨W, hW⟩ ⟨V, h_step_24819⟩ hVW, h2, Ideal.map_top]
  · intro i hi t hai
    have h_step_36107 : i < E.length := by simpa using hi
    have hgi : (E.map fun D => D.comap f)[i]'hi = (E[i]'h_step_36107).comap f := by simp
    rw [hgi]
    have h1 : schemeSheafComapDef_13 (E[i]'h_step_36107) W = (c.aux_decl_105 hWU).finsetDef_119 {t} :=
      eq_of_sheaf_finset_lem_3 hWU c (E[i]'h_step_36107) {t} (hsome i h_step_36107 t hai)
    have h2 : (E[i]'h_step_36107).ideal ⟨W, hW⟩
        = Ideal.span ((c.aux_decl_105 hWU).aux_sym_271 '' ((({t} : Finset (Fin m))) : Set (Fin m))) :=
      AuxNs4495.ideal_eq_of_sheaf_finset_lem (c.aux_decl_105 hWU) hW (E[i]'h_step_36107) {t} h1
    refine eq_of_scheme_sheaf_lem_72 h_step_24819 c' ((E[i]'h_step_36107).comap f) {t} ?_
    rw [AlgebraicGeometry.Scheme.IdealSheafData.ideal_comap_eq_of_sheaf_lem (E[i]'h_step_36107) f
      ⟨W, hW⟩ ⟨V, h_step_24819⟩ hVW _ h2]
    congr 1
    rw [Set.image_image]
    exact Set.image_congr fun j _ => (h_step_40667 j).symm

theorem comap_of_scheme_sheaf_lem_38 [AlgebraicGeometry.Smooth p]
    (hsq : IsPullback q f (Spec.map φ) p) (E : List X.IdealSheafData) (hE : AuxNs918 p E)
    (D : X.IdealSheafData) (hD : D ∈ E) :
    schemeSheafDef_14 q (D.comap f) := by
  obtain ⟨i, hi, h_step_53596⟩ := List.mem_iff_getElem.1 hD
  refine of_sheaf_lem_19 (D.comap f) ?_
  intro y
  obtain ⟨U, hxU, m, c, a, hinj, hnone, hsome⟩ :=
    (((iff_of_scheme_sheaf_lem_39 p E).1 hE).2 (f.base y)).aux_lem_7012
  obtain ⟨W, h_step_45073, hxW, hWU⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset hxU
  obtain ⟨V, hVW, c', h_step_24819, hyV, h_step_40667⟩ :=
    le_of_scheme_lem_20 hsq (c.aux_decl_105 hWU) y hxW
  have hcomap : (D.comap f).ideal ⟨V, h_step_24819⟩
      = Ideal.map (f.appLE W V hVW).hom (D.ideal ⟨W, h_step_45073⟩) :=
    AlgebraicGeometry.Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 D f ⟨W, h_step_45073⟩
      ⟨V, h_step_24819⟩ hVW
  refine ⟨V, hyV, m, c', ?_⟩
  cases hai : a i with
  | none =>
      left
      have h1 := hnone i hi hai
      rw [h_step_53596] at h1
      have h2 : schemeSheafComapDef_13 D W = ⊤ := eq_of_scheme_sheaf_lem_278 D hWU h1
      have h3 : D.ideal ⟨W, h_step_45073⟩ = ⊤ := eq_of_scheme_sheaf_lem_330 h_step_45073 D h2
      rw [h3, Ideal.map_top] at hcomap
      exact eq_of_scheme_sheaf_lem_41 h_step_24819 (D.comap f) hcomap
  | some t =>
      right
      refine ⟨t, ?_⟩
      have h1 := hsome i hi t hai
      rw [h_step_53596] at h1
      have h2 : schemeSheafComapDef_13 D W = (c.aux_decl_105 hWU).finsetDef_119 {t} :=
        eq_of_sheaf_finset_lem_3 hWU c D {t} h1
      have h3 : D.ideal ⟨W, h_step_45073⟩
          = Ideal.span ((c.aux_decl_105 hWU).aux_sym_271 '' ((({t} : Finset (Fin m)) : Finset (Fin m)) :
              Set (Fin m))) :=
        AuxNs4495.ideal_eq_of_sheaf_finset_lem (c.aux_decl_105 hWU) h_step_45073 D {t} h2
      refine eq_of_scheme_sheaf_lem_72 h_step_24819 c' (D.comap f) {t} ?_
      rw [hcomap, h3, Ideal.map_span, Set.image_image]
      exact congrArg Ideal.span (Set.image_congr fun j _ => (h_step_40667 j).symm)

theorem comap_of_scheme_sheaf_lem_86 [AlgebraicGeometry.Smooth p]
    (hsq : IsPullback q f (Spec.map φ) p) (E : List X.IdealSheafData) (hE : AuxNs918 p E) :
    AuxNs918 q (E.map fun D => D.comap f) := by
  rw [iff_of_scheme_sheaf_lem_39]
  refine ⟨?_, ?_⟩
  · intro D hD
    rw [List.mem_map] at hD
    obtain ⟨D₀, h_step_19176, rfl⟩ := hD
    exact comap_of_scheme_sheaf_lem_38 hsq E hE D₀ h_step_19176
  · intro y
    exact comap_of_scheme_sheaf_lem_48 hsq E y
      (((iff_of_scheme_sheaf_lem_39 p E).1 hE).2 (f.base y))

private theorem comap_eq_of_scheme_sheaf_lem_114 {A B : Scheme.{u}} (g : A ⟶ B) {W : B.Opens}
    (hW : IsAffineOpen W) {V : A.Opens} (hV : IsAffineOpen V) (e : V ≤ g ⁻¹ᵁ W)
    (D : B.IdealSheafData) (hD : schemeSheafComapDef_13 D W = ⊤) :
    schemeSheafComapDef_13 (D.comap g) V = ⊤ := by
  refine eq_of_scheme_sheaf_lem_41 hV (D.comap g) ?_
  rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 D g ⟨W, hW⟩ ⟨V, hV⟩ e,
    eq_of_scheme_sheaf_lem_330 hW D hD, Ideal.map_top]

private theorem comap_eq_of_scheme_sheaf_lem_197 {A B : Scheme.{u}} {aux_sym_4940 aux_sym_7528 : Type u} [Field aux_sym_4940]
    [Field aux_sym_7528] {pB : B ⟶ Spec (CommRingCat.of aux_sym_4940)} {aux_sym_2443 : A ⟶ Spec (CommRingCat.of aux_sym_7528)}
    (g : A ⟶ B) {W : B.Opens} (hW : IsAffineOpen W) {V : A.Opens} (hV : IsAffineOpen V)
    (e : V ≤ g ⁻¹ᵁ W) {n : ℕ} (aux_sym_3954 : AuxNs4495 pB W n) (aux_sym_3048 : AuxNs4495 aux_sym_2443 V n)
    (h_step_40667 : ∀ j : Fin n, aux_sym_3048.aux_sym_271 j = (g.appLE W V e).hom (aux_sym_3954.aux_sym_271 j))
    (D : B.IdealSheafData) (T : Finset (Fin n)) (hD : schemeSheafComapDef_13 D W = aux_sym_3954.finsetDef_119 T) :
    schemeSheafComapDef_13 (D.comap g) V = aux_sym_3048.finsetDef_119 T := by
  have h_step_26873 : D.ideal ⟨W, hW⟩ = Ideal.span (aux_sym_3954.aux_sym_271 '' (T : Set (Fin n))) :=
    AuxNs4495.ideal_eq_of_sheaf_finset_lem aux_sym_3954 hW D T hD
  refine eq_of_scheme_sheaf_lem_72 hV aux_sym_3048 (D.comap g) T ?_
  rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 D g ⟨W, hW⟩ ⟨V, hV⟩ e,
    h_step_26873, Ideal.map_span, Set.image_image]
  exact congrArg Ideal.span (Set.image_congr fun j _ => (h_step_40667 j).symm)

theorem comap_of_scheme_sheaf_lem_46 (hsq : IsPullback q f (Spec.map φ) p)
    (Z : X.IdealSheafData) (E : List X.IdealSheafData) (aux_sym_5944 : AuxNs3933 p Z E) :
    AuxNs3933 q (Z.comap f) (E.map fun D => D.comap f) := by
  refine of_scheme_sheaf_lem_299 ?_
  intro y hy
  have hx : f.base y ∈ Z.support := by
    rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap] at hy
    exact hy
  obtain ⟨U, hxU, m, c, a, S, hinj, hnone, hsome, hZU⟩ := aux_sym_5944.aux_lem_7012 hx
  obtain ⟨W, h_step_45073, hxW, hWU⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset hxU
  obtain ⟨V, h_step_29619, c', h_step_24819, hyV, h_step_40667⟩ :=
    le_of_scheme_lem_20 hsq (c.aux_decl_105 hWU) y hxW
  refine ⟨V, hyV, m, c', a, S, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj t h1 h2
    exact hinj i (by simpa using hi) j (by simpa using hj) t h1 h2
  · intro i hi hai
    have hi' : i < E.length := by simpa using hi
    have hgi : (E.map fun D => D.comap f)[i]'hi = (E[i]'hi').comap f := by simp
    rw [hgi]
    exact comap_eq_of_scheme_sheaf_lem_114 f h_step_45073 h_step_24819 h_step_29619 _
      (eq_of_scheme_sheaf_lem_278 _ hWU (hnone i hi' hai))
  · intro i hi t hai
    have hi' : i < E.length := by simpa using hi
    have hgi : (E.map fun D => D.comap f)[i]'hi = (E[i]'hi').comap f := by simp
    rw [hgi]
    exact comap_eq_of_scheme_sheaf_lem_197 f h_step_45073 h_step_24819 h_step_29619 (c.aux_decl_105 hWU) c' h_step_40667 _ {t}
      (eq_of_sheaf_finset_lem_3 hWU c _ {t} (hsome i hi' t hai))
  · exact comap_eq_of_scheme_sheaf_lem_197 f h_step_45073 h_step_24819 h_step_29619 (c.aux_decl_105 hWU) c' h_step_40667 Z S
      (eq_of_sheaf_finset_lem_3 hWU c Z S hZU)

end AuxNs1889

section Chosen

theorem scheme_lem_60 {k K : Type u} [Field k] [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (φ : CommRingCat.of k ⟶ CommRingCat.of K) :
    IsPullback (pullback.snd p (Spec.map φ)) (pullback.fst p (Spec.map φ)) (Spec.map φ) p :=
  (IsPullback.of_hasPullback p (Spec.map φ)).flip

theorem scheme_lem_102 {k K : Type u} [Field k] [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (φ : CommRingCat.of k ⟶ CommRingCat.of K) :
    AlgebraicGeometry.Smooth (pullback.snd p (Spec.map φ)) :=
  of_scheme_lem_382 (scheme_lem_60 p φ)

theorem scheme_le_lem_5 {k K : Type u} [Field k] [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (φ : CommRingCat.of k ⟶ CommRingCat.of K)
    {U : X.Opens} {m : ℕ} (c : AuxNs4495 p U m) (y : ↥(pullback p (Spec.map φ)))
    (hy : (pullback.fst p (Spec.map φ)).base y ∈ U) :
    ∃ (V : (pullback p (Spec.map φ)).Opens) (hV : V ≤ pullback.fst p (Spec.map φ) ⁻¹ᵁ U)
      (c' : AuxNs4495 (pullback.snd p (Spec.map φ)) V m),
      IsAffineOpen V ∧ y ∈ V ∧
        ∀ j : Fin m,
          c'.aux_sym_271 j = ((pullback.fst p (Spec.map φ)).appLE U V hV).hom (c.aux_sym_271 j) :=
  le_of_scheme_lem_20 (scheme_lem_60 p φ) c y hy

theorem scheme_comap_of_sheaf_lem_4 {k K : Type u} [Field k] [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (φ : CommRingCat.of k ⟶ CommRingCat.of K)
    (E : List X.IdealSheafData) (y : ↥(pullback p (Spec.map φ)))
    (hy : AuxNs6368 p E ((pullback.fst p (Spec.map φ)).base y)) :
    AuxNs6368 (pullback.snd p (Spec.map φ))
      (E.map fun D => D.comap (pullback.fst p (Spec.map φ))) y :=
  comap_of_scheme_sheaf_lem_48 (scheme_lem_60 p φ) E y hy

theorem scheme_comap_of_sheaf_lem_5 {k K : Type u} [Field k] [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (φ : CommRingCat.of k ⟶ CommRingCat.of K)
    (E : List X.IdealSheafData) (hE : AuxNs918 p E) :
    AuxNs918 (pullback.snd p (Spec.map φ))
      (E.map fun D => D.comap (pullback.fst p (Spec.map φ))) :=
  comap_of_scheme_sheaf_lem_86 (scheme_lem_60 p φ) E hE

theorem scheme_comap_of_sheaf_lem_13 {k K : Type u} [Field k] [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (φ : CommRingCat.of k ⟶ CommRingCat.of K)
    (E : List X.IdealSheafData) (hE : AuxNs918 p E) (D : X.IdealSheafData) (hD : D ∈ E) :
    schemeSheafDef_14 (pullback.snd p (Spec.map φ)) (D.comap (pullback.fst p (Spec.map φ))) :=
  comap_of_scheme_sheaf_lem_38 (scheme_lem_60 p φ) E hE D hD

theorem scheme_comap_of_sheaf_lem_15 {k K : Type u} [Field k] [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (φ : CommRingCat.of k ⟶ CommRingCat.of K)
    (Z : X.IdealSheafData) (E : List X.IdealSheafData) (aux_sym_5944 : AuxNs3933 p Z E) :
    AuxNs3933 (pullback.snd p (Spec.map φ)) (Z.comap (pullback.fst p (Spec.map φ)))
      (E.map fun D => D.comap (pullback.fst p (Spec.map φ))) :=
  comap_of_scheme_sheaf_lem_46 (scheme_lem_60 p φ) Z E aux_sym_5944

end Chosen

end AuxNs6572
