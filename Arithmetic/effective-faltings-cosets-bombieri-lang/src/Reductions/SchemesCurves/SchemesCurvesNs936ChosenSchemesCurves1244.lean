import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart26
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart76
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesIdealPart6
import Reductions.SchemesCurves.SchemesCurvesNs936CoordArtinGalois50Part2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEq76
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq484
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace SchemesCurvesNs936

section General

variable {k K : Type u} [Field k] [Field K] {φ : CommRingCat.of k ⟶ CommRingCat.of K}
  {X Y : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of K)}
  {f : Y ⟶ X}

theorem schemes_curves_prop_lem_1244 (hsq : IsPullback q f (Spec.map φ) p) :
    AlgebraicGeometry.IsAffineHom f := by
  have hφ : AlgebraicGeometry.IsAffineHom (Spec.map φ) := inferInstance
  exact MorphismProperty.of_isPullback (P := @AlgebraicGeometry.IsAffineHom) hsq hφ

theorem schemes_curves_prop_lem_1188 [AlgebraicGeometry.Smooth p]
    (hsq : IsPullback q f (Spec.map φ) p) :
    AlgebraicGeometry.Smooth q := by
  have hp : AlgebraicGeometry.Smooth p := inferInstance
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @AlgebraicGeometry.Smooth)
    hsq.flip hp

def schemesCurvesDef_502 (g : Y ⟶ X) {U : X.Opens} {m : ℕ} (c : SchemesCurvesNs632 p U m) :
    ULift.{u} (Fin m) → Γ(↑(g ⁻¹ᵁ U), ⊤) :=
  fun i => (g ⁻¹ᵁ U).topIso.inv.hom ((g.appLE U (g ⁻¹ᵁ U) le_rfl).hom (c.artinGaloisDef_50 i.down))

theorem schemes_curves_eq_lem_2050 (g : Y ⟶ X) {U : X.Opens} {m : ℕ} (c : SchemesCurvesNs632 p U m)
    (i : ULift.{u} (Fin m)) :
    schemesCurvesDef_502 g c i =
      (g ⁻¹ᵁ U).topIso.inv.hom ((g.appLE U (g ⁻¹ᵁ U) le_rfl).hom (c.artinGaloisDef_50 i.down)) :=
  rfl

private theorem schemes_curves_eq_of_scheme_lem_604 {Z : Scheme.{u}} {A : (Z.Opens)ᵒᵖ} (g : A ⟶ A) :
    Z.presheaf.map g = 𝟙 _ := by
  obtain rfl : g = 𝟙 A := Subsingleton.elim g (𝟙 A)
  exact Z.presheaf.map_id A

private theorem schemes_curves_eq_of_scheme_lem_682 {Z W : Scheme.{u}} (g : Z ⟶ W)
    (e : (⊤ : Z.Opens) ≤ g ⁻¹ᵁ ⊤) : g.appLE ⊤ ⊤ e = g.appTop := by
  have h1 : Z.presheaf.map (homOfLE e).op = 𝟙 Γ(Z, ⊤) := schemes_curves_eq_of_scheme_lem_604 _
  calc g.appLE ⊤ ⊤ e = g.app ⊤ ≫ Z.presheaf.map (homOfLE e).op := rfl
    _ = g.appTop := by rw [h1]; exact Category.comp_id _

private theorem schemes_curves_eq_of_scheme_lem_864 {Z : Scheme.{u}} (A : Z.Opens)
    (e : (⊤ : A.toScheme.Opens) ≤ A.ι ⁻¹ᵁ A) : A.ι.appLE A ⊤ e = A.topIso.inv := by
  simp
  exact AlgebraicGeometry.Scheme.schemes_curves_eq_of_scheme_lem_1036 _ _ _

private theorem schemes_curves_eq_of_scheme_lem_1012 {X₁ X₂ X₃ : Scheme.{u}} (a : X₁ ⟶ X₂) (b : X₂ ⟶ X₃)
    {A : X₃.Opens} {B : X₂.Opens} {C : X₁.Opens} (e₁ : B ≤ b ⁻¹ᵁ A) (e₂ : C ≤ a ⁻¹ᵁ B)
    (e₃ : C ≤ (a ≫ b) ⁻¹ᵁ A) :
    b.appLE A B e₁ ≫ a.appLE B C e₂ = (a ≫ b).appLE A C e₃ := by
  rw [Scheme.Hom.appLE_comp_appLE]

private theorem schemes_curves_eq_of_scheme_lem_648 {Z W : Scheme.{u}} (g : Z ⟶ W) {A : W.Opens}
    {B : Z.Opens} (e : B ≤ g ⁻¹ᵁ A) (r : B.toScheme ⟶ A.toScheme) (hr : r ≫ A.ι = B.ι ≫ g)
    (x : Γ(W, A)) :
    r.appTop.hom (A.topIso.inv.hom x) = B.topIso.inv.hom ((g.appLE A B e).hom x) := by
  have eA : (⊤ : A.toScheme.Opens) ≤ A.ι ⁻¹ᵁ A := by intro z _; exact z.2
  have eB : (⊤ : B.toScheme.Opens) ≤ B.ι ⁻¹ᵁ B := by intro z _; exact z.2
  have h_scheme_le_hyp : (⊤ : B.toScheme.Opens) ≤ r ⁻¹ᵁ (⊤ : A.toScheme.Opens) := by simp
  have matrix_linear_eq_lem_662 : (⊤ : B.toScheme.Opens) ≤ (B.ι ≫ g) ⁻¹ᵁ A := by intro z _; exact e z.2
  have matrix_linear_eq_lem_9940 : (⊤ : B.toScheme.Opens) ≤ (r ≫ A.ι) ⁻¹ᵁ A := by rw [hr]; exact matrix_linear_eq_lem_662
  have hgen : ∀ m₁ m₂ : B.toScheme ⟶ W, m₁ = m₂ →
      ∀ (k₁ : (⊤ : B.toScheme.Opens) ≤ m₁ ⁻¹ᵁ A) (k₂ : (⊤ : B.toScheme.Opens) ≤ m₂ ⁻¹ᵁ A),
        m₁.appLE A ⊤ k₁ = m₂.appLE A ⊤ k₂ := by
    rintro m₁ m₂ rfl _ _
    rfl
  have key : A.topIso.inv ≫ r.appTop = g.appLE A B e ≫ B.topIso.inv := by
    rw [← schemes_curves_eq_of_scheme_lem_864 A eA, ← schemes_curves_eq_of_scheme_lem_864 B eB,
      ← schemes_curves_eq_of_scheme_lem_682 r h_scheme_le_hyp, schemes_curves_eq_of_scheme_lem_1012 r A.ι eA h_scheme_le_hyp matrix_linear_eq_lem_9940,
      schemes_curves_eq_of_scheme_lem_1012 B.ι g e eB matrix_linear_eq_lem_662]
    exact hgen _ _ hr matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662
  have h2 := congrArg (fun ψ : Γ(W, A) ⟶ Γ(B.toScheme, ⊤) => ψ.hom x) key
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2
  exact h2

theorem schemes_curves_prop_lem_986 (hsq : IsPullback q f (Spec.map φ) p)
    {U : X.Opens} {m : ℕ} (c : SchemesCurvesNs632 p U m) :
    AlgebraicGeometry.Etale
      (AffineSpace.homOfVector ((f ⁻¹ᵁ U).ι ≫ q) (schemesCurvesDef_502 f c)) := by
  have h_eq_hyp_7306 : (f ∣_ U) ≫ U.ι = (f ⁻¹ᵁ U).ι ≫ f := morphismRestrict_ι f U
  have card_abs_le_lem_130 : IsPullback (f ∣_ U) (f ⁻¹ᵁ U).ι U.ι f := isPullback_morphismRestrict f U
  have h_step_hyp_29958 : IsPullback ((f ⁻¹ᵁ U).ι ≫ q) (f ∣_ U) (Spec.map φ) (U.ι ≫ p) :=
    card_abs_le_lem_130.flip.paste_horiz hsq
  have val_fld_1804 : AffineSpace.homOfVector ((f ⁻¹ᵁ U).ι ≫ q) (schemesCurvesDef_502 f c)
      ≫ schemesCurvesDef_378 K m = (f ⁻¹ᵁ U).ι ≫ q := AffineSpace.homOfVector_over _ _
  have hmo : AffineSpace.map (ULift.{u} (Fin m)) (Spec.map φ) ≫ schemesCurvesDef_378 k m
      = schemesCurvesDef_378 K m ≫ Spec.map φ := by simp
  have IsAbsLePred70 : IsPullback (schemesCurvesDef_378 K m)
      (AffineSpace.map (ULift.{u} (Fin m)) (Spec.map φ)) (Spec.map φ) (schemesCurvesDef_378 k m) :=
    (AffineSpace.isPullback_map (n := ULift.{u} (Fin m)) (Spec.map φ)).flip
  have hL2 : (AffineSpace.homOfVector ((f ⁻¹ᵁ U).ι ≫ q) (schemesCurvesDef_502 f c)
        ≫ AffineSpace.map (ULift.{u} (Fin m)) (Spec.map φ)) ≫ schemesCurvesDef_378 k m
      = (f ⁻¹ᵁ U).ι ≫ q ≫ Spec.map φ := by
    rw [Category.assoc, hmo, ← Category.assoc, val_fld_1804, Category.assoc]
  have h_le_hyp_668 : ((f ∣_ U) ≫ c.map) ≫ schemesCurvesDef_378 k m = (f ⁻¹ᵁ U).ι ≫ f ≫ p := by
    rw [Category.assoc, c.val_fld_5964, ← Category.assoc, h_eq_hyp_7306, Category.assoc]
  have h_step_hyp_25946 : AffineSpace.homOfVector ((f ⁻¹ᵁ U).ι ≫ q) (schemesCurvesDef_502 f c)
      ≫ AffineSpace.map (ULift.{u} (Fin m)) (Spec.map φ) = (f ∣_ U) ≫ c.map := by
    refine AffineSpace.hom_ext ?_ ?_
    · refine hL2.trans ?_
      rw [hsq.w]
      exact h_le_hyp_668.symm
    · intro i
      have matrix_eq_lem_588 : (AffineSpace.map (ULift.{u} (Fin m)) (Spec.map φ)).appTop.hom
            (AffineSpace.coord (Spec (CommRingCat.of k)) i)
          = AffineSpace.coord (Spec (CommRingCat.of K)) i := by simp
      have h_step_hyp_33808 : (AffineSpace.homOfVector ((f ⁻¹ᵁ U).ι ≫ q)
            (schemesCurvesDef_502 f c)).appTop.hom
              (AffineSpace.coord (Spec (CommRingCat.of K)) i)
          = schemesCurvesDef_502 f c i :=
        AffineSpace.homOfVector_appTop_coord _ _ i
      have hc : c.map.appTop.hom (AffineSpace.coord (Spec (CommRingCat.of k)) i)
          = U.topIso.inv.hom (c.artinGaloisDef_50 i.down) := by
        rw [SchemesCurvesNs632.schemes_curves_eq_lem_2450]
        exact (CommRingCat.inv_hom_apply ..).symm
      simp only [AlgebraicGeometry.Scheme.Hom.comp_appTop, CommRingCat.hom_comp,
        RingHom.comp_apply]
      rw [matrix_eq_lem_588, h_step_hyp_33808, hc, schemes_curves_eq_lem_2050]
      exact (schemes_curves_eq_of_scheme_lem_648 (A := U) (B := f ⁻¹ᵁ U) f le_rfl (f ∣_ U) h_eq_hyp_7306
        (c.artinGaloisDef_50 i.down)).symm
  have h_step_hyp_26880 : IsPullback
      (AffineSpace.homOfVector ((f ⁻¹ᵁ U).ι ≫ q) (schemesCurvesDef_502 f c)
        ≫ schemesCurvesDef_378 K m) (f ∣_ U) (Spec.map φ) (c.map ≫ schemesCurvesDef_378 k m) := by
    rw [val_fld_1804, c.val_fld_5964]
    exact h_step_hyp_29958
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Etale) (h_step_hyp_26880.of_right h_step_hyp_25946 IsAbsLePred70).flip c.val_fld_5402

def SchemesCurvesNs632.schemesCurvesDef_596 {U : X.Opens} {m : ℕ} (c : SchemesCurvesNs632 p U m)
    (hsq : IsPullback q f (Spec.map φ) p) : SchemesCurvesNs632 q (f ⁻¹ᵁ U) m :=
  SchemesCurvesNs632.matrixLinearDef_706 q (f ⁻¹ᵁ U) (schemesCurvesDef_502 f c)
    (schemes_curves_prop_lem_986 hsq c)

theorem SchemesCurvesNs632.schemes_curves_eq_lem_2154 {U : X.Opens} {m : ℕ} (c : SchemesCurvesNs632 p U m)
    (hsq : IsPullback q f (Spec.map φ) p) :
    (c.schemesCurvesDef_596 hsq).map =
      AffineSpace.homOfVector ((f ⁻¹ᵁ U).ι ≫ q) (schemesCurvesDef_502 f c) :=
  SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_584 q (f ⁻¹ᵁ U) (schemesCurvesDef_502 f c)
    (schemes_curves_prop_lem_986 hsq c)

private theorem schemes_curves_eq_of_scheme_lem_642 {A B : Scheme.{u}} (g : B ⟶ A) {U : A.Opens}
    {V : B.Opens} (hgU : V ≤ g ⁻¹ᵁ U) :
    U.topIso.inv ≫ (g.resLE U V hgU).appTop = g.appLE U V hgU ≫ V.topIso.inv := by
  rw [Scheme.Hom.appTop, Scheme.Hom.resLE_app_top, Iso.inv_hom_id_assoc]

private theorem schemes_curves_eq_of_scheme_lem_240 {A B : Scheme.{u}} (g : B ⟶ A) {U : A.Opens}
    {V : B.Opens} (hgU : V ≤ g ⁻¹ᵁ U) (x : Γ(A, U)) :
    (g.resLE U V hgU).appTop.hom (U.topIso.inv.hom x)
      = V.topIso.inv.hom ((g.appLE U V hgU).hom x) := by
  have h := congrArg (fun u : Γ(A, U) ⟶ Γ(V.toScheme, ⊤) => CommRingCat.Hom.hom u x)
    (schemes_curves_eq_of_scheme_lem_642 g hgU)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
  exact h

theorem SchemesCurvesNs632.schemes_curves_eq_lem_2078 {U : X.Opens} {m : ℕ} (c : SchemesCurvesNs632 p U m)
    (hsq : IsPullback q f (Spec.map φ) p) :
    (c.schemesCurvesDef_596 hsq).map ≫ AffineSpace.map (ULift.{u} (Fin m)) (Spec.map φ) =
      f.resLE U (f ⁻¹ᵁ U) le_rfl ≫ c.map := by
  rw [SchemesCurvesNs632.schemes_curves_eq_lem_2154 c hsq]
  apply AffineSpace.hom_ext
  · simp [hsq.w, SchemesCurvesNs632.val_fld_5964]
  · intro i
    have hc : c.map.appTop.hom (AffineSpace.coord (Spec (CommRingCat.of k)) i)
        = U.topIso.inv.hom (c.artinGaloisDef_50 i.down) := by
      rw [SchemesCurvesNs632.schemes_curves_eq_lem_2450]
      exact (CommRingCat.inv_hom_apply ..).symm
    have hL : (AffineSpace.homOfVector ((f ⁻¹ᵁ U).ι ≫ q) (schemesCurvesDef_502 f c) ≫
          AffineSpace.map (ULift.{u} (Fin m)) (Spec.map φ)).appTop.hom
            (AffineSpace.coord (Spec (CommRingCat.of k)) i)
        = schemesCurvesDef_502 f c i := by
      rw [AlgebraicGeometry.Scheme.Hom.comp_appTop]
      simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
      rw [AffineSpace.map_appTop_coord]
      exact AffineSpace.homOfVector_appTop_coord _ _ _
    have hR : (f.resLE U (f ⁻¹ᵁ U) le_rfl ≫ c.map).appTop.hom
            (AffineSpace.coord (Spec (CommRingCat.of k)) i)
        = schemesCurvesDef_502 f c i := by
      rw [AlgebraicGeometry.Scheme.Hom.comp_appTop]
      simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
      rw [hc, schemes_curves_eq_lem_2050]
      exact schemes_curves_eq_of_scheme_lem_240 f le_rfl (c.artinGaloisDef_50 i.down)
    exact hL.trans hR.symm

@[simp] theorem SchemesCurvesNs632.schemes_curves_eq_lem_3376 {U : X.Opens} {m : ℕ} (c : SchemesCurvesNs632 p U m)
    (hsq : IsPullback q f (Spec.map φ) p) (j : Fin m) :
    (c.schemesCurvesDef_596 hsq).artinGaloisDef_50 j = (f.appLE U (f ⁻¹ᵁ U) le_rfl).hom (c.artinGaloisDef_50 j) := by
  have h1 := AffineSpace.homOfVector_appTop_coord ((f ⁻¹ᵁ U).ι ≫ q) (schemesCurvesDef_502 f c)
    (ULift.up j : ULift.{u} (Fin m))
  rw [SchemesCurvesNs632.schemes_curves_eq_lem_2450, SchemesCurvesNs632.schemes_curves_eq_lem_2154, h1,
    schemes_curves_eq_lem_2050 f c (ULift.up j : ULift.{u} (Fin m))]
  exact CommRingCat.hom_inv_apply ..

private theorem schemes_curves_eq_of_scheme_lem_726 {Z : Scheme.{u}} {A B C D : (Z.Opens)ᵒᵖ}
    (g₁ : A ⟶ B) (g₂ : B ⟶ C) (g₃ : A ⟶ D) (g₄ : D ⟶ C) (x : Z.presheaf.obj A) :
    (Z.presheaf.map g₂).hom ((Z.presheaf.map g₁).hom x)
      = (Z.presheaf.map g₄).hom ((Z.presheaf.map g₃).hom x) := by
  have h1 : (Z.presheaf.map g₂).hom ((Z.presheaf.map g₁).hom x)
      = (Z.presheaf.map (g₁ ≫ g₂)).hom x := by
    rw [Functor.map_comp]; rfl
  have h2 : (Z.presheaf.map g₄).hom ((Z.presheaf.map g₃).hom x)
      = (Z.presheaf.map (g₃ ≫ g₄)).hom x := by
    rw [Functor.map_comp]; rfl
  rw [h1, h2, AlgebraicGeometry.Scheme.schemes_curves_eq_of_scheme_lem_1036 Z (g₁ ≫ g₂) (g₃ ≫ g₄)]

private theorem schemes_curves_eq_of_scheme_lem_874 {Z W : Scheme.{u}} (g : Z ⟶ W) (A : W.Opens)
    (B C : Z.Opens) (e : B ≤ g ⁻¹ᵁ A) (hCB : C ≤ B) (hCA : C ≤ g ⁻¹ᵁ A) :
    g.appLE A C hCA = g.appLE A B e ≫ Z.presheaf.map (homOfLE hCB).op := by
  have hL : g.appLE A C hCA = g.app A ≫ Z.presheaf.map (homOfLE hCA).op := rfl
  have hR : g.appLE A B e = g.app A ≫ Z.presheaf.map (homOfLE e).op := rfl
  have mvpoly_poly_coeff_eq_lem_106 : Z.presheaf.map ((homOfLE e).op ≫ (homOfLE hCB).op)
      = Z.presheaf.map (homOfLE hCA).op :=
    AlgebraicGeometry.Scheme.schemes_curves_eq_of_scheme_lem_1036 _ _ _
  rw [hL, hR, Category.assoc, ← Functor.map_comp, mvpoly_poly_coeff_eq_lem_106]

theorem schemes_curves_eq_lem_1172 (hsq : IsPullback q f (Spec.map φ) p)
    {U : X.Opens} {m : ℕ} (c : SchemesCurvesNs632 p U m) (y : ↥Y) (hy : f.base y ∈ U) :
    ∃ (V : Y.Opens) (hV : V ≤ f ⁻¹ᵁ U) (c' : SchemesCurvesNs632 q V m),
      IsAffineOpen V ∧ y ∈ V ∧
        ∀ j : Fin m, c'.artinGaloisDef_50 j = (f.appLE U V hV).hom (c.artinGaloisDef_50 j) := by
  have h_mem_hyp_1954 : y ∈ (f ⁻¹ᵁ U : Y.Opens) := hy
  obtain ⟨V, h_step_hyp_28078, hyV, h_scheme_hyp_2⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset h_mem_hyp_1954
  have hV : V ≤ f ⁻¹ᵁ U := h_scheme_hyp_2
  refine ⟨V, hV, (c.schemesCurvesDef_596 hsq).core_arithmetic_prop_of_inj_lem hV, h_step_hyp_28078, hyV, fun j => ?_⟩
  have happ : f.appLE U V hV
      = f.appLE U (f ⁻¹ᵁ U) le_rfl ≫ Y.presheaf.map (homOfLE hV).op :=
    schemes_curves_eq_of_scheme_lem_874 f U (f ⁻¹ᵁ U) V le_rfl hV hV
  have h2 : (f.appLE U V hV).hom (c.artinGaloisDef_50 j)
      = (Y.presheaf.map (homOfLE hV).op).hom
          ((f.appLE U (f ⁻¹ᵁ U) le_rfl).hom (c.artinGaloisDef_50 j)) := by
    rw [happ]
    simp only [CommRingCat.hom_comp, RingHom.comp_apply]
  rw [SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_524 (c.schemesCurvesDef_596 hsq) hV j,
    SchemesCurvesNs632.schemes_curves_eq_lem_3376 c hsq j]
  exact h2.symm

private theorem schemes_curves_eq_of_ideal_scheme_lem_122 {Z : Scheme.{u}} {V : Z.Opens}
    (hV : IsAffineOpen V) (D : Z.IdealSheafData) (hD : D.ideal ⟨V, hV⟩ = ⊤) :
    idealSchemeIdealDef_4 D V = ⊤ := by
  have : IsAffine V.toScheme := hV
  have e1 : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V := by
    intro z _
    exact z.2
  apply AlgebraicGeometry.Scheme.IdealSheafData.ext_of_isAffine
  rw [schemes_curves_eq_of_ideal_scheme_lem_962,
    AlgebraicGeometry.Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 D V.ι ⟨V, hV⟩
      ⟨⊤, isAffineOpen_top V.toScheme⟩ e1, hD, Ideal.map_top]
  simp

private theorem schemes_curves_eq_of_ideal_scheme_lem_964 {Z : Scheme.{u}} {V : Z.Opens}
    (hV : IsAffineOpen V) (D : Z.IdealSheafData) (hD : idealSchemeIdealDef_4 D V = ⊤) :
    D.ideal ⟨V, hV⟩ = ⊤ := by
  have : IsAffine V.toScheme := hV
  have e1 : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V := by
    intro z _
    exact z.2
  have hD' : D.comap V.ι = ⊤ := by
    rw [← schemes_curves_eq_of_ideal_scheme_lem_962]
    exact hD
  have h1 : Ideal.map (V.ι.appLE V ⊤ e1).hom (D.ideal ⟨V, hV⟩) = ⊤ := by
    rw [← AlgebraicGeometry.Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 D V.ι ⟨V, hV⟩
      ⟨⊤, isAffineOpen_top V.toScheme⟩ e1, hD']
    simp
  rw [schemes_curves_eq_of_scheme_lem_864] at h1
  have coreArithmeticDef_2274 : (V.topIso.hom.hom).comp (V.topIso.inv.hom) = RingHom.id _ := by
    rw [← CommRingCat.hom_comp, Iso.inv_hom_id, CommRingCat.hom_id]
  have h2 : Ideal.map V.topIso.hom.hom (Ideal.map V.topIso.inv.hom (D.ideal ⟨V, hV⟩))
      = D.ideal ⟨V, hV⟩ := by
    rw [Ideal.map_map, coreArithmeticDef_2274, Ideal.map_id]
  rw [h1, Ideal.map_top] at h2
  exact h2.symm

theorem schemes_curves_eq_of_ideal_lem_230 (hsq : IsPullback q f (Spec.map φ) p)
    (E : List X.IdealSheafData) (y : ↥Y) (hy : SchemesCurvesNs908 p E (f.base y)) :
    SchemesCurvesNs908 q (E.map fun D => D.comap f) y := by
  obtain ⟨U, hxU, m, c, a, hinj, hnone, hsome⟩ := hy.convex_measure_exists_lem_112
  obtain ⟨W, hW, hxW, hWU⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset hxU
  obtain ⟨V, hVW, c', h_step_hyp_28078, hyV, h_step_hyp_46074⟩ :=
    schemes_curves_eq_lem_1172 hsq (c.core_arithmetic_prop_of_inj_lem hWU) y hxW
  refine schemes_curves_prop_of_ideal_scheme_lem_246 ⟨V, hyV, m, c', a, ?_, ?_, ?_⟩
  · intro i hi j hj t h1 h2
    simp only [List.length_map] at hi hj
    exact hinj i hi j hj t h1 h2
  · intro i hi hai
    have h_lt_hyp_1496 : i < E.length := by simpa using hi
    have hgi : (E.map fun D => D.comap f)[i]'hi = (E[i]'h_lt_hyp_1496).comap f := by simp
    rw [hgi]
    have h1 : idealSchemeIdealDef_4 (E[i]'h_lt_hyp_1496) W = ⊤ :=
      schemes_curves_eq_of_ideal_scheme_lem_806 (E[i]'h_lt_hyp_1496) hWU (hnone i h_lt_hyp_1496 hai)
    have h2 : (E[i]'h_lt_hyp_1496).ideal ⟨W, hW⟩ = ⊤ :=
      schemes_curves_eq_of_ideal_scheme_lem_964 hW (E[i]'h_lt_hyp_1496) h1
    refine schemes_curves_eq_of_ideal_scheme_lem_122 h_step_hyp_28078 ((E[i]'h_lt_hyp_1496).comap f) ?_
    rw [AlgebraicGeometry.Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 (E[i]'h_lt_hyp_1496) f
      ⟨W, hW⟩ ⟨V, h_step_hyp_28078⟩ hVW, h2, Ideal.map_top]
  · intro i hi t hai
    have h_lt_hyp_1496 : i < E.length := by simpa using hi
    have hgi : (E.map fun D => D.comap f)[i]'hi = (E[i]'h_lt_hyp_1496).comap f := by simp
    rw [hgi]
    have h1 : idealSchemeIdealDef_4 (E[i]'h_lt_hyp_1496) W = (c.core_arithmetic_prop_of_inj_lem hWU).mvpolyPolyIdealDef_54 {t} :=
      schemes_curves_eq_of_ideal_lem_314 hWU c (E[i]'h_lt_hyp_1496) {t} (hsome i h_lt_hyp_1496 t hai)
    have h2 : (E[i]'h_lt_hyp_1496).ideal ⟨W, hW⟩
        = Ideal.span ((c.core_arithmetic_prop_of_inj_lem hWU).artinGaloisDef_50 '' ((({t} : Finset (Fin m))) : Set (Fin m))) :=
      SchemesCurvesNs632.ideal_eq_lem_158 (c.core_arithmetic_prop_of_inj_lem hWU) hW (E[i]'h_lt_hyp_1496) {t} h1
    refine schemes_curves_eq_of_ideal_scheme_lem_210 h_step_hyp_28078 c' ((E[i]'h_lt_hyp_1496).comap f) {t} ?_
    rw [AlgebraicGeometry.Scheme.IdealSheafData.ideal_eq_lem_124 (E[i]'h_lt_hyp_1496) f
      ⟨W, hW⟩ ⟨V, h_step_hyp_28078⟩ hVW _ h2]
    congr 1
    rw [Set.image_image]
    exact Set.image_congr fun j _ => (h_step_hyp_46074 j).symm

theorem schemes_curves_prop_of_ideal_lem_96 [AlgebraicGeometry.Smooth p]
    (hsq : IsPullback q f (Spec.map φ) p) (E : List X.IdealSheafData) (hE : SchemesCurvesNs108 p E)
    (D : X.IdealSheafData) (hD : D ∈ E) :
    IsIdealSchemePropPred2 q (D.comap f) := by
  obtain ⟨i, hi, h_lt_hyp_2190⟩ := List.mem_iff_getElem.1 hD
  refine schemes_curves_prop_of_ideal_lem_132 (D.comap f) ?_
  intro y
  obtain ⟨U, hxU, m, c, a, hinj, hnone, hsome⟩ :=
    (((schemes_curves_prop_of_ideal_scheme_lem_582 p E).1 hE).2 (f.base y)).convex_measure_exists_lem_112
  obtain ⟨W, h_step_hyp_50912, hxW, hWU⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset hxU
  obtain ⟨V, hVW, c', h_step_hyp_28078, hyV, h_step_hyp_46074⟩ :=
    schemes_curves_eq_lem_1172 hsq (c.core_arithmetic_prop_of_inj_lem hWU) y hxW
  have hcomap : (D.comap f).ideal ⟨V, h_step_hyp_28078⟩
      = Ideal.map (f.appLE W V hVW).hom (D.ideal ⟨W, h_step_hyp_50912⟩) :=
    AlgebraicGeometry.Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 D f ⟨W, h_step_hyp_50912⟩
      ⟨V, h_step_hyp_28078⟩ hVW
  refine ⟨V, hyV, m, c', ?_⟩
  cases hai : a i with
  | none =>
      left
      have h1 := hnone i hi hai
      rw [h_lt_hyp_2190] at h1
      have h2 : idealSchemeIdealDef_4 D W = ⊤ := schemes_curves_eq_of_ideal_scheme_lem_806 D hWU h1
      have h3 : D.ideal ⟨W, h_step_hyp_50912⟩ = ⊤ := schemes_curves_eq_of_ideal_scheme_lem_964 h_step_hyp_50912 D h2
      rw [h3, Ideal.map_top] at hcomap
      exact schemes_curves_eq_of_ideal_scheme_lem_122 h_step_hyp_28078 (D.comap f) hcomap
  | some t =>
      right
      refine ⟨t, ?_⟩
      have h1 := hsome i hi t hai
      rw [h_lt_hyp_2190] at h1
      have h2 : idealSchemeIdealDef_4 D W = (c.core_arithmetic_prop_of_inj_lem hWU).mvpolyPolyIdealDef_54 {t} :=
        schemes_curves_eq_of_ideal_lem_314 hWU c D {t} h1
      have h3 : D.ideal ⟨W, h_step_hyp_50912⟩
          = Ideal.span ((c.core_arithmetic_prop_of_inj_lem hWU).artinGaloisDef_50 '' ((({t} : Finset (Fin m)) : Finset (Fin m)) :
              Set (Fin m))) :=
        SchemesCurvesNs632.ideal_eq_lem_158 (c.core_arithmetic_prop_of_inj_lem hWU) h_step_hyp_50912 D {t} h2
      refine schemes_curves_eq_of_ideal_scheme_lem_210 h_step_hyp_28078 c' (D.comap f) {t} ?_
      rw [hcomap, h3, Ideal.map_span, Set.image_image]
      exact congrArg Ideal.span (Set.image_congr fun j _ => (h_step_hyp_46074 j).symm)

theorem schemes_curves_eq_of_ideal_lem_394 [AlgebraicGeometry.Smooth p]
    (hsq : IsPullback q f (Spec.map φ) p) (E : List X.IdealSheafData) (hE : SchemesCurvesNs108 p E) :
    SchemesCurvesNs108 q (E.map fun D => D.comap f) := by
  rw [schemes_curves_prop_of_ideal_scheme_lem_582]
  refine ⟨?_, ?_⟩
  · intro D hD
    rw [List.mem_map] at hD
    obtain ⟨D₀, h_eq_hyp_3386, rfl⟩ := hD
    exact schemes_curves_prop_of_ideal_lem_96 hsq E hE D₀ h_eq_hyp_3386
  · intro y
    exact schemes_curves_eq_of_ideal_lem_230 hsq E y
      (((schemes_curves_prop_of_ideal_scheme_lem_582 p E).1 hE).2 (f.base y))

private theorem schemes_curves_eq_of_ideal_scheme_lem_556 {A B : Scheme.{u}} (g : A ⟶ B) {W : B.Opens}
    (hW : IsAffineOpen W) {V : A.Opens} (hV : IsAffineOpen V) (e : V ≤ g ⁻¹ᵁ W)
    (D : B.IdealSheafData) (hD : idealSchemeIdealDef_4 D W = ⊤) :
    idealSchemeIdealDef_4 (D.comap g) V = ⊤ := by
  refine schemes_curves_eq_of_ideal_scheme_lem_122 hV (D.comap g) ?_
  rw [AlgebraicGeometry.Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 D g ⟨W, hW⟩ ⟨V, hV⟩ e,
    schemes_curves_eq_of_ideal_scheme_lem_964 hW D hD, Ideal.map_top]

private theorem schemes_curves_prop_of_ideal_scheme_lem_510 {A B : Scheme.{u}} {CoreArithmeticNs1898 CoreArithmeticNs2796 : Type u} [Field CoreArithmeticNs1898]
    [Field CoreArithmeticNs2796] {pB : B ⟶ Spec (CommRingCat.of CoreArithmeticNs1898)} {polynomial_rings_eq_lem_1446 : A ⟶ Spec (CommRingCat.of CoreArithmeticNs2796)}
    (g : A ⟶ B) {W : B.Opens} (hW : IsAffineOpen W) {V : A.Opens} (hV : IsAffineOpen V)
    (e : V ≤ g ⁻¹ᵁ W) {n : ℕ} (coreArithmeticDef_1054 : SchemesCurvesNs632 pB W n) (coreArithmeticDef_800 : SchemesCurvesNs632 polynomial_rings_eq_lem_1446 V n)
    (h_step_hyp_46074 : ∀ j : Fin n, coreArithmeticDef_800.artinGaloisDef_50 j = (g.appLE W V e).hom (coreArithmeticDef_1054.artinGaloisDef_50 j))
    (D : B.IdealSheafData) (T : Finset (Fin n)) (hD : idealSchemeIdealDef_4 D W = coreArithmeticDef_1054.mvpolyPolyIdealDef_54 T) :
    idealSchemeIdealDef_4 (D.comap g) V = coreArithmeticDef_800.mvpolyPolyIdealDef_54 T := by
  have h_mem_hyp_2074 : D.ideal ⟨W, hW⟩ = Ideal.span (coreArithmeticDef_1054.artinGaloisDef_50 '' (T : Set (Fin n))) :=
    SchemesCurvesNs632.ideal_eq_lem_158 coreArithmeticDef_1054 hW D T hD
  refine schemes_curves_eq_of_ideal_scheme_lem_210 hV coreArithmeticDef_800 (D.comap g) T ?_
  rw [AlgebraicGeometry.Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 D g ⟨W, hW⟩ ⟨V, hV⟩ e,
    h_mem_hyp_2074, Ideal.map_span, Set.image_image]
  exact congrArg Ideal.span (Set.image_congr fun j _ => (h_step_hyp_46074 j).symm)

theorem schemes_curves_eq_of_ideal_lem_224 (hsq : IsPullback q f (Spec.map φ) p)
    (Z : X.IdealSheafData) (E : List X.IdealSheafData) (IsConvexMeasureExistsPred82 : SchemesCurvesBaseNs2 p Z E) :
    SchemesCurvesBaseNs2 q (Z.comap f) (E.map fun D => D.comap f) := by
  refine schemes_curves_prop_of_ideal_supp_lem_106 ?_
  intro y hy
  have hx : f.base y ∈ Z.support := by
    rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap] at hy
    exact hy
  obtain ⟨U, hxU, m, c, a, S, hinj, hnone, hsome, hZU⟩ := IsConvexMeasureExistsPred82.convex_measure_exists_lem_112 hx
  obtain ⟨W, h_step_hyp_50912, hxW, hWU⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset hxU
  obtain ⟨V, h_step_hyp_33630, c', h_step_hyp_28078, hyV, h_step_hyp_46074⟩ :=
    schemes_curves_eq_lem_1172 hsq (c.core_arithmetic_prop_of_inj_lem hWU) y hxW
  refine ⟨V, hyV, m, c', a, S, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj t h1 h2
    exact hinj i (by simpa using hi) j (by simpa using hj) t h1 h2
  · intro i hi hai
    have hi' : i < E.length := by simpa using hi
    have hgi : (E.map fun D => D.comap f)[i]'hi = (E[i]'hi').comap f := by simp
    rw [hgi]
    exact schemes_curves_eq_of_ideal_scheme_lem_556 f h_step_hyp_50912 h_step_hyp_28078 h_step_hyp_33630 _
      (schemes_curves_eq_of_ideal_scheme_lem_806 _ hWU (hnone i hi' hai))
  · intro i hi t hai
    have hi' : i < E.length := by simpa using hi
    have hgi : (E.map fun D => D.comap f)[i]'hi = (E[i]'hi').comap f := by simp
    rw [hgi]
    exact schemes_curves_prop_of_ideal_scheme_lem_510 f h_step_hyp_50912 h_step_hyp_28078 h_step_hyp_33630 (c.core_arithmetic_prop_of_inj_lem hWU) c' h_step_hyp_46074 _ {t}
      (schemes_curves_eq_of_ideal_lem_314 hWU c _ {t} (hsome i hi' t hai))
  · exact schemes_curves_prop_of_ideal_scheme_lem_510 f h_step_hyp_50912 h_step_hyp_28078 h_step_hyp_33630 (c.core_arithmetic_prop_of_inj_lem hWU) c' h_step_hyp_46074 Z S
      (schemes_curves_eq_of_ideal_lem_314 hWU c Z S hZU)

end General

section Chosen

theorem schemes_curves_prop_of_scheme_lem_460 {k K : Type u} [Field k] [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (φ : CommRingCat.of k ⟶ CommRingCat.of K) :
    IsPullback (pullback.snd p (Spec.map φ)) (pullback.fst p (Spec.map φ)) (Spec.map φ) p :=
  (IsPullback.of_hasPullback p (Spec.map φ)).flip

theorem schemes_curves_prop_of_scheme_lem_830 {k K : Type u} [Field k] [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (φ : CommRingCat.of k ⟶ CommRingCat.of K) :
    AlgebraicGeometry.Smooth (pullback.snd p (Spec.map φ)) :=
  schemes_curves_prop_lem_1188 (schemes_curves_prop_of_scheme_lem_460 p φ)

theorem schemes_curves_prop_of_scheme_lem_390 {k K : Type u} [Field k] [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (φ : CommRingCat.of k ⟶ CommRingCat.of K)
    {U : X.Opens} {m : ℕ} (c : SchemesCurvesNs632 p U m) (y : ↥(pullback p (Spec.map φ)))
    (hy : (pullback.fst p (Spec.map φ)).base y ∈ U) :
    ∃ (V : (pullback p (Spec.map φ)).Opens) (hV : V ≤ pullback.fst p (Spec.map φ) ⁻¹ᵁ U)
      (c' : SchemesCurvesNs632 (pullback.snd p (Spec.map φ)) V m),
      IsAffineOpen V ∧ y ∈ V ∧
        ∀ j : Fin m,
          c'.artinGaloisDef_50 j = ((pullback.fst p (Spec.map φ)).appLE U V hV).hom (c.artinGaloisDef_50 j) :=
  schemes_curves_eq_lem_1172 (schemes_curves_prop_of_scheme_lem_460 p φ) c y hy

theorem schemes_curves_eq_of_ideal_scheme_lem_154 {k K : Type u} [Field k] [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (φ : CommRingCat.of k ⟶ CommRingCat.of K)
    (E : List X.IdealSheafData) (y : ↥(pullback p (Spec.map φ)))
    (hy : SchemesCurvesNs908 p E ((pullback.fst p (Spec.map φ)).base y)) :
    SchemesCurvesNs908 (pullback.snd p (Spec.map φ))
      (E.map fun D => D.comap (pullback.fst p (Spec.map φ))) y :=
  schemes_curves_eq_of_ideal_lem_230 (schemes_curves_prop_of_scheme_lem_460 p φ) E y hy

theorem schemes_curves_eq_of_ideal_scheme_lem_374 {k K : Type u} [Field k] [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (φ : CommRingCat.of k ⟶ CommRingCat.of K)
    (E : List X.IdealSheafData) (hE : SchemesCurvesNs108 p E) :
    SchemesCurvesNs108 (pullback.snd p (Spec.map φ))
      (E.map fun D => D.comap (pullback.fst p (Spec.map φ))) :=
  schemes_curves_eq_of_ideal_lem_394 (schemes_curves_prop_of_scheme_lem_460 p φ) E hE

theorem schemes_curves_prop_of_ideal_scheme_lem_414 {k K : Type u} [Field k] [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (φ : CommRingCat.of k ⟶ CommRingCat.of K)
    (E : List X.IdealSheafData) (hE : SchemesCurvesNs108 p E) (D : X.IdealSheafData) (hD : D ∈ E) :
    IsIdealSchemePropPred2 (pullback.snd p (Spec.map φ)) (D.comap (pullback.fst p (Spec.map φ))) :=
  schemes_curves_prop_of_ideal_lem_96 (schemes_curves_prop_of_scheme_lem_460 p φ) E hE D hD

theorem schemes_curves_eq_of_ideal_scheme_lem_798 {k K : Type u} [Field k] [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (φ : CommRingCat.of k ⟶ CommRingCat.of K)
    (Z : X.IdealSheafData) (E : List X.IdealSheafData) (IsConvexMeasureExistsPred82 : SchemesCurvesBaseNs2 p Z E) :
    SchemesCurvesBaseNs2 (pullback.snd p (Spec.map φ)) (Z.comap (pullback.fst p (Spec.map φ)))
      (E.map fun D => D.comap (pullback.fst p (Spec.map φ))) :=
  schemes_curves_eq_of_ideal_lem_224 (schemes_curves_prop_of_scheme_lem_460 p φ) Z E IsConvexMeasureExistsPred82

end Chosen

end SchemesCurvesNs936
