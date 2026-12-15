import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936PolyEqIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq184
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs294
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPolyIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart76
import Reductions.SchemesCurves.SchemesCurvesNs936CoordArtinGalois50Part2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart6
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs294

variable {X X₁ : Scheme.{u}} {k : Type u} [Field k]
  {p : X ⟶ Spec (CommRingCat.of k)} {π : X₁ ⟶ X} {U : X.Opens} {m : ℕ}
  {c : SchemesCurvesNs632 p U m} {S : Finset (Fin m)} {s : Fin m}

private theorem schemes_curves_eq_lem_3890 {R₁ R₂ R₃ : CommRingCat.{u}} (a : R₁ ⟶ R₂)
    (b : R₂ ⟶ R₃) (x : R₁) : (a ≫ b).hom x = b.hom (a.hom x) := rfl

private theorem schemes_curves_eq_of_scheme_lem_858 {A B C : Scheme.{u}} (φ : A ⟶ B) (ψ : B ⟶ C)
    (t : Γ(C, ⊤)) :
    ((φ ≫ ψ).appTop).hom t = (φ.appTop).hom ((ψ.appTop).hom t) := rfl

private theorem schemes_curves_eq_lem_782 {T : Type u} [TopologicalSpace T]
    (F : (TopologicalSpace.Opens T)ᵒᵖ ⥤ CommRingCat.{u})
    {A B : (TopologicalSpace.Opens T)ᵒᵖ} (α β : A ⟶ B) : F.map α = F.map β := by
  rw [Quiver.Hom.unop_inj (Subsingleton.elim α.unop β.unop)]

private theorem schemes_curves_eq_lem_2142 {T : Type u} [TopologicalSpace T]
    (F : (TopologicalSpace.Opens T)ᵒᵖ ⥤ CommRingCat.{u})
    {A B C : (TopologicalSpace.Opens T)ᵒᵖ} (a : A ⟶ B) (b : B ⟶ C) (c : A ⟶ C) :
    F.map a ≫ F.map b = F.map c := by
  rw [← F.map_comp]
  exact schemes_curves_eq_lem_782 F _ c

private theorem scheme_le_lem_20 {Y : Scheme.{u}} (W : Y.Opens) :
    (⊤ : W.toScheme.Opens) ≤ W.ι ⁻¹ᵁ W := by
  intro x _
  exact x.2

private theorem schemes_curves_le_of_scheme_lem_20 {Y Y₁ : Scheme.{u}} (g : Y₁ ⟶ Y) :
    (⊤ : Y₁.Opens) ≤ g ⁻¹ᵁ (⊤ : Y.Opens) := by
  simp

private theorem schemes_curves_eq_of_scheme_lem_658 {Y : Scheme.{u}} (W : Y.Opens) :
    W.topIso.inv = W.ι.appLE W ⊤ (scheme_le_lem_20 W) := by
  simp [Scheme.Hom.appLE]
  exact (schemes_curves_eq_lem_2142 Y.presheaf _ _ _).symm

private theorem schemes_curves_eq_of_scheme_lem_410 {Y Y₁ : Scheme.{u}} (g₁ g₂ : Y₁ ⟶ Y) (h : g₁ = g₂)
    (W : Y.Opens) (V : Y₁.Opens) (e₁ : V ≤ g₁ ⁻¹ᵁ W) (e₂ : V ≤ g₂ ⁻¹ᵁ W) :
    g₁.appLE W V e₁ = g₂.appLE W V e₂ := by
  subst h
  rfl

private theorem schemes_curves_eq_of_scheme_lem_276 {Y Y₁ : Scheme.{u}} (f : Y₁ ⟶ Y)
    (W : Y.Opens) (V : Y₁.Opens) (hV : V ≤ f ⁻¹ᵁ W) :
    f.appLE W V hV ≫ V.topIso.inv = W.topIso.inv ≫ (f.resLE W V hV).appTop := by
  have happ : (f.resLE W V hV).appTop
      = (f.resLE W V hV).appLE ⊤ ⊤ (schemes_curves_le_of_scheme_lem_20 (f.resLE W V hV)) :=
    (Scheme.Hom.appLE_eq_app (f.resLE W V hV)).symm
  rw [schemes_curves_eq_of_scheme_lem_658, schemes_curves_eq_of_scheme_lem_658, happ,
    Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
  exact schemes_curves_eq_of_scheme_lem_410 (V.ι ≫ f) (f.resLE W V hV ≫ W.ι) (by simp) W ⊤ _ _

private theorem schemes_curves_eq_of_scheme_lem_158 {Y Y₁ : Scheme.{u}} (f : Y₁ ⟶ Y)
    (W : Y.Opens) (V : Y₁.Opens) (hV : V ≤ f ⁻¹ᵁ W) :
    W.topIso.hom ≫ f.appLE W V hV = (f.resLE W V hV).appTop ≫ V.topIso.hom := by
  have h := schemes_curves_eq_of_scheme_lem_276 f W V hV
  calc W.topIso.hom ≫ f.appLE W V hV
      = W.topIso.hom ≫ (f.appLE W V hV ≫ V.topIso.inv) ≫ V.topIso.hom := by
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    _ = W.topIso.hom ≫ (W.topIso.inv ≫ (f.resLE W V hV).appTop) ≫ V.topIso.hom := by rw [h]
    _ = (f.resLE W V hV).appTop ≫ V.topIso.hom := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc]

private theorem schemes_curves_eq_of_scheme_lem_788 {Y Y₁ : Scheme.{u}} (f : Y₁ ⟶ Y)
    (W : Y.Opens) (V : Y₁.Opens) (hV : V ≤ f ⁻¹ᵁ W) (y : Γ(W.toScheme, ⊤)) :
    (f.appLE W V hV).hom (W.topIso.hom.hom y)
      = V.topIso.hom.hom ((f.resLE W V hV).appTop.hom y) := by
  have h2 : (W.topIso.hom ≫ f.appLE W V hV).hom y
      = ((f.resLE W V hV).appTop ≫ V.topIso.hom).hom y := by
    rw [schemes_curves_eq_of_scheme_lem_158 f W V hV]
  rw [schemes_curves_eq_lem_3890, schemes_curves_eq_lem_3890] at h2
  exact h2

private theorem schemes_curves_eq_of_scheme_lem_1112 {Y Y₁ : Scheme.{u}} (f : Y₁ ⟶ Y) (W : Y.Opens)
    (V : Y₁.Opens) (hV : V ≤ f ⁻¹ᵁ W) (a : Γ(Y, W)) :
    V.topIso.inv.hom ((f.appLE W V hV).hom a)
      = ((f.resLE W V hV).appTop).hom (W.topIso.inv.hom a) := by
  have h := schemes_curves_eq_of_scheme_lem_276 f W V hV
  have h2 := congrArg (fun φ : Γ(Y, W) ⟶ Γ(V.toScheme, ⊤) => CommRingCat.Hom.hom φ a) h
  rw [schemes_curves_eq_lem_3890, schemes_curves_eq_lem_3890] at h2
  exact h2

theorem schemes_curves_eq_of_ideal_lem_316 (B : SchemesCurvesNs294 π c S s) (D : X.IdealSheafData) :
    idealSchemeIdealDef_4 (D.comap π) B.domain =
      (idealSchemeIdealDef_4 D U).comap (π.resLE U B.domain B.prop_fld_1928) := by
  rw [schemes_curves_eq_of_ideal_scheme_lem_962, schemes_curves_eq_of_ideal_scheme_lem_962,
    ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
    ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
    AlgebraicGeometry.Scheme.Hom.resLE_comp_ι]

theorem schemes_curves_dvd_of_ideal_scheme_lem_2 (B : SchemesCurvesNs294 π c S s)
    (Z : X.IdealSheafData) (hs : s ∈ S) (IsConvexMeasureExistsPred82 : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S) :
    idealSchemeIdealDef_4 (idealIdealSchemeDef_24 π Z) B.domain = B.artin_galois_eq_lem_7100.mvpolyPolyIdealDef_54 {s} := by
  have h1 := schemes_curves_eq_of_ideal_lem_316 B Z
  rw [schemes_curves_eq_of_ideal_scheme_lem_404, h1, IsConvexMeasureExistsPred82]
  exact schemes_curves_eq_of_scheme_lem_62 c B.artin_galois_eq_lem_7100 (π.resLE U B.domain B.prop_fld_1928) B.comm hs

theorem schemes_curves_eq_of_ideal_lem_356 (B : SchemesCurvesNs294 π c S s)
    (D : X.IdealSheafData) (j : Fin m) (hj : j ∈ S) (hjs : j ≠ s)
    (hD : idealSchemeIdealDef_4 D U = c.mvpolyPolyIdealDef_54 {j}) :
    idealSchemeIdealDef_4 (D.comap π) B.domain =
      B.artin_galois_eq_lem_7100.mvpolyPolyIdealDef_54 {j} * B.artin_galois_eq_lem_7100.mvpolyPolyIdealDef_54 {s} := by
  rw [schemes_curves_eq_of_ideal_lem_316 B D, hD]
  exact schemes_curves_eq_of_scheme_lem_622 c B.artin_galois_eq_lem_7100
    (π.resLE U B.domain B.prop_fld_1928) B.comm j hj hjs

theorem schemes_curves_eq_of_ideal_lem_510 (B : SchemesCurvesNs294 π c S s)
    (D : X.IdealSheafData) (hD : idealSchemeIdealDef_4 D U = c.mvpolyPolyIdealDef_54 {s}) :
    idealSchemeIdealDef_4 (D.comap π) B.domain = B.artin_galois_eq_lem_7100.mvpolyPolyIdealDef_54 {s} := by
  rw [schemes_curves_eq_of_ideal_lem_316 B D, hD]
  exact schemes_curves_eq_of_scheme_lem_808 c B.artin_galois_eq_lem_7100
    (π.resLE U B.domain B.prop_fld_1928) B.comm

theorem schemes_curves_eq_of_ideal_lem_302 (B : SchemesCurvesNs294 π c S s)
    (D : X.IdealSheafData) (j : Fin m) (hj : j ∉ S)
    (hD : idealSchemeIdealDef_4 D U = c.mvpolyPolyIdealDef_54 {j}) :
    idealSchemeIdealDef_4 (D.comap π) B.domain = B.artin_galois_eq_lem_7100.mvpolyPolyIdealDef_54 {j} := by
  rw [schemes_curves_eq_of_ideal_lem_316 B D, hD]
  exact schemes_curves_eq_of_scheme_lem_490 c B.artin_galois_eq_lem_7100
    (π.resLE U B.domain B.prop_fld_1928) B.comm j hj

theorem schemes_curves_eq_of_ideal_lem_494 (B : SchemesCurvesNs294 π c S s)
    (D : X.IdealSheafData) (hD : idealSchemeIdealDef_4 D U = ⊤) :
    idealSchemeIdealDef_4 (D.comap π) B.domain = ⊤ := by
  rw [schemes_curves_eq_of_ideal_lem_316 B D, hD, Scheme.IdealSheafData.comap_top]

theorem schemes_curves_eq_lem_856 (B : SchemesCurvesNs294 π c S s) (i : Fin m)
    (hi : i ∈ S) (his : i ≠ s) :
    (π.appLE U B.domain B.prop_fld_1928).hom (c.artinGaloisDef_50 i) =
      B.artin_galois_eq_lem_7100.artinGaloisDef_50 i * B.artin_galois_eq_lem_7100.artinGaloisDef_50 s := by
  have h0 : ((B.artin_galois_eq_lem_7100.map ≫ schemesCurvesDef_616 k m S s).appTop).hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i : ULift.{u} (Fin m)))
      = ((π.resLE U B.domain B.prop_fld_1928 ≫ c.map).appTop).hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i : ULift.{u} (Fin m))) :=
    congrArg (fun φ : B.domain.toScheme ⟶ schemeDef_144 k m =>
      (φ.appTop).hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i : ULift.{u} (Fin m)))) B.comm
  rw [schemes_curves_eq_of_scheme_lem_858, schemes_curves_eq_of_scheme_lem_858,
    schemes_curves_eq_lem_4078 k m S s i hi his, map_mul] at h0
  have h_eq_hyp_322 := h0.symm
  rw [SchemesCurvesNs632.schemes_curves_eq_lem_2450 c i, SchemesCurvesNs632.schemes_curves_eq_lem_2450 B.artin_galois_eq_lem_7100 i, SchemesCurvesNs632.schemes_curves_eq_lem_2450 B.artin_galois_eq_lem_7100 s,
    schemes_curves_eq_of_scheme_lem_788 π U B.domain B.prop_fld_1928, h_eq_hyp_322, map_mul]

theorem schemes_curves_eq_lem_3006 (B : SchemesCurvesNs294 π c S s) :
    (π.appLE U B.domain B.prop_fld_1928).hom (c.artinGaloisDef_50 s) = B.artin_galois_eq_lem_7100.artinGaloisDef_50 s := by
  have h1 : (schemesCurvesDef_616 k m S s).appTop ≫ B.artin_galois_eq_lem_7100.map.appTop
      = c.map.appTop ≫ (π.resLE U B.domain B.prop_fld_1928).appTop := by
    refine CommRingCat.hom_ext (RingHom.ext fun z => ?_)
    exact congrArg (fun φ : B.domain.toScheme ⟶ schemeDef_144 k m => (φ.appTop).hom z) B.comm
  have h2 : B.artin_galois_eq_lem_7100.map.appTop.hom
        ((schemesCurvesDef_616 k m S s).appTop.hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s : ULift.{u} (Fin m))))
      = (π.resLE U B.domain B.prop_fld_1928).appTop.hom
          (c.map.appTop.hom
            (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s : ULift.{u} (Fin m)))) := by
    have h3 : ((schemesCurvesDef_616 k m S s).appTop ≫ B.artin_galois_eq_lem_7100.map.appTop).hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s : ULift.{u} (Fin m)))
        = (c.map.appTop ≫ (π.resLE U B.domain B.prop_fld_1928).appTop).hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s : ULift.{u} (Fin m))) := by
      rw [h1]
    exact h3
  rw [schemes_curves_eq_lem_2066] at h2
  rw [SchemesCurvesNs632.schemes_curves_eq_lem_2450 c s, SchemesCurvesNs632.schemes_curves_eq_lem_2450 B.artin_galois_eq_lem_7100 s, h2]
  exact schemes_curves_eq_of_scheme_lem_788 π U B.domain B.prop_fld_1928 _

theorem schemes_curves_eq_lem_2686 (B : SchemesCurvesNs294 π c S s) (i : Fin m) (hi : i ∉ S) :
    (π.appLE U B.domain B.prop_fld_1928).hom (c.artinGaloisDef_50 i) = B.artin_galois_eq_lem_7100.artinGaloisDef_50 i := by
  have hcomm : (schemesCurvesDef_616 k m S s).appTop ≫ (B.artin_galois_eq_lem_7100.map).appTop
      = (c.map).appTop ≫ (π.resLE U B.domain B.prop_fld_1928).appTop := by
    refine CommRingCat.hom_ext (RingHom.ext fun z => ?_)
    exact congrArg (fun φ : B.domain.toScheme ⟶ schemeDef_144 k m => (φ.appTop).hom z) B.comm
  have hx : (B.artin_galois_eq_lem_7100.map).appTop.hom
        ((schemesCurvesDef_616 k m S s).appTop.hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i : ULift.{u} (Fin m))))
      = (π.resLE U B.domain B.prop_fld_1928).appTop.hom
        ((c.map).appTop.hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i : ULift.{u} (Fin m)))) := by
    have h2 : ((schemesCurvesDef_616 k m S s).appTop ≫ (B.artin_galois_eq_lem_7100.map).appTop).hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i : ULift.{u} (Fin m)))
        = ((c.map).appTop ≫ (π.resLE U B.domain B.prop_fld_1928).appTop).hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i : ULift.{u} (Fin m))) := by
      rw [hcomm]
    rw [schemes_curves_eq_lem_3890, schemes_curves_eq_lem_3890] at h2
    exact h2
  rw [schemes_curves_eq_lem_2130 k m S s i hi] at hx
  simp only [SchemesCurvesNs632.schemes_curves_eq_lem_2450]
  rw [hx]
  exact schemes_curves_eq_of_scheme_lem_788 π U B.domain B.prop_fld_1928 _

theorem schemes_curves_ne_lem_62 (B : SchemesCurvesNs294 π c S s) (i : Fin m) :
    (π.appLE U B.domain B.prop_fld_1928).hom (c.artinGaloisDef_50 i) =
      if i ∈ S ∧ i ≠ s then B.artin_galois_eq_lem_7100.artinGaloisDef_50 i * B.artin_galois_eq_lem_7100.artinGaloisDef_50 s else B.artin_galois_eq_lem_7100.artinGaloisDef_50 i := by
  by_cases h : i ∈ S ∧ i ≠ s
  · rw [if_pos h]
    exact B.schemes_curves_eq_lem_856 i h.1 h.2
  · rw [if_neg h]
    by_cases hi : i ∈ S
    · have h_step_hyp_58492 : i = s := by
        by_contra coeff_ne_zero_of_val_lem
        exact h ⟨hi, coeff_ne_zero_of_val_lem⟩
      rw [h_step_hyp_58492]
      exact B.schemes_curves_eq_lem_3006
    · exact B.schemes_curves_eq_lem_2686 i hi

theorem mvpoly_poly_ne_lem_28 (B : SchemesCurvesNs294 π c S s) (i : Fin m) :
    (π.appLE U B.domain B.prop_fld_1928).hom
        (c.idealDef_158 (MvPolynomial.X (ULift.up i : ULift.{u} (Fin m)))) =
      if i ∈ S ∧ i ≠ s then B.artin_galois_eq_lem_7100.artinGaloisDef_50 i * B.artin_galois_eq_lem_7100.artinGaloisDef_50 s else B.artin_galois_eq_lem_7100.artinGaloisDef_50 i := by
  rw [SchemesCurvesNs632.mvpoly_poly_eq_lem_468]
  exact B.schemes_curves_ne_lem_62 i

def mvpolyPolyDef_86 (B : SchemesCurvesNs294 π c S s) :
    MvPolynomial (ULift.{u} (Fin m)) Γ(X, U) →+* Γ(X₁, B.domain) :=
  MvPolynomial.eval₂Hom (π.appLE U B.domain B.prop_fld_1928).hom
    (fun i : ULift.{u} (Fin m) => B.artin_galois_eq_lem_7100.artinGaloisDef_50 i.down)

theorem mvpoly_poly_eq_lem_916 (B : SchemesCurvesNs294 π c S s) :
    B.mvpolyPolyDef_86 = MvPolynomial.eval₂Hom (π.appLE U B.domain B.prop_fld_1928).hom
      (fun i : ULift.{u} (Fin m) => B.artin_galois_eq_lem_7100.artinGaloisDef_50 i.down) := rfl

theorem mvpoly_poly_eq_lem_2540 (B : SchemesCurvesNs294 π c S s) (a : Γ(X, U)) :
    B.mvpolyPolyDef_86 (MvPolynomial.C a) = (π.appLE U B.domain B.prop_fld_1928).hom a := by
  simp [mvpolyPolyDef_86]

theorem mvpoly_poly_eq_lem_2202 (B : SchemesCurvesNs294 π c S s) (i : Fin m) :
    B.mvpolyPolyDef_86 (MvPolynomial.X (ULift.up i : ULift.{u} (Fin m))) = B.artin_galois_eq_lem_7100.artinGaloisDef_50 i := by
  simp [mvpolyPolyDef_86]

def mvpolyPolyDef_1356 (_B : SchemesCurvesNs294 π c S s) (i : Fin m) :
    MvPolynomial (ULift.{u} (Fin m)) Γ(X, U) :=
  (if i ∈ S ∧ i ≠ s then
      MvPolynomial.X (ULift.up i : ULift.{u} (Fin m)) *
        MvPolynomial.X (ULift.up s : ULift.{u} (Fin m))
    else MvPolynomial.X (ULift.up i : ULift.{u} (Fin m))) - MvPolynomial.C (c.artinGaloisDef_50 i)

theorem mvpoly_poly_ne_lem_4 (B : SchemesCurvesNs294 π c S s) (i : Fin m) :
    B.mvpolyPolyDef_1356 i =
      (if i ∈ S ∧ i ≠ s then
          MvPolynomial.X (ULift.up i : ULift.{u} (Fin m)) *
            MvPolynomial.X (ULift.up s : ULift.{u} (Fin m))
        else MvPolynomial.X (ULift.up i : ULift.{u} (Fin m))) -
        MvPolynomial.C (c.artinGaloisDef_50 i) := rfl

theorem schemes_curves_eq_zero_lem_76 (B : SchemesCurvesNs294 π c S s) (i : Fin m) :
    B.mvpolyPolyDef_86 (B.mvpolyPolyDef_1356 i) = 0 := by
  rw [mvpoly_poly_ne_lem_4]
  by_cases h : i ∈ S ∧ i ≠ s
  · rw [if_pos h, map_sub, map_mul, mvpoly_poly_eq_lem_2202, mvpoly_poly_eq_lem_2202, mvpoly_poly_eq_lem_2540, B.schemes_curves_ne_lem_62 i,
      if_pos h, sub_self]
  · rw [if_neg h, map_sub, mvpoly_poly_eq_lem_2202, mvpoly_poly_eq_lem_2540, B.schemes_curves_ne_lem_62 i, if_neg h, sub_self]

theorem schemes_curves_eq_zero_of_mvpoly_poly_lem_18 (B : SchemesCurvesNs294 π c S s)
    (a : MvPolynomial (ULift.{u} (Fin m)) Γ(X, U))
    (ha : a ∈ Ideal.span (Set.range B.mvpolyPolyDef_1356)) : B.mvpolyPolyDef_86 a = 0 := by
  have h : Ideal.span (Set.range B.mvpolyPolyDef_1356) ≤ RingHom.ker B.mvpolyPolyDef_86 := by
    rw [Ideal.span_le]
    rintro x ⟨i, rfl⟩
    exact RingHom.mem_ker.mpr (B.schemes_curves_eq_zero_lem_76 i)
  exact RingHom.mem_ker.mp (h ha)

def mvpolyPolyIdealDef_12 (B : SchemesCurvesNs294 π c S s) :
    (MvPolynomial (ULift.{u} (Fin m)) Γ(X, U) ⧸ Ideal.span (Set.range B.mvpolyPolyDef_1356)) →+*
      Γ(X₁, B.domain) :=
  Ideal.Quotient.lift (Ideal.span (Set.range B.mvpolyPolyDef_1356)) B.mvpolyPolyDef_86
    B.schemes_curves_eq_zero_of_mvpoly_poly_lem_18

theorem ideal_eq_of_mvpoly_poly_lem_62 (B : SchemesCurvesNs294 π c S s)
    (a : MvPolynomial (ULift.{u} (Fin m)) Γ(X, U)) :
    B.mvpolyPolyIdealDef_12 (Ideal.Quotient.mk (Ideal.span (Set.range B.mvpolyPolyDef_1356)) a) = B.mvpolyPolyDef_86 a := rfl

private theorem schemes_curves_eq_lem_3728 {R T : CommRingCat.{u}} (e : R ≅ T) (x : R) :
    e.inv.hom (e.hom.hom x) = x := by
  have h := congrArg (fun φ : R ⟶ R => CommRingCat.Hom.hom φ x) e.hom_inv_id
  simpa only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, CommRingCat.hom_id,
    RingHom.id_apply] using h

private theorem schemes_curves_eq_lem_1176 {R T : CommRingCat.{u}} (e : R ≅ T) (x : T) :
    e.hom.hom (e.inv.hom x) = x := by
  have h := congrArg (fun φ : T ⟶ T => CommRingCat.Hom.hom φ x) e.inv_hom_id
  simpa only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, CommRingCat.hom_id,
    RingHom.id_apply] using h

private def mvpolyPolyDef_478 (k : Type u) [Field k] (m : ℕ) :
    CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k) ≅ Γ(schemeDef_144 k m, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).symm ≪≫
    Scheme.Γ.mapIso (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).op

private theorem schemes_curves_eq_of_mvpoly_poly_lem_26 (k : Type u) [Field k] (m : ℕ)
    (x : MvPolynomial (ULift.{u} (Fin m)) k) :
    (mvpolyPolyDef_478 k m).hom.hom x = mvpolyPolyDef_404 k m x := rfl

private theorem mvpoly_poly_eq_lem_1468 (k : Type u) [Field k] (m : ℕ)
    (i : ULift.{u} (Fin m)) :
    (mvpolyPolyDef_478 k m).hom.hom (MvPolynomial.X i)
      = AffineSpace.coord (Spec (CommRingCat.of k)) i := by
  have h_step_hyp_41612 : ∀ x : Γ(schemeDef_144 k m, ⊤),
      ((AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom.appTop).hom
        (((AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).inv.appTop).hom x) = x := by
    intro x
    exact schemes_curves_eq_lem_1176
      (Scheme.Γ.mapIso (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).op) x
  have h := AffineSpace.SpecIso_inv_appTop_coord (CommRingCat.of k) i
  have h2 : (mvpolyPolyDef_478 k m).hom.hom (MvPolynomial.X i)
      = ((AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom.appTop).hom
        (((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv).hom
          (MvPolynomial.X i)) := rfl
  rw [h2, ← h, h_step_hyp_41612]

private theorem mvpoly_poly_eq_lem_1884 (k : Type u) [Field k] (m : ℕ) :
    (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom ≫
        Spec.map (CommRingCat.ofHom
          (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k)) =
      schemesCurvesDef_378 k m := by
  have h : (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).inv ≫
      schemesCurvesDef_378 k m =
      Spec.map (CommRingCat.ofHom
        (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k)) := by
    simp
  rw [← h, Iso.hom_inv_id_assoc]

private theorem mvpoly_poly_scheme_eq_lem_36 (k : Type u) [Field k] (m : ℕ) (a : k) :
    (mvpolyPolyDef_478 k m).hom.hom (MvPolynomial.C a)
      = ((schemesCurvesDef_378 k m).appTop).hom
        (((Scheme.ΓSpecIso (CommRingCat.of k)).inv).hom a) := by
  have h0 : (Spec.map (CommRingCat.ofHom
        (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k))).appTop ≫
      (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom.appTop
      = (schemesCurvesDef_378 k m).appTop := by
    refine CommRingCat.hom_ext (RingHom.ext fun z => ?_)
    exact congrArg (fun φ : schemeDef_144 k m ⟶ Spec (CommRingCat.of k) =>
      (φ.appTop).hom z) (mvpoly_poly_eq_lem_1884 k m)
  have key : (CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k)) ≫
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv ≫
        (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom.appTop
      = (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (schemesCurvesDef_378 k m).appTop := by
    rw [← Category.assoc, Scheme.ΓSpecIso_inv_naturality, Category.assoc, h0]
  have e1 : (mvpolyPolyDef_478 k m).hom.hom (MvPolynomial.C a)
      = ((CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k)) ≫
          (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv ≫
            (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom.appTop).hom a := rfl
  rw [e1, key]
  rfl

private theorem schemes_curves_eq_lem_3400 (k : Type u) [Field k] (m : ℕ) {T : CommRingCat.{u}}
    (u v : Γ(schemeDef_144 k m, ⊤) ⟶ T)
    (hτ : ∀ t : Γ(Spec (CommRingCat.of k), ⊤),
      u.hom (((schemesCurvesDef_378 k m).appTop).hom t)
        = v.hom (((schemesCurvesDef_378 k m).appTop).hom t))
    (hc : ∀ j : Fin m,
      u.hom (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m)))
        = v.hom (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m)))) :
    u = v := by
  have key : ∀ w : MvPolynomial (ULift.{u} (Fin m)) k,
      u.hom ((mvpolyPolyDef_478 k m).hom.hom w) = v.hom ((mvpolyPolyDef_478 k m).hom.hom w) := by
    intro w
    refine MvPolynomial.induction_on
      (motive := fun z : MvPolynomial (ULift.{u} (Fin m)) k =>
        u.hom ((mvpolyPolyDef_478 k m).hom.hom z) = v.hom ((mvpolyPolyDef_478 k m).hom.hom z))
      w (fun a => ?_) (fun q r hq hr => ?_) (fun q i hq => ?_)
    · rw [mvpoly_poly_scheme_eq_lem_36]
      exact hτ _
    · simp only [map_add]
      rw [hq, hr]
    · obtain ⟨j⟩ := i
      simp only [map_mul]
      rw [hq, mvpoly_poly_eq_lem_1468, hc j]
  refine CommRingCat.hom_ext (RingHom.ext fun z => ?_)
  have h := key ((mvpolyPolyDef_478 k m).inv.hom z)
  rwa [schemes_curves_eq_lem_1176] at h

private theorem schemes_curves_eq_lem_380 (t : Γ(Spec (CommRingCat.of k), ⊤)) :
    ((schemesCurvesDef_616 k m S s).appTop).hom (((schemesCurvesDef_378 k m).appTop).hom t)
      = ((schemesCurvesDef_378 k m).appTop).hom t := by
  have h : ((schemesCurvesDef_616 k m S s ≫ schemesCurvesDef_378 k m).appTop).hom t
      = ((schemesCurvesDef_378 k m).appTop).hom t :=
    congrArg (fun φ : schemeDef_144 k m ⟶ Spec (CommRingCat.of k) => (φ.appTop).hom t)
      (schemes_curves_eq_lem_2800 k m S s)
  rw [schemes_curves_eq_of_scheme_lem_858] at h
  exact h

private theorem schemes_curves_eq_lem_2384 (B : SchemesCurvesNs294 π c S s) (z : Γ(schemeDef_144 k m, ⊤)) :
    (B.artin_galois_eq_lem_7100.map.appTop).hom (((schemesCurvesDef_616 k m S s).appTop).hom z)
      = ((π.resLE U B.domain B.prop_fld_1928).appTop).hom ((c.map.appTop).hom z) := by
  have h : ((B.artin_galois_eq_lem_7100.map ≫ schemesCurvesDef_616 k m S s).appTop).hom z
      = ((π.resLE U B.domain B.prop_fld_1928 ≫ c.map).appTop).hom z :=
    congrArg (fun φ : B.domain.toScheme ⟶ schemeDef_144 k m => (φ.appTop).hom z) B.comm
  rw [schemes_curves_eq_of_scheme_lem_858, schemes_curves_eq_of_scheme_lem_858] at h
  exact h

private theorem scheme_eq_lem_126 {Y : Scheme.{u}} {q : Y ⟶ Spec (CommRingCat.of k)}
    {W : Y.Opens} (d : SchemesCurvesNs632 q W m) (t : Γ(Spec (CommRingCat.of k), ⊤)) :
    W.topIso.hom.hom ((d.map.appTop).hom (((schemesCurvesDef_378 k m).appTop).hom t))
      = schemeDef_282 k q W (((Scheme.ΓSpecIso (CommRingCat.of k)).hom).hom t) := by
  have ha : mvpolyPolyDef_404 k m
      (MvPolynomial.C (((Scheme.ΓSpecIso (CommRingCat.of k)).hom).hom t))
      = ((schemesCurvesDef_378 k m).appTop).hom t := by
    rw [← schemes_curves_eq_of_mvpoly_poly_lem_26 k m, mvpoly_poly_scheme_eq_lem_36, schemes_curves_eq_lem_3728]
  rw [← ha]
  exact SchemesCurvesNs632.mvpoly_poly_eq_lem_2418 d _

private def mvpolyPolyIdealDef_126 (B : SchemesCurvesNs294 π c S s) :
    Γ(X, U) →+*
      (MvPolynomial (ULift.{u} (Fin m)) Γ(X, U) ⧸ Ideal.span (Set.range B.mvpolyPolyDef_1356)) :=
  (Ideal.Quotient.mk (Ideal.span (Set.range B.mvpolyPolyDef_1356))).comp MvPolynomial.C

private theorem mvpoly_poly_ideal_eq_lem_142 (B : SchemesCurvesNs294 π c S s) (y : Γ(X, U)) :
    mvpolyPolyIdealDef_126 B y = Ideal.Quotient.mk (Ideal.span (Set.range B.mvpolyPolyDef_1356)) (MvPolynomial.C y) := rfl

private theorem schemes_curves_eq_lem_3560 (B : SchemesCurvesNs294 π c S s) (y : Γ(X, U)) :
    B.mvpolyPolyIdealDef_12 (mvpolyPolyIdealDef_126 B y) = (π.appLE U B.domain B.prop_fld_1928).hom y := by
  rw [mvpoly_poly_ideal_eq_lem_142, ideal_eq_of_mvpoly_poly_lem_62, mvpoly_poly_eq_lem_2540]

private def mvpolyPolyIdealDef_122 (B : SchemesCurvesNs294 π c S s) :
    Γ(schemeDef_144 k m, ⊤) ⟶
      CommRingCat.of
        (MvPolynomial (ULift.{u} (Fin m)) Γ(X, U) ⧸ Ideal.span (Set.range B.mvpolyPolyDef_1356)) :=
  CommRingCat.ofHom
    ((MvPolynomial.eval₂Hom ((mvpolyPolyIdealDef_126 B).comp (schemeDef_282 k p U))
        (fun i : ULift.{u} (Fin m) =>
          Ideal.Quotient.mk (Ideal.span (Set.range B.mvpolyPolyDef_1356)) (MvPolynomial.X i))).comp
      (mvpolyPolyDef_478 k m).inv.hom)

private def mvpolyPolyIdealDef_76 (B : SchemesCurvesNs294 π c S s) :
    Γ(U.toScheme, ⊤) ⟶
      CommRingCat.of
        (MvPolynomial (ULift.{u} (Fin m)) Γ(X, U) ⧸ Ideal.span (Set.range B.mvpolyPolyDef_1356)) :=
  CommRingCat.ofHom ((mvpolyPolyIdealDef_126 B).comp (U.topIso.hom.hom))

private theorem mvpoly_poly_eq_of_scheme_lem_4 (B : SchemesCurvesNs294 π c S s) (y : Γ(U.toScheme, ⊤)) :
    (mvpolyPolyIdealDef_76 B).hom y
      = Ideal.Quotient.mk (Ideal.span (Set.range B.mvpolyPolyDef_1356))
        (MvPolynomial.C (U.topIso.hom.hom y)) := rfl

private theorem mvpoly_poly_ideal_eq_lem_106 (B : SchemesCurvesNs294 π c S s) (j : Fin m) :
    (mvpolyPolyIdealDef_122 B).hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m)))
      = Ideal.Quotient.mk (Ideal.span (Set.range B.mvpolyPolyDef_1356))
        (MvPolynomial.X (ULift.up j : ULift.{u} (Fin m))) := by
  have h : (mvpolyPolyDef_478 k m).inv.hom
      (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m)))
      = MvPolynomial.X (ULift.up j : ULift.{u} (Fin m)) := by
    rw [← mvpoly_poly_eq_lem_1468 k m (ULift.up j : ULift.{u} (Fin m)), schemes_curves_eq_lem_3728]
  have h2 : (mvpolyPolyIdealDef_122 B).hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m)))
      = (MvPolynomial.eval₂Hom ((mvpolyPolyIdealDef_126 B).comp (schemeDef_282 k p U))
          (fun i : ULift.{u} (Fin m) =>
            Ideal.Quotient.mk (Ideal.span (Set.range B.mvpolyPolyDef_1356)) (MvPolynomial.X i)))
        ((mvpolyPolyDef_478 k m).inv.hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m)))) := rfl
  rw [h2, h, MvPolynomial.eval₂Hom_X']

private theorem scheme_eq_lem_252 (B : SchemesCurvesNs294 π c S s)
    (t : Γ(Spec (CommRingCat.of k), ⊤)) :
    (mvpolyPolyIdealDef_122 B).hom (((schemesCurvesDef_378 k m).appTop).hom t)
      = mvpolyPolyIdealDef_126 B (schemeDef_282 k p U
          (((Scheme.ΓSpecIso (CommRingCat.of k)).hom).hom t)) := by
  have ha : (mvpolyPolyDef_478 k m).hom.hom
      (MvPolynomial.C (((Scheme.ΓSpecIso (CommRingCat.of k)).hom).hom t))
      = ((schemesCurvesDef_378 k m).appTop).hom t := by
    rw [mvpoly_poly_scheme_eq_lem_36, schemes_curves_eq_lem_3728]
  have h : (mvpolyPolyDef_478 k m).inv.hom (((schemesCurvesDef_378 k m).appTop).hom t)
      = MvPolynomial.C (((Scheme.ΓSpecIso (CommRingCat.of k)).hom).hom t) := by
    rw [← ha, schemes_curves_eq_lem_3728]
  have h2 : (mvpolyPolyIdealDef_122 B).hom (((schemesCurvesDef_378 k m).appTop).hom t)
      = (MvPolynomial.eval₂Hom ((mvpolyPolyIdealDef_126 B).comp (schemeDef_282 k p U))
          (fun i : ULift.{u} (Fin m) =>
            Ideal.Quotient.mk (Ideal.span (Set.range B.mvpolyPolyDef_1356)) (MvPolynomial.X i)))
        ((mvpolyPolyDef_478 k m).inv.hom (((schemesCurvesDef_378 k m).appTop).hom t)) := rfl
  rw [h2, h, MvPolynomial.eval₂Hom_C]
  rfl

private theorem mvpoly_poly_ideal_eq_lem_56 (B : SchemesCurvesNs294 π c S s) (j : Fin m) :
    (mvpolyPolyIdealDef_76 B).hom
        ((c.map.appTop).hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m))))
      = Ideal.Quotient.mk (Ideal.span (Set.range B.mvpolyPolyDef_1356))
        (MvPolynomial.C (c.artinGaloisDef_50 j)) := by
  rw [mvpoly_poly_eq_of_scheme_lem_4, ← SchemesCurvesNs632.schemes_curves_eq_lem_2450 c j]

private theorem mvpoly_poly_ideal_ne_lem_2 (B : SchemesCurvesNs294 π c S s) (j : Fin m) :
    Ideal.Quotient.mk (Ideal.span (Set.range B.mvpolyPolyDef_1356))
        ((if j ∈ S ∧ j ≠ s then
            MvPolynomial.X (ULift.up j : ULift.{u} (Fin m)) *
              MvPolynomial.X (ULift.up s : ULift.{u} (Fin m))
          else MvPolynomial.X (ULift.up j : ULift.{u} (Fin m))) :
            MvPolynomial (ULift.{u} (Fin m)) Γ(X, U))
      = Ideal.Quotient.mk (Ideal.span (Set.range B.mvpolyPolyDef_1356))
        (MvPolynomial.C (c.artinGaloisDef_50 j)) := by
  have h : Ideal.Quotient.mk (Ideal.span (Set.range B.mvpolyPolyDef_1356)) (B.mvpolyPolyDef_1356 j) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, rfl⟩)
  rw [mvpoly_poly_ne_lem_4, map_sub, sub_eq_zero] at h
  exact h

private theorem schemes_curves_eq_lem_1270 (B : SchemesCurvesNs294 π c S s) :
    (schemesCurvesDef_616 k m S s).appTop ≫ mvpolyPolyIdealDef_122 B = c.map.appTop ≫ mvpolyPolyIdealDef_76 B := by
  refine schemes_curves_eq_lem_3400 k m _ _ (fun t => ?_) (fun j => ?_)
  · rw [schemes_curves_eq_lem_3890, schemes_curves_eq_lem_3890, schemes_curves_eq_lem_380,
      scheme_eq_lem_252, mvpoly_poly_eq_of_scheme_lem_4, scheme_eq_lem_126 c t]
    rfl
  · rw [schemes_curves_eq_lem_3890, schemes_curves_eq_lem_3890, mvpoly_poly_ideal_eq_lem_56]
    by_cases h_mem_hyp_3684 : j ∈ S
    · by_cases hjs : j = s
      · subst hjs
        rw [schemes_curves_eq_lem_2066, mvpoly_poly_ideal_eq_lem_106]
        have hrel := mvpoly_poly_ideal_ne_lem_2 B j
        rw [if_neg (by simp)] at hrel
        exact hrel
      · rw [schemes_curves_eq_lem_4078 k m S s j h_mem_hyp_3684 hjs, map_mul, mvpoly_poly_ideal_eq_lem_106,
          mvpoly_poly_ideal_eq_lem_106, ← map_mul]
        have hrel := mvpoly_poly_ideal_ne_lem_2 B j
        rw [if_pos ⟨h_mem_hyp_3684, hjs⟩] at hrel
        exact hrel
    · rw [schemes_curves_eq_lem_2130 k m S s j h_mem_hyp_3684, mvpoly_poly_ideal_eq_lem_106]
      have hrel := mvpoly_poly_ideal_ne_lem_2 B j
      rw [if_neg (by tauto)] at hrel
      exact hrel

private theorem bij_prop_lem_10 (B : SchemesCurvesNs294 π c S s)
    (hU : IsAffineOpen U)
    (hB : IsPullback B.artin_galois_eq_lem_7100.map (π.resLE U B.domain B.prop_fld_1928) (schemesCurvesDef_616 k m S s) c.map) :
    Function.Bijective B.mvpolyPolyIdealDef_12 := by
  have h_step_hyp_37136 : IsAffine U.toScheme := hU
  have h_step_hyp_63032 : IsAffine (CategoryTheory.Limits.pullback (schemesCurvesDef_616 k m S s) c.map) :=
    inferInstance
  have h_step_hyp_39594 : IsAffine B.domain.toScheme := IsAffine.of_isIso hB.isoPullback.hom
  have HP : IsPushout (schemesCurvesDef_616 k m S s).appTop c.map.appTop B.artin_galois_eq_lem_7100.map.appTop
      (π.resLE U B.domain B.prop_fld_1928).appTop :=
    AlgebraicGeometry.isPushout_appTop_of_isPullback hB
  obtain ⟨Δ, hinl, hinr⟩ :
      ∃ Δ : Γ(B.domain.toScheme, ⊤) ⟶
          CommRingCat.of
            (MvPolynomial (ULift.{u} (Fin m)) Γ(X, U) ⧸ Ideal.span (Set.range B.mvpolyPolyDef_1356)),
        B.artin_galois_eq_lem_7100.map.appTop ≫ Δ = mvpolyPolyIdealDef_122 B ∧
          (π.resLE U B.domain B.prop_fld_1928).appTop ≫ Δ = mvpolyPolyIdealDef_76 B :=
    ⟨HP.desc (mvpolyPolyIdealDef_122 B) (mvpolyPolyIdealDef_76 B) (schemes_curves_eq_lem_1270 B),
      HP.inl_desc _ _ _, HP.inr_desc _ _ _⟩
  have h_step_hyp_62528 : ∀ z, Δ.hom ((B.artin_galois_eq_lem_7100.map.appTop).hom z) = (mvpolyPolyIdealDef_122 B).hom z := by
    intro z
    have h := congrArg (fun φ => CommRingCat.Hom.hom φ z) hinl
    rw [schemes_curves_eq_lem_3890] at h
    exact h
  have h_step_hyp_48626 : ∀ y, Δ.hom (((π.resLE U B.domain B.prop_fld_1928).appTop).hom y)
      = (mvpolyPolyIdealDef_76 B).hom y := by
    intro y
    have h := congrArg (fun φ => CommRingCat.Hom.hom φ y) hinr
    rw [schemes_curves_eq_lem_3890] at h
    exact h
  have h_le_hyp_8330 : Δ ≫ CommRingCat.ofHom B.mvpolyPolyIdealDef_12 = B.domain.topIso.hom := by
    refine HP.hom_ext ?_ ?_
    · rw [← Category.assoc, hinl]
      refine schemes_curves_eq_lem_3400 k m _ _ (fun t => ?_) (fun j => ?_)
      · rw [schemes_curves_eq_lem_3890, schemes_curves_eq_lem_3890, scheme_eq_lem_252,
          ← scheme_eq_lem_126 c t, CommRingCat.hom_ofHom, schemes_curves_eq_lem_3560,
          schemes_curves_eq_of_scheme_lem_788 π U B.domain B.prop_fld_1928,
          ← schemes_curves_eq_lem_2384 B (((schemesCurvesDef_378 k m).appTop).hom t),
          schemes_curves_eq_lem_380]
      · rw [schemes_curves_eq_lem_3890, schemes_curves_eq_lem_3890, mvpoly_poly_ideal_eq_lem_106,
          CommRingCat.hom_ofHom, ideal_eq_of_mvpoly_poly_lem_62, mvpoly_poly_eq_lem_2202, SchemesCurvesNs632.schemes_curves_eq_lem_2450 B.artin_galois_eq_lem_7100 j]
    · rw [← Category.assoc, hinr]
      refine CommRingCat.hom_ext (RingHom.ext fun y => ?_)
      rw [schemes_curves_eq_lem_3890, schemes_curves_eq_lem_3890, CommRingCat.hom_ofHom,
        mvpoly_poly_eq_of_scheme_lem_4, ideal_eq_of_mvpoly_poly_lem_62, mvpoly_poly_eq_lem_2540,
        schemes_curves_eq_of_scheme_lem_788 π U B.domain B.prop_fld_1928]
  have h_step_hyp_14602 : ∀ z, B.mvpolyPolyIdealDef_12 (Δ.hom z) = B.domain.topIso.hom.hom z := by
    intro z
    have h := congrArg (fun φ => CommRingCat.Hom.hom φ z) h_le_hyp_8330
    rw [schemes_curves_eq_lem_3890] at h
    exact h
  have h_eq_hyp_6194 : (Δ.hom).comp ((B.domain.topIso.inv.hom).comp B.mvpolyPolyIdealDef_12)
      = RingHom.id _ := by
    refine Ideal.Quotient.ringHom_ext ?_
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [ideal_eq_of_mvpoly_poly_lem_62, mvpoly_poly_eq_lem_2540, schemes_curves_eq_of_scheme_lem_1112, h_step_hyp_48626, mvpoly_poly_eq_of_scheme_lem_4,
        schemes_curves_eq_lem_1176]
    · obtain ⟨j⟩ := i
      simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [ideal_eq_of_mvpoly_poly_lem_62, mvpoly_poly_eq_lem_2202, SchemesCurvesNs632.schemes_curves_eq_lem_2450 B.artin_galois_eq_lem_7100 j, schemes_curves_eq_lem_3728,
        h_step_hyp_62528, mvpoly_poly_ideal_eq_lem_106]
  have h_step_hyp_35304 : ∀ q, Δ.hom (B.domain.topIso.inv.hom (B.mvpolyPolyIdealDef_12 q)) = q := by
    intro q
    have h := RingHom.congr_fun h_eq_hyp_6194 q
    simpa only [RingHom.comp_apply, RingHom.id_apply] using h
  refine ⟨fun x y hxy => ?_, fun y => ⟨Δ.hom (B.domain.topIso.inv.hom y), ?_⟩⟩
  · rw [← h_step_hyp_35304 x, ← h_step_hyp_35304 y, hxy]
  · rw [h_step_hyp_14602, schemes_curves_eq_lem_1176]

theorem surj_prop_lem_66 (B : SchemesCurvesNs294 π c S s) (hU : IsAffineOpen U)
    (hB : IsPullback B.artin_galois_eq_lem_7100.map (π.resLE U B.domain B.prop_fld_1928) (schemesCurvesDef_616 k m S s) c.map) :
    Function.Surjective B.mvpolyPolyDef_86 := by
  intro y
  obtain ⟨q, hq⟩ := (bij_prop_lem_10 B hU hB).2 y
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact ⟨a, hq⟩

theorem ideal_eq_lem_442 (B : SchemesCurvesNs294 π c S s) (hU : IsAffineOpen U)
    (hB : IsPullback B.artin_galois_eq_lem_7100.map (π.resLE U B.domain B.prop_fld_1928) (schemesCurvesDef_616 k m S s) c.map) :
    RingHom.ker B.mvpolyPolyDef_86 = Ideal.span (Set.range B.mvpolyPolyDef_1356) := by
  refine le_antisymm ?_ ?_
  · intro a ha
    have h0 : B.mvpolyPolyIdealDef_12 (Ideal.Quotient.mk (Ideal.span (Set.range B.mvpolyPolyDef_1356)) a) = 0 := by
      rw [ideal_eq_of_mvpoly_poly_lem_62]
      exact RingHom.mem_ker.mp ha
    have h1 : Ideal.Quotient.mk (Ideal.span (Set.range B.mvpolyPolyDef_1356)) a = 0 :=
      (bij_prop_lem_10 B hU hB).1 (by rw [h0, map_zero])
    exact (Ideal.Quotient.eq_zero_iff_mem).mp h1
  · intro a ha
    exact RingHom.mem_ker.mpr (B.schemes_curves_eq_zero_of_mvpoly_poly_lem_18 a ha)

theorem bij_prop_lem_38 (B : SchemesCurvesNs294 π c S s) (hU : IsAffineOpen U)
    (hB : IsPullback B.artin_galois_eq_lem_7100.map (π.resLE U B.domain B.prop_fld_1928) (schemesCurvesDef_616 k m S s) c.map) :
    Function.Bijective B.mvpolyPolyIdealDef_12 :=
  bij_prop_lem_10 B hU hB

end SchemesCurvesNs294

end SchemesCurvesNs936

end
