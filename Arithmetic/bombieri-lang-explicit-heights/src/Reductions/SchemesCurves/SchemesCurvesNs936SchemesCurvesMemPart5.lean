import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq184
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs294
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart31
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPolyIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart76
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

variable {X X₁ : Scheme.{u}} {k : Type u} [Field k]
  {p : X ⟶ Spec (CommRingCat.of k)} {π : X₁ ⟶ X} {U : X.Opens} {m : ℕ}
  {c : SchemesCurvesNs632 p U m} {S : Finset (Fin m)} {s : Fin m}

theorem schemes_curves_mem_of_ideal_lem_46 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (IsConvexMeasureExistsPred82 : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S) (i : Fin m) (hi : i ∈ S) :
    c.artinGaloisDef_50 i ∈ Z.ideal ⟨U, hU⟩ := by
  rw [SchemesCurvesNs632.ideal_eq_lem_158 c hU Z S IsConvexMeasureExistsPred82]
  exact Ideal.subset_span (Set.mem_image_of_mem c.artinGaloisDef_50 (Finset.mem_coe.mpr hi))

theorem ideal_eq_zero_lem_12 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (IsConvexMeasureExistsPred82 : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S) (i : Fin m) (hi : i ∈ S) :
    (Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) (c.artinGaloisDef_50 i) = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact schemes_curves_mem_of_ideal_lem_46 hU Z IsConvexMeasureExistsPred82 i hi

theorem schemes_curves_prop_lem_1530 (hU : IsAffineOpen U) (B : SchemesCurvesNs294 π c S s)
    (hB : IsPullback B.artin_galois_eq_lem_7100.map (π.resLE U B.domain B.prop_fld_1928) (schemesCurvesDef_616 k m S s) c.map) :
    IsAffineOpen B.domain := by
  have h_step_hyp_37136 : IsAffine U.toScheme := hU
  have hA : IsAffine (schemeDef_144 k m) := inferInstance
  have hP : IsAffine (Limits.pullback (schemesCurvesDef_616 k m S s) c.map) := inferInstance
  exact IsAffine.of_isIso hB.isoPullback.hom

private theorem ideal_eq_zero_lem_30 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (IsConvexMeasureExistsPred82 : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S) (B : SchemesCurvesNs294 π c S s) :
    ∀ a ∈ Z.ideal ⟨U, hU⟩,
      ((Ideal.Quotient.mk (Ideal.span {B.artin_galois_eq_lem_7100.artinGaloisDef_50 s})).comp
          (π.appLE U B.domain B.prop_fld_1928).hom) a = 0 := by
  have key : Ideal.span (c.artinGaloisDef_50 '' (S : Set (Fin m))) ≤
      Ideal.comap (π.appLE U B.domain B.prop_fld_1928).hom
        (Ideal.span {B.artin_galois_eq_lem_7100.artinGaloisDef_50 s}) := by
    rw [Ideal.span_le]
    rintro x ⟨i, hi, rfl⟩
    have hmem : (π.appLE U B.domain B.prop_fld_1928).hom (c.artinGaloisDef_50 i) ∈
        Ideal.span {B.artin_galois_eq_lem_7100.artinGaloisDef_50 s} := by
      by_cases his : i = s
      · subst his
        rw [SchemesCurvesNs294.schemes_curves_eq_lem_3006 B]
        exact Ideal.mem_span_singleton_self _
      · rw [SchemesCurvesNs294.schemes_curves_eq_lem_856 B i (Finset.mem_coe.mp hi) his]
        exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    exact hmem
  intro a ha
  rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
  rw [SchemesCurvesNs632.ideal_eq_lem_158 c hU Z S IsConvexMeasureExistsPred82] at ha
  exact Ideal.mem_comap.mp (key ha)

def idealIdealDef_10 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (IsConvexMeasureExistsPred82 : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S) (B : SchemesCurvesNs294 π c S s) (_hs : s ∈ S) :
    (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) →+* (Γ(X₁, B.domain) ⧸ Ideal.span {B.artin_galois_eq_lem_7100.artinGaloisDef_50 s}) :=
  Ideal.Quotient.lift (Z.ideal ⟨U, hU⟩)
    ((Ideal.Quotient.mk (Ideal.span {B.artin_galois_eq_lem_7100.artinGaloisDef_50 s})).comp
      (π.appLE U B.domain B.prop_fld_1928).hom)
    (ideal_eq_zero_lem_30 hU Z IsConvexMeasureExistsPred82 B)

theorem ideal_eq_lem_336 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (IsConvexMeasureExistsPred82 : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S) (B : SchemesCurvesNs294 π c S s) (hs : s ∈ S)
    (a : Γ(X, U)) :
    idealIdealDef_10 hU Z IsConvexMeasureExistsPred82 B hs ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) a) =
      (Ideal.Quotient.mk (Ideal.span {B.artin_galois_eq_lem_7100.artinGaloisDef_50 s}))
        ((π.appLE U B.domain B.prop_fld_1928).hom a) :=
  rfl

def mvpolyPolyIdealDef_130 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (IsConvexMeasureExistsPred82 : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S) (B : SchemesCurvesNs294 π c S s) (hs : s ∈ S) :
    MvPolynomial ↥(S.erase s) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) →+*
      (Γ(X₁, B.domain) ⧸ Ideal.span {B.artin_galois_eq_lem_7100.artinGaloisDef_50 s}) :=
  MvPolynomial.eval₂Hom (idealIdealDef_10 hU Z IsConvexMeasureExistsPred82 B hs)
    (fun t => (Ideal.Quotient.mk (Ideal.span {B.artin_galois_eq_lem_7100.artinGaloisDef_50 s})) (B.artin_galois_eq_lem_7100.artinGaloisDef_50 t.1))

theorem mvpoly_poly_eq_of_ideal_lem_2 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (IsConvexMeasureExistsPred82 : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S) (B : SchemesCurvesNs294 π c S s) (hs : s ∈ S)
    (r : Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) :
    mvpolyPolyIdealDef_130 hU Z IsConvexMeasureExistsPred82 B hs (MvPolynomial.C r) = idealIdealDef_10 hU Z IsConvexMeasureExistsPred82 B hs r :=
  MvPolynomial.eval₂Hom_C _ _ r

theorem mvpoly_poly_ideal_eq_lem_12 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (IsConvexMeasureExistsPred82 : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S) (B : SchemesCurvesNs294 π c S s) (hs : s ∈ S)
    (t : ↥(S.erase s)) :
    mvpolyPolyIdealDef_130 hU Z IsConvexMeasureExistsPred82 B hs (MvPolynomial.X t) =
      (Ideal.Quotient.mk (Ideal.span {B.artin_galois_eq_lem_7100.artinGaloisDef_50 s})) (B.artin_galois_eq_lem_7100.artinGaloisDef_50 t.1) :=
  MvPolynomial.eval₂Hom_X' _ _ t

private def mvpolyPolyIdealDef_88 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (cc : SchemesCurvesNs632 p U m) (CoreArithmeticNs3092 : Finset (Fin m)) (matrixLinearDef_1370 : Fin m) (j : Fin m) :
    MvPolynomial ↥(CoreArithmeticNs3092.erase matrixLinearDef_1370) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) :=
  if h : j ∈ CoreArithmeticNs3092.erase matrixLinearDef_1370 then MvPolynomial.X ⟨j, h⟩
  else MvPolynomial.C ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) (cc.artinGaloisDef_50 j))

private theorem mvpoly_poly_eq_of_ideal_lem_6 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (cc : SchemesCurvesNs632 p U m) (CoreArithmeticNs3092 : Finset (Fin m)) (matrixLinearDef_1370 : Fin m) (j : Fin m)
    (h : j ∈ CoreArithmeticNs3092.erase matrixLinearDef_1370) :
    mvpolyPolyIdealDef_88 hU Z cc CoreArithmeticNs3092 matrixLinearDef_1370 j = MvPolynomial.X ⟨j, h⟩ :=
  dif_pos h

private theorem mvpoly_poly_ideal_eq_lem_18 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (cc : SchemesCurvesNs632 p U m) (CoreArithmeticNs3092 : Finset (Fin m)) (matrixLinearDef_1370 : Fin m) (j : Fin m)
    (h : j ∉ CoreArithmeticNs3092.erase matrixLinearDef_1370) :
    mvpolyPolyIdealDef_88 hU Z cc CoreArithmeticNs3092 matrixLinearDef_1370 j =
      MvPolynomial.C ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) (cc.artinGaloisDef_50 j)) :=
  dif_neg h

private def mvpolyPolyIdealDef_182 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (cc : SchemesCurvesNs632 p U m) (CoreArithmeticNs3092 : Finset (Fin m)) (matrixLinearDef_1370 : Fin m) :
    MvPolynomial (ULift.{u} (Fin m)) Γ(X, U) →+*
      MvPolynomial ↥(CoreArithmeticNs3092.erase matrixLinearDef_1370) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) :=
  MvPolynomial.eval₂Hom
    ((MvPolynomial.C : (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) →+*
        MvPolynomial ↥(CoreArithmeticNs3092.erase matrixLinearDef_1370) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩)).comp
      (Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)))
    (fun i => mvpolyPolyIdealDef_88 hU Z cc CoreArithmeticNs3092 matrixLinearDef_1370 i.down)

private theorem mvpoly_poly_ideal_eq_lem_92 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (cc : SchemesCurvesNs632 p U m) (CoreArithmeticNs3092 : Finset (Fin m)) (matrixLinearDef_1370 : Fin m) (a : Γ(X, U)) :
    mvpolyPolyIdealDef_182 hU Z cc CoreArithmeticNs3092 matrixLinearDef_1370 (MvPolynomial.C a) =
      MvPolynomial.C ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) a) :=
  MvPolynomial.eval₂Hom_C _ _ a

private theorem mvpoly_poly_eq_of_ideal_lem (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (cc : SchemesCurvesNs632 p U m) (CoreArithmeticNs3092 : Finset (Fin m)) (matrixLinearDef_1370 : Fin m) (j : Fin m) :
    mvpolyPolyIdealDef_182 hU Z cc CoreArithmeticNs3092 matrixLinearDef_1370 (MvPolynomial.X (ULift.up j)) = mvpolyPolyIdealDef_88 hU Z cc CoreArithmeticNs3092 matrixLinearDef_1370 j :=
  MvPolynomial.eval₂Hom_X' _ _ (ULift.up j)

private theorem schemes_curves_eq_zero_of_ideal_lem_14 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (IsConvexMeasureExistsPred82 : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S) (B : SchemesCurvesNs294 π c S s) (hs : s ∈ S)
    (i : Fin m) :
    mvpolyPolyIdealDef_182 hU Z c S s (B.mvpolyPolyDef_1356 i) = 0 := by
  have hpr : B.mvpolyPolyDef_1356 i =
      (if i ∈ S ∧ i ≠ s then
          MvPolynomial.X (ULift.up i) * MvPolynomial.X (ULift.up s)
        else MvPolynomial.X (ULift.up i)) - MvPolynomial.C (c.artinGaloisDef_50 i) := rfl
  have h_step_hyp_1964 : s ∉ S.erase s := fun hc => (Finset.mem_erase.mp hc).1 rfl
  rw [hpr]
  by_cases h : i ∈ S ∧ i ≠ s
  · rw [if_pos h, map_sub, map_mul, mvpoly_poly_eq_of_ideal_lem, mvpoly_poly_eq_of_ideal_lem, mvpoly_poly_ideal_eq_lem_92,
      mvpoly_poly_ideal_eq_lem_18 hU Z c S s s h_step_hyp_1964,
      ideal_eq_zero_lem_12 hU Z IsConvexMeasureExistsPred82 s hs, ideal_eq_zero_lem_12 hU Z IsConvexMeasureExistsPred82 i h.1, map_zero,
      mul_zero, sub_zero]
  · have hnot : i ∉ S.erase s := fun hc =>
      h ⟨(Finset.mem_erase.mp hc).2, (Finset.mem_erase.mp hc).1⟩
    rw [if_neg h, map_sub, mvpoly_poly_eq_of_ideal_lem, mvpoly_poly_ideal_eq_lem_92,
      mvpoly_poly_ideal_eq_lem_18 hU Z c S s i hnot, sub_self]

private theorem ideal_eq_zero_lem_2 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (IsConvexMeasureExistsPred82 : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S) (B : SchemesCurvesNs294 π c S s) (hs : s ∈ S) :
    ∀ a ∈ Ideal.span (Set.range B.mvpolyPolyDef_1356), mvpolyPolyIdealDef_182 hU Z c S s a = 0 := by
  have hsub : Ideal.span (Set.range B.mvpolyPolyDef_1356) ≤ RingHom.ker (mvpolyPolyIdealDef_182 hU Z c S s) := by
    rw [Ideal.span_le]
    rintro x ⟨i, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker]
    exact schemes_curves_eq_zero_of_ideal_lem_14 hU Z IsConvexMeasureExistsPred82 B hs i
  intro a ha
  exact RingHom.mem_ker.mp (hsub ha)

private def mvpolyPolyIdealDef_168 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (IsConvexMeasureExistsPred82 : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S) (B : SchemesCurvesNs294 π c S s) (hs : s ∈ S)
    (hB : IsPullback B.artin_galois_eq_lem_7100.map (π.resLE U B.domain B.prop_fld_1928) (schemesCurvesDef_616 k m S s) c.map) :
    Γ(X₁, B.domain) →+* MvPolynomial ↥(S.erase s) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) :=
  (Ideal.Quotient.lift (Ideal.span (Set.range B.mvpolyPolyDef_1356)) (mvpolyPolyIdealDef_182 hU Z c S s)
      (ideal_eq_zero_lem_2 hU Z IsConvexMeasureExistsPred82 B hs)).comp
    (RingEquiv.ofBijective B.mvpolyPolyIdealDef_12 (B.bij_prop_lem_38 hU hB)).symm.toRingHom

private theorem schemes_curves_eq_of_mvpoly_poly_lem_114 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (IsConvexMeasureExistsPred82 : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S) (B : SchemesCurvesNs294 π c S s) (hs : s ∈ S)
    (hB : IsPullback B.artin_galois_eq_lem_7100.map (π.resLE U B.domain B.prop_fld_1928) (schemesCurvesDef_616 k m S s) c.map)
    (f : MvPolynomial (ULift.{u} (Fin m)) Γ(X, U)) :
    mvpolyPolyIdealDef_168 hU Z IsConvexMeasureExistsPred82 B hs hB (B.mvpolyPolyDef_86 f) = mvpolyPolyIdealDef_182 hU Z c S s f := by
  have h1 : (RingEquiv.ofBijective B.mvpolyPolyIdealDef_12 (B.bij_prop_lem_38 hU hB)).symm
      (B.mvpolyPolyDef_86 f) = (Ideal.Quotient.mk (Ideal.span (Set.range B.mvpolyPolyDef_1356))) f := by
    apply (RingEquiv.ofBijective B.mvpolyPolyIdealDef_12 (B.bij_prop_lem_38 hU hB)).injective
    rw [RingEquiv.apply_symm_apply]
    exact (SchemesCurvesNs294.ideal_eq_of_mvpoly_poly_lem_62 B f).symm
  have h2 : mvpolyPolyIdealDef_168 hU Z IsConvexMeasureExistsPred82 B hs hB (B.mvpolyPolyDef_86 f)
      = (Ideal.Quotient.lift (Ideal.span (Set.range B.mvpolyPolyDef_1356)) (mvpolyPolyIdealDef_182 hU Z c S s)
          (ideal_eq_zero_lem_2 hU Z IsConvexMeasureExistsPred82 B hs))
          ((RingEquiv.ofBijective B.mvpolyPolyIdealDef_12 (B.bij_prop_lem_38 hU hB)).symm
            (B.mvpolyPolyDef_86 f)) := rfl
  simp only [h2, h1, Ideal.Quotient.lift_mk]

private theorem schemes_curves_eq_of_ideal_lem_50 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (IsConvexMeasureExistsPred82 : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S) (B : SchemesCurvesNs294 π c S s) (hs : s ∈ S)
    (hB : IsPullback B.artin_galois_eq_lem_7100.map (π.resLE U B.domain B.prop_fld_1928) (schemesCurvesDef_616 k m S s) c.map)
    (i : Fin m) :
    mvpolyPolyIdealDef_168 hU Z IsConvexMeasureExistsPred82 B hs hB (B.artin_galois_eq_lem_7100.artinGaloisDef_50 i) = mvpolyPolyIdealDef_88 hU Z c S s i := by
  rw [← SchemesCurvesNs294.mvpoly_poly_eq_lem_2202 B i, schemes_curves_eq_of_mvpoly_poly_lem_114, mvpoly_poly_eq_of_ideal_lem]

private theorem schemes_curves_eq_zero_of_ideal_lem_16 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (IsConvexMeasureExistsPred82 : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S) (B : SchemesCurvesNs294 π c S s) (hs : s ∈ S)
    (hB : IsPullback B.artin_galois_eq_lem_7100.map (π.resLE U B.domain B.prop_fld_1928) (schemesCurvesDef_616 k m S s) c.map) :
    mvpolyPolyIdealDef_168 hU Z IsConvexMeasureExistsPred82 B hs hB (B.artin_galois_eq_lem_7100.artinGaloisDef_50 s) = 0 := by
  rw [schemes_curves_eq_of_ideal_lem_50 hU Z IsConvexMeasureExistsPred82 B hs hB s,
    mvpoly_poly_ideal_eq_lem_18 hU Z c S s s (fun hc => (Finset.mem_erase.mp hc).1 rfl),
    ideal_eq_zero_lem_12 hU Z IsConvexMeasureExistsPred82 s hs, map_zero]

private def mvpolyPolyIdealDef_174 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (IsConvexMeasureExistsPred82 : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S) (B : SchemesCurvesNs294 π c S s) (hs : s ∈ S)
    (hB : IsPullback B.artin_galois_eq_lem_7100.map (π.resLE U B.domain B.prop_fld_1928) (schemesCurvesDef_616 k m S s) c.map) :
    (Γ(X₁, B.domain) ⧸ Ideal.span {B.artin_galois_eq_lem_7100.artinGaloisDef_50 s}) →+*
      MvPolynomial ↥(S.erase s) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) :=
  Ideal.Quotient.lift (Ideal.span {B.artin_galois_eq_lem_7100.artinGaloisDef_50 s}) (mvpolyPolyIdealDef_168 hU Z IsConvexMeasureExistsPred82 B hs hB)
    (by
      intro a ha
      obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      rw [map_mul, schemes_curves_eq_zero_of_ideal_lem_16 hU Z IsConvexMeasureExistsPred82 B hs hB, mul_zero])

private theorem ideal_eq_lem_210 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (IsConvexMeasureExistsPred82 : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S) (B : SchemesCurvesNs294 π c S s) (hs : s ∈ S)
    (hB : IsPullback B.artin_galois_eq_lem_7100.map (π.resLE U B.domain B.prop_fld_1928) (schemesCurvesDef_616 k m S s) c.map)
    (a : Γ(X₁, B.domain)) :
    mvpolyPolyIdealDef_174 hU Z IsConvexMeasureExistsPred82 B hs hB ((Ideal.Quotient.mk (Ideal.span {B.artin_galois_eq_lem_7100.artinGaloisDef_50 s})) a)
      = mvpolyPolyIdealDef_168 hU Z IsConvexMeasureExistsPred82 B hs hB a :=
  rfl

theorem bij_prop_of_ideal_lem_4 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (IsConvexMeasureExistsPred82 : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S) (B : SchemesCurvesNs294 π c S s) (hs : s ∈ S)
    (hB : IsPullback B.artin_galois_eq_lem_7100.map (π.resLE U B.domain B.prop_fld_1928) (schemesCurvesDef_616 k m S s) c.map) :
    Function.Bijective (mvpolyPolyIdealDef_130 hU Z IsConvexMeasureExistsPred82 B hs) := by
  have hcomp : (mvpolyPolyIdealDef_130 hU Z IsConvexMeasureExistsPred82 B hs).comp (mvpolyPolyIdealDef_182 hU Z c S s)
      = (Ideal.Quotient.mk (Ideal.span {B.artin_galois_eq_lem_7100.artinGaloisDef_50 s})).comp B.mvpolyPolyDef_86 := by
    refine MvPolynomial.ringHom_ext ?_ ?_
    · intro a
      simp only [RingHom.comp_apply]
      rw [mvpoly_poly_ideal_eq_lem_92, SchemesCurvesNs294.mvpoly_poly_eq_lem_2540 B a, mvpoly_poly_eq_of_ideal_lem_2, ideal_eq_lem_336]
    · rintro ⟨i⟩
      simp only [RingHom.comp_apply]
      rw [mvpoly_poly_eq_of_ideal_lem, SchemesCurvesNs294.mvpoly_poly_eq_lem_2202 B i]
      by_cases h : i ∈ S.erase s
      · rw [mvpoly_poly_eq_of_ideal_lem_6 hU Z c S s i h, mvpoly_poly_ideal_eq_lem_12]
      · have h_zmod_eq_hyp_14 : (π.appLE U B.domain B.prop_fld_1928).hom (c.artinGaloisDef_50 i) = B.artin_galois_eq_lem_7100.artinGaloisDef_50 i := by
          by_cases his : i = s
          · subst his
            exact SchemesCurvesNs294.schemes_curves_eq_lem_3006 B
          · exact SchemesCurvesNs294.schemes_curves_eq_lem_2686 B i
              (fun hi => h (Finset.mem_erase.mpr ⟨his, hi⟩))
        rw [mvpoly_poly_ideal_eq_lem_18 hU Z c S s i h, mvpoly_poly_eq_of_ideal_lem_2, ideal_eq_lem_336, h_zmod_eq_hyp_14]
  constructor
  · have hleft : (mvpolyPolyIdealDef_174 hU Z IsConvexMeasureExistsPred82 B hs hB).comp (mvpolyPolyIdealDef_130 hU Z IsConvexMeasureExistsPred82 B hs)
        = RingHom.id (MvPolynomial ↥(S.erase s) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩)) := by
      refine MvPolynomial.ringHom_ext ?_ ?_
      · intro r
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
        simp only [RingHom.comp_apply, RingHom.id_apply]
        rw [mvpoly_poly_eq_of_ideal_lem_2, ideal_eq_lem_336, ideal_eq_lem_210, ← SchemesCurvesNs294.mvpoly_poly_eq_lem_2540 B a,
          schemes_curves_eq_of_mvpoly_poly_lem_114, mvpoly_poly_ideal_eq_lem_92]
      · intro t
        simp only [RingHom.comp_apply, RingHom.id_apply]
        rw [mvpoly_poly_ideal_eq_lem_12, ideal_eq_lem_210, schemes_curves_eq_of_ideal_lem_50]
        exact mvpoly_poly_eq_of_ideal_lem_6 hU Z c S s t.1 t.2
    intro x y hxy
    have hx : mvpolyPolyIdealDef_174 hU Z IsConvexMeasureExistsPred82 B hs hB ((mvpolyPolyIdealDef_130 hU Z IsConvexMeasureExistsPred82 B hs) x) = x :=
      DFunLike.congr_fun hleft x
    have hy : mvpolyPolyIdealDef_174 hU Z IsConvexMeasureExistsPred82 B hs hB ((mvpolyPolyIdealDef_130 hU Z IsConvexMeasureExistsPred82 B hs) y) = y :=
      DFunLike.congr_fun hleft y
    rw [← hx, ← hy, hxy]
  · intro y
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨f, rfl⟩ := B.surj_prop_lem_66 hU hB b
    exact ⟨mvpolyPolyIdealDef_182 hU Z c S s f, DFunLike.congr_fun hcomp f⟩

def mvpolyPolyIdealDef_106 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (IsConvexMeasureExistsPred82 : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S) (B : SchemesCurvesNs294 π c S s) (hs : s ∈ S)
    (hB : IsPullback B.artin_galois_eq_lem_7100.map (π.resLE U B.domain B.prop_fld_1928) (schemesCurvesDef_616 k m S s) c.map) :
    (Γ(X₁, B.domain) ⧸ Ideal.span {B.artin_galois_eq_lem_7100.artinGaloisDef_50 s}) ≃+*
      MvPolynomial ↥(S.erase s) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) :=
  (RingEquiv.ofBijective (mvpolyPolyIdealDef_130 hU Z IsConvexMeasureExistsPred82 B hs) (bij_prop_of_ideal_lem_4 hU Z IsConvexMeasureExistsPred82 B hs hB)).symm

theorem schemes_curves_eq_of_mvpoly_poly_lem_22 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (IsConvexMeasureExistsPred82 : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S) (B : SchemesCurvesNs294 π c S s) (hs : s ∈ S)
    (hB : IsPullback B.artin_galois_eq_lem_7100.map (π.resLE U B.domain B.prop_fld_1928) (schemesCurvesDef_616 k m S s) c.map)
    (f : MvPolynomial ↥(S.erase s) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩)) :
    (mvpolyPolyIdealDef_106 hU Z IsConvexMeasureExistsPred82 B hs hB).symm f = mvpolyPolyIdealDef_130 hU Z IsConvexMeasureExistsPred82 B hs f :=
  rfl

theorem mvpoly_poly_ideal_eq_lem_20 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (IsConvexMeasureExistsPred82 : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S) (B : SchemesCurvesNs294 π c S s) (hs : s ∈ S)
    (hB : IsPullback B.artin_galois_eq_lem_7100.map (π.resLE U B.domain B.prop_fld_1928) (schemesCurvesDef_616 k m S s) c.map)
    (a : Γ(X, U)) :
    mvpolyPolyIdealDef_106 hU Z IsConvexMeasureExistsPred82 B hs hB
        ((Ideal.Quotient.mk (Ideal.span {B.artin_galois_eq_lem_7100.artinGaloisDef_50 s}))
          ((π.appLE U B.domain B.prop_fld_1928).hom a)) =
      MvPolynomial.C ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) a) := by
  apply (mvpolyPolyIdealDef_106 hU Z IsConvexMeasureExistsPred82 B hs hB).symm.injective
  rw [RingEquiv.symm_apply_apply, schemes_curves_eq_of_mvpoly_poly_lem_22, mvpoly_poly_eq_of_ideal_lem_2, ideal_eq_lem_336]

theorem mvpoly_poly_ideal_eq_lem_82 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (IsConvexMeasureExistsPred82 : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S) (B : SchemesCurvesNs294 π c S s) (hs : s ∈ S)
    (hB : IsPullback B.artin_galois_eq_lem_7100.map (π.resLE U B.domain B.prop_fld_1928) (schemesCurvesDef_616 k m S s) c.map)
    (i : Fin m) (hi : i ∈ S) (his : i ≠ s) :
    mvpolyPolyIdealDef_106 hU Z IsConvexMeasureExistsPred82 B hs hB
        ((Ideal.Quotient.mk (Ideal.span {B.artin_galois_eq_lem_7100.artinGaloisDef_50 s})) (B.artin_galois_eq_lem_7100.artinGaloisDef_50 i)) =
      MvPolynomial.X ⟨i, Finset.mem_erase.mpr ⟨his, hi⟩⟩ := by
  apply (mvpolyPolyIdealDef_106 hU Z IsConvexMeasureExistsPred82 B hs hB).symm.injective
  rw [RingEquiv.symm_apply_apply, schemes_curves_eq_of_mvpoly_poly_lem_22]
  exact (mvpoly_poly_ideal_eq_lem_12 hU Z IsConvexMeasureExistsPred82 B hs ⟨i, Finset.mem_erase.mpr ⟨his, hi⟩⟩).symm

theorem ideal_eq_zero_lem_42 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (IsConvexMeasureExistsPred82 : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S) (B : SchemesCurvesNs294 π c S s) (hs : s ∈ S)
    (hB : IsPullback B.artin_galois_eq_lem_7100.map (π.resLE U B.domain B.prop_fld_1928) (schemesCurvesDef_616 k m S s) c.map) :
    mvpolyPolyIdealDef_106 hU Z IsConvexMeasureExistsPred82 B hs hB
        ((Ideal.Quotient.mk (Ideal.span {B.artin_galois_eq_lem_7100.artinGaloisDef_50 s})) (B.artin_galois_eq_lem_7100.artinGaloisDef_50 s)) = 0 := by
  have h : (Ideal.Quotient.mk (Ideal.span {B.artin_galois_eq_lem_7100.artinGaloisDef_50 s})) (B.artin_galois_eq_lem_7100.artinGaloisDef_50 s) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  rw [h, map_zero]

theorem mvpoly_poly_ideal_eq_lem_130 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (IsConvexMeasureExistsPred82 : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S) (B : SchemesCurvesNs294 π c S s) (hs : s ∈ S)
    (hB : IsPullback B.artin_galois_eq_lem_7100.map (π.resLE U B.domain B.prop_fld_1928) (schemesCurvesDef_616 k m S s) c.map)
    (i : Fin m) (hi : i ∉ S) :
    mvpolyPolyIdealDef_106 hU Z IsConvexMeasureExistsPred82 B hs hB
        ((Ideal.Quotient.mk (Ideal.span {B.artin_galois_eq_lem_7100.artinGaloisDef_50 s})) (B.artin_galois_eq_lem_7100.artinGaloisDef_50 i)) =
      MvPolynomial.C ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) (c.artinGaloisDef_50 i)) := by
  have h : B.artin_galois_eq_lem_7100.artinGaloisDef_50 i = (π.appLE U B.domain B.prop_fld_1928).hom (c.artinGaloisDef_50 i) :=
    (SchemesCurvesNs294.schemes_curves_eq_lem_2686 B i hi).symm
  rw [h]
  exact mvpoly_poly_ideal_eq_lem_20 hU Z IsConvexMeasureExistsPred82 B hs hB (c.artinGaloisDef_50 i)

theorem schemes_curves_prop_of_ideal_lem_188 (hU : IsAffineOpen U) {Z : X.IdealSheafData}
    (hπ : SchemesCurvesNs742 π Z) (IsConvexMeasureExistsPred82 : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S) (hs : s ∈ S) :
    IsAffineOpen (idealSchemeDef_106 π c S hπ IsConvexMeasureExistsPred82 s hs).domain :=
  schemes_curves_prop_lem_1530 hU (idealSchemeDef_106 π c S hπ IsConvexMeasureExistsPred82 s hs)
    (schemes_curves_prop_of_ideal_scheme_lem_334 π c S hπ IsConvexMeasureExistsPred82 s hs)

def mvpolyPolyIdealDef_124 (hU : IsAffineOpen U) {Z : X.IdealSheafData}
    (hπ : SchemesCurvesNs742 π Z) (IsConvexMeasureExistsPred82 : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S) (hs : s ∈ S) :
    (Γ(X₁, (idealSchemeDef_106 π c S hπ IsConvexMeasureExistsPred82 s hs).domain) ⧸
        Ideal.span {(idealSchemeDef_106 π c S hπ IsConvexMeasureExistsPred82 s hs).artin_galois_eq_lem_7100.artinGaloisDef_50 s}) ≃+*
      MvPolynomial ↥(S.erase s) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) :=
  mvpolyPolyIdealDef_106 hU Z IsConvexMeasureExistsPred82 (idealSchemeDef_106 π c S hπ IsConvexMeasureExistsPred82 s hs) hs
    (schemes_curves_prop_of_ideal_scheme_lem_334 π c S hπ IsConvexMeasureExistsPred82 s hs)

theorem mvpoly_poly_ideal_eq_lem_100 (hU : IsAffineOpen U) {Z : X.IdealSheafData}
    (hπ : SchemesCurvesNs742 π Z) (IsConvexMeasureExistsPred82 : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S) (hs : s ∈ S)
    (a : Γ(X, U)) :
    mvpolyPolyIdealDef_124 hU hπ IsConvexMeasureExistsPred82 hs
        ((Ideal.Quotient.mk
            (Ideal.span {(idealSchemeDef_106 π c S hπ IsConvexMeasureExistsPred82 s hs).artin_galois_eq_lem_7100.artinGaloisDef_50 s}))
          ((π.appLE U (idealSchemeDef_106 π c S hπ IsConvexMeasureExistsPred82 s hs).domain
            (idealSchemeDef_106 π c S hπ IsConvexMeasureExistsPred82 s hs).prop_fld_1928).hom a)) =
      MvPolynomial.C ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) a) :=
  mvpoly_poly_ideal_eq_lem_20 hU Z IsConvexMeasureExistsPred82 (idealSchemeDef_106 π c S hπ IsConvexMeasureExistsPred82 s hs) hs
    (schemes_curves_prop_of_ideal_scheme_lem_334 π c S hπ IsConvexMeasureExistsPred82 s hs) a

theorem mvpoly_poly_ideal_eq_lem_26 (hU : IsAffineOpen U) {Z : X.IdealSheafData}
    (hπ : SchemesCurvesNs742 π Z) (IsConvexMeasureExistsPred82 : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S) (hs : s ∈ S)
    (i : Fin m) (hi : i ∈ S) (his : i ≠ s) :
    mvpolyPolyIdealDef_124 hU hπ IsConvexMeasureExistsPred82 hs
        ((Ideal.Quotient.mk
            (Ideal.span {(idealSchemeDef_106 π c S hπ IsConvexMeasureExistsPred82 s hs).artin_galois_eq_lem_7100.artinGaloisDef_50 s}))
          ((idealSchemeDef_106 π c S hπ IsConvexMeasureExistsPred82 s hs).artin_galois_eq_lem_7100.artinGaloisDef_50 i)) =
      MvPolynomial.X ⟨i, Finset.mem_erase.mpr ⟨his, hi⟩⟩ :=
  mvpoly_poly_ideal_eq_lem_82 hU Z IsConvexMeasureExistsPred82 (idealSchemeDef_106 π c S hπ IsConvexMeasureExistsPred82 s hs) hs
    (schemes_curves_prop_of_ideal_scheme_lem_334 π c S hπ IsConvexMeasureExistsPred82 s hs) i hi his

theorem ideal_eq_zero_lem_18 (hU : IsAffineOpen U) {Z : X.IdealSheafData}
    (hπ : SchemesCurvesNs742 π Z) (IsConvexMeasureExistsPred82 : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S) (hs : s ∈ S) :
    mvpolyPolyIdealDef_124 hU hπ IsConvexMeasureExistsPred82 hs
        ((Ideal.Quotient.mk
            (Ideal.span {(idealSchemeDef_106 π c S hπ IsConvexMeasureExistsPred82 s hs).artin_galois_eq_lem_7100.artinGaloisDef_50 s}))
          ((idealSchemeDef_106 π c S hπ IsConvexMeasureExistsPred82 s hs).artin_galois_eq_lem_7100.artinGaloisDef_50 s)) = 0 :=
  ideal_eq_zero_lem_42 hU Z IsConvexMeasureExistsPred82 (idealSchemeDef_106 π c S hπ IsConvexMeasureExistsPred82 s hs) hs
    (schemes_curves_prop_of_ideal_scheme_lem_334 π c S hπ IsConvexMeasureExistsPred82 s hs)

theorem mvpoly_poly_ideal_eq_lem_116 (hU : IsAffineOpen U) {Z : X.IdealSheafData}
    (hπ : SchemesCurvesNs742 π Z) (IsConvexMeasureExistsPred82 : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S) (hs : s ∈ S)
    (i : Fin m) (hi : i ∉ S) :
    mvpolyPolyIdealDef_124 hU hπ IsConvexMeasureExistsPred82 hs
        ((Ideal.Quotient.mk
            (Ideal.span {(idealSchemeDef_106 π c S hπ IsConvexMeasureExistsPred82 s hs).artin_galois_eq_lem_7100.artinGaloisDef_50 s}))
          ((idealSchemeDef_106 π c S hπ IsConvexMeasureExistsPred82 s hs).artin_galois_eq_lem_7100.artinGaloisDef_50 i)) =
      MvPolynomial.C ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) (c.artinGaloisDef_50 i)) :=
  mvpoly_poly_ideal_eq_lem_130 hU Z IsConvexMeasureExistsPred82 (idealSchemeDef_106 π c S hπ IsConvexMeasureExistsPred82 s hs) hs
    (schemes_curves_prop_of_ideal_scheme_lem_334 π c S hπ IsConvexMeasureExistsPred82 s hs) i hi

theorem ideal_eq_lem_238 (hU : IsAffineOpen U)
    {Z : X.IdealSheafData} (hπ : SchemesCurvesNs742 π Z)
    (IsConvexMeasureExistsPred82 : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S) (hs : s ∈ S) :
    (idealIdealSchemeDef_24 π Z).ideal
        ⟨(idealSchemeDef_106 π c S hπ IsConvexMeasureExistsPred82 s hs).domain,
          schemes_curves_prop_of_ideal_lem_188 hU hπ IsConvexMeasureExistsPred82 hs⟩ =
      Ideal.span {(idealSchemeDef_106 π c S hπ IsConvexMeasureExistsPred82 s hs).artin_galois_eq_lem_7100.artinGaloisDef_50 s} := by
  rw [SchemesCurvesNs632.ideal_eq_lem_158 (idealSchemeDef_106 π c S hπ IsConvexMeasureExistsPred82 s hs).artin_galois_eq_lem_7100
      (schemes_curves_prop_of_ideal_lem_188 hU hπ IsConvexMeasureExistsPred82 hs) (idealIdealSchemeDef_24 π Z) {s}
      (SchemesCurvesNs294.schemes_curves_dvd_of_ideal_scheme_lem_2 (idealSchemeDef_106 π c S hπ IsConvexMeasureExistsPred82 s hs) Z hs IsConvexMeasureExistsPred82),
    Finset.coe_singleton, Set.image_singleton]

end SchemesCurvesNs936

end
