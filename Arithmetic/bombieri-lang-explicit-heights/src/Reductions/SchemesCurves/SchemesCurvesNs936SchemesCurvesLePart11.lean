import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936BasicIdealScheme64
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesIff
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart14
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs560
import Reductions.SchemesCurves.SchemesCurvesNs936Abs292
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs374
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIffPrime

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs444

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
  {S S' : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492}

theorem schemes_curves_le_lem_226 (P : SchemesCurvesNs444 S S') {i : ℕ} (hi : i ≤ S.mvpolyPolySuppDef) : i ≤ S'.mvpolyPolySuppDef := by
  rw [← P.coeff_sum_mem_of_mvpoly_poly_lem_54]; exact hi

theorem schemes_curves_le_lem_64 (P : SchemesCurvesNs444 S S') {i : ℕ} (hi : i < S.mvpolyPolySuppDef) : i < S'.mvpolyPolySuppDef := by
  rw [← P.coeff_sum_mem_of_mvpoly_poly_lem_54]; exact hi

private def IsSchemesCurvesLePred10 (P : SchemesCurvesNs444 S S') [AlgebraicGeometry.IsReduced Y] :
    ∀ i : ℕ, i ≤ S'.mvpolyPolySuppDef → (S.schemeDef_40 i ≅ S'.schemeDef_40 i) := fun i =>
  Nat.rec (motive := fun n => n ≤ S'.mvpolyPolySuppDef → (S.schemeDef_40 n ≅ S'.schemeDef_40 n))
    (fun _ => eqToIso (S.scheme_eq_lem_336.trans S'.scheme_eq_lem_336.symm))
    (fun n ih hn => coprod.mapIso (ih (Nat.le_of_succ_le hn))
      (P.schemesCurvesDef_604 n (lt_of_lt_of_le (Nat.lt_succ_self n) hn))) i

theorem schemes_curves_le_lem_236 (P : SchemesCurvesNs444 S S')
    [AlgebraicGeometry.IsReduced Y] :
    ∃ e : ∀ i : ℕ, i ≤ S'.mvpolyPolySuppDef → (S.schemeDef_40 i ≅ S'.schemeDef_40 i),
      (∀ h : (0 : ℕ) ≤ S'.mvpolyPolySuppDef,
          (e 0 h).hom = eqToHom (S.scheme_eq_lem_336.trans S'.scheme_eq_lem_336.symm)) ∧
      (∀ (i : ℕ) (hi : i < S'.mvpolyPolySuppDef),
          S.schemesCurvesDef_690 i ≫ (e (i + 1) hi).hom = (e i hi.le).hom ≫ S'.schemesCurvesDef_690 i) ∧
      (∀ (i : ℕ) (hi : i < S'.mvpolyPolySuppDef),
          S.schemesCurvesDef_388 i ≫ (e (i + 1) hi).hom =
            (P.schemesCurvesDef_604 i hi).hom ≫ S'.schemesCurvesDef_388 i) := by
  refine ⟨IsSchemesCurvesLePred10 P, fun _ => rfl, ?_, ?_⟩
  · intro i hi
    show (coprod.inl : S.schemeDef_40 i ⟶ S.schemeDef_40 i ⨿ S.schemeDef_120 i) ≫
        coprod.map (IsSchemesCurvesLePred10 P i hi.le).hom (P.schemesCurvesDef_604 i hi).hom =
      (IsSchemesCurvesLePred10 P i hi.le).hom ≫
        (coprod.inl : S'.schemeDef_40 i ⟶ S'.schemeDef_40 i ⨿ S'.schemeDef_120 i)
    simp
  · intro i hi
    show (coprod.inr : S.schemeDef_120 i ⟶ S.schemeDef_40 i ⨿ S.schemeDef_120 i) ≫
        coprod.map (IsSchemesCurvesLePred10 P i hi.le).hom (P.schemesCurvesDef_604 i hi).hom =
      (P.schemesCurvesDef_604 i hi).hom ≫
        (coprod.inr : S'.schemeDef_120 i ⟶ S'.schemeDef_40 i ⨿ S'.schemeDef_120 i)
    simp

def schemesCurvesDef_56 (P : SchemesCurvesNs444 S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i ≤ S'.mvpolyPolySuppDef) : S.schemeDef_40 i ≅ S'.schemeDef_40 i :=
  P.schemes_curves_le_lem_236.choose i hi

theorem schemes_curves_eq_lem_3262 (P : SchemesCurvesNs444 S S') [AlgebraicGeometry.IsReduced Y]
    (h : (0 : ℕ) ≤ S'.mvpolyPolySuppDef) :
    (P.schemesCurvesDef_56 0 h).hom =
      eqToHom (S.scheme_eq_lem_336.trans S'.scheme_eq_lem_336.symm) :=
  P.schemes_curves_le_lem_236.choose_spec.1 h

@[reassoc]
theorem schemes_curves_eq_lem_2438 (P : SchemesCurvesNs444 S S')
    [AlgebraicGeometry.IsReduced Y] (i : ℕ) (hi : i < S'.mvpolyPolySuppDef) :
    S.schemesCurvesDef_690 i ≫ (P.schemesCurvesDef_56 (i + 1) hi).hom =
      (P.schemesCurvesDef_56 i hi.le).hom ≫ S'.schemesCurvesDef_690 i :=
  P.schemes_curves_le_lem_236.choose_spec.2.1 i hi

@[reassoc]
theorem schemes_curves_eq_lem_1762 (P : SchemesCurvesNs444 S S')
    [AlgebraicGeometry.IsReduced Y] (i : ℕ) (hi : i < S'.mvpolyPolySuppDef) :
    S.schemesCurvesDef_388 i ≫ (P.schemesCurvesDef_56 (i + 1) hi).hom =
      (P.schemesCurvesDef_604 i hi).hom ≫ S'.schemesCurvesDef_388 i :=
  P.schemes_curves_le_lem_236.choose_spec.2.2 i hi

def schemesCurvesDef_420 (P : SchemesCurvesNs444 S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i ≤ S'.mvpolyPolySuppDef) : S.schemeDef_206 i ≅ S'.schemeDef_206 i :=
  coprod.mapIso (P.schemesCurvesDef_740 i hi) (P.schemesCurvesDef_56 i hi)

theorem schemes_curves_eq_lem_2874 (P : SchemesCurvesNs444 S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i ≤ S'.mvpolyPolySuppDef) :
    (P.schemesCurvesDef_420 i hi).hom =
      coprod.map (P.schemesCurvesDef_740 i hi).hom (P.schemesCurvesDef_56 i hi).hom := rfl

@[reassoc]
theorem schemes_curves_eq_lem_3530 (P : SchemesCurvesNs444 S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i ≤ S'.mvpolyPolySuppDef) :
    (coprod.inl : S.schemeDef_268 i ⟶ S.schemeDef_206 i) ≫ (P.schemesCurvesDef_420 i hi).hom =
      (P.schemesCurvesDef_740 i hi).hom ≫ (coprod.inl : S'.schemeDef_268 i ⟶ S'.schemeDef_206 i) := by
  rw [P.schemes_curves_eq_lem_2874 i hi]
  simp

@[reassoc]
theorem schemes_curves_eq_lem_366 (P : SchemesCurvesNs444 S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i ≤ S'.mvpolyPolySuppDef) :
    (coprod.inr : S.schemeDef_40 i ⟶ S.schemeDef_206 i) ≫ (P.schemesCurvesDef_420 i hi).hom =
      (P.schemesCurvesDef_56 i hi).hom ≫ (coprod.inr : S'.schemeDef_40 i ⟶ S'.schemeDef_206 i) := by
  rw [P.schemes_curves_eq_lem_2874 i hi]
  simp

private theorem schemes_curves_eq_of_ideal_scheme_lem_456 {A B : Scheme.{u}} (e : A ≅ B) (I : B.IdealSheafData) :
    (I.comap e.hom).comap e.inv = I := by
  rw [← Scheme.IdealSheafData.comap_comp, e.inv_hom_id, Scheme.IdealSheafData.comap_id]

private theorem schemes_curves_eq_of_ideal_scheme_lem_522 {A B : Scheme.{u}} (e : A ≅ B) (I : A.IdealSheafData) :
    (I.comap e.inv).comap e.hom = I := by
  rw [← Scheme.IdealSheafData.comap_comp, e.hom_inv_id, Scheme.IdealSheafData.comap_id]

private theorem schemes_curves_eq_of_ideal_scheme_lem_498 {A B A' B' : Scheme.{u}} (eA : A ≅ A') (eB : B ≅ B')
    (u : A ⟶ B) (u' : A' ⟶ B') (hcomm : u ≫ eB.hom = eA.hom ≫ u')
    (J : A'.IdealSheafData) :
    (J.map u').comap eB.hom = (J.comap eA.hom).map u := by
  have hcomm' : u' ≫ eB.inv = eA.inv ≫ u := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← hcomm, Category.assoc, eB.hom_inv_id,
      Category.comp_id]
  refine le_antisymm ?_ ?_
  · rw [Scheme.IdealSheafData.le_map_iff_comap_le, ← Scheme.IdealSheafData.comap_comp, hcomm,
      Scheme.IdealSheafData.comap_comp]
    exact Scheme.IdealSheafData.comap_mono _
      (Scheme.IdealSheafData.le_map_iff_comap_le.mp le_rfl)
  · have key : ((J.comap eA.hom).map u).comap eB.inv ≤ J.map u' := by
      rw [Scheme.IdealSheafData.le_map_iff_comap_le, ← Scheme.IdealSheafData.comap_comp, hcomm',
        Scheme.IdealSheafData.comap_comp]
      have h2 : (((J.comap eA.hom).map u).comap u).comap eA.inv ≤
          (J.comap eA.hom).comap eA.inv :=
        Scheme.IdealSheafData.comap_mono eA.inv
          (Scheme.IdealSheafData.le_map_iff_comap_le.mp
            (le_rfl : (J.comap eA.hom).map u ≤ (J.comap eA.hom).map u))
      rw [schemes_curves_eq_of_ideal_scheme_lem_456 eA J] at h2
      exact h2
    have h3 : (((J.comap eA.hom).map u).comap eB.inv).comap eB.hom ≤
        (J.map u').comap eB.hom :=
      Scheme.IdealSheafData.comap_mono eB.hom key
    rwa [schemes_curves_eq_of_ideal_scheme_lem_522 eB] at h3

theorem schemes_curves_eq_lem_1058 (P : SchemesCurvesNs444 S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i < S'.mvpolyPolySuppDef) :
    (S'.idealSchemeDef_50 i).comap (P.schemesCurvesDef_420 i hi.le).hom = S.idealSchemeDef_50 i := by
  have h := schemes_curves_eq_of_ideal_scheme_lem_498 (P.schemesCurvesDef_740 i hi.le) (P.schemesCurvesDef_420 i hi.le)
      (coprod.inl : S.schemeDef_268 i ⟶ S.schemeDef_206 i)
      (coprod.inl : S'.schemeDef_268 i ⟶ S'.schemeDef_206 i)
      (P.schemes_curves_eq_lem_3530 i hi.le) (S'.idealSchemeDef_58 i)
  rw [P.schemes_curves_eq_lem_2260 i hi] at h
  exact h

private theorem schemes_curves_eq_lem_2842 (P : SchemesCurvesNs444 S S')
    [AlgebraicGeometry.IsReduced Y] (i : ℕ) (hi : i < S'.mvpolyPolySuppDef) :
    (P.schemesCurvesDef_420 (i + 1) hi).hom ≫ S'.schemesCurvesDef_22 i
      = S.schemesCurvesDef_22 i ≫ (P.schemesCurvesDef_420 i hi.le).hom := by
  refine coprod.hom_ext ?_ ?_
  · rw [P.schemes_curves_eq_lem_3530_assoc (i + 1) hi, S'.schemes_curves_eq_lem_1814 i, S.schemes_curves_eq_of_scheme_lem_994 i,
      P.schemes_curves_eq_lem_3530 i hi.le]
    exact P.schemes_curves_eq_lem_2786_assoc i hi _
  · refine S.schemes_curves_eq_of_scheme_lem_1040 i ?_ ?_
    · rw [P.schemes_curves_eq_lem_366_assoc (i + 1) hi, P.schemes_curves_eq_lem_2438_assoc i hi,
        S'.schemes_curves_eq_lem_632 i, S.schemes_curves_eq_of_scheme_lem_1080 i,
        P.schemes_curves_eq_lem_366 i hi.le]
    · rw [P.schemes_curves_eq_lem_366_assoc (i + 1) hi, P.schemes_curves_eq_lem_1762_assoc i hi,
        S'.schemes_curves_eq_lem_1746 i, S.schemes_curves_eq_of_scheme_lem_52 i,
        P.schemes_curves_eq_lem_3530 i hi.le]
      exact P.schemes_curves_eq_lem_3624_assoc i hi _

theorem schemes_curves_prop_lem_1414 (P : SchemesCurvesNs444 S S') [AlgebraicGeometry.IsReduced Y]
    (h : S.IsSchemesCurvesLtPred8) (h' : S'.IsSchemesCurvesLtPred8) :
    (S.schemesCurvesDef_326 h).SchemesCurvesNs26 (S'.schemesCurvesDef_326 h') := by
  refine ⟨P.coeff_sum_mem_of_mvpoly_poly_lem_54, fun i hi => P.schemesCurvesDef_420 i (P.schemes_curves_le_lem_226 hi), ?_, ?_, ?_⟩
  · show (P.schemesCurvesDef_420 0 (Nat.zero_le _)).hom ≫ S'.schemesCurvesDef_610.hom = S.schemesCurvesDef_610.hom
    refine coprod.hom_ext ?_ ?_
    · rw [P.schemes_curves_eq_lem_3530_assoc 0 (Nat.zero_le _), S'.schemes_curves_eq_lem_1812,
        S.schemes_curves_eq_lem_1812]
      exact P.schemes_curves_eq_lem_492
    · have hB : IsInitial (S.schemeDef_40 0) := initialIsInitial
      exact hB.hom_ext _ _
  · intro i hi
    rw [schemes_curves_eq_lem_2286 S' h' i, schemes_curves_eq_lem_2286 S h i]
    exact P.schemes_curves_eq_lem_2842 i (P.schemes_curves_le_lem_64 hi)
  · intro i hi
    exact P.schemes_curves_eq_lem_1058 i (P.schemes_curves_le_lem_64 hi)

theorem schemes_curves_prop_lem_340 (P : SchemesCurvesNs444 S S') [AlgebraicGeometry.IsReduced Y]
    (h : S.IsSchemesCurvesLtPred8) (h' : S'.IsSchemesCurvesLtPred8) :
    (S.schemesCurvesDef_126 h).SchemesCurvesNs26 (S'.schemesCurvesDef_126 h') :=
  (P.schemes_curves_prop_lem_1414 h h').schemesCurvesDef_272

end SchemesCurvesNs444

end SchemesCurvesNs936

end
