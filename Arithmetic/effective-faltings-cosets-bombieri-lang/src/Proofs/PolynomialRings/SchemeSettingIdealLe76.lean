module
public import Proofs.SchemesCurves.SchemeSettingMvpolyPolySubmodule

@[expose] public section

namespace Arithmetic2.V.SchemeSetting

open AlgebraicGeometry MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem ideal_le_lem_76 :
    ¬HomogeneousIdeal.irrelevant mvpolyPolySubmoduleDef_20 ≤ ⊥ := by
  intro h
  have hX : (X 0 : MvPolynomial (Fin 2) ℚ) ∈ HomogeneousIdeal.irrelevant mvpolyPolySubmoduleDef_20 := by
    rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
      DirectSum.decompose_of_mem_ne mvpolyPolySubmoduleDef_20 (mvpoly_poly_mem_lem_104 0) one_ne_zero]
  have hbot : (X 0 : MvPolynomial (Fin 2) ℚ) ∈ (⊥ : HomogeneousIdeal mvpolyPolySubmoduleDef_20).toIdeal :=
    h hX
  rw [HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at hbot
  exact X_ne_zero 0 hbot

private noncomputable def idealDef_102 : ProjectiveSpectrum mvpolyPolySubmoduleDef_20 where
  asHomogeneousIdeal := ⊥
  isPrime := by
    rw [HomogeneousIdeal.toIdeal_bot]
    exact Ideal.isPrime_bot
  not_irrelevant_le := ideal_le_lem_76

private theorem polynomial_rings_eq_lem_3806 :
    closure ({idealDef_102} : Set (ProjectiveSpectrum mvpolyPolySubmoduleDef_20)) = Set.univ := by
  refine Set.eq_univ_of_forall fun y ↦ ?_
  rw [← ProjectiveSpectrum.le_iff_mem_closure, ← ProjectiveSpectrum.as_ideal_le_as_ideal]
  exact bot_le

private theorem irred_eq_lem_10 : IrreducibleSpace mvpolyPolySchemeDef_2 := by
  rw [irreducibleSpace_def]
  have h := (isIrreducible_singleton (x := idealDef_102)).closure
  rw [polynomial_rings_eq_lem_3806] at h
  exact h

private theorem polynomial_rings_prop_lem_446 (x : mvpolyPolySchemeDef_2) :
    _root_.IsReduced (mvpolyPolySchemeDef_2.presheaf.stalk x) := by
  have : x.asHomogeneousIdeal.toIdeal.IsPrime := x.isPrime
  have : _root_.IsReduced
      (HomogeneousLocalization.AtPrime mvpolyPolySubmoduleDef_20 x.asHomogeneousIdeal.toIdeal) :=
    isReduced_of_injective (algebraMap _ (Localization.AtPrime x.asHomogeneousIdeal.toIdeal))
      (HomogeneousLocalization.val_injective _)
  exact isReduced_of_injective (Proj.stalkIso mvpolyPolySubmoduleDef_20 x).hom.hom
    (Proj.stalkIso mvpolyPolySubmoduleDef_20 x).commRingCatIsoToRingEquiv.injective

theorem polynomial_rings_eq_lem_1298 : IsSchemesCurvesEqPred192 := by
  have := irred_eq_lem_10
  have : AlgebraicGeometry.IsReduced mvpolyPolySchemeDef_2 :=
    @isReduced_of_isReduced_stalk _ polynomial_rings_prop_lem_446
  exact isIntegral_of_irreducibleSpace_of_isReduced mvpolyPolySchemeDef_2

end Arithmetic2.V.SchemeSetting
