module
public import Proofs.Scheme.SchemeKaehlerMvpoly

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956

open AlgebraicGeometry MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem aux_le_lem_5929 :
    ¬HomogeneousIdeal.irrelevant aux_sym_8591 ≤ ⊥ := by
  intro h
  have hX : (X 0 : MvPolynomial (Fin 2) ℚ) ∈ HomogeneousIdeal.irrelevant aux_sym_8591 := by
    rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
      DirectSum.decompose_of_mem_ne aux_sym_8591 (aux_sym_3373 0) one_ne_zero]
  have hbot : (X 0 : MvPolynomial (Fin 2) ℚ) ∈ (⊥ : HomogeneousIdeal aux_sym_8591).toIdeal :=
    h hX
  rw [HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at hbot
  exact X_ne_zero 0 hbot

private noncomputable def schemeIdealDef_3 : ProjectiveSpectrum aux_sym_8591 where
  asHomogeneousIdeal := ⊥
  isPrime := by
    rw [HomogeneousIdeal.toIdeal_bot]
    exact Ideal.isPrime_bot
  not_irrelevant_le := aux_le_lem_5929

private theorem scheme_eq_lem_49 :
    closure ({schemeIdealDef_3} : Set (ProjectiveSpectrum aux_sym_8591)) = Set.univ := by
  refine Set.eq_univ_of_forall fun y ↦ ?_
  rw [← ProjectiveSpectrum.le_iff_mem_closure, ← ProjectiveSpectrum.as_ideal_le_as_ideal]
  exact bot_le

private theorem aux_lem_10734 : IrreducibleSpace aux_sym_3157 := by
  rw [irreducibleSpace_def]
  have h := (isIrreducible_singleton (x := schemeIdealDef_3)).closure
  rw [scheme_eq_lem_49] at h
  exact h

private theorem aux_lem_7176 (x : aux_sym_3157) :
    _root_.IsReduced (aux_sym_3157.presheaf.stalk x) := by
  have : x.asHomogeneousIdeal.toIdeal.IsPrime := x.isPrime
  have : _root_.IsReduced
      (HomogeneousLocalization.AtPrime aux_sym_8591 x.asHomogeneousIdeal.toIdeal) :=
    isReduced_of_injective (algebraMap _ (Localization.AtPrime x.asHomogeneousIdeal.toIdeal))
      (HomogeneousLocalization.val_injective _)
  exact isReduced_of_injective (Proj.stalkIso aux_sym_8591 x).hom.hom
    (Proj.stalkIso aux_sym_8591 x).commRingCatIsoToRingEquiv.injective

theorem aux_lem_6085 : auxDef_6418 := by
  have := aux_lem_10734
  have : AlgebraicGeometry.IsReduced aux_sym_3157 :=
    @isReduced_of_isReduced_stalk _ aux_lem_7176
  exact isIntegral_of_irreducibleSpace_of_isReduced aux_sym_3157

end aux_sym_5167.V.aux_sym_956
