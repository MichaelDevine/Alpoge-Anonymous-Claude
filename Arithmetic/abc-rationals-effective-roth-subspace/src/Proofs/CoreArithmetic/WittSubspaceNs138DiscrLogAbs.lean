import Proofs.CoreArithmetic.WittSubspaceNs138CoreArithmeticStruct286
import Proofs.PolynomialRings.WittSubspaceNs138PolynomialRingsNs1506
import Proofs.WittSubspace.EffectiveFormTangent2Part2
import Proofs.WittSubspace.WittSubspaceNs86MvpolyPolyInf
import Proofs.CoreArithmetic.AbcStatementTowerPart2
import Proofs.CoreArithmetic.AbelianHeightsNs338CoreArithmeticStruct30

namespace ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
open Arithmetic2 Arithmetic2.V Arithmetic2.V.EffectiveForm

theorem discr_log_abs_le_lem_54 (witt_subspace_eq_of_mvpoly_poly_lem_350 : IsCoreArithmeticLePred296) (a : ℕ) {i j : ℕ} (h : i ≤ j) (b : ℕ) : artinGaloisDef_40 a i b ≤
    artinGaloisDef_40 a j b :=
  ((witt_subspace_eq_of_mvpoly_poly_lem_350 a).2.2 _ (witt_subspace_eq_of_mvpoly_poly_lem_350 a).1).1 _ _ b b (Nat.pow_le_pow_right (by norm_num) h) le_rfl

theorem core_arithmetic_prop_lem_3288 (s : PolynomialRingsNs1930.AbelianHeightsNs338.CoreArithmeticStruct30) (span : WittSubspaceNs626.IsWittPrimeMonoMemPred2)
    (bounded : CombinatoricsGraphNs518) (witt_subspace_eq_of_mvpoly_poly_lem_350 : IsCoreArithmeticLePred296)
    (aux : IsWittMvpolyPolyExistsPred44) (h_step_hyp_60470 : WittSubspaceWeightNs4) (tensor : WittSubspaceHelpersNs)
    (point : ∀ a, CoreArithmeticNs3494 (artinGaloisDef_40 a 4) (IsMvpolyPolySumNeZeroPred8 a))
    (formula : ∀ a, CoreArithmeticNs3494 (artinGaloisDef_40 a 7) (IsInfPlaceFinPlaceFinrankLePred12 a)) {i : ℕ}
    (hi : 8 ≤ i) (a : ℕ) : TotDegSumStruct a (artinGaloisDef_40 a i) :=
  PolynomialRingsNs1930.AbelianHeightsNs338.core_arithmetic_prop_lem_398 s span bounded witt_subspace_eq_of_mvpoly_poly_lem_350 aux h_step_hyp_60470 tensor
      (point a _ (discr_log_abs_le_lem_54 witt_subspace_eq_of_mvpoly_poly_lem_350 a (by norm_num)))
    (formula a _ fun _ => le_rfl) _ (discr_log_abs_le_lem_54 witt_subspace_eq_of_mvpoly_poly_lem_350 a hi)

end ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
