import Proofs.CoreArithmetic.WittSubspaceNs66CoreArithmeticStruct286
import Proofs.WittSubspace.WittSubspaceNs66MvpolyPolyLog
import Proofs.CoreArithmetic.OneCoreArithmeticStruct30

namespace Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310

theorem discr_log_abs_le_lem_54 (witt_subspace_eq_of_mvpoly_poly_lem_350 : IsCoreArithmeticLePred296) (a : ℕ) {i j : ℕ} (h : i ≤ j) (b : ℕ) : artinGaloisDef_40 a i b ≤ artinGaloisDef_40 a j b :=
  ((witt_subspace_eq_of_mvpoly_poly_lem_350 a).2.2 _ (witt_subspace_eq_of_mvpoly_poly_lem_350 a).1).1 _ _ b b (Nat.pow_le_pow_right (by norm_num) h) le_rfl

theorem core_arithmetic_prop_lem_3288 (s : One.CoreArithmeticStruct30) (span : CombinatoricsGraphNs30.IsWittPrimeMonoMemPred) (bounded : CombinatoricsGraphNs518) (witt_subspace_eq_of_mvpoly_poly_lem_350 : IsCoreArithmeticLePred296)
    (aux : IsWittMvpolyPolyExistsPred44) (h_step_hyp_60470 : WittSubspaceWeightNs4) (tensor : WittSubspaceHelpersNs)
    (point : ∀ a, CoreArithmeticNs3494 (artinGaloisDef_40 a 4) (IsMvpolyPolySumNeZeroPred8 a)) (formula : ∀ a, CoreArithmeticNs3494 (artinGaloisDef_40 a 7) (IsInfPlaceFinPlaceFinrankLePred12 a)) {i : ℕ}
    (hi : 8 ≤ i) (a : ℕ) : TotDegSumStruct a (artinGaloisDef_40 a i) :=
  One.core_arithmetic_prop_lem_398 s span bounded witt_subspace_eq_of_mvpoly_poly_lem_350 aux h_step_hyp_60470 tensor (point a _ (discr_log_abs_le_lem_54 witt_subspace_eq_of_mvpoly_poly_lem_350 a (by norm_num)))
    (formula a _ fun _ => le_rfl) _ (discr_log_abs_le_lem_54 witt_subspace_eq_of_mvpoly_poly_lem_350 a hi)

structure CoreArithmeticStruct118 : Prop where
  card_le_lem_860 : MatrixLinearNs1300 IsInfPlaceFinPlaceLogHeightExistsPred
  abelian_heights_prop_lem_146 : MatrixLinearNs1300 IsMvpolyPolyDerivExistsPred30
  quot : IsWittSubspaceEqPred754
  gradient : IsMonoEqPred
  forms : IsWittSubspaceEqPred38
  ideal_exists_of_mvpoly_poly_lem_16 : IsWittSubspaceEqPred690
  point : IsWittSubspaceEqPred556
  polynomial_rings_prop_of_finrank_lem : IsWittSubspaceEqPred1510
  field : IsWittSubspaceEqPred124
  dual : IsWittSubspaceEqPred424
  core_arithmetic_eq_of_log_lem_2 : IsWittSubspaceEqPred1324

theorem core_arithmetic_prop_lem_3828 (s : CoreArithmeticStruct286) (t : CoreArithmeticStruct118) (zeros : PolynomialRingsNs86.IsMvpolyPolyIdealEqZeroPred) (dual : AbelianHeightsStruct214)
    (ext : MatrixLinearNs2526.PolynomialRingsStruct226) (sum : WittSubspaceNs1084.CombinatoricsGraphNs824) (count : WittSubspaceNs1084.IsFinrankAbsSumExistsPred2)
    (frames : IsWittSubspaceEqPred1190) : IsWittSubspaceEqPred396 ∧ IsMvpolyPolyDerivExistsPred34 :=
  ⟨t.core_arithmetic_eq_of_log_lem_2 dual ext _ _ (t.dual s.witt_subspace_eq_of_mvpoly_poly_lem_350 sum count t.abelian_heights_prop_lem_146 s.kernel s.parameters t.point t.polynomial_rings_prop_of_finrank_lem t.field t.quot frames),
    t.ideal_exists_of_mvpoly_poly_lem_16 s.witt_subspace_eq_of_mvpoly_poly_lem_350 t.card_le_lem_860 t.quot t.gradient (t.forms zeros) frames⟩

end Arithmetic2.V.WittSubspaceNs66
