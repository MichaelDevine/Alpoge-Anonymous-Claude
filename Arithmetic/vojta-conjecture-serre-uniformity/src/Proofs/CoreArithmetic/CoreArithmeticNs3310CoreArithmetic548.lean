module

public import Proofs.WittSubspace.CoreArithmeticNs3310MvpolyPolyLe
public import Proofs.WittSubspace.EffectiveFormCardLePred42
public import Proofs.WittSubspace.ArtinGaloisNs60FinPlaceLog
public import Proofs.WittSubspace.PolynomialRingsNs106WeightedHomogEq
public import Proofs.WittSubspace.WittSubspaceNs1084IdealNormIdeal
public import Proofs.WittSubspace.WittSubspaceNs1084PrimeSpectrumFin
public import Proofs.CoreArithmetic.MatrixLinearNs2526CoreArithmeticEq
public import Proofs.ArtinGalois.MatrixLinearNs2526ArtinGalois394

@[expose] public section

namespace Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs3310
open Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310 Arithmetic2.V.EffectiveForm.Field

theorem core_arithmetic_prop_lem_548 (witt_subspace_eq_of_mvpoly_poly_lem_350 : IsPolynomialRingsLePred138) (h_step_hyp_2496 : AbelianHeightsNs30) (h_step_hyp_47362 : CombinatoricsGraphQuotientsNs)
    (h_step_hyp_41690 : ArtinGaloisNs3112) (sum_le_lem_1128 : PolynomialRingsNs2132) (frames : IsWittSubspaceEqPred562)
    (core_arithmetic_eq_lem_19256 : IsWittSubspaceEqPred1148) (card_le_lem_860 : IsWittSubspaceEqPred174) (mvpolyPolySuppDef_58 : IsWittSubspaceEqPred1250)
    (val_fld_6536 : AbelianHeightsNs76) (polynomial_rings_prop_lem_2038 : AbelianHeightsNs134) (matrix_linear_dvd_of_ideal_prime_lem : AbelianHeightsNs478) (sum_eq_lem_2612 : IsWittSubspaceEqPred70)
    (h_step_hyp_46514 : IsWittSubspaceEqPred1394) (val_fld_5852 : IsWittSubspaceEqPred1118) (val_fld_40 : IsWittSubspaceEqPred1372)
    (ideal_exists_of_mvpoly_poly_lem_16 : AbelianHeightsNs486) (core_arithmetic_eq_lem_18852 : ArtinGaloisNs2356) (cover : IsWittSubspaceEqPred1298)
    (val_fld_930 : AbelianHeightsNs66) (core_arithmetic_eq_of_log_lem_2 : IsWittSubspaceEqPred1370) : IsWittSubspaceEqPred592 := by
  intro G G' matrix_eq_zero_lem_168 h_eq_hyp_746 h_step_hyp_50254
  obtain ⟨good, hG'⟩ := matrix_eq_zero_lem_168
  have hL := witt_subspace_eq_of_mvpoly_poly_lem_350 G good
  have lift : ∀ i j, i < j → Lift G^[99 ^ i] G^[99 ^ j] := hL.2.2.2.2.2.2.2.1
  have h_le_hyp_9490 : ∀ i ≤ 99, ∀ b, G^[99 ^ i] b ≤ jump G b := hL.2.2.2.2.2.2.2.2.1
  have top : ∀ i < 99, Lift G^[99 ^ i] G' := fun i hi =>
    ⟨(lift i (i + 1) (by omega)).1, fun b =>
      ((lift i (i + 1) (by omega)).2 b).trans ((h_le_hyp_9490 (i + 1) (by omega) b).trans (by simpa using hG' b))⟩
  have above : ∀ i b, G b ≤ G^[99 ^ i] b := fun i b => by
    simpa using hL.2.2.2.1 1 (99 ^ i) b b (Nat.one_le_pow _ _ (by norm_num)) le_rfl
  have sz : ∀ i, PolynomialRingsNs10.CoreArithmeticNs134 G^[99 ^ i] := fun i => h_eq_hyp_746 _ (above i)
  have matrixDef_726 : ∀ i, IsMvpolyPolyCardLePred4 G^[99 ^ i] := fun i => h_step_hyp_50254 _ (above i)
  have norm_le_lem_540 := h_step_hyp_2496 _ _ (lift 1 2 (by norm_num))
  have polynomial_rings_eq_lem_2624 := h_step_hyp_47362 _ _ (lift 1 2 (by norm_num))
  have h_step_hyp_44570 := frames ArtinGaloisNs60.fin_place_eq_lem_34 _ _ (lift 2 3 (by norm_num)) norm_le_lem_540 polynomial_rings_eq_lem_2624 (matrixDef_726 2)
  have hq3 := h_step_hyp_2496 _ _ (lift 1 3 (by norm_num))
  have h_eq_hyp_7852 := core_arithmetic_eq_lem_19256 _ _ (lift 3 4 (by norm_num)) hq3 h_step_hyp_44570
  have h_le_hyp_11738 := val_fld_6536 PolynomialRingsNs106.witt_subspace_eq_lem_1648 _ _ (lift 4 5 (by norm_num)) h_eq_hyp_7852
    (card_le_lem_860 _ _ (lift 1 4 (by norm_num))) (mvpolyPolySuppDef_58 _ _ (lift 1 4 (by norm_num)))
  have h_le_hyp_6990 := matrix_linear_dvd_of_ideal_prime_lem polynomial_rings_prop_lem_2038 _ _ (lift 5 6 (by norm_num)) h_le_hyp_11738
  have h_eq_hyp_2860 := val_fld_40 _ _ (lift 5 6 (by norm_num)) (val_fld_5852 _ _ (lift 4 5 (by norm_num)) (sz 4))
  have h_le_hyp_5428 := sum_le_lem_1128 _ _ (lift 2 3 (by norm_num)) (sz 2) norm_le_lem_540
  have h_eq_hyp_8126 := core_arithmetic_eq_lem_18852 _ _ (lift 3 4 (by norm_num)) (sz 3) h_le_hyp_5428 h_step_hyp_44570
  have h_eq_hyp_6104 := val_fld_930 WittSubspaceNs1084.witt_subspace_eq_lem_2602 WittSubspaceNs1084.log_eq_lem_46 _ _ (top 4 (by norm_num)) (sz 4)
    (h_step_hyp_41690 _ _ (lift 3 4 (by norm_num)) (sz 3)) (cover _ _ (lift 3 4 (by norm_num)) (sz 3)) h_eq_hyp_8126
  exact ⟨frames ArtinGaloisNs60.fin_place_eq_lem_34 _ _ (top 2 (by norm_num)) norm_le_lem_540 polynomial_rings_eq_lem_2624 (matrixDef_726 2), matrix_linear_dvd_of_ideal_prime_lem polynomial_rings_prop_lem_2038 _ _ (top 5 (by norm_num)) h_le_hyp_11738,
    sum_eq_lem_2612 _ _ (top 4 (by norm_num)) h_eq_hyp_7852, h_step_hyp_46514 _ _ (top 5 (by norm_num)) (sum_eq_lem_2612 _ _ (lift 4 5 (by norm_num)) h_eq_hyp_7852),
    ideal_exists_of_mvpoly_poly_lem_16 _ _ (top 6 (by norm_num)) h_eq_hyp_2860 h_le_hyp_6990, core_arithmetic_eq_of_log_lem_2 MatrixLinearNs2526.core_arithmetic_eq_lem_3742 MatrixLinearNs2526.artin_galois_eq_lem_1400 G' h_eq_hyp_6104⟩

end Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs3310
