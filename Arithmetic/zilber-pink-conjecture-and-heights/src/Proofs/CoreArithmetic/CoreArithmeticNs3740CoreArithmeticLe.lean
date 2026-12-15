import Proofs.MatrixLinear.CoreArithmeticNs3740MatrixLinear1372
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.MatrixLinear.CoreArithmeticNs3740MatrixLinearLe
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740
open Matrix Complex
open W hiding ArtinGaloisNs72 IsMatrixLinearExistsPred224 IsFinrankSubmoduleMatrixEqZeroPred IsLogCardExistsPred10 IsBijExistsPred2 IsMatrixExistsPred16 SchemesCurvesNs922 IsMatrixLinearExistsPred560 IsCardSumExistsPred8 IsLinIndepExistsPred22 IsIdealPrimeExistsPred32 ArtinGaloisStruct224 IsArtinGaloisLePred64 MatrixLinearStruct282 GaloisFinrankStruct2 NormStruct12 IsNormSumProdExistsPred IsCompactNormExistsPred
open CombinatoricsGraphNs1064 (AbelianHeightsNs314 IsAbsPropPred2 CoreArithmeticNs1730 matrixMatrixDef_4 tensorKronecker)
open Metric
theorem core_arithmetic_le_lem_5618 : MatrixLinearNs1074 := by
  unfold MatrixLinearNs1074 IsDetAbsLePred2
  intro N
  refine ⟨(N * N + N + 1) + (N * N + N + 8) + (10 + ((N * N + N + 1 + 2) * N + 3) * (2 * N)), ?_⟩
  intro D X hn hS hX M Z y hT
  have h_step_hyp_61424 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have h_diff_hyp : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  have h1b : (1 : ℝ) ≤ X + Z + 2 := by linarith
  refine ⟨?_, ?_⟩
  · obtain ⟨P, hP⟩ := matrix_linear_le_of_det_abs_lem_6 N D X hn hS hX Z y hT
    exact ⟨P, fun i => (hP i).trans (pow_le_pow_right₀ h1b (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))⟩
  · intro γ hγ coeff_ne_zero_of_val_lem h3
    have core_arithmetic_exists_lem_828 : 0 ≤ derivDef_10 D y (arithmeticAction γ y) := matrix_linear_le_lem_2030 D hT.1 _
    constructor
    · have h := matrix_linear_le_of_det_abs_lem N D X hn hS hX M Z y hT γ hγ coeff_ne_zero_of_val_lem h3
      exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1b (Nat.le_add_left _ _)) core_arithmetic_exists_lem_828)
    · have h := matrix_linear_le_of_det_abs_lem_4 N D X hn hS hX M Z y hT γ hγ coeff_ne_zero_of_val_lem
      refine h.trans ?_
      have h_step_hyp_30480 : (1 : ℝ) ≤ 1 + derivDef_10 D y (arithmeticAction γ y) := by linarith
      exact mul_le_mul (pow_le_pow_right₀ h1b (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)))
        (pow_le_pow_right₀ h_step_hyp_30480 (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))) (by positivity) (by positivity)
end PureShimura.CoreArithmeticNs3740
