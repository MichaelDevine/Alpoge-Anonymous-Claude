import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticStruct360
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E.CoreArithmeticNs42 Arithmetic2.E.PolynomialRingsNs34
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

theorem core_arithmetic_eq_lem_21544 : IsCoreArithmeticEqPred682 := by
  intro _ val_fld_5784 val_fld_3550 core_arithmetic_eq_lem_6156 val_fld_5506 val_fld_4764 val_fld_2834
  intro A d n ι _ _ K dep τ a hK hS N s t y hN hst hrp
  have h_eq_hyp_1620 := a.wittSubspaceDef_534 N s t y hN hst hrp
  have hmid : K.CoreArithmeticNs2922 y := (core_arithmetic_eq_lem_6156 K hK).mid (K.Q ^ 10) y hrp.1 le_rfl
  have h_eq_hyp_2968 := (val_fld_5506 K hK (MatrixLinearNs1586 dep)).core_arithmetic_prop_lem_586 a.F _ y _ 10 (K.Q ^ 10) hrp
  have h_step_hyp_51998 : CoreArithmeticNs48.IsMvpolyPolyPropPred200 K.S a.F y (N * K.coreArithmeticDef_1504 50) (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) := by
    push_cast at h_eq_hyp_2968
    exact h_eq_hyp_2968
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have matrix_eq_zero_lem_168 := hK.core_arithmetic_le_lem_4924
  have val_fld_4140 := hK.convex_measure_eventually_lem_86
  have artin_galois_ne_zero_lem_828 := hK.convex_measure_lt_lem_126 10
  have h_eq_hyp_9720 := hK.convex_measure_lt_lem_126 40
  have h_eq_hyp_8392 := hK.convex_measure_lt_lem_126 50
  have he0 : 0 ≤ (N : ℝ) * K.coreArithmeticDef_1504 50 := mul_nonneg (Nat.cast_nonneg N) h_eq_hyp_8392.le
  have htop := a.top y (N * K.coreArithmeticDef_1504 50) hmid he0 h_step_hyp_51998
  unfold logPrimeDef_12 at htop
  have sumDef_588 := (val_fld_4764 K hK a.F a.F a.IsMatrixLinearExistsPred640 1 a.val_fld_160 (fun α => (a.size α).2)
    (val_fld_5784 K dep τ hK hS).card.2.2).2.1
  have hc : K.Q ^ 10 + K.Q ^ 10 ≤ K.Q ^ 59 := by
    calc K.Q ^ 10 + K.Q ^ 10 = 2 * K.Q ^ 10 := by ring
      _ ≤ 100 * K.Q ^ 10 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ K.Q ^ 59 := hK.core_arithmetic_le_lem_4868 (show 10 <        59 by norm_num)
  have h_step_hyp_16176 := (val_fld_2834 K hK a.F _ _ y y _ _ 10 10 (K.Q ^ 10) (K.Q ^ 10) sumDef_588 hrp hrp le_rfl le_rfl hc).2.2.1
  have hX : norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ≤ N * (9 / 10 * K.Q * K.lam) + N * K.coreArithmeticDef_1504 50 := by
    have hw := ((val_fld_3550 K dep τ hK hS).prop_fld_1080 N s t hst).1
    have := (abs_le.1 h_step_hyp_16176).2
    linarith
  have hQe : (K.Q : ℝ) * K.coreArithmeticDef_1504 10 = K.coreArithmeticDef_1504 9 := hK.core_arithmetic_eq_lem_21514 9
  have h_eq_hyp_7130 : (K.Q : ℝ) ^ 11 * K.coreArithmeticDef_1504 50 = K.coreArithmeticDef_1504 39 := hK.core_arithmetic_eq_lem_15244 (by norm_num)
  have h_le_hyp_7904 : K.coreArithmeticDef_1504 50 ≤ K.lam := by
    have := hK.convex_measure_le_lem_3740 (show 0 ≤ 50 by norm_num)
    rwa [CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_lt_lem_878] at this
  have matrix_linear_le_lem_1420 := hK.core_arithmetic_le_lem_574 (show 9 < 10 by norm_num)
  have h_lt_hyp_1800 := hK.core_arithmetic_le_lem_574 (show 9 < 39 by norm_num)
  have h_lt_hyp_1836 := hK.core_arithmetic_le_lem_574 (show 9 < 40 by norm_num)
  have hP0 : 0 ≤ (N : ℝ) * K.J * K.lam :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg N) matrix_eq_zero_lem_168.le) (zero_le_one.trans val_fld_4140)
  have hP1 : K.J ≤ (N : ℝ) * K.J * K.lam := by
    have h1 : 1 ≤ (N : ℝ) * K.lam := one_le_mul_of_one_le_of_one_le hN1 val_fld_4140
    calc K.J = K.J * 1 := (mul_one _).symm
      _ ≤ K.J * ((N : ℝ) * K.lam) := mul_le_mul_of_nonneg_left h1 matrix_eq_zero_lem_168.le
      _ = (N : ℝ) * K.J * K.lam := by ring
  have a1 : K.coreArithmeticDef_1504 10 * K.J * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ≤ K.coreArithmeticDef_1504 10 * K.J * (N * (9 / 10 * K.Q * K.lam) + N * K.coreArithmeticDef_1504 50) :=
    mul_le_mul_of_nonneg_left hX (mul_nonneg artin_galois_ne_zero_lem_828.le matrix_eq_zero_lem_168.le)
  have a2 : K.coreArithmeticDef_1504 10 * K.J * (N * K.coreArithmeticDef_1504 50) ≤ K.coreArithmeticDef_1504 10 * ((N : ℝ) * K.J * K.lam) :=
    calc K.coreArithmeticDef_1504 10 * K.J * (N * K.coreArithmeticDef_1504 50) = (K.coreArithmeticDef_1504 10 * K.J * N) * K.coreArithmeticDef_1504 50 := by ring
      _ ≤ (K.coreArithmeticDef_1504 10 * K.J * N) * K.lam :=
        mul_le_mul_of_nonneg_left h_le_hyp_7904 (mul_nonneg (mul_nonneg artin_galois_ne_zero_lem_828.le matrix_eq_zero_lem_168.le) (Nat.cast_nonneg N))
      _ = K.coreArithmeticDef_1504 10 * ((N : ℝ) * K.J * K.lam) := by ring
  have a3 : K.coreArithmeticDef_1504 10 * K.J * (N * (9 / 10 * K.Q * K.lam)) = 9 / 10 * K.coreArithmeticDef_1504 9 * ((N : ℝ) * K.J * K.lam) := by
    rw [← hQe]; ring
  have polynomial_rings_le_lem_1128 : (K.Q : ℝ) ^ 11 * K.lam * K.J * (N * K.coreArithmeticDef_1504 50) = K.coreArithmeticDef_1504 39 * ((N : ℝ) * K.J * K.lam) := by
    rw [← h_eq_hyp_7130]; ring
  have polynomial_rings_le_lem_1056 : K.coreArithmeticDef_1504 40 * K.J ≤ K.coreArithmeticDef_1504 40 * ((N : ℝ) * K.J * K.lam) := mul_le_mul_of_nonneg_left hP1 h_eq_hyp_9720.le
  have h_eq_hyp_9614 := mul_le_mul_of_nonneg_right matrix_linear_le_lem_1420 hP0
  have h_eq_hyp_6182 := mul_le_mul_of_nonneg_right h_lt_hyp_1800 hP0
  have h_eq_hyp_6826 := mul_le_mul_of_nonneg_right h_lt_hyp_1836 hP0
  have coreArithmeticDef_306 := mul_nonneg (hK.convex_measure_lt_lem_126 9).le hP0
  linarith
