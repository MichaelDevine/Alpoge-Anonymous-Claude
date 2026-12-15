import Proofs.CoreArithmetic.CoreArithmeticNs122CoreArithmeticEqPart2
import Proofs.AbelianHeights.CoreArithmeticNs122AbelianHeightsLe
import Proofs.AbelianHeights.AbelianHeightsNs18FinrankLe110

namespace Arithmetic2.CoreArithmeticNs202.CoreArithmeticNs122

open Corollaries Corollaries.ConvexMeasureNs62 Arithmetic2.CoreArithmeticNs202.AbelianHeightsNs18 Module

theorem abelian_heights_le_lem_178 {D D' : ℕ} (h : D ≤ D') : AbelianHeightsNs446.FinrankStruct78 D (IsAbelianHeightsLePred94 D') 1 :=
  fun _ _ _ hF t h0 h1 => finrank_le_lem_96 (hF.trans h) t h0 h1

theorem abelian_heights_le_lem_822 (D : ℕ) : (1 : ℝ) ≤ IsAbelianHeightsLePred94 D :=
  Nat.one_le_cast.2 (one_le_two.trans (finrank_ne_zero_lem_8 D))

theorem finrank_le_lem_84 : FinrankStruct136 IsAbelianHeightsLePred32 :=
  abelian_heights_prop_of_finrank_lem fun _ _ _ _ _ _ _ hm h_step_hyp_39844 hN =>
    finrank_le_lem_218 (abelian_heights_le_lem_822 _) (abelian_heights_le_lem_178 (Nat.mul_le_mul_left 6 hm)) h_step_hyp_39844 hN

theorem finrank_le_lem_232 (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic]
    (N : ℕ) (h_step_hyp_39844 : ¬ AbelianHeightsNs446.IsAbelianHeightsExistsPred60 W) (hN : AbelianHeightsNs446.IsAbelianHeightsExistsPred120 W N) : N ≤ IsAbelianHeightsLePred32 (finrank ℚ K) := by
  have h1 : (N : ℝ) ≤ 6 * (10 ^ 1800) ^ 2 * (2 * 180 * (AbelianHeightsNs446.MatrixLinearNs650 (IsAbelianHeightsLePred94 (6 * finrank ℚ K)) 1
      (finrank ℚ K) : ℝ) ^ (AbelianHeightsNs446.linear_recurrence_eq_lem_486 + 2)) ^ (2 * 180 : ℝ) :=
    AbelianHeightsNs446.PolynomialRingsNs2126.artin_galois_eq_lem_7062 _ 1 (abelian_heights_le_lem_822 _) K (abelian_heights_le_lem_178 le_rfl) W N h_step_hyp_39844 hN
  rw [show (2 * 180 : ℝ) = (360 : ℕ) by norm_num, Real.rpow_natCast] at h1
  refine le_trans ?_ (abelian_heights_le_lem_34 le_rfl)
  generalize AbelianHeightsNs446.linear_recurrence_eq_lem_486 + 2 = k at h1 ⊢
  exact_mod_cast h1

end Arithmetic2.CoreArithmeticNs202.CoreArithmeticNs122

theorem abelian_heights_eq_lem_2764 : StrongUniformity :=
  Arithmetic2.CoreArithmeticNs202.CoreArithmeticNs122.abelian_heights_eq_lem_1232
    (Arithmetic2.CoreArithmeticNs202.CoreArithmeticNs122.core_arithmetic_eq_lem_7396 _ Arithmetic2.CoreArithmeticNs202.CoreArithmeticNs122.finrank_le_lem_84)
