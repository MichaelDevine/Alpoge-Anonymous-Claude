module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmeticNs2422

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree.CoreArithmeticNs600
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

theorem log_le_lem_914 {T k q : ℝ} (hT : 100 ≤ T) (core_arithmetic_exists_lem_758 : 0 ≤ k) (hk : k ≤ T ^ 61) (polynomial_rings_eq_lem_1442 : 0 ≤ q) (hq : q ≤ T) :
    Real.log (1 + (k + 2 + q)) ≤ T ^ 2 := by
  have val_fld_5822 : 1 ≤ T := by linarith
  have h_le_hyp_1386 : T ≤ T ^ 61 := le_self_pow₀ val_fld_5822 (by norm_num)
  have h1 : 1 + (k + 2 + q) ≤ T ^ 62 := by
    have he : T ^ 62 = T * T ^ 61 := by ring
    rw [he]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ T - 1 by linarith) (show (0 : ℝ) ≤ T ^ 61 - T by linarith)]
  have hpos : 0 < 1 + (k + 2 + q) := by linarith
  have h_log_height_hyp_12 : Real.log T ≤ T := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  calc Real.log (1 + (k + 2 + q)) ≤ Real.log (T ^ 62) := Real.log_le_log hpos h1
    _ = 62 * Real.log T := by rw [Real.log_pow]; norm_num
    _ ≤ 62 * T := by linarith
    _ ≤ T ^ 2 := by nlinarith

end AnalyticZeroFree.CoreArithmeticNs600
