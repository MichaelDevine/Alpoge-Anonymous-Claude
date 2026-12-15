module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleWittSubspaceLePart2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleLogAbsLePart2

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.CoreArithmeticNs134
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110

theorem log_le_lem_1150 (a b c : ℕ) : 0 ≤ Real.log ((a : ℝ) * b * c) := by
  have h : ((a : ℝ) * b * c) = ((a * b * c : ℕ) : ℝ) := by push_cast; ring
  rw [h]; exact Real.log_natCast_nonneg _

end AnalyticZeroFree.CoreArithmeticNs134
