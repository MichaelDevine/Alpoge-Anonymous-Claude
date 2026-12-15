import Proofs.CoreArithmetic.CoreArithmeticNs1126CoreArithmeticNs710Part2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

theorem log_le_lem_34 (box : IsLogLePred24) (polynomial_rings_eq_lem_5996 : CoreArithmeticNs1126.ConvexMeasureNs636) : IsLogPrimeEqZeroPred4 := by
  intro A q n y z R hn hR polynomial_rings_eq_lem_7266 abelianHeightsDef_16 hy hz
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have hy' : ConvexMeasureNs1194 y 1 R := convex_measure_iff_lem_166.2 hy
  have hz' : ConvexMeasureNs1194 z 1 R := convex_measure_iff_lem_166.2 hz
  have col := mul_le_mul_of_nonneg_left (polynomial_rings_eq_lem_5996 A one_pos polynomial_rings_eq_lem_7266 abelianHeightsDef_16 hy' hz' q n hn) diff_on_diff_exists_lem_8
  have part := (box A y z R hR polynomial_rings_eq_lem_7266 abelianHeightsDef_16 hy hz).1.2 {q}
  rw [Finset.sum_singleton] at part
  simp only [mul_add, mul_sub] at col
  simp only [ConvexMeasureReductionNs.logPrimeDef_12]
  nlinarith [part, col]

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134
