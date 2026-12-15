import Proofs.ConvexMeasure.BoxPrime280Part2
import Proofs.ConvexMeasure.CoreArithmeticNs1126MatrixEq1782Part2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.Box
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

namespace CoreArithmeticNs3882
variable {A : ConvexMeasureReductionNs}

theorem core_arithmetic_eq_of_prime_lem_122 (ℓ : Nat.Primes) {y z : A.M.F} {R : ℕ} (hy : ConvexMeasureNs1194 y 1 R) (hz : ConvexMeasureNs1194 z 1 R) (i : ℤ) :
    (CoreArithmeticNs1126.convexMeasureDef_754 R (fun j => y.step ((j : ℝ) * 1)) (fun j => z.step ((j : ℝ) * 1)) i).index ℓ =
      primeDef_280 A ℓ y z R i := by
  have h := hy.convex_measure_prop_lem_1492 one_pos hz i
  simp only [div_one, Nat.floor_natCast, mul_one] at h
  simp only [mul_one]
  rw [CoreArithmeticNs1126.ConvexMeasureNs1974.index, CoreArithmeticNs1126.ConvexMeasureNs356.core_arithmetic_eq_lem_2532, CoreArithmeticNs1126.ConvexMeasureNs356.convex_measure_eq_of_prime_lem_40, primeDef_280, h, WittSubspaceNs50.conv]

end CoreArithmeticNs3882

theorem core_arithmetic_eq_lem_9034 (IsConvexMeasureLePred64 : CoreArithmeticNs1126.ConvexMeasureNs356) : CoreArithmeticNs3882 := by
  intro A ℓ y z R hy hz
  have hy' : ConvexMeasureNs1194 y 1 R := convex_measure_iff_lem_166.2 hy
  have hz' : ConvexMeasureNs1194 z 1 R := convex_measure_iff_lem_166.2 hz
  rw [IsConvexMeasureLePred64 A ℓ one_pos hy' hz', one_mul]
  simp only [div_one, Nat.floor_natCast]
  exact Finset.sum_congr rfl fun i _ => by rw [CoreArithmeticNs3882.core_arithmetic_eq_of_prime_lem_122 ℓ hy' hz' i]

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.Box
