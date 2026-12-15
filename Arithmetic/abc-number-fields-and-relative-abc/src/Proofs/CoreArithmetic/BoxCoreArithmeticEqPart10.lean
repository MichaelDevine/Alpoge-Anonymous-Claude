import Proofs.ConvexMeasure.BoxPrime280Part2
import Proofs.ConvexMeasure.CoreArithmeticNs1126MatrixEq1782Part2
import Proofs.CoreArithmetic.CoreArithmeticNs1126ConvexMeasureLePart2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.Box
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854 Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs1126

namespace CoreArithmeticNs528
variable {A : ConvexMeasureReductionNs}

theorem core_arithmetic_eq_of_prime_lem_94 (ℓ : Nat.Primes) {y z : A.M.F} {R : ℕ} (hy : ConvexMeasureNs2026.ConvexMeasureNs836 y R) (hz : ConvexMeasureNs2026.ConvexMeasureNs836 z R)
    (i : ℤ) : primeDef_280 A ℓ y z R i =
      (convexMeasureDef_754 R (fun j : ℤ => y.step (j : ℝ)) (fun j : ℤ => z.step (j : ℝ)) i).index ℓ := by
  have h := (convex_measure_iff_lem_166.2 hy).convex_measure_prop_lem_1492 one_pos (convex_measure_iff_lem_166.2 hz) i
  simp only [mul_one, div_one, Nat.floor_natCast] at h
  rw [primeDef_280, ConvexMeasureNs1974.index, ConvexMeasureNs356.core_arithmetic_eq_lem_2532, ConvexMeasureNs356.convex_measure_eq_of_prime_lem_40, h, WittSubspaceNs50.conv]

end CoreArithmeticNs528

open CoreArithmeticNs528 in
theorem core_arithmetic_eq_lem_12836 (good : CoreArithmeticNs1126.CoreArithmeticNs710) : CoreArithmeticNs528 := by
  intro A y z R i polynomial_rings_eq_lem_7266 abelianHeightsDef_16 hy hz
  have hg := CoreArithmeticNs2800.convex_measure_le_lem_1914 good (r := R) (Y := fun j : ℤ => y.step (j : ℝ))
    (Z := fun j : ℤ => z.step (j : ℝ)) (fun _ => ⟨polynomial_rings_eq_lem_7266.2 _, abelianHeightsDef_16.2 _⟩) i
  simp only [core_arithmetic_eq_of_prime_lem_94 _ hy hz]
  exact ⟨hg.fin.core_arithmetic_exists_lem_6, hg.fin.log_prime_abs_le_lem⟩

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.Box
