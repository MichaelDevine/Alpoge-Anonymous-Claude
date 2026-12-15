import Proofs.CoreArithmetic.CoreArithmeticNs134LogLePred24Part2

open MeasureTheory
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134
open PlacedTensorLiouville Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

namespace ConvexMeasureNs602

theorem convex_measure_eq_lem_3934 {A : ConvexMeasureReductionNs} {y : A.M.F} {R : ℕ} (hl : ConvexMeasureNs2026.ConvexMeasureNs836 y R) (l : ℤ) {a : ℝ}
    (ha : a ∈ Set.Ioc ((l : ℝ) - 1) l) : y.step a = y.step l := by
  rw [hl.1 a, Int.ceil_eq_iff.2 ha]

theorem integral_eq_lem_104 {A : ConvexMeasureReductionNs} {y : A.M.F} {R : ℕ} (hl : ConvexMeasureNs2026.ConvexMeasureNs836 y R) (l : ℤ) :
    ∫ a in Set.Ioc ((l : ℝ) - 1) l, -A.deg_ne_lem (y.step a) = -A.deg_ne_lem (y.step l) := by
  rw [setIntegral_congr_fun measurableSet_Ioc fun a
      ha => by rw [convex_measure_eq_lem_3934 hl l ha], setIntegral_const]
  simp

end ConvexMeasureNs602

theorem convex_measure_le_lem_3256 : ConvexMeasureNs602 := by
  intro A y R l hy hl
  have hnn : ∀ a, 0 ≤ -A.deg_ne_lem (y.step a) := fun a => neg_nonneg.2 (A.sum_le_lem_244 (hy.2 a))
  calc -A.deg_ne_lem (y.step l) = ∫ a in Set.Ioc ((l : ℝ) - 1) l, -A.deg_ne_lem (y.step a) :=
        (ConvexMeasureNs602.integral_eq_lem_104 hl l).symm
    _ ≤ ∫ a, -A.deg_ne_lem (y.step a) := setIntegral_le_integral (A.integrable_le_lem_16 hy).neg
        (Filter.Eventually.of_forall hnn)
    _ = A.D y := by rw [ConvexMeasureReductionNs.D, integral_neg]

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134
