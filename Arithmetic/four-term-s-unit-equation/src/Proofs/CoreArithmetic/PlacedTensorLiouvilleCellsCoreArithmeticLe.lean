module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs20
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticIffPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart23

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666
namespace ConvexMeasureNs2026
namespace MatrixLinearNs2790
open CoreArithmeticNs170 CoreArithmeticNs170.Sub
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

section Cells
variable {c : ConvexMeasureNs20 M} {π : ℤ → M.toCoreArithmeticNs170.matrixLinearDef_1282}

theorem core_arithmetic_le_lem_2164 (IsAbsExistsPred156 : ∀ m, Sub.matrixLinearDef_58 (π m) ⊤ = c.z.step m ⊓ c.z'.step (-m)) (n : ℕ) (m : ℤ) :
    Sub.matrixLinearDef_58 (π m) ⊤ ≤ ((n : ℝ≥0) • c.z).step (n * m) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [FilteredRingGrading.convex_measure_ne_zero_lem_168]
  · rw [IsAbsExistsPred156, FilteredRingGrading.convex_measure_eq_lem_7182 (Nat.cast_ne_zero.2 hn), NNReal.coe_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hn)]
    exact inf_le_left

theorem core_arithmetic_eq_lem_11088 (matrix_linear_eq_zero_lem_1342 : ∀ m m', m ≠ m' → π m * π m' = 0)
    (steps : ∀ m : ℤ, c.z.step m = ⨆ i ≥ m, Sub.matrixLinearDef_58 (π i) ⊤) (n : ℕ) {m : ℤ} {b : ℝ} (hb : n * m < b) :
    (((n : ℝ≥0) • c.z).step b).matrixLinearDef_58 (π m) = ⊥ := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Nat.cast_zero, CoreArithmeticNs3666.zero_smul', FilteredRingGrading.convex_measure_eq_lem_136, FilteredRingGrading.convex_measure_le_lem_886 (by simpa using hb), Sub.core_arithmetic_le_lem_1906]
  · have lt : m < ⌈b / n⌉ := Int.lt_ceil.2 ((lt_div_iff₀' (Nat.cast_pos.2 hn.bot_lt)).2 hb)
    rw [FilteredRingGrading.convex_measure_eq_lem_7182 (Nat.cast_ne_zero.2 hn), NNReal.coe_natCast, c.int.1, steps, ConvexMeasureNs826.core_arithmetic_eq_lem_25566]
    refine iSup_eq_bot.2 fun i => ?_
    rw [ConvexMeasureNs826.core_arithmetic_eq_lem_25566]
    exact iSup_eq_bot.2 fun hi => by rw [← matrix_linear_eq_lem_2128, matrix_linear_eq_zero_lem_1342 m i (lt.trans_le hi).ne, matrix_linear_le_lem_1668]

theorem core_arithmetic_le_of_sum_lem_32 (matrix_linear_eq_zero_lem_1342 : ∀ m m', m ≠ m' → π m * π m' = 0)
    (total : ∑ m ∈ Finset.Icc (-(c.R : ℤ)) c.R, π m = 1)
    (steps : ∀ m : ℤ, c.z.step m = ⨆ i ≥ m, Sub.matrixLinearDef_58 (π i) ⊤) {x y : M.F} {n : ℕ}
    (h : ∀ (m : ℤ) a, (x.step a).matrixLinearDef_58 (π m) ≤ y.step (a + n * m)) (a b : ℝ) :
    x.step a ⊓ ((n : ℝ≥0) • c.z).step b ≤ y.step (a + b) := by
  rw [← matrix_linear_eq_lem_11784 (x.step a ⊓ _), ← total]
  refine sum_le_lem_1514 fun m _ => ?_
  rcases le_or_gt b (n * m) with hb | hb
  · exact (core_arithmetic_le_lem_2282 _ inf_le_left).trans ((h m a).trans (y.anti (add_le_add_right hb a)))
  · exact (core_arithmetic_le_lem_2282 _ inf_le_right).trans ((core_arithmetic_eq_lem_11088 matrix_linear_eq_zero_lem_1342 steps n hb).trans_le bot_le)

theorem core_arithmetic_le_lem_5762 (IsAbsExistsPred156 : ∀ m, Sub.matrixLinearDef_58 (π m) ⊤ = c.z.step m ⊓ c.z'.step (-m)) {x : M.F}
    (keep : ∀ a m, (x.step a).matrixLinearDef_58 (π m) ≤ x.step a) (n : ℕ) (m : ℤ) (a : ℝ) :
    ((x.convex_measure_eq_lem_126 (n * m : ℤ)).step a).matrixLinearDef_58 (π m) ≤ (x ⊞₂ (n : ℝ≥0) • c.z).step a := by
  have box := FilteredRingGrading.convex_measure_le_lem_2472 x ((n : ℝ≥0) • c.z) (a - n * m) (n * m)
  rw [sub_add_cancel] at box
  rw [FilteredRingGrading.convex_measure_eq_zero_lem_412, Int.cast_mul, Int.cast_natCast]
  exact (le_inf (keep _ m) ((core_arithmetic_le_lem_2282 _ le_top).trans (core_arithmetic_le_lem_2164 IsAbsExistsPred156 n m))).trans box
end Cells

end MatrixLinearNs2790
end ConvexMeasureNs2026
end PlacedTensorLiouville
