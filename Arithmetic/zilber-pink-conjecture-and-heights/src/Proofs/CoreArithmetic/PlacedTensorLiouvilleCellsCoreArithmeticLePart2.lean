module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs20Part2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleCoreArithmeticIff
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart54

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
  rw [IsAbsExistsPred156]; refine inf_le_left.trans ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [FilteredRingGrading.convex_measure_ne_zero_lem_168]
  · rw [FilteredRingGrading.convex_measure_eq_lem_7182 (by exact_mod_cast hn), NNReal.coe_natCast, mul_div_cancel_left₀ _ (by exact_mod_cast hn)]

theorem core_arithmetic_eq_lem_11088 (matrix_linear_eq_zero_lem_1342 : ∀ m m', m ≠ m' → π m * π m' = 0)
    (steps : ∀ m : ℤ, c.z.step m = ⨆ i ≥ m, Sub.matrixLinearDef_58 (π i) ⊤) (n : ℕ) {m : ℤ} {b : ℝ} (hb : n * m < b) :
    (((n : ℝ≥0) • c.z).step b).matrixLinearDef_58 (π m) = ⊥ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Nat.cast_zero, zero_mul] at hb
    simp [FilteredRingGrading.convex_measure_ne_zero_lem_168, not_le.2 hb, CoreArithmeticNs170.Sub.core_arithmetic_le_lem_1906]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hle : ((n : ℝ≥0) • c.z).step b ≤ c.z.step (m + 1 : ℤ) := by
    rw [FilteredRingGrading.convex_measure_eq_lem_7182 (by exact_mod_cast hn), NNReal.coe_natCast, c.int.1]
    exact c.z.anti (Int.cast_le.2 (Int.lt_ceil.2 ((lt_div_iff₀ hn').2 (by linarith))))
  refine le_bot_iff.1 ((Sub.submodule_eq_lem_330 _).le_iff_le.2 (hle.trans ?_))
  rw [steps]; refine iSup₂_le fun i hi => (Sub.submodule_eq_lem_330 _).le_iff_le.1 ?_
  rw [← Sub.matrix_linear_eq_lem_2128, matrix_linear_eq_zero_lem_1342 m i (by omega), Sub.matrix_linear_le_lem_1668]

theorem core_arithmetic_le_of_sum_lem_32 (matrix_linear_eq_zero_lem_1342 : ∀ m m', m ≠ m' → π m * π m' = 0)
    (total : ∑ m ∈ Finset.Icc (-(c.R : ℤ)) c.R, π m = 1)
    (steps : ∀ m : ℤ, c.z.step m = ⨆ i ≥ m, Sub.matrixLinearDef_58 (π i) ⊤) {x y : M.F} {n : ℕ}
    (h : ∀ (m : ℤ) a, (x.step a).matrixLinearDef_58 (π m) ≤ y.step (a + n * m)) (a b : ℝ) :
    x.step a ⊓ ((n : ℝ≥0) • c.z).step b ≤ y.step (a + b) := by
  refine (Sub.matrix_linear_eq_lem_11784 _).symm.le.trans (total ▸ sum_le_lem_1514 fun m _ => ?_)
  by_cases hm : (n : ℝ) * m < b
  · exact ((Sub.submodule_eq_lem_330 _).monotone_l inf_le_right).trans
      ((core_arithmetic_eq_lem_11088 matrix_linear_eq_zero_lem_1342 steps n hm).le.trans bot_le)
  · exact ((Sub.submodule_eq_lem_330 _).monotone_l inf_le_left).trans ((h m a).trans (y.anti (by linarith)))

theorem core_arithmetic_le_lem_5762 (IsAbsExistsPred156 : ∀ m, Sub.matrixLinearDef_58 (π m) ⊤ = c.z.step m ⊓ c.z'.step (-m)) {x : M.F}
    (keep : ∀ a m, (x.step a).matrixLinearDef_58 (π m) ≤ x.step a) (n : ℕ) (m : ℤ) (a : ℝ) :
    ((x.convex_measure_eq_lem_126 (n * m : ℤ)).step a).matrixLinearDef_58 (π m) ≤ (x ⊞₂ (n : ℝ≥0) • c.z).step a := by
  rw [FilteredRingGrading.convex_measure_eq_zero_lem_412]
  refine (le_inf (keep _ m) (((Sub.submodule_eq_lem_330 _).monotone_l le_top).trans (core_arithmetic_le_lem_2164 IsAbsExistsPred156 n m))).trans ?_
  convert FilteredRingGrading.convex_measure_le_lem_2472 x _ (a - ((n * m : ℤ) : ℝ)) (n * m) using 2; push_cast; ring
end Cells
end MatrixLinearNs2790
end ConvexMeasureNs2026
end PlacedTensorLiouville
