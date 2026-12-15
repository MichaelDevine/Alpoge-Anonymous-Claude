module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMatrixMatrix2
import Proofs.CoreArithmetic.CoreArithmeticNs3200TensorLiouville2Part2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs110 CoreArithmeticNs3200

theorem convex_measure_eq_lem_2980 (A : MatrixLinearNs110) : Nonempty (ConvexMeasureNs62 A) := by
  classical
  obtain ⟨f, hf, φ, hφ, hr⟩ := sum_eq_lem_276 A
  refine ⟨{
    deg := fun S => if h : A.ConvexMeasureNs104 S then f (IsSubmoduleIffPred S h) else 0
    summable := fun t _ => matrix_linear_ne_of_matrix_lem t
    nonpos := fun S h => by
      have := hr _ _ (.neg (IsSubmoduleIffPred S h)); rw [map_neg, hφ] at this; simp only [dif_pos h]; linarith
    convex_measure_eq_lem_4092 := fun S S' h h' => by
      have := hr _ _ (.add (IsSubmoduleIffPred S h) (IsSubmoduleIffPred S' h'))
      have := hr _ _ (.sub (IsSubmoduleIffPred S h) (IsSubmoduleIffPred S' h'))
      simp only [map_sub, map_add, hφ] at *
      simp only [dif_pos h, dif_pos h', dif_pos (convex_measure_eq_lem_7706 h h'), core_arithmetic_eq_lem_15324 h h']; linarith
    reindex := fun e S h => by simp only [dif_pos h, dif_pos (matrix_eq_lem_2464 _ h), core_arithmetic_eq_lem_20480 e h]
    act := @fun g _ _ S h => by simp only [dif_pos h, dif_pos (convex_measure_mem_lem_258 g h), ← core_arithmetic_eq_lem_19082 g h, hf]
    step := fun U hU => by simpa only [dif_pos (convex_measure_eq_lem_6330 hU), hφ] using hr _ _ (.step hU)
    IsAbsExistsPred156 := fun g S h hg => by
      have := hr _ _ (.IsAbsExistsPred156 hg h); rw [map_sub, hφ, hφ] at this
      simp only [dif_pos h, dif_pos (matrix_eq_lem_2464 _ h)]; linarith
    cut := fun S h => by
      have := hr _ _ (.cut h); rw [map_sub, map_add, hφ, hφ, hφ] at this
      simp only [dif_pos h, dif_pos (matrix_eq_lem_860 _ h), dif_pos (matrix_eq_lem_2464 _ h)]; linarith }⟩

end PlacedTensorLiouville
