module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMatrixMatrix2
import Proofs.CoreArithmetic.CoreArithmeticNs3200TensorLiouville2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs110 CoreArithmeticNs3200

theorem convex_measure_eq_lem_2980 (A : MatrixLinearNs110) : Nonempty (ConvexMeasureNs62 A) := by
  classical
  obtain ⟨f, hG, φ, hφ, artin_galois_le_lem_3434⟩ := sum_eq_lem_276 A
  refine ⟨{
    deg := fun S => if h : A.ConvexMeasureNs104 S then f (IsSubmoduleIffPred S h) else 0
    summable := fun t S h => matrix_linear_ne_of_matrix_lem t h
    nonpos := fun S h => ?_
    convex_measure_eq_lem_4092 := fun S S' h h' => ?_
    reindex := fun e S h => ?_
    act := fun g _ _ S h => ?_
    step := fun U hU => ?_
    IsAbsExistsPred156 := fun g S h hg => ?_
    cut := fun S h => ?_ }⟩
  · have := artin_galois_le_lem_3434 _ _ (.neg (IsSubmoduleIffPred S h))
    rw [map_neg, hφ] at this
    rw [dite_eq_left h]
    linarith
  · have h₁ := artin_galois_le_lem_3434 _ _ (.add (IsSubmoduleIffPred S h) (IsSubmoduleIffPred S' h'))
    have h₂ := artin_galois_le_lem_3434 _ _ (.sub (IsSubmoduleIffPred S h) (IsSubmoduleIffPred S' h'))
    simp only [map_sub, map_add, hφ] at h₁ h₂
    rw [dite_eq_left h, dite_eq_left h', dite_eq_left (convex_measure_eq_lem_7706 h h'), core_arithmetic_eq_lem_15324 h h']
    linarith
  · rw [dite_eq_left h, dite_eq_left (matrix_eq_lem_2464 _ h), core_arithmetic_eq_lem_20480 e h]
  · rw [dite_eq_left h, dite_eq_left (convex_measure_mem_lem_258 g h), ← core_arithmetic_eq_lem_19082 g h, hG]
  · rw [dite_eq_left (convex_measure_eq_lem_6330 hU), ← hφ]
    exact artin_galois_le_lem_3434 _ _ (.step hU)
  · have := artin_galois_le_lem_3434 _ _ (.IsAbsExistsPred156 hg h)
    rw [map_sub, hφ, hφ] at this
    rw [dite_eq_left h, dite_eq_left (matrix_eq_lem_2464 _ h)]
    linarith
  · have := artin_galois_le_lem_3434 _ _ (.cut h)
    rw [map_sub, map_add, hφ, hφ, hφ] at this
    rw [dite_eq_left h, dite_eq_left (matrix_eq_lem_2464 _ h), dite_eq_left (matrix_eq_lem_860 _ h)]
    linarith

end PlacedTensorLiouville
