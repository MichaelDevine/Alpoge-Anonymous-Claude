import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticStruct360
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem core_arithmetic_eq_lem_25464 (z : ι → ℤ) (F : MatrixLinearNs1586 dep → convexMeasureDef_52) :
    G.matrix_linear_exists_lem dep z F = matrix_linear_exists_lem_20 (sumDef_428 (fun β : WittSubspaceNs122 dep => (β, false)) (fun β => (β, true)) fun β => z (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) F := by
  funext x ω
  rcases x with ⟨β, _ | _⟩
  · simp [G.matrix_linear_exists_lem, matrix_linear_exists_lem_20, sumDef_428]
  · simp [G.matrix_linear_exists_lem, matrix_linear_exists_lem_20, sumDef_428]

theorem core_arithmetic_eq_lem_9760 : CoreArithmeticNs82 (fun β : WittSubspaceNs122 dep => ((β, false) : MatrixLinearNs1586 dep)) fun β => (β, true) :=
  ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩

theorem core_arithmetic_eq_lem_4990 {n : ℕ} (s t : WittSubspaceNs122 dep → ℝ≥0) (ξ : ℝ≥0) (β : WittSubspaceNs122 dep) (hst : s β ≤ t β) (l : ℕ) :
    core_arithmetic_eq_of_matrix_lem_476 (fun j : Fin n => (ξ • G.wt (n := n) dep s t) ((β, false), j)) l ≤ core_arithmetic_eq_of_matrix_lem_476 (fun j : Fin n => (ξ • G.wt (n := n) dep s t) ((β, true), j)) l := by
  unfold core_arithmetic_eq_of_matrix_lem_476
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, G.wt]
  split_ifs <;> (try simp_all) <;> exact mul_le_mul_of_nonneg_left hst ξ.2

theorem core_arithmetic_eq_lem_4524 : IsCoreArithmeticEqPred144 := by
  intro _ h_step_hyp_16870 A d n K ι _ _ dep F z s t ξ y e i m hst
  rw [core_arithmetic_eq_lem_25464]
  refine h_step_hyp_16870 K (fun β : WittSubspaceNs122 dep => ((β, false) : MatrixLinearNs1586 dep)) (fun β => (β, true)) (fun β => z (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) F _ y e i m
    core_arithmetic_eq_lem_9760 fun β => ?_
  rcases hst β with h | h
  · exact Or.inr (core_arithmetic_eq_lem_4990 s t ξ β h)
  · exact Or.inl h

end Arithmetic2.E.CoreArithmeticNs3364
