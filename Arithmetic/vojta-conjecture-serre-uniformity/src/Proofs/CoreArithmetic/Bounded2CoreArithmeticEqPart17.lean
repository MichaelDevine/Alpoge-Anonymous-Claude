import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart22
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLe

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70
open Arithmetic2.E.CoreArithmeticNs3364 (CoreArithmeticNs82)
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

private theorem core_arithmetic_eq_lem_9760 {ι : Type} {dep : ι → ℕ} :
    CoreArithmeticNs82 (fun β : WittSubspaceNs122 dep => ((β, false) : MatrixLinearNs1586 dep)) fun β => (β, true) :=
  ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩

private theorem core_arithmetic_eq_lem_4990 {ι : Type} {dep : ι → ℕ} {n : ℕ} (s t : WittSubspaceNs122 dep → ℝ≥0)
    (ξ : ℝ≥0) (β : WittSubspaceNs122 dep) (hst : s β ≤ t β) (l : ℕ) :
    core_arithmetic_eq_of_matrix_lem_476 (fun j : Fin n => (ξ • G.wt (n := n) dep s t) ((β, false), j)) l ≤
      core_arithmetic_eq_of_matrix_lem_476 (fun j : Fin n => (ξ • G.wt (n := n) dep s t) ((β, true), j)) l := by
  unfold core_arithmetic_eq_of_matrix_lem_476
  have hmul : ξ * s β ≤ ξ * t β := by gcongr
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, G.wt, Bool.false_eq_true, ite_true, ite_false]
  split_ifs <;> simp [hmul]

theorem core_arithmetic_eq_lem_4524 : IsCoreArithmeticEqPred144 := by
  intro h_step_hyp_29856 _ A n K hK ι _ _ dep F z z' s t ξ y e i m hst h
  have hfr : coreArithmeticDef_1100 K dep z' = coreArithmeticDef_198 (fun β : WittSubspaceNs122 dep => ((β, false) : MatrixLinearNs1586 dep))
      (fun β => (β, true)) (fun β => K.val (z' (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) - K.val (z (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)))
      (coreArithmeticDef_1100 K dep z) := by
    funext α x
    rcases α with ⟨β, _ | _⟩
    · simp only [coreArithmeticDef_1100, G.matrix_linear_exists_lem, coreArithmeticDef_198]
      simp
      ring
    · simp [coreArithmeticDef_1100, G.matrix_linear_exists_lem, coreArithmeticDef_198]
  rw [hfr]
  refine ((h_step_hyp_29856 K hK F (coreArithmeticDef_1100 K dep z)).wittSubspaceDef_454 (fun β : WittSubspaceNs122 dep => ((β, false) : MatrixLinearNs1586 dep))
    (fun β => (β, true)) _ _ y e i m core_arithmetic_eq_lem_9760 fun β => ?_).2 h
  rcases hst β with hle | heq
  · exact Or.inr (core_arithmetic_eq_lem_4990 s t ξ β hle)
  · exact Or.inl (by rw [heq, sub_self])

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
