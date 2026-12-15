import Proofs.CoreArithmetic.WittSubspaceNs334

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

namespace CoreArithmeticNs1468

theorem abs_le_lem_1002 (e : ℕ) (k : Unit) (i : Fin e) : (WittSubspaceNs806.ev 0 e k i).natAbs ≤ 1 := by
  rw [WittSubspaceNs806.witt_subspace_eq_lem_2214]
  rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
  · simp [h]
  · simp [zero_pow h.ne']

end CoreArithmeticNs1468

theorem core_arithmetic_eq_lem_25426 : ∀ (_ : Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226.MatrixLinearNs1594), IsCoreArithmeticLePred152 := by
  intro h_step_hyp_54660 A e S hS
  have h := h_step_hyp_54660 A (WittSubspaceNs806.ev 0 e) S 1 hS one_ne_zero (CoreArithmeticNs1468.abs_le_lem_1002 e)
  simp only [Nat.cast_one, Real.log_one, mul_zero, zero_add, Fintype.card_unit, Fintype.card_fin] at h
  linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334
