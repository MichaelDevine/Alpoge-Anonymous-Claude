import Proofs.MatrixLinear.CoreArithmeticNs2488SubmoduleMonoAbs
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticIffPart2
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixMatrix8
import Proofs.LinearRecurrence.LinearRecurrenceNatNs8NatIdPart2

namespace CoreArithmeticNs2522

open Matrix CoreArithmeticNs2488 Module

theorem wittPrimeDef : IsMatrixComputableCardExistsPred2 := by
  refine ⟨coreArithmeticDef_1256, by unfold coreArithmeticDef_1256; fun_prop, fun κ _ _ j E N hN h hF T hT => ?_⟩
  obtain ⟨_, hs⟩ := h.core_arithmetic_eq_lem_3128
  let i : matrixMatrixDef_220 j →ₗ[ℤ] Matrix κ κ ℤ := (matrixMatrixDef_220 j).subtype.toAddMonoidHom.toIntLinearMap
  have hi : Function.Injective i := Subtype.val_injective
  have : Module.Finite ℤ (matrixMatrixDef_220 j) := .of_injective i hi
  have : Module.IsTorsionFree ℤ (matrixMatrixDef_220 j) := hi.moduleIsTorsionFree i (map_smul i)
  obtain ⟨n, hn, hx⟩ := (hF.matrix_linear_prop_lem_2224 h hs).abs_ne_zero_of_finrank_lem (h.core_arithmetic_prop_lem_2532 hs) (by simpa using hN)
    ((LinearMap.finrank_le_finrank_of_injective hi).trans (by
      rw [finrank_matrix, finrank_self, mul_one, sq]
      exact Nat.mul_le_mul hN hN)) ⟨T, hT⟩
  refine ⟨n, hn, ?_⟩
  have := AddSubgroup.mem_map_of_mem (matrixMatrixDef_220 j).subtype.toAddMonoidHom hx
  rw [AddMonoidHom.map_closure] at this
  refine AddSubgroup.closure_mono ?_ this
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨y.2, le_of_eq_of_le ?_ hy⟩
  change (y.1 * (E⁻¹ * y.1ᵀ * E)).trace = ((star y).1 * y.1).trace
  rw [mul_assoc, ← hs, nonsing_inv_mul_cancel_left _ _ h.matrix_eq_fld, trace_mul_comm]

end CoreArithmeticNs2522
