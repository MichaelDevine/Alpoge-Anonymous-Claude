import Proofs.Matrix.MatrixFinrankSubmodule5
import Proofs.Matrix.MatrixTraceRingHomIff
import Proofs.Matrix.MatrixDetSubring
import Proofs.Computability.PrimeComputableFinset2

namespace AuxNs4304

open Matrix AuxNs4254 Module

theorem aux_decl_143 : matrix_card_aux := by
  refine ⟨auxDef_6014, by unfold auxDef_6014; fun_prop, fun κ _ _ j E N hN h hF T hT => ?_⟩
  obtain ⟨_, hs⟩ := h.aux_eq_lem_2133
  let i : matrixSubringComapDef j →ₗ[ℤ] Matrix κ κ ℤ := (matrixSubringComapDef j).subtype.toAddMonoidHom.toIntLinearMap
  have hi : Function.Injective i := Subtype.val_injective
  have : Module.Finite ℤ (matrixSubringComapDef j) := .of_injective i hi
  have : Module.IsTorsionFree ℤ (matrixSubringComapDef j) := hi.moduleIsTorsionFree i (map_smul i)
  obtain ⟨n, hn, hx⟩ := (hF.of_matrix_lem_336 h hs).aux_ne_zero_lem_470 (h.aux_lem_21509 hs) (by simpa using hN)
    ((LinearMap.finrank_le_finrank_of_injective hi).trans (by
      rw [finrank_matrix, finrank_self, mul_one, sq]
      exact Nat.mul_le_mul hN hN)) ⟨T, hT⟩
  refine ⟨n, hn, ?_⟩
  have := AddSubgroup.mem_map_of_mem (matrixSubringComapDef j).subtype.toAddMonoidHom hx
  rw [AddMonoidHom.map_closure] at this
  refine AddSubgroup.closure_mono ?_ this
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨y.2, le_of_eq_of_le ?_ hy⟩
  change (y.1 * (E⁻¹ * y.1ᵀ * E)).trace = ((star y).1 * y.1).trace
  rw [mul_assoc, ← hs, nonsing_inv_mul_cancel_left _ _ h.fld_1968, trace_mul_comm]

end AuxNs4304
