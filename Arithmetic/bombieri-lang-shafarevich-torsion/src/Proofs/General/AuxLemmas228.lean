import Mathlib
import Proofs.Convex.ConvexMvpolyPoly4
import Proofs.Matrix.MatrixDetComplex13
import Proofs.Matrix.MatrixTraceFinrank7
import Proofs.Convex.ConvexMatrixDetIff
import Proofs.Matrix.MatrixDetComplexEq35
import Proofs.Matrix.MatrixDetLinearMapEq8
import Proofs.Matrix.MatrixDetComplexEq32
import Proofs.Matrix.MatrixRingHomComplexEq3
import Proofs.Matrix.MatrixFinrankSubmodule9
set_option autoImplicit false

namespace aux_sym_9078

theorem aux_lem_2932 : aux_sym_5162 := by
  intro g τ₀ h
  refine ⟨fun s hs => ⟨MatrixDetNs40.aux_lem_17085 h hs, MatrixDetNs40.aux_mem_lem_388 h s⟩,
    fun Y hY hS => MatrixDetNs40.aux_eq_lem_16148 h hY hS, fun s hs => ⟨MatrixDetNs33.aux_eq_lem_1764 h hs,
      MatrixRingHomNs3.aux_lem_17171 h hs⟩, fun 𝔩 h_step_13154 => MatrixFinrankNs.finrank_complex_iff_lem_2 𝔩 h_step_13154 ?_⟩
  intro Y hY hS
  exact (MatrixDetNs40.aux_eq_lem_16148 h hY hS).exists

end aux_sym_9078
