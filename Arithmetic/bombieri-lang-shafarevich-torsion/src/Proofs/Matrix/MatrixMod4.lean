module
public import Proofs.MvPolynomial.MvpolyMatrixLinearMap

public section

namespace aux_sym_5167.aux_sym_6953.AuxNs41

open AuxNs5437

theorem aux_lem_11229 : finsetDef_57 := by
  intro ι B _ _ C j
  refine ⟨fun c => ?_, fun c => ?_, fun c c' => ?_⟩
  · funext J
    simp only [matrixFinsetDef_11, finsetCardSumDef_6, Matrix.mulVec_sum, Matrix.mulVec_smul]
  · funext J
    rw [matrixFinsetDef_11, matrixFinsetDef_11, Matrix.mulVec_mulVec, ← Matrix.map_mul, C.diff_mul_diff,
      Matrix.map_zero _ (map_zero _), Matrix.zero_mulVec]
    rfl
  · funext J
    simp only [matrixFinsetDef_11, Pi.add_apply, Matrix.mulVec_add]

end aux_sym_5167.aux_sym_6953.AuxNs41
