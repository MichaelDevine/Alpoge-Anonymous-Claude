module

public import Proofs.NumberField.NumberFieldMatrixDet41
public import Proofs.Matrix.MatrixDetTraceNeZero3
public import Proofs.Matrix.MatrixDetTraceLe8

@[expose] public section

namespace AuxNs3019

theorem aux_lem_14585 : matrixDetZmodDef_7 := by
  intro p hp l aux_sym_2101 A₁ A₂ hA₁ hA₂ hs₁ hs₂ τ₁ τ₂ hτ₁ hτ₂ ψ hψ h_step_51863
  exact AuxNs1262.matrix_le_of_det_zmod_lem hp.out aux_sym_2101 hA₁ hA₂ hs₁ hs₂ hτ₁ hτ₂ hψ h_step_51863

theorem aux_lem_19001 : matrixDetTraceDef_11 := by
  intro p hp l _ A hA hs τ hτ J c aux_sym_5952 hc h_step_37372 a
  exact AuxNs1262.trace_le_of_matrix_det_lem hp.out hA hs hτ aux_sym_5952 hc h_step_37372 a

end AuxNs3019
