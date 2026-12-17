import Proofs.NumberField.NumberFieldMvpolyMatrixDefs5
import Proofs.Matrix.MatrixDetSubmoduleEqZero
set_option autoImplicit false

theorem aux_sym_3085.P.aux_sym_1707 : aux_sym_3085.complexDef_511 := fun _ _ _ k h i => by
  obtain ⟨e, f, n, T, a, b, c, t, p⟩ := aux_sym_3085.P.AuxNs3051.aux_decl_21 k h i
  exact ⟨_, _, n, b, a, c, by simpa only [t] using p⟩
