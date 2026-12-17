module
public import Proofs.Matrix.MatrixZmodPrimeEq9
public import Proofs.Matrix.MatrixZmodPrimeEqZero2

@[expose] public section

namespace AuxNs3019

theorem aux_lem_33497 : matrixZmodPrimeDef_12 := by
  intro p _
  exact ⟨zmod_complex_eq_of_matrix_lem, fun ψ hψ X => zmod_complex_eq_zero_of_matrix_lem_2 hψ X⟩

end AuxNs3019
