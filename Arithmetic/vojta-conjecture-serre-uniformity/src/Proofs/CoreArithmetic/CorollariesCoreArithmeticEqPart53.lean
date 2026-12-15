module
public import Proofs.CoreArithmetic.CorollariesSumZmodEq
public import Proofs.CoreArithmetic.CorollariesSumZmodExists

@[expose] public section

namespace Corollaries

theorem core_arithmetic_eq_lem_25800 : IsMatrixPrimeSumExistsPred := by
  intro p _
  exact ⟨sum_zmod_eq_of_matrix_lem, fun ψ hψ X => sum_zmod_exists_of_matrix_lem_2 hψ X⟩

end Corollaries
