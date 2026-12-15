module
public import Proofs.AbelianHeights.CorollariesAbelianHeights192Part2
public import Proofs.MatrixLinear.CorollariesMatrixLinearExists

@[expose] public section

namespace Corollaries

open Matrix

theorem matrix_card_zmod_eq_lem : IsMatrixPrimeCardExistsPred := by
  intro p _ μ M M' hp hμ h
  exact matrix_linear_exists_of_matrix_card_lem μ (hμ.trans (by rw [ZMod.card]; omega)) M M' fun a =>
    (h a).imp fun U ⟨hU, h_step_hyp_40784⟩ => ⟨hU, by rw [h_step_hyp_40784, Matrix.mulVec_mulVec]⟩

end Corollaries
