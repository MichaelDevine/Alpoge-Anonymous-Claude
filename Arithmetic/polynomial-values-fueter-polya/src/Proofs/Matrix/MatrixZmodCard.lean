module
public import Proofs.Weierstrass.WeierstrassValuationMvpoly2
public import Proofs.Matrix.MatrixFinrankSubmoduleEq4

@[expose] public section

namespace AuxNs3019

open Matrix

theorem aux_lem_8941 : matrixZmodFinsetDef := by
  intro p _ μ M M' hp hμ h
  exact eq_of_matrix_finset_lem_2 μ (hμ.trans (by rw [ZMod.card]; omega)) M M' fun a =>
    (h a).imp fun U ⟨hU, h_step_36029⟩ => ⟨hU, by rw [h_step_36029, Matrix.mulVec_mulVec]⟩

end AuxNs3019
