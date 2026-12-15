import Proofs.MatrixLinear.UniformBoundsArtinGaloisNs1316
import Proofs.PolynomialRings.MatrixLinearNs2114SumExists6
set_option autoImplicit false

theorem UniformBounds.MatrixLinearNs2114.val_iff_lem_404 : UniformBounds.IsMatrixLinearExistsPred654 := by
  intro k K _ _ _ _ _ σ _ _ z D polynomial_rings_iff_lem_218 O h
  have := h.1
  exact (UniformBounds.MatrixLinearNs2114.matrix_linear_prop_of_matrix_lem z D polynomial_rings_iff_lem_218.tb polynomial_rings_iff_lem_218.dual O h.2).imp_left fun q a => (q a).imp fun u e => ⟨e.1, by rw [one_mul, pow_one]; exact e.2⟩
