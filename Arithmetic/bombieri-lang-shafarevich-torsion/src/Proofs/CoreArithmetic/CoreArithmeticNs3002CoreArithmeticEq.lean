import Proofs.MatrixLinear.UniformBoundsArtinGaloisNs1316
import Proofs.PolynomialRings.CoreArithmeticNs3002RatNormSumLe
set_option autoImplicit false

namespace UniformBounds.CoreArithmeticNs3002

theorem core_arithmetic_eq_of_matrix_lem_476 : UniformBounds.CoreArithmeticNs2850 := by
  intro k K _ _ _ _ ι κ _ _ z x a
  refine val_le_lem_48 (ht z) (fun O => le_max_left _ _) (fun O s m => ?_) a
  obtain ⟨b, rfl⟩ := m
  exact le_max_of_le_right (Finset.le_sup (f := fun i => O.valuation (z i)) (Finset.mem_univ b))

end UniformBounds.CoreArithmeticNs3002
