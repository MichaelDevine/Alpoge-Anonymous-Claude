import Proofs.ArtinGalois.UniformPoints2ArtinGaloisNs2372
import Proofs.PolynomialRings.PolynomialRingsNs1032CoreArithmeticEq

set_option autoImplicit false
theorem UniformPoints2.PolynomialRingsNs1032.core_arithmetic_eq_lem_17544 : UniformPoints2.IsArtinGaloisEqPred1630 := fun ⟨c, hc, H⟩ => ⟨c, hc, fun σ _ _ _ _ ι κ _ _ _ π q w l =>
  UniformPoints2.PolynomialRingsNs1032.matrix_linear_prop_of_matrix_lem π (fun α q w => H σ ι κ α π q w l) q w⟩
