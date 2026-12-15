import Proofs.PolynomialRings.PolynomialRingsNs1080HomArtinGaloisNs1088
import Proofs.PolynomialRings.PolynomialRingsNs2270MvpolyPoly42
set_option autoImplicit false
namespace PolynomialRingsNs1080.PolynomialRingsNs2270
theorem core_arithmetic_prop_lem_2 : PolynomialRingsNs1080.PolynomialRingsNs1500 := fun _ _ _ _ h _ n =>
  haveI := h.1
  matrix_linear_prop_of_matrix_lem h.2 fun a => n fun G m => a G m
end PolynomialRingsNs1080.PolynomialRingsNs2270
