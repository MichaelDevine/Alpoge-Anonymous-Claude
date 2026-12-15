import Proofs.LinearRecurrence.LinearRecurrenceNs22Matrix316
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.PolynomialRings.WPolynomialRingsNs988
import Proofs.MatrixLinear.CoreArithmeticNs3740MatrixLinearPred4
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.LinearRecurrenceNs22
open Matrix Polynomial Finset
section
variable {R : Type} [CommRing R] (n : ℕ)
end
theorem core_arithmetic_eq_lem_15052 : MatrixLinearNs906 := fun m => by
  obtain ⟨c, l, r, l', h⟩ := PureShimuraBounds.W.linear_recurrence_eq_lem_962 m
  have := PureShimuraBounds.CoreArithmeticNs3752.ArtinGaloisNs1958.polynomial_rings_prop_lem_664 l
  have := PureShimuraBounds.CoreArithmeticNs3752.ArtinGaloisNs1958.polynomial_rings_prop_lem_664 l'
  exact ⟨c, r, h⟩
end PureShimura.CoreArithmeticNs3740.LinearRecurrenceNs22
