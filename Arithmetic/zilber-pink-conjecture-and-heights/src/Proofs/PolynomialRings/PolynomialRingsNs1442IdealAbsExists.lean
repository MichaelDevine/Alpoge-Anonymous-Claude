import Proofs.MatrixLinear.MatrixLinearNs826MatrixDetPrime
import Proofs.MatrixLinear.FinitelyGeneratedOfDegreMatrixLinearNs1992

set_option autoImplicit false
namespace PureShimura.MatrixLinearNs826.PolynomialRingsNs1442

theorem IsIdealAbsExistsPred (h : CombinatoricsGraphNs1064.FinitelyGeneratedOfDegree.IsMvpolyPolyLinIndepIffPred2) : IsAbsExistsPred92 := fun D M k M0 LinearRecurrenceNs110 linear_recurrence_eq_lem_476 => by
  obtain ⟨r, θ, 𝒯, ⟨a, b, _, ⟨j, rfl⟩, c, d⟩, e⟩ := h D M k M0 LinearRecurrenceNs110 linear_recurrence_eq_lem_476
  exact ⟨j, r, θ, ⟨𝒯, e, a⟩, c, fun i => mul_one (k * j) ▸ (d 1 _).2 ⟨_, MvPolynomial.isHomogeneous_X ℂ i, fun _ _ =>
    (MvPolynomial.eval_X i).symm⟩, b, fun j f => (d j f).1⟩

end PureShimura.MatrixLinearNs826.PolynomialRingsNs1442
