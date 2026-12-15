import Proofs.ComplexAnalytic.ComplexAnalyticNs198MvpolyPolySubmodule
import Proofs.PolynomialRings.ProjectiveVarietiesPolyNeZero

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ComplexAnalyticNs198
open Matrix Complex MatrixLinearNs2372 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

theorem val_iff_of_mvpoly_poly_lem_16 (c0 : MatrixLinearNs2372.MatrixLinearNs1428.CoreArithmeticNs100) (K : Subfield ℂ) : IsMvpolyPolySubmoduleIffPred6 K := by
  intro κ _ N x j hind halg
  exact OptimalSubvarieties.BinaryPolynomial.ProjectiveVarieties.mvpoly_poly_eventually_lem_12 (a := fun i => x (j i)) c0 x j (fun _ => rfl) hind
    (OptimalSubvarieties.BinaryPolynomial.ProjectiveVarieties.poly_ne_zero_lem_34 hind x fun k h => (hind.option_iff_transcendental (x k)).1 h (halg k))

theorem polynomial_rings_eq_lem_4908 : PolynomialRingsStruct232 → coreArithmeticDef_1042 → CoreArithmeticStruct312 → IsFinrankExistsPred178 → CoreArithmeticNs1604 → OptimalSubvarieties.IsMatrixLinearExistsPred488 → OptimalSubvarieties.IsAnalyticMatrixDerivExistsPred :=
  fun G L K B _ _ => complex_analytic_eq_lem_74 (val_iff_of_mvpoly_poly_lem_16 G.c0 _) L K B

end OptimalSubvarieties.ComplexAnalyticNs198
