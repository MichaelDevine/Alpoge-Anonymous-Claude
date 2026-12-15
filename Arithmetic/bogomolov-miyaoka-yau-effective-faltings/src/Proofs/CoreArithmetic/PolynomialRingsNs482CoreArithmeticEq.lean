import Proofs.CoreArithmetic.PolynomialRingsNs482ArtinGaloisNs440
import Proofs.PolynomialRings.PolynomialRingsNs2068PolynomialRingsEq
import Proofs.PolynomialRings.PolynomialRingsNs486PolynomialRingsEq
import Proofs.PolynomialRings.PolynomialRingsNs2118PolynomialRingsEq
import Proofs.PolynomialRings.PolynomialRingsNs1736DerivCoeffEq
import Proofs.PolynomialRings.PolynomialRingsNs1270DerivCoeffEq

namespace Arithmetic2.MilnorWood.PolynomialRingsNs482

theorem core_arithmetic_eq_lem_24556 : IsCoreArithmeticEqPred186 := by
  intro cells δ R _ G hG
  refine ⟨PolynomialRingsNs486.polynomial_rings_exists_lem_616 δ G hG, fun x X ρ hX => ⟨fun y => PolynomialRingsNs2068.polynomial_rings_iff_lem_80 X y,
    fun R' _ φ => PolynomialRingsNs1736.polynomial_rings_eq_lem_5144 hX R' φ, fun μ Φ hΦ => PolynomialRingsNs1736.coeff_exists_lem_64 hX hΦ,
    fun M c G' hG' => ConvexMeasureNs1032.PolynomialRingsNs634.PolynomialRingsNs2118.polynomial_rings_exists_of_mvpoly_poly_lem_120 G G' x X ρ hX M c hG',
    fun hR hx hg X' ρ' hX' => PolynomialRingsNs1270.polynomial_rings_exists_lem_810 cells hR hG hX hX' hx hg⟩⟩

end Arithmetic2.MilnorWood.PolynomialRingsNs482
