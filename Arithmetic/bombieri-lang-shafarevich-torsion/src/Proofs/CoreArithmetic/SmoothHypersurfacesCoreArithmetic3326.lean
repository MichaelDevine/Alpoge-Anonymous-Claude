import Proofs.CoreArithmetic.SmoothHypersurfacesCoreArithmeticEq
import Proofs.AbelianHeights.QuantitativeGoodReduction
import Proofs.PolynomialRings.QuantitativeMvpolyPolyIdeal

namespace SmoothHypersurfaces

theorem core_arithmetic_prop_lem_3326 (hm : MatrixLinearNs206) (l : CoreArithmeticStruct358) (g : CoreArithmeticStruct486) (x : CoreArithmeticStruct84) : IsPolynomialRingsExistsPred12 ∧ IsMvpolyPolyPrimeSpectrumExistsPred ∧ MatrixLinearNs1456 ∧
    Quantitative.Szpiro ∧ Quantitative.ArtinGaloisNs1736 ∧ Quantitative.IsMvpolyPolyExistsPred140 ∧ Quantitative.IsMvpolyPolyIdealExistsPred154 :=
  have h := complex_analytic_prop_lem_44 hm l g x core_arithmetic_eq_lem_19960
  ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, h.1.2.2.2.2, h.2.2, h.2.1⟩

end SmoothHypersurfaces
