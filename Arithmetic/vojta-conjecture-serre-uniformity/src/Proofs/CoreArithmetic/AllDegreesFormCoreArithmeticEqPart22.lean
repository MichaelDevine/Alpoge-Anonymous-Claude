import Proofs.WittSubspace.AllDegreesFormWittSubspaceLePart4
import Proofs.AbelianHeights.AllDegreesFormAbelianHeightsLe
import Proofs.PolynomialRings.AllDegreesFormPolynomialRingsLePart5
import Proofs.PolynomialRings.AllDegreesFormPolynomialRingsLePart4
import Proofs.PolynomialRings.AllDegreesFormPolynomialRingsMvpoly
import Proofs.AbelianHeights.AllDegreesFormLogHeightLePart2
import Proofs.AbelianHeights.AllDegreesFormLogHeightLePart3
import Proofs.CombinatoricsGraph.AllDegreesFormMvpolyPolySum
import Proofs.AbelianHeights.AllDegreesFormLogHeightLe
import Proofs.CoreArithmetic.DCoreArithmeticEqPart8
import Proofs.CoreArithmetic.AllDegreesFormLogLe1510
import Proofs.CoreArithmetic.AllDegreesFormLogExpLePart2

namespace Arithmetic2.AllDegreesForm
open Arithmetic2.D

theorem core_arithmetic_eq_lem_12258 {B : ℕ → ℕ} (hB : IsWittSubspaceEqPred1580 B) : IsPolynomialRingsEqPred746 (coreArithmeticDef_2294 B) :=
  polynomial_rings_eq_lem_6788 _ _ _ _ _ core_arithmetic_eq_lem_22296 schemesCurvesDef_826 schemes_curves_prop_lem_1360 polynomial_rings_eq_lem_6522 polynomial_rings_le_lem_1400 core_arithmetic_eq_lem_774 hB

theorem core_arithmetic_eq_lem_5856 {B : ℕ → ℕ} (hB : IsWittSubspaceEqPred1580 B) :
    IsPolynomialRingsEqPred228 fun a N _ => 9 * coreArithmeticDef_2294 B a N * (coreArithmeticDef_2294 B a N).factorial :=
  abelian_heights_eq_lem_2870 _ core_arithmetic_eq_lem_12210 (core_arithmetic_eq_lem_12258 hB)

theorem core_arithmetic_prop_lem_2806 {B : ℕ → ℕ} (hB : IsWittSubspaceEqPred1580 B) (hU : PlaneModel.ArtinGaloisNs3092)
    (hG : PlaneModel.ArtinGaloisStruct512) (hC : PlaneModel.ArtinGaloisStruct124) (hD : PlaneModel.CardNatDegStruct)
    (hO : PlaneModel.PolynomialRingsNs1190) : IsMvpolyPolyCoeffEqZeroPred6 (sumDef_630 (coreArithmeticDef_2294 B)) :=
  abelian_heights_eq_lem_1028 _ core_arithmetic_eq_lem_22296 (combinatorics_graph_eq_lem_4942 abelian_heights_eq_lem_688 hU hG hC hD hO)
    (core_arithmetic_eq_lem_12258 hB)

end Arithmetic2.AllDegreesForm
