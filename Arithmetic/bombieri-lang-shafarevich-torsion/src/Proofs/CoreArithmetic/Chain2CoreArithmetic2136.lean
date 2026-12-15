import Proofs.CoreArithmetic.OneCoreArithmeticStruct30
import Proofs.CoreArithmetic.OneCoreArithmeticEqPart2
import Proofs.PolynomialRings.OneCoreArithmeticLt
import Proofs.PolynomialRings.ArtinGaloisNs2960PolynomialRingsLe
import Proofs.CoreArithmetic.OneCoreArithmeticDvd
import Proofs.CombinatoricsGraph.OnePolyCoeff
import Proofs.CombinatoricsGraph.OneOrderCoeffEq104
import Proofs.CombinatoricsGraph.OneCardNormLe
import Proofs.PolynomialRings.OneCoeffEq14
import Proofs.MatrixLinear.OneSystemPolynomialRingsStruct324
import Proofs.AbelianHeights.OneAbelianHeightsLe
import Proofs.AbelianHeights.OneAlgebraAbelianHeightsEq

namespace Arithmetic2.Variants.PolynomialRingsNs2322.Chain2
open Arithmetic2.One Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960

theorem core_arithmetic_prop_lem_2136 : CoreArithmeticStruct380 where
  integer := polynomial_rings_le_lem_926
  convexMeasureDef_208 := tot_deg_le_lem_8
  simple := combinatorics_graph_le_lem_1438
  core_arithmetic_eq_lem_24118 := core_arithmetic_eq_lem_9030
  relation := matrix_card_le_lem_28
  height := combinatorics_graph_eq_lem_5920
  mono := core_arithmetic_eq_lem_12180
  core_arithmetic_prop_of_finrank_compact_lem := polynomial_rings_le_lem_1664
  mvpolyPolyDef_368 := matrix_linear_eq_lem_10878
  step := abelian_heights_eq_lem_2828
  core_arithmetic_eq_lem_18102 := core_arithmetic_eq_lem_3342
  bound := core_arithmetic_le_lem_5260

theorem core_arithmetic_prop_lem_3712 (witt_subspace_eq_of_mvpoly_poly_lem_350 : IsCoreArithmeticLePred296) (gate : ∀ a, TotDegSumStruct a (artinGaloisDef_40 a 8)) (symbols : CoreArithmeticNs138)
    (core_arithmetic_eq_lem_18102 : ArtinGaloisConstantsNs2 PolynomialRingsNs70.IsArtinGaloisLePred164) (zero : IsFinrankLogLePred8 IsFinrankLogLePred2) :
    (∀ d n : ℕ, AbcStatement.SharpInequalityAt d (1 / (n + 1)) (core_arithmetic_eq_lem_19206 d n)) ∧ AbcStatement.IsMvpolyPolyEqPred12 :=
  core_arithmetic_prop_lem_1570 core_arithmetic_prop_lem_2136 witt_subspace_eq_of_mvpoly_poly_lem_350 gate symbols core_arithmetic_eq_lem_18102 zero polynomial_rings_eq_lem_6968

end Arithmetic2.Variants.PolynomialRingsNs2322.Chain2
