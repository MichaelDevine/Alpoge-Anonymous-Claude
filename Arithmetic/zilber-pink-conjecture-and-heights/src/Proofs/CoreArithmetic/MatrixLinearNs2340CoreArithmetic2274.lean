import Proofs.CoreArithmetic.MatrixLinearNs2340ArtinGaloisExists
import Proofs.CoreArithmetic.CoreArithmeticNs2842CardExists
import Proofs.ArtinGalois.MatrixLinearNs1876Sum210

set_option autoImplicit false
namespace MixedShimuraBounds.MatrixLinearNs2340
open MixedShimura
theorem core_arithmetic_prop_lem_2274 (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) (pt : MatrixLinearNs642.IsPolynomialRingsExistsPred100) (matrixLinearDef_486 : OptimalSubvarieties.MatrixLinearNs192.MatrixLinearStruct158) (tac_step_4 : ArtinGaloisNs298.IsWittSubspaceEqPred1046) (finrank_eq_lem_10 : OptimalSubvarieties.IsMatrixExistsPred246 9) (norm_le_lem_130 : PureShimuraBounds.K.IsNormAbsNeZeroPred) (convex_eq_lem_2 : PureShimuraBounds.B.IsMatrixLinearExistsPred622)
    (polyIdealPrimeDef : PureShimuraBounds.B.CardStruct106) (mul : PureShimuraBounds.B.IsCardMemPred4) (sp : PureShimuraBounds.MatrixLinearNs1876.IsArtinGaloisExistsPred184) (F : ℕ → ℕ) (diffOnDiffProdDef : PureShimuraBounds.PolynomialRingsNs712 F) : IsComplexAnalyticLePred8 (PureShimuraBounds.IsCombinatoricsGraphLePred60 F) :=
  card_nat_deg_norm_le_lem a x pt matrixLinearDef_486 tac_step_4 norm_le_lem_130 convex_eq_lem_2 polyIdealPrimeDef mul sp diffOnDiffProdDef (CoreArithmeticNs2842.core_arithmetic_eq_lem_5166 a x norm_le_lem_130 finrank_eq_lem_10 F diffOnDiffProdDef)
end MixedShimuraBounds.MatrixLinearNs2340
