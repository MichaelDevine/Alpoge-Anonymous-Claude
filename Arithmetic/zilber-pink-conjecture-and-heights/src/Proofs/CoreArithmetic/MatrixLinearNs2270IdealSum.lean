import Proofs.MatrixLinear.MatrixLinearNs1292ArtinGaloisNs3068
import Proofs.MatrixLinear.MatrixLinearNs2270PolynomialRingsEq

set_option autoImplicit false
namespace PureShimuraBounds.MatrixLinearNs1292.MatrixLinearNs2270
variable {F G : Sc}
theorem idealSumDef (h : ArtinGaloisNs3068 F G) (lin : SumStruct4 F) (matrixLinearDef_1370 : CoreArithmeticNs3092 F) : ArtinGaloisNs2522 G := matrix_linear_eq_lem_11564 h.1 h.2 lin matrixLinearDef_1370
theorem core_arithmetic_eq_lem_13896 (aut : MatrixLinearNs2372.F.IsArtinGaloisExistsPred448) (h : ArtinGaloisNs3068 F G) (lin : SumStruct4 F) (schemes_curves_eq_lem_2204 : IsTendstoEventuallyPred2 F) (tor : IsFinrankNcardAbsLePred8 F) : IsMatrixLinearExistsPred480 G :=
  matrix_linear_le_lem_252 aut h.1 h.2 lin (fun R n M l x b c => (schemes_curves_eq_lem_2204 R (Fin n) b ((Fintype.card_fin n).trans_le c)).2 M l x) tor
end PureShimuraBounds.MatrixLinearNs1292.MatrixLinearNs2270
