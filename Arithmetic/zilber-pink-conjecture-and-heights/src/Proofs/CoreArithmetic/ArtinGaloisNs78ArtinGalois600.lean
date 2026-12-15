import Proofs.PolynomialRings.ArtinGaloisNs78ComputableEq10
import Proofs.PolynomialRings.ArtinGaloisNs78CoeffSum2
import Proofs.PolynomialRings.ArtinGaloisNs78MatrixLinearEqPart2
import Proofs.PolynomialRings.ArtinGaloisNs78MvpolyPolyCoeff
import Proofs.PolynomialRings.ArtinGaloisNs78Mono

set_option autoImplicit false
namespace MixedShimuraBounds.ArtinGaloisNs78
open MixedShimura PureShimuraBounds.B
theorem artin_galois_prop_lem_600 (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) (artinGaloisDef_260 : IsArtinGaloisExistsPred448) (norm_sum_eq_lem_28 : MatrixLinearNs2598) (go : ArtinGaloisNs298.IsWittSubspaceEqPred1046) (li : SumStruct4) (IsNormLePred22 : IsMatrixLinearExistsPred622) (sp : IsAbsMemPred40) (matrix_linear_eq_lem_534 : IsMatrixLinearExistsPred318) (mu : IsCardMemPred4) :
    ∀ F, PureShimuraBounds.PolynomialRingsNs712 F → IsCoreArithmeticEqPred2584 F :=
  polynomial_rings_eq_lem_6940 a.b.hB1 a.l.val_fld_366 (computable_eq_lem_10 a go mu) (coeffSumDef_2 x.lv go IsNormLePred22 sp matrix_linear_eq_lem_534 mu) (IsConvexMeasureIffPred li) (polynomial_rings_eq_lem_6198 a x artinGaloisDef_260 norm_sum_eq_lem_28)
end MixedShimuraBounds.ArtinGaloisNs78
