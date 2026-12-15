import Proofs.PolynomialRings.WCoreArithmeticNs410
import Proofs.CoreArithmetic.WComputableCardEq
import Proofs.CoreArithmetic.WCoreArithmeticEq
import Proofs.PolynomialRings.WPolynomialRingsEq
import Proofs.PolynomialRings.WPolynomialRingsEqPart2
import Proofs.MatrixLinear.WHom
import Proofs.MatrixLinear.WMvpolyPolyCoeff
import Proofs.CoreArithmetic.WSchemesCurvesNs118
import Proofs.PolynomialRings.WMatrixLinearNs684
import Proofs.CoreArithmetic.MatrixLinearNs828
import Proofs.CoreArithmetic.ArtinGaloisNs1384
import Proofs.MatrixLinear.WMatrixLinearLe
import Proofs.AbelianHeights.WExistsMvpolyPoly
import Proofs.CoreArithmetic.ECoreArithmetic1740
import Proofs.PolynomialRings.ProjectiveVarietiesPolynomialRingsEqPart23

namespace ProjectiveVarieties.W

theorem core_arithmetic_prop_lem_1502 : MatrixLinearStruct112 where
  witt_subspace_eq_of_mvpoly_poly_lem_350 := CoreArithmeticNs410
  degBound := computable_card_eq_lem
  core_arithmetic_eq_lem_23980 := core_arithmetic_eq_lem_11232
  position := polynomial_rings_eq_lem_2308
  IsMatrixLinearIffPred80 := polynomial_rings_eq_lem_4584
  val_fld_3058 := computable_eq_lem_292
  val_fld_4270 := matrix_linear_exists_lem_518
  val_fld_2120 := SchemesCurvesNs118
  cut := MatrixLinearNs684
  order := MatrixLinearNs828
  generator := ArtinGaloisNs1384
  val_fld_4660 := matrix_linear_le_lem_1992
  core_arithmetic_eq_lem_2052 := abelian_heights_eq_lem_1902

theorem core_arithmetic_eq_lem_2052 : CoreArithmeticNs3310 :=
  matrix_linear_prop_lem_2180 core_arithmetic_eq_lem_15082 E.core_arithmetic_eq_lem_20606.val_fld_2690 core_arithmetic_prop_lem_1502 (E.core_arithmetic_prop_lem_1740.val_fld_3912 core_arithmetic_eq_lem_15082 E.core_arithmetic_eq_lem_20606) (polynomial_rings_eq_lem_5328 core_arithmetic_eq_lem_15082) (E.core_arithmetic_prop_lem_1740.val_fld_3220 core_arithmetic_eq_lem_15082 E.core_arithmetic_eq_lem_20606)

end ProjectiveVarieties.W
