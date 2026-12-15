import Proofs.CoreArithmetic.CoreArithmeticEqPart26
import Proofs.MatrixLinear.FMatrixLinearMem
import Proofs.PolynomialRings.FSchemesCurvesNs842
import Proofs.CoreArithmetic.FCoreArithmeticEqPart4
import Proofs.MatrixLinear.FPrimeEq246
import Proofs.CoreArithmetic.FCoreArithmeticEqPart2
import Proofs.PolynomialRings.PolynomialRingsEqPart3
import Proofs.CoreArithmetic.FCoreArithmeticEqPart5
import Proofs.PolynomialRings.FCardAbsProd
import Proofs.MatrixLinear.FMatrixLinearNe
import Proofs.PolynomialRings.FPolynomialRingsExists
import Proofs.CoreArithmetic.DCoreArithmetic3168
import Proofs.CoreArithmetic.WSchemesCurvesNs118

namespace ProjectiveVarieties.F

theorem core_arithmetic_prop_lem_2408 : PolynomialRingsStruct462 where
  val_fld_3142 := core_arithmetic_eq_lem_19834
  val_fld_2366 := matrix_linear_mem_lem_1332
  split := SchemesCurvesNs842
  val_fld_4886 := core_arithmetic_eq_lem_2708
  val_fld_2622 := prime_eq_lem_246
  tac_step_30 := core_arithmetic_eq_lem_20252
  val_fld_910 := polynomial_rings_eq_lem_1344
  connected := core_arithmetic_eq_lem_5250
  transfer := matrix_exists_lem_274
  maximal := matrix_linear_ne_zero_lem_704
  natural := polynomial_rings_exists_lem_246

theorem core_arithmetic_eq_lem_168 : PolynomialRingsNs1922 :=
  polynomial_rings_eq_lem_2064 ⟨core_arithmetic_eq_lem_15082, D.core_arithmetic_eq_lem_1208.witt_subspace_eq_of_mvpoly_poly_lem_350, W.SchemesCurvesNs118 core_arithmetic_eq_lem_15082 E.core_arithmetic_eq_lem_20606.val_fld_2690, D.core_arithmetic_prop_lem_3168.proper D.core_arithmetic_eq_lem_1208, D.core_arithmetic_prop_lem_3168.summand D.core_arithmetic_eq_lem_1208⟩
    core_arithmetic_prop_lem_2408

end ProjectiveVarieties.F
