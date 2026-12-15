module
public import Proofs.ComplexAnalytic.ComplexAnalyticNs82ZmodIff18
public import Proofs.MatrixLinear.MatrixLinearNs154ComplexAnalyticEq
public import Proofs.CoreArithmetic.CoreArithmeticNs3564CoeffEq910
public import Proofs.CoreArithmetic.CoreArithmeticNs3564CoreArithmeticNe
public import Proofs.MatrixLinear.CoreArithmeticNs3564Coeff38
public import Proofs.MatrixLinear.CoreArithmeticNs3564MatrixLinearEq
public import Proofs.CoreArithmetic.CoreArithmeticNs3564CoreArithmeticEqPart3
public import Proofs.ComplexAnalytic.CoreArithmeticNs3564LawsAnalyticIff2
public import Proofs.ComplexAnalytic.CoreArithmeticNs3564SumExistsSubmodule
public import Proofs.ComplexAnalytic.CoreArithmeticNs3564DiffEqDeriv
public import Proofs.MatrixLinear.CoreArithmeticNs3564RingMvpolyPolyCoeff
public import Proofs.ArtinGalois.CoreArithmeticNs3564FieldIdealIdeal28
public import Proofs.MatrixLinear.CoreArithmeticNs3564IdealExistsSubmodule

@[expose] public section

namespace Corollaries.CoreArithmeticNs3564

theorem core_arithmetic_eq_lem_13006 : IsPrimeSuppAbsExistsPred :=
  matrix_linear_ne_zero_lem_424
    { order := deriv_coeff_abs_eq_lem
      artinGaloisDef_1462 := artin_galois_eq_lem_3610
      count := matrix_linear_eq_lem_3506
      IsAbsExistsPred204 := core_arithmetic_eq_lem_13162
      val_fld_1838 := complex_analytic_eq_lem_666
      theta := matrix_linear_eq_lem_8904
      zeros := card_abs_eq_lem_8
      witt_subspace_eq_of_mvpoly_poly_lem_350 := matrix_linear_eq_lem_910
      translation := complex_analytic_eq_lem_782
      artin_galois_eq_lem_9182 := matrix_linear_mem_lem_1098
      core_arithmetic_prop_of_log_supp_lem := matrix_linear_eq_lem_10920
      ideal_discr_finrank_exists_lem := complex_analytic_eq_lem_338
      line := core_arithmetic_exists_lem_560
      distinct := core_arithmetic_eq_lem_20152 }

end Corollaries.CoreArithmeticNs3564
