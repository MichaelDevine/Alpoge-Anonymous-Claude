module
public import Proofs.CoreArithmetic.CorollariesCoreArithmetic1684
public import Proofs.PolynomialRings.CorollariesCoeffEq720
public import Proofs.ComplexAnalytic.CorollariesTendsto2
public import Proofs.CoreArithmetic.CorollariesDerivEventually12
public import Proofs.MatrixLinear.CorollariesZetaLseries2Part2

namespace Corollaries

public theorem core_arithmetic_eq_lem_2388 : IsPolynomialRingsNeZeroPred52 :=
  fun _ hj _ _ _ hu h₁ h₂ ↦ core_arithmetic_eq_lem_17598 hj hu h₁ h₂

public theorem core_arithmetic_eq_lem_8366 : IsDerivEventuallyPred :=
  fun _ _ _ hψ h0 h1 h_eventually_hyp_212 ↦ polynomial_rings_prop_of_deriv_lem_2 hψ h0 h1 h_eventually_hyp_212

public theorem core_arithmetic_eq_lem_16054 : IsMvpolyPolyEventuallyPred8 :=
  fun _ _ _ hψ h ↦ mvpoly_poly_eventually_lem_16 hψ h

public theorem core_arithmetic_eq_lem_9346 : IsMvpolyPolyPrimeEventuallyPred :=
  fun _ _ _ _ _ _ _ hp diff_det_eq_of_matrix_lem_6 hA h_step_hyp_15398 h ↦ complex_analytic_eq_zero_of_mvpoly_poly_lem_8 hp diff_det_eq_of_matrix_lem_6 hA h_step_hyp_15398 h

public theorem core_arithmetic_eq_lem_13252 : IsDerivEventuallyPred2 :=
  fun _ _ _ _ _ _ he hζ hg hg0 hg1 hR h_step_hyp_14068 hM prop_fld_1538 h_eq_hyp_9244 h_step_hyp_16080 ↦
    deriv_eventually_lem_12 he hζ hg hg0 hg1 hR h_step_hyp_14068 hM prop_fld_1538 h_eq_hyp_9244 h_step_hyp_16080

public theorem core_arithmetic_eq_lem_22942 : IsDerivPrimeEventuallyPred :=
  fun _ _ _ hp hu ↦ deriv_eventually_of_prime_lem hp hu

end Corollaries
