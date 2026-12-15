import Proofs.PolynomialRings.CInjCardExists
import Proofs.CoreArithmetic.CoreArithmeticNs2896Surj24
import Proofs.CoreArithmetic.MixedShimuraBoundsAbsLe1170

set_option autoImplicit false
namespace MixedShimuraBounds.CoreArithmeticNs2896
open ArtinGaloisNs298.C CoreArithmeticNs1418 CoreArithmeticNs1418.P

theorem core_arithmetic_eq_lem_18838 (core_arithmetic_iff_lem_726 : IsConvexLtPred) (matrix_linear_mem_lem_244 : IsSumExistsPred40) (sum_eq_lem_1098 : IsDetNeZeroPred8) (adj : IsMatrixLinearEqZeroPred12) (h_step_hyp_3546 : NormStruct40) (core_arithmetic_eq_lem_3076 : IsDerivInjCardExistsPred) (ch : PolynomialRingsMapsNs) (artin_galois_eq_lem_6632 : CoreArithmeticNs2176) (nz : PolynomialRingsNs300) (coe : CoreArithmeticNs1244)
    (complex_analytic_subset_lem : ComplexAnalyticNs182) (artin_galois_exists_lem_670 : CoreArithmeticNs1770) (lim : CombinatoricsGraphNs804) : MixedShimuraBounds.C.IsInjCardExistsPred := fun g r a M b R tac_step_4 hb hr => by
  have MatrixLinearNs1918 : 65536 ≤ R := tac_step_4.matrix_linear_mem_of_mvpoly_poly_lem_134.mono hb
  obtain ⟨I, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, L, Y, z, s, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7⟩ := InjCardStruct8 core_arithmetic_iff_lem_726 matrix_linear_mem_lem_244 sum_eq_lem_1098 adj h_step_hyp_3546 core_arithmetic_eq_lem_3076 ch artin_galois_eq_lem_6632 nz coe complex_analytic_subset_lem artin_galois_exists_lem_670 lim tac_step_4 hb hr
    (B := PureShimuraBounds.A 9 R) ((MixedShimuraBounds.core_arithmetic_le_lem_6708 (by omega) (by omega)).trans (MixedShimuraBounds.core_arithmetic_le_lem_4240 (m := 1) (by norm_num) R))
  exact ⟨I, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, L, Y, z, s, h1, PureShimuraBounds.PolynomialRingsNs120.ComplexAnalyticNs128.complex_analytic_eq_lem_494 h2 (by norm_num), h3, h4, h5,
    fun p hp => core_arithmetic_eq_lem_23628 p ⟨hp.1, p, hp, fun i j => by simp⟩, h7⟩

end MixedShimuraBounds.CoreArithmeticNs2896
