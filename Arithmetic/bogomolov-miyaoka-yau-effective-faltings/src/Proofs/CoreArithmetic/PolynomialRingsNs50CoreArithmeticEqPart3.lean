import Proofs.CoreArithmetic.PolynomialRingsNs50WittSubspaceNs56
import Proofs.MatrixLinear.MatrixLinearNs2618SuppCoeffEq
import Proofs.MatrixLinear.BaseChangeMatrixLinear54
import Proofs.MatrixLinear.MatrixLinearNs2736Matrix808

namespace Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50

theorem core_arithmetic_eq_lem_20366 : IsCoreArithmeticEqPred402 := by
  intro val_fld_4704 R _ g C hC
  refine ⟨MatrixLinearNs2618.ideal_prime_iff_of_fin_place_lem_2 hC, fun j hj => MatrixLinearNs2618.combinatorics_graph_eq_lem_5658 hC hj,
    fun C' hC' hg hr => MatrixLinearNs2618.matrix_linear_eq_lem_2432 hC hC' hg hr, MatrixLinearNs2618.matrix_linear_eq_lem_11596 hC,
    fun μ => ?_, fun R' _ ρ => ⟨BaseChange.artin_galois_prop_lem_444 ρ hC, BaseChange.matrix_det_eq_of_mvpoly_poly_lem_14 ρ C, BaseChange.coeff_eq_zero_lem_128 ρ,
      fun y hy => BaseChange.matrix_linear_mem_lem_2406 ρ hy, fun C' μ Φ Φ' _ h h_step_hyp_48670 hcomm => BaseChange.core_arithmetic_exists_lem_2 ρ h h_step_hyp_48670 hcomm⟩,
    fun R₀ _ ρ hρ hc => BaseChange.matrix_linear_eq_of_inj_coeff_lem_2 ρ hρ hC (MatrixLinearNs2618.ideal_prime_iff_of_fin_place_lem_2 hC) hc⟩
  obtain ⟨Φ, hΦ, matrix_linear_eq_lem_10524⟩ := ((val_fld_4704 R).2 μ).1
  obtain ⟨C', h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628⟩ := MatrixLinearNs2736.witt_exists_of_prime_lem hC hΦ matrix_linear_eq_lem_10524
  exact ⟨C', Φ, h1, h2, h3, matrix_linear_eq_lem_10524, h4, h5, core_arithmetic_eq_lem_23628⟩

end Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50
