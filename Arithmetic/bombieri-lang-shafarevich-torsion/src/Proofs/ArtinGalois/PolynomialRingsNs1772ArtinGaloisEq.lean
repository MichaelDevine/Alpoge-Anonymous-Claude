import Proofs.PolynomialRings.UniformPoints2PolynomialRingsNs2010
import Proofs.PolynomialRings.PolynomialRingsNs1772PolynomialRingsIff

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.PolynomialRingsNs1772
open MvPolynomial IntermediateField Set
open MatrixLinearNs2160.MatrixLinearNs718.J (IsDerivExistsPred14 matrix_det_le_of_prod_lem)

theorem artin_galois_eq_lem_608 (ideal_prime_eq_lem_30 : UniformPoints2.IsMvpolyPolyIdealIffPred24) (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) : UniformPoints2.IsPolynomialRingsEqPred940 := by
  intro k K _ _ _ _ fg σ _ _ u D polynomial_rings_iff_lem_218 m f pole tac_step_4
  obtain ⟨η, q, χ, A, B, i, D', top, h_step_hyp_38630, complex_analytic_eq_zero_of_mvpoly_poly_lem_12, z, q0, witt_subspace_eq_lem_336, matrix_linear_exists_lem_1364, sumDef_142, e⟩ := pole
  have id := ((ideal_prime_eq_lem_30 k K σ).2 η h_step_hyp_38630.tb.1).1 χ z complex_analytic_eq_zero_of_mvpoly_poly_lem_12
  obtain ⟨O, val_iff_lem_160, m1, core_arithmetic_eq_lem_18448, log_sum_prod_exists_lem, st⟩ := norm_iff_lem top (o := none) (i := some i) (Option.some_ne_none i).symm (h_step_hyp_38630.tb.1.ne_zero i) z
    (fun a p => Ideal.mem_span_singleton.1 (id.le p)) q0 witt_subspace_eq_lem_336 sumDef_142
  obtain ⟨w, hw, l⟩ := tac_step_4 O ⟨val_iff_lem_160, fun c => by simpa using m1 (C c)⟩
  have ch := ((matrixLinearDef_1116 k K fg σ u polynomial_rings_iff_lem_218.tb).2 _ D' h_step_hyp_38630).2 D polynomial_rings_iff_lem_218 w
  have mvpolyPolyDef_950 : O.valuation (IsDerivExistsPred14 D' w) ≤ 1 := matrix_det_le_of_prod_lem w fun τ => Finset.prod_le_one' fun b _ => (O.valuation_le_one_iff _).2 (st _ (fun j p => by
    obtain ⟨j, rfl⟩ := Option.ne_none_iff_exists'.1 p
    rw [show D' (τ b) (η (some j)) = _ from h_step_hyp_38630.dual (τ b) j]
    split_ifs
    · exact one_mem _
    · exact zero_mem _) _ (hw b))
  have abelian_heights_eq_lem_2914 : f * IsDerivExistsPred14 D' u ^ m ∈ O := by
    rw [← O.valuation_le_one_iff, map_mul, map_pow]
    rw [one_mul] at l
    refine (mul_le_mul' l le_rfl).trans ?_
    rw [← mul_pow, ← map_mul, mul_comm, ← ch]
    exact pow_le_one' mvpolyPolyDef_950 m
  obtain ⟨matrix_linear_eq_lem_4104, coreArithmeticDef_2210⟩ := log_sum_prod_exists_lem B matrix_linear_exists_lem_1364
  refine core_arithmetic_eq_lem_18448 ?_
  rw [show (η (some i))⁻¹ = aeval η A * (f * IsDerivExistsPred14 D' u ^ m) * (aeval η B)⁻¹ from inv_eq_of_mul_eq_one_right (by
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← e, mul_inv_cancel₀ matrix_linear_eq_lem_4104])]
  exact mul_mem (mul_mem (m1 A) abelian_heights_eq_lem_2914) coreArithmeticDef_2210
end UniformPoints2.PolynomialRingsNs1772
