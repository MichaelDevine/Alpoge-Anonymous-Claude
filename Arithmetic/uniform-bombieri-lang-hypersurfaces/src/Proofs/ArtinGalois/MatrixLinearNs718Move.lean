import Proofs.PolynomialRings.MatrixLinearNs718PolynomialRingsEq
import Proofs.MatrixLinear.ValIff160
set_option autoImplicit false

namespace MatrixLinearNs2160.MatrixLinearNs718

theorem move : PolynomialRingsStruct36 := by
  intro E L σ _ polynomial_rings_eq_lem_3886 _ _ _ _ _ ψ Z D₀ n D y IsConvexMeasureExistsPred82 cr hy
  let _ := ψ.toAlgebra
  have := IsConvexMeasureExistsPred82.fin
  have matrix_linear_mem_lem_432 : IsTranscendenceBasis ℚ Z := IsConvexMeasureExistsPred82.ind.isTranscendenceBasis_iff_isAlgebraic.2
    (IntermediateField.isAlgebraic_adjoin_iff_top.1 inferInstance)
  obtain ⟨al, e, j, ideal_zmod_eventually_lem, hj⟩ := MatrixLinearNs428.prime_val_lt_lem_2 matrix_linear_mem_lem_432 IsConvexMeasureExistsPred82.dual cr.tb cr.dual hy
  refine ⟨j, ideal_zmod_eventually_lem, fun O u ⟨hk, u0, ht, hw⟩ => ?_⟩
  have core_arithmetic_eq_lem_19620 := MatrixLinearNs428.matrix_linear_prop_of_mvpoly_poly_lem_76 cr.tb u0 ht hw
  obtain ⟨u', h_step_hyp_42406, h1, h2, pr⟩ := MatrixLinearNs428.IsCoreArithmeticExistsPred22 matrix_linear_mem_lem_432 e hk u0 ht hw
  obtain ⟨D', hD'⟩ := (polynomial_rings_eq_lem_3638 E σ u' polynomial_rings_eq_lem_3886.fg h_step_hyp_42406).1
  refine ⟨MatrixLinearNs428.matrix_det_exists_lem_18 core_arithmetic_eq_lem_19620 cr.dual, u', e 0, D', hD', ⟨fun c => ?_, h1, h2⟩, (congrArg O.valuation hj).trans_le
    (MatrixLinearNs428.matrix_linear_prop_of_mvpoly_poly_lem_14 core_arithmetic_eq_lem_19620 hk u0 ht hw (fun N K h c hc => ?_) e h_step_hyp_42406 hD'.dual pr)⟩
  · have := hk c
    rw [ValuationSubring.mem_comap]
    simpa using this
  · exact Val.core_arithmetic_prop_of_prime_lem_8 (D := D) (fun m => by simpa using hk (m : ℚ)⁻¹) (K := K) (fun a => h a a.2) hc

end MatrixLinearNs2160.MatrixLinearNs718
