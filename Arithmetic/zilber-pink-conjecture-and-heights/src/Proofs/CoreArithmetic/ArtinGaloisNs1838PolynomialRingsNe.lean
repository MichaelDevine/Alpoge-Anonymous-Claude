import Proofs.MatrixLinear.CoreArithmeticNs3034MatrixEq2760
import Proofs.CoreArithmetic.CoreArithmeticNs3034MatrixLinear1292

set_option autoImplicit false
namespace PureShimura.ArtinGaloisNs1838
theorem polynomial_rings_ne_zero_of_matrix_abs_lem (coeff_nat_deg_sum_iff_lem : CoreArithmeticNs1734.IsNcardAbsExistsPred22) : IsArtinGaloisExistsPred476 := fun s => by
  obtain ⟨c, -, hc⟩ := CoreArithmeticNs1734.CoreArithmeticNs2402.IsMatrixLinearPropPred s.hH.1
  refine (CoreArithmeticNs3034.prime_val_lt_lem_2 coeff_nat_deg_sum_iff_lem s c).imp fun _ h => ⟨h.1, fun p e a b O _ j φ N Z u G' Γ ⟨P, M, L, _⟩ z hu matrix_linear_eq_lem_2250 hs q => ?_⟩
  obtain ⟨c1, hp, -, -, -, hμ, co, -⟩ := h.2 p e a b
  subst a
  obtain ⟨Γ₀, w, k, up, e1, linear_recurrence_eq_lem_486, e2⟩ := CoreArithmeticNs3034.zmodZmodDef ((hc p _ hp c1 hμ).2 O _ P.2 (Ideal.mem_span_singleton_self _)) P z hu hs q
  obtain ⟨E, rfl⟩ := CoreArithmeticNs3034.polynomial_rings_eq_zero_of_mvpoly_poly_lem_152.1 matrix_linear_eq_lem_2250
  obtain ⟨x, hx, g, hg, matrix_linear_eq_lem_9940⟩ := co O j φ N Γ₀ w P M L up (CoreArithmeticNs3034.polynomial_rings_eq_zero_of_mvpoly_poly_lem_152.2 ⟨-((p : O) ^ (2 * N + 1) • (Γ₀.map φ * E)), by
    rw [← e1, mul_add, mul_one, mul_smul_comm, smul_neg, smul_smul, ← pow_add, show 2 * N + (2 * N + 1) = 4 * N + 1 by ring,
      add_neg_cancel_right]⟩)
  exact ⟨x, hx, _, CoreArithmeticNs3034.matrix_linear_eq_lem_2506 linear_recurrence_eq_lem_486.1 hg, by rw [e2, matrix_linear_eq_lem_9940, mul_assoc]⟩
end PureShimura.ArtinGaloisNs1838
