import Proofs.MatrixLinear.PolynomialRingsNs656PolyNatDeg
import Proofs.PolynomialRings.PolynomialRingsNs656LogCardSum
noncomputable section
namespace Arithmetic2.EffectiveForm
open MvPolynomial CoreArithmeticNs3662 PolynomialRingsNs656

theorem polynomial_rings_eq_lem_6740 : IsCoreArithmeticEqPred2476 := by
  intro hC h_eq_hyp_4996 hP K _ _ _ u v D hu core_arithmetic_eq_lem_15176
  refine ⟨⟨fun ⟨P, h1, h2⟩ y hy => polynomial_rings_eq_zero_lem_328 hC P h1 h2 D y hy,
    fun H => matrix_linear_prop_lem_1264 hC h_eq_hyp_4996 hP u v D hu core_arithmetic_eq_lem_15176 H⟩, ?_⟩
  intro Φ ψ hx
  have h_step_hyp_36800 : Φ.D u = 1 := hx ▸ Φ.hD
  have fwd : ∀ y, aeval ![u, v] (matrix_linear_eq_of_mvpoly_poly_lem_274 D y) = 0 →
      aeval ![u, v] (matrix_linear_eq_of_mvpoly_poly_lem_274 D fun m => if m.1 < D then (m.1 + 1) * y (m.1 + 1, m.2) else 0) +
        aeval ![u, v] (matrix_linear_eq_of_mvpoly_poly_lem_274 D fun m => if m.2 < D then (m.2 + 1) * y (m.1, m.2 + 1) else 0) * Φ.D v = 0 := by
    intro y hy
    have := log_card_sum_le_lem Φ.D ![u, v] (matrix_linear_eq_of_mvpoly_poly_lem_274 D y)
    rw [hy, map_zero] at this
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, h_step_hyp_36800, mul_one] at this
    rw [deriv_lt_lem_2, deriv_lt_lem_12]
    exact this.symm
  constructor
  · rintro rfl; exact fwd
  · intro H
    have hu' : ∀ c : ℂ, u ≠ algebraMap ℂ K c := fun c h => by
      rw [h, Derivation.map_algebraMap] at h_step_hyp_36800; exact zero_ne_one h_step_hyp_36800
    obtain ⟨G, hG, det_exists_lem_30, core_arithmetic_eq_lem_3242, core_arithmetic_exists_lem_828⟩ := mvpoly_poly_irred_iff_lem hC h_eq_hyp_4996 hP u v (Or.inl hu')
    let sumDef_200 := fun m : ℕ × ℕ => G.coeff (Finsupp.equivFunOnFinite.symm ![m.1, m.2])
    have he : matrix_linear_eq_of_mvpoly_poly_lem_274 D sumDef_200 = G := hP.combinatorics_graph_eq_lem_462 G D (fun j => by
      fin_cases j
      · exact core_arithmetic_exists_lem_828.trans core_arithmetic_eq_lem_15176.le
      · exact core_arithmetic_eq_lem_3242.trans hu.le)
    have h0 : aeval ![u, v] (matrix_linear_eq_of_mvpoly_poly_lem_274 D sumDef_200) = 0 := by rw [he]; exact (det_exists_lem_30 G).2 dvd_rfl
    have h1 := H sumDef_200 h0
    have h2 := fwd sumDef_200 h0
    rw [deriv_lt_lem_12, he] at h1 h2
    have coeff_ne_zero_of_val_lem := deriv_ne_zero_of_mvpoly_poly_lem_2 u v (polynomial_rings_prop_lem_1528 hu') hG det_exists_lem_30
    apply mul_left_cancel₀ coeff_ne_zero_of_val_lem
    linear_combination h1 - h2

end Arithmetic2.EffectiveForm
