import Proofs.MatrixLinear.MatrixLinearNs2158MatrixLinearMvpolyPart2
import Proofs.PolynomialRings.MatrixLinearNs2158PolynomialRings748Part2

open Arithmetic2.Hyperbolic.MatrixLinearNs2158

namespace Arithmetic2.Hyperbolic

theorem core_arithmetic_eq_lem_6402 : IsCoreArithmeticEqPred1406 := by
  intro hD k K κ ι _ _ _ _ _ _ _ n ξ t Δ Z c F G B IsConvexMeasureExistsPred82 hc hB a1 O hO
  classical
  by_contra coeff_ne_zero_of_val_lem
  push Not at coeff_ne_zero_of_val_lem
  obtain ⟨a0, -, ha0⟩ :=
    Finset.exists_max_image Finset.univ (fun a => O.valuation (mvpolyPolyDef_778 ξ t (F a)))
    ⟨a1, Finset.mem_univ _⟩
  obtain ⟨ideal_zmod_eventually_lem⟩ := ‹Nonempty κ›
  have hlt : ∀ j, O.valuation (mvpolyPolyDef_778 ξ t (G j)) < O.valuation (mvpolyPolyDef_778 ξ t (F a0)) :=
    fun j => (coeff_ne_zero_of_val_lem j).trans_le (ha0 a1 (Finset.mem_univ _))
  have abs_sum_le_lem_246 : O.valuation (mvpolyPolyDef_778 ξ t (F a0)) ≠ 0 := ne_bot_of_gt (hlt ideal_zmod_eventually_lem)
  have core_arithmetic_eq_zero_lem_46 : mvpolyPolyDef_778 ξ t (F a0) ≠ 0 := fun h0 => abs_sum_le_lem_246 (by rw [h0, map_zero])
  refine matrix_linear_prop_of_mvpoly_poly_lem_338 hD (fun B _ _ _ _ => polynomial_rings_prop_lem_900 k B) IsConvexMeasureExistsPred82 hc hB O hO a0 core_arithmetic_eq_zero_lem_46
    (fun a => ?_) (fun j => ?_)
  · rw [← O.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (ha0 a (Finset.mem_univ _)) zero_le
  · rw [map_div₀]
    exact (div_lt_one₀ (pos_iff_ne_zero.2 abs_sum_le_lem_246)).2 (hlt j)

end Arithmetic2.Hyperbolic
