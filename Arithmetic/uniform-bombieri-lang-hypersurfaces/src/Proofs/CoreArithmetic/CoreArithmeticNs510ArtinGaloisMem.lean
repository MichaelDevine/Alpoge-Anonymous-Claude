import Proofs.PolynomialRings.UniformPoints2CoreArithmetic830
import Proofs.MatrixLinear.CoreArithmeticNs510MvpolyPolyNe

set_option autoImplicit false
namespace UniformPoints2.CoreArithmeticNs510
open UniformBounds ArtinGaloisNs3042 MatrixLinearNs2160.MatrixLinearNs718.J Set

theorem artin_galois_mem_lem_392 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (val_iff_lem_404 : UniformBounds.IsMatrixLinearExistsPred654) (val_abs_ne_zero_lem_4 : UniformBounds.IsMatrixLinearExistsPred558) (deriv_sum_eq_of_coeff_lem : UniformBounds.IsAnalyticDerivExistsPred) (val_exists_lem_172 : UniformBounds.IsCardValIffPred) (core_arithmetic_eq_lem_4714 : UniformPoints2.IsMvpolyPolyTotDegIffPred) : UniformPoints2.IsPolynomialRingsLtPred112 := by
  rintro k K _ _ _ _ fg σ _ _ z D f ι _ x O b J π m c e g w ⟨a, x1⟩ ⟨matrix_linear_eq_lem_4104, coreArithmeticDef_2492, u, i, d, hu⟩ coreArithmeticDef_570 un tac_step_4 le
  obtain ⟨o, -, -, up, -⟩ := val_abs_ne_zero_lem_4 k K fg σ O u i d
  obtain ⟨polynomial_rings_lt_lem_158, core_arithmetic_eq_lem_4396, -⟩ := core_arithmetic_eq_lem_4714 k K fg σ z D f O _ o.2 coreArithmeticDef_570
  obtain ⟨g1, g2⟩ := tac_step_26 matrixLinearDef_1116 val_iff_lem_404 deriv_sum_eq_of_coeff_lem val_exists_lem_172 f matrix_linear_eq_lem_4104 (y := fun a => x (J a) / x b) (fun j => ⟨J j, rfl⟩) hu polynomial_rings_lt_lem_158 tac_step_4
  have vb : 0 < O.valuation (x b) := (Valuation.pos_iff _).2 matrix_linear_eq_lem_4104
  have l : ∀ j, O.valuation (x j) ≤ O.valuation (x b) := fun j => by
    have := (O.valuation_le_one_iff _).2 (coreArithmeticDef_2492 j)
    rwa [map_div₀, div_le_one₀ vb] at this
  have n0 : x b ^ c * w ^ m ≠ 0 := mul_ne_zero (pow_ne_zero _ matrix_linear_eq_lem_4104) (pow_ne_zero _ polynomial_rings_lt_lem_158)
  have normDef_18 : 0 < O.valuation (x b ^ c * w ^ m) := (Valuation.pos_iff _).2 n0
  rcases lt_or_ge (O.valuation (g / (x b ^ c * w ^ m))) 1 with q | q
  · refine ⟨_, g2, ?_⟩
    have p : MatrixLinearNs1134 O (Function.update u i π i) := by rwa [Function.update_self]
    obtain ⟨-, D', f', ch, abs_ne_zero_lem_140⟩ := matrix_linear_eq_lem_7804 matrixLinearDef_1116 deriv_sum_eq_of_coeff_lem f (up π un) p
    have IsConvexMeasureLePred102 := drop o.2 (abs_ne_zero_lem_140 i) un (by simpa using f'.dual i i) (N := e) (by
      rw [map_div₀, le_div_iff₀ normDef_18, ← map_pow, ← map_mul, ← mul_assoc]
      exact le) q
    have wl : O.valuation w ≤ O.valuation (IsDerivExistsPred14 D (Function.update u i π)) := by
      simpa using ((val_exists_lem_172 k K fg σ z D f O o).2.1 _ i 1 w 1 (up π un) p).1 ⟨_, coreArithmeticDef_570.1, by simp [w]⟩
    rw [← Function.update_idem (a := i) π _ u, ch (Function.update _ _ _), matrix_eq_lem_724 f'.dual,
      show π ^ e * x b ^ (c + 4 * Fintype.card σ) * w ^ (m + 2) = x b ^ (c + 4 * Fintype.card σ) * w ^ (m + 1) * (w * π ^ e) by ring, map_mul, map_mul _ (_ * _), map_mul _ w, map_mul _ (IsDerivExistsPred14 D _), map_pow _ π]
    exact mul_le_mul' le_rfl (mul_le_mul' wl IsConvexMeasureLePred102)
  · refine ⟨_, g1, ?_⟩
    rw [map_div₀, one_le_div₀ normDef_18] at q
    rw [show π ^ e * x b ^ (c + 4 * Fintype.card σ) * w ^ (m + 2) = π ^ e * (x b ^ c * w ^ m) * (x b ^ (2 * Fintype.card σ) * w) ^ 2 by ring, map_mul, map_mul _ g, map_mul, map_pow]
    exact mul_le_mul' ((mul_le_of_le_one_left' (pow_le_one' un.2.1.le e)).trans q) le_rfl
end UniformPoints2.CoreArithmeticNs510
