import Proofs.CoreArithmetic.CoreArithmeticNs2932PolynomialRingsEq

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs736.CoreArithmeticNs2932
open PureShimura PureShimura.PolynomialRingsNs280 Matrix Complex Metric K Function
open CombinatoricsGraphNs1064 (matrixMatrixDef_4 IsAbsPropPred2)
open H (matrix_linear_eq_lem_120)
variable {F : ℕ → ℕ} {S : WittSubspaceNs1120} (artinGaloisDef_260 : N.IsArtinGaloisExistsPred448) (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (coreArithmeticDef_1672 : CombinatoricsGraphNs1064.IsAnalyticCompactExpExistsPred) (g : PolynomialRingsNs712 F)

include artinGaloisDef_260 cn coreArithmeticDef_1672 g

theorem submodule_mem_lem_284 (matrix_linear_eq_lem_2250 : MatrixLinearNs698 F) (cN : MatrixLinearNs826 F) (co : IsDiffAbsExistsPred F) : IsMatrixExistsPred44 (IsCombinatoricsGraphLePred60 F) := fun D R b s l k f σ h m y hy => by
  obtain ⟨γ, i, a, matrix_deriv_coeff_eq_lem, q⟩ := matrix_linear_eq_lem_2250.at g s 0 1 (by omega) y hy
  have n := cN.at g s 1 2 (by omega) a matrix_deriv_coeff_eq_lem
  have u := ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 i
  have core_arithmetic_le_lem_1694 := (n.sys y hy γ u q).trans (norm_le_lem_900 (polynomial_rings_eq_lem_2 g s 2))
  obtain ⟨t, t0, x, hx, tr⟩ := q
  have im : ∀ j, 0 ≤ (I * t j).im := fun j => by simpa using t0 j
  obtain ⟨Θ, -, IsMvpolyPolyCardExistsPred10, e⟩ := tensorLiouvilleDef_130 artinGaloisDef_260 cn coreArithmeticDef_1672 n (polynomial_rings_eq_lem_2 g s 2) (polynomial_rings_eq_lem_2 g s 6) hx h fun y u => m y (artin_galois_prop_lem_1860 (artin_galois_le_lem_1132 g l) u)
  have mvpolyPolyDef_950 := (matrixDetDef_42 n hx im).1.trans (core_arithmetic_le_of_norm_lem_10 ((exp_norm_le_lem_120 t).trans (((n.ht x hx t t0 _ tr).2.trans (norm_le_lem_900 (polynomial_rings_eq_lem_2 g s 2))).trans
    (core_arithmetic_le_of_norm_lem_10 core_arithmetic_le_lem_1694 (polynomial_rings_eq_lem_2 g s 6)))) (polynomial_rings_eq_lem_2 g s 10))
  replace IsMvpolyPolyCardExistsPred10 := (IsMvpolyPolyCardExistsPred10 _ (exp_mem_lem_12 im)).1
  replace e := e _ _ im tr
  obtain ⟨_, _, c0, -⟩ := (cn D).2.2.2.2
  have core_arithmetic_eq_lem_9840 : matrixMatrixDef_4 D y ≤ ‖D.detDef_26 (IsAbsPropPred2 D γ) y‖ := (abs_le_of_sq_le_sq' (by
    nlinarith [sq_nonneg ‖D.detDef_26 (IsAbsPropPred2 D γ) y‖, (c0 y hy).1, (c0 y hy).2.1, (c0 _ tr.1).2.1, (CombinatoricsGraphNs1064.P.schemesCurvesDef_654 cn u hy).2.2]) (norm_nonneg _)).2
  have c1 : (1 : ℝ) ≤ (F^[6] R : ℕ) := Nat.one_le_cast.2 (polynomial_rings_eq_lem_2 g s 6)
  have h_step_hyp_7516 : 0 ≤ σ := (mul_nonneg_iff_of_pos_right (by positivity)).1 ((norm_nonneg _).trans IsMvpolyPolyCardExistsPred10)
  have p := @norm_le_lem_444 (F^[2] R) _ _ y
  have p' := @norm_le_lem_444 (F^[10] R) _ _ y
  rw [h.2 γ i y hy, norm_mul, norm_pow, mul_comm] at e
  calc _ ≤ _ := polynomial_rings_le_lem_388 (k := k) (((co.at g s 0 2).1 y hy).2.1.trans (mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_9840 p.le)) (norm_nonneg (f y))
    _ ≤ σ * (F^[6] R : ℕ) ^ k * mvpoly_poly_coeff_ne_zero_lem (F^[10] R) y ^ k * mvpoly_poly_coeff_ne_zero_lem (F^[2] R) y ^ k := by rw [IsAbsPropPred2, e]; gcongr
    _ = σ * ((F^[6] R : ℕ) * mvpoly_poly_coeff_ne_zero_lem (F^[10] R) y * mvpoly_poly_coeff_ne_zero_lem (F^[2] R) y) ^ k := by ring
    _ ≤ σ * mvpoly_poly_coeff_ne_zero_lem b y ^ k := by
      gcongr
      exact (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (core_arithmetic_le_lem_3840 (polynomial_rings_eq_lem_2 g s 6)) p'.le).trans (artin_galois_eq_lem_318 (polynomial_rings_eq_lem_2 g s 11))) p.le).trans
        (artin_galois_eq_lem_318 ((polynomial_rings_eq_lem_2 g s 12).trans (artin_galois_le_lem_1132 g l)))
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ core_arithmetic_le_lem_1252 k.le_succ) h_step_hyp_7516

end PureShimuraBounds.PolynomialRingsNs736.CoreArithmeticNs2932
