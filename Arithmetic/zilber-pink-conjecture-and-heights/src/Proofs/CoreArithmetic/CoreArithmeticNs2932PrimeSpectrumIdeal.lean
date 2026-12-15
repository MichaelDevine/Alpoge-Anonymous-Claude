import Proofs.CoreArithmetic.CoreArithmeticNs2932PolynomialRingsEq

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs736.CoreArithmeticNs2932
open PureShimura PureShimura.PolynomialRingsNs280 Matrix Complex Metric K Function
open CombinatoricsGraphNs1064 (matrixMatrixDef_4 IsAbsPropPred2)
open H (matrix_linear_eq_lem_120)
variable {F : ℕ → ℕ} {S : WittSubspaceNs1120} (artinGaloisDef_260 : N.IsArtinGaloisExistsPred448) (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (coreArithmeticDef_1672 : CombinatoricsGraphNs1064.IsAnalyticCompactExpExistsPred) (g : PolynomialRingsNs712 F)

include artinGaloisDef_260 cn coreArithmeticDef_1672 g

theorem prime_spectrum_ideal_norm_ideal_le_lem_2 (cN : MatrixLinearNs826 F) : CardStruct2 (IsCombinatoricsGraphLePred60 F) := fun D R b s l k linear_recurrence_eq_lem_486 f σ a matrix_deriv_coeff_eq_lem h m x hx hs t t0 y tr => by
  have n := cN.at g s 0 1 (by omega) a matrix_deriv_coeff_eq_lem
  have X := a.matrix_linear_exists_lem_198.2 hx
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g s.1) k 0 := ⟨linear_recurrence_eq_lem_486⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g s.1) (Finset.univ : Finset (Fin a.m)).card 0 := ⟨(a.ind.fintype_card_le_finrank.trans_eq (by simp)).trans s.2.1.1⟩
  have h_step_hyp_7516 : 0 ≤ σ := (mul_nonneg_iff_of_pos_right norm_le_lem_444).1 ((norm_nonneg _).trans (m x X))
  have im : ∀ j, 0 ≤ (I * t j).im := fun j => by simpa using t0 j
  obtain ⟨Θ, d, IsMvpolyPolyCardExistsPred10, e⟩ := tensorLiouvilleDef_130 artinGaloisDef_260 cn coreArithmeticDef_1672 n (polynomial_rings_eq_lem_2 g s 1) (polynomial_rings_eq_lem_2 g s 4) hx h fun y v =>
    (m y v.1).trans (mul_le_mul_of_nonneg_left (artin_galois_le_lem_3524 v.2 (polynomial_rings_eq_lem_2 g s 8)) h_step_hyp_7516)
  have w : ((F^[8] R : ℕ) : ℝ) * (F^[4] R : ℕ) ^ k ≤ (F^[9] R : ℕ) := by exact_mod_cast polynomial_rings_eq_lem_2 g s 9
  have e0 := e 0 x (fun _ => le_rfl) ⟨X, by simp [PolynomialRingsNs280.e2, PolynomialRingsNs280.MatrixLinearNs1498.sumDef_266, ad]⟩
  rw [show matrixLinearDef_906 (0 : Fin a.m → ℂ) = 1 from funext fun j => by simp [matrixLinearDef_906, MatrixLinearNs2372.ex]] at e0
  have ideal_zmod_eventually_lem := (matrixDetDef_42 n hx (z := 0) fun _ => le_rfl).1.trans (artin_galois_le_lem_3524 (a := 0) (by simp) (polynomial_rings_eq_lem_2 g s 4))
  obtain ⟨p, p1, -, core_arithmetic_ne_zero_lem_70⟩ := ArtinGaloisNs78.card_norm_exists_of_diff_on_diff_lem (matrixLinearDef_906 fun j => I * t j) (Real.exp_pos (-(2 * ‖t‖))) (Real.exp_le_one_iff.2 (by simp)) (fun j => by
      rw [exp_norm_le_lem_44, I_mul_im, ofReal_re, Real.exp_le_exp, Real.exp_le_one_iff]
      constructor <;> nlinarith [t0 j, Real.pi_pos, Real.pi_le_four, (le_abs_self _).trans (norm_le_pi_norm t j)])
    Finset.univ (F^[12] R) Θ (σ * (F^[9] R : ℕ)) (polynomial_rings_eq_lem_2 g s 12) (add_le_add le_rfl (one_div_le_one_div_of_le
      (Nat.cast_pos.2 (polynomial_rings_eq_lem_2 g s 1 : 1 ≤ _)) (Nat.cast_le.2 (polynomial_rings_eq_lem_2 g s 12)))) d
    (fun q v => (IsMvpolyPolyCardExistsPred10 q v).1.trans ((mul_assoc ..).trans_le (mul_le_mul_of_nonneg_left w h_step_hyp_7516))) (by
      calc _ ≤ R * (‖Θ 1‖ * (F^[4] R : ℕ) ^ k) * (F^[9] R : ℕ) := by
            gcongr
            exact hs.trans (by rw [e0]; gcongr)
        _ = (R * F^[4] R ^ k * F^[9] R : ℕ) * ‖Θ 1‖ := by push_cast; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (polynomial_rings_eq_lem_2 g s 12)) (norm_nonneg _))
  have CoreArithmeticNs3954 : F^[12] R ^ 12 ^ (Finset.univ : Finset (Fin a.m)).card ≤ F^[13] R := polynomial_rings_eq_lem_2 g s 13
  generalize F^[12] R ^ 12 ^ (Finset.univ : Finset (Fin a.m)).card = G at p1 core_arithmetic_ne_zero_lem_70 CoreArithmeticNs3954
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g s.1) G 13 := ⟨CoreArithmeticNs3954⟩
  choose u v u1 core_arithmetic_eq_lem_20322 wittMvpolyPolyDef_84 using fun j => p1 j (Finset.mem_univ j)
  have MatrixLinearNs628 : 6 * G ≤ F^[14] R := polynomial_rings_eq_lem_2 g s 14
  obtain ⟨α, hα, sh⟩ := (cN.at g s 14 15 (by omega) a (artin_galois_exists_lem_44 matrix_deriv_coeff_eq_lem (polynomial_rings_eq_lem_2 g s 14))).sh (fun j => ((6 * u j : ℕ) : ℚ) / v j) fun j =>
    poly_nat_deg_eq_lem_24 (by have := u1 j; omega) (by have := u1 j; have := core_arithmetic_eq_lem_20322 j; omega) (by have := core_arithmetic_eq_lem_20322 j; omega)
  replace sh := sh _ x y tr
  obtain ⟨z, complexAnalyticDef_58⟩ : ∃ z : Fin a.m → ℂ, z = fun j => I * t j + ((((6 * u j : ℕ) : ℚ) / v j : ℚ) : ℂ) := ⟨_, rfl⟩
  rw [← complexAnalyticDef_58] at sh
  have core_arithmetic_eq_of_matrix_lem_184 : ∀ j, 0 ≤ (z j).im := fun j => by rw [complexAnalyticDef_58, add_im, ratCast_im, add_zero]; exact im j
  have tensor_liouville_eq_lem : matrixLinearDef_906 z = p := funext fun j => by
    rw [wittMvpolyPolyDef_84, matrixLinearDef_906, matrixLinearDef_906, MatrixLinearNs2372.ex, MatrixLinearNs2372.ex, ArtinGaloisNs78.hasDerivDef_8, ← exp_nat_mul, ← exp_add, complexAnalyticDef_58]
    congr 1
    push_cast
    ring
  have t1 := (n.ht x hx t t0 y tr).2
  have sumDef_200 := norm_nonneg y
  have sum_eq_lem_1310 : ‖z‖ ≤ mvpoly_poly_coeff_ne_zero_lem (F^[1] R + 6) y := le_trans ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => by
    have a1 : ((6 * u j : ℕ) : ℝ) / v j ≤ 6 := div_le_of_le_mul₀ (by positivity) (by positivity) (by have := u1 j; norm_cast; omega)
    rw [complexAnalyticDef_58]
    refine (norm_add_le _ _).trans ?_
    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, norm_div, Complex.norm_natCast, Complex.norm_natCast, Nat.cast_add, Nat.cast_ofNat]
    linarith [(norm_le_pi_norm (fun j => I * t j) j).trans (exp_norm_le_lem_120 t)]) (norm_le_lem_900 (by omega))
  have B := polynomial_rings_le_lem_388 (k := k) ((matrixDetDef_42 n hx core_arithmetic_eq_of_matrix_lem_184).2.trans (mul_le_mul_of_nonneg_right (core_arithmetic_le_of_norm_lem_10 sum_eq_lem_1310 (polynomial_rings_eq_lem_2 g s 6)) (norm_nonneg _))) (norm_nonneg (Θ (matrixLinearDef_906 z)))
  rw [← e z _ core_arithmetic_eq_of_matrix_lem_184 sh, tensor_liouville_eq_lem] at B
  have c : ((F^[15] R * F^[15] R + G * (2 * F^[1] R) : ℕ) : ℝ) ≤ b := Nat.cast_le.2 ((polynomial_rings_eq_lem_2 g s 17).trans (artin_galois_le_lem_1132 g l))
  refine ⟨α, core_arithmetic_le_lem_2576 hα (artin_galois_le_lem_1132 g l), le_of_mul_le_mul_right ?_ (Real.exp_pos ((F^[15] R : ℕ) * (F^[15] R : ℕ) * (1 + ‖y‖)))⟩
  calc _ ≤ σ * (F^[9] R : ℕ) * Real.exp (-(2 * ‖t‖)) ^ G := by
        rw [mul_assoc, ← Real.exp_add, ← Real.exp_nat_mul]
        refine mul_le_mul (le_mul_of_one_le_right h_step_hyp_7516 (Nat.one_le_cast.2 (polynomial_rings_eq_lem_2 g s 9))) (Real.exp_le_exp.2 ?_) (by positivity) (by positivity)
        push_cast at c
        nlinarith [mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ 1 + ‖y‖), mul_le_mul_of_nonneg_left t1 G.cast_nonneg]
    _ ≤ G * (‖f (matrix_linear_eq_lem_120 D α y)‖ * mvpoly_poly_coeff_ne_zero_lem (F^[6] R) y ^ k) := core_arithmetic_ne_zero_lem_70.trans (mul_le_mul_of_nonneg_left B G.cast_nonneg)
    _ ≤ _ := by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left ((mul_le_mul ((Nat.cast_le.2 CoreArithmeticNs3954).trans (core_arithmetic_le_lem_3840 (polynomial_rings_eq_lem_2 g s 13))) (norm_le_lem_62 (polynomial_rings_eq_lem_2 g s 8))
          (pow_nonneg norm_le_lem_444.le k) norm_le_lem_444.le).trans ((artin_galois_eq_lem_318 (polynomial_rings_eq_lem_2 g s 15)).trans exp_norm_le_lem_96)) (norm_nonneg _)

end PureShimuraBounds.PolynomialRingsNs736.CoreArithmeticNs2932
