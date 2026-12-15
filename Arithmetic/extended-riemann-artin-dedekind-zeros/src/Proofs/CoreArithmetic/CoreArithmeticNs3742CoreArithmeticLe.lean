module

public import Proofs.ConvexMeasure.ConvexMeasureNs440Zmod364

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.CoreArithmeticNs3742

open AnalyticZeroFree PlacedTensorLiouville CoreArithmeticNs3666

theorem core_arithmetic_le_lem_6364 {w : AnalyticZeroFree.CombinatoricsGraphNs232} (x y : w.A.M.F) : norm_integral_eq_of_measurable_lem x ≤ dist x y + norm_integral_eq_of_measurable_lem y := by
  have h1 := abs_le_lem_16 x y
  have h2 := (abs_le.mp (abs_le_lem_606 x y)).2
  have h3 := dist_nonneg (x := x) (y := y)
  have h4 := convex_measure_eq_zero_lem_728 x
  have h5 := convex_measure_eq_zero_lem_728 y
  nlinarith [sq_nonneg (norm_integral_eq_of_measurable_lem x - norm_integral_eq_of_measurable_lem y - dist x y), sq_nonneg (norm_integral_eq_of_measurable_lem x - norm_integral_eq_of_measurable_lem y + dist x y)]

theorem combinatorics_graph_le_lem_3158 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (x + y)]

theorem core_arithmetic_le_lem_2852 {T G σ' R k : ℝ} (val_fld_5822 : 1 ≤ T) (h_step_hyp_47444 : T ≤ G) (hσ : 1 ≤ σ') (hk : k ≤ T) (h_step_hyp_14068 : 0 ≤ R)
    (hR : R ≤ G ^ 7) : (k + 1) * R ≤ 2 * (σ' * G * T) ^ 8 := by
  have val_fld_2938 : 1 ≤ G := val_fld_5822.trans h_step_hyp_47444
  have h2 : k + 1 ≤ 2 * T := by linarith
  have e1 : G ^ 7 ≤ G ^ 8 := pow_le_pow_right₀ val_fld_2938 (by norm_num)
  have e2 : T ≤ T ^ 8 := le_self_pow₀ val_fld_5822 (by norm_num)
  have matrix_linear_eq_lem_9940 : (1 : ℝ) ≤ σ' ^ 8 := one_le_pow₀ hσ
  have matrix_linear_eq_lem_662 : G ^ 7 * T ≤ σ' ^ 8 * G ^ 8 * T ^ 8 := by
    have a := mul_le_mul e1 e2 (by linarith) (pow_nonneg (by linarith) _)
    have b := mul_le_mul_of_nonneg_right matrix_linear_eq_lem_9940
      (mul_nonneg (pow_nonneg (by linarith : (0 : ℝ) ≤ G) 8) (pow_nonneg (by linarith : (0 : ℝ) ≤ T) 8))
    have matrix_linear_eq_lem_8308 : σ' ^ 8 * G ^ 8 * T ^ 8 = σ' ^ 8 * (G ^ 8 * T ^ 8) := by ring
    linarith
  calc (k + 1) * R ≤ (2 * T) * G ^ 7 := mul_le_mul h2 hR h_step_hyp_14068 (by linarith)
    _ = 2 * (G ^ 7 * T) := by ring
    _ ≤ 2 * (σ' ^ 8 * G ^ 8 * T ^ 8) := by linarith
    _ = 2 * (σ' * G * T) ^ 8 := by ring

theorem core_arithmetic_le_lem_3938 {T G σ' hi k MatrixLinearNs2022 : ℝ} (val_fld_5822 : 1 ≤ T) (h_step_hyp_47444 : T ≤ G) (hσ : 1 ≤ σ') (hk : k ≤ T) (core_arithmetic_exists_lem_758 : 0 ≤ k)
    (h_coeff_eq_hyp_48 : σ' + hi ≤ k * σ') (h_ne_zero_hyp_1144 : 0 ≤ σ' + hi) (h : MatrixLinearNs2022 ≤ (k + 1) * ((σ' + hi) * G ^ 20)) :
    MatrixLinearNs2022 ≤ 4 * (σ' * G * T) ^ 23 := by
  have val_fld_2938 : 1 ≤ G := val_fld_5822.trans h_step_hyp_47444
  have h_le_hyp_11494 : 0 ≤ σ' := by linarith
  have h2 : k + 1 ≤ 2 * T := by linarith
  have h3 : σ' + hi ≤ σ' * T := h_coeff_eq_hyp_48.trans (by nlinarith)
  have e1 : σ' ≤ σ' ^ 23 := le_self_pow₀ hσ (by norm_num)
  have matrix_linear_eq_lem_9940 : G ^ 20 * T ^ 2 ≤ G ^ 23 * T ^ 23 :=
    mul_le_mul (pow_le_pow_right₀ val_fld_2938 (by norm_num)) (pow_le_pow_right₀ val_fld_5822 (by norm_num))
      (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
  have h4 : σ' * G ^ 20 * T ^ 2 ≤ (σ' * G * T) ^ 23 := by
    calc σ' * G ^ 20 * T ^ 2 = σ' * (G ^ 20 * T ^ 2) := by ring
      _ ≤ σ' ^ 23 * (G ^ 23 * T ^ 23) :=
          mul_le_mul e1 matrix_linear_eq_lem_9940 (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)) (pow_nonneg h_le_hyp_11494 _)
      _ = (σ' * G * T) ^ 23 := by ring
  have h5 : 0 ≤ (σ' * G * T) ^ 23 := pow_nonneg (mul_nonneg (mul_nonneg h_le_hyp_11494 (by linarith)) (by linarith)) _
  calc MatrixLinearNs2022 ≤ (k + 1) * ((σ' + hi) * G ^ 20) := h
    _ ≤ (2 * T) * ((σ' * T) * G ^ 20) :=
        mul_le_mul h2 (mul_le_mul_of_nonneg_right h3 (pow_nonneg (by linarith) _))
          (mul_nonneg h_ne_zero_hyp_1144 (pow_nonneg (by linarith) _)) (by linarith)
    _ = 2 * (σ' * G ^ 20 * T ^ 2) := by ring
    _ ≤ 4 * (σ' * G * T) ^ 23 := by linarith

theorem log_le_lem_1088 {k c cs cp : ℕ} {m Θ hi CoreArithmeticNs2996 coreArithmeticDef_1150 : ℝ} (prop_fld_1940 : 3 ≤ k) (hc : 1000 ≤ c) (hPl : 2 * cp ≤ cs)
    (hhi : 0 ≤ hi) (h_le_hyp_80 : 0 ≤ coreArithmeticDef_1150) (h_le_hyp_6188 : m ≤ Θ) (hm0 : 0 ≤ m) (h_le_hyp_10286 : 0 < cs → 1 ≤ Θ)
    (h_ideal_eq_hyp_24 : coreArithmeticDef_1150 ^ 2 ≤ 4 * (cs : ℝ) * (m + Θ + 1)) :
    14 * ((k : ℝ) + 1) * coreArithmeticDef_1150 + 2 * (cp : ℝ) ≤ c * Θ ^ 2 * ((cs : ℝ) * (hi * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996) + k)) / 2 := by
  have h_le_hyp_7428 : (3 : ℝ) ≤ k := by exact_mod_cast prop_fld_1940
  have h_eq_hyp_36 : (2 : ℝ) * cp ≤ cs := by exact_mod_cast hPl
  have h_le_hyp_7788 : 0 ≤ hi * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996) := mul_nonneg hhi (Real.sqrt_nonneg _)
  have h_le_hyp_8238 : (1000 : ℝ) ≤ c := by exact_mod_cast hc
  rcases Nat.eq_zero_or_pos cs with h0 | hpos
  · have hV : coreArithmeticDef_1150 ^ 2 ≤ 0 := by
      have := h_ideal_eq_hyp_24
      rw [h0, Nat.cast_zero, mul_zero, zero_mul] at this
      exact this
    have h_step_hyp_43020 : coreArithmeticDef_1150 = 0 := (pow_eq_zero_iff (n := 2) (by norm_num)).mp (le_antisymm hV (sq_nonneg _))
    have hcp : cp = 0 := by omega
    rw [h_step_hyp_43020, hcp, h0]; simp
  · have hΘ : 1 ≤ Θ := h_le_hyp_10286 hpos
    have h_eq_hyp_352 : (1 : ℝ) ≤ cs := by exact_mod_cast hpos
    set V : ℝ := 4 * (cs : ℝ) * (m + Θ + 1) with h_step_hyp_56340
    have hV1 : 1 ≤ V := by
      have := one_le_mul_of_one_le_of_one_le h_eq_hyp_352 (by linarith : (1 : ℝ) ≤ m + Θ + 1)
      rw [h_step_hyp_56340]; linarith
    have h_exp_le_hyp_62 : V ≤ V ^ 2 := by
      have := mul_le_mul_of_nonneg_left hV1 (by linarith : (0 : ℝ) ≤ V)
      rw [sq]; linarith
    have h_le_hyp_8692 : coreArithmeticDef_1150 ≤ V := combinatorics_graph_le_lem_3158 h_le_hyp_80 (by linarith) (h_ideal_eq_hyp_24.trans h_exp_le_hyp_62)
    have h_le_hyp_2356 : Θ ≤ Θ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hΘ (by linarith : (0 : ℝ) ≤ Θ)
      rw [sq]; linarith
    have h_le_hyp_3788 : V ≤ 12 * (cs : ℝ) * Θ ^ 2 := by
      have a := mul_le_mul_of_nonneg_left (by linarith : m + Θ + 1 ≤ 3 * Θ) (by positivity : (0 : ℝ) ≤ 4 * cs)
      have b := mul_le_mul_of_nonneg_left h_le_hyp_2356 (by positivity : (0 : ℝ) ≤ 12 * cs)
      rw [h_step_hyp_56340]; linarith
    have mvpoly_poly_eq_lem_1986 : 14 * ((k : ℝ) + 1) * coreArithmeticDef_1150 ≤ 14 * (2 * k) * (12 * (cs : ℝ) * Θ ^ 2) :=
      mul_le_mul (by linarith) (h_le_hyp_8692.trans h_le_hyp_3788) h_le_hyp_80 (by positivity)
    have polynomial_rings_eq_lem_4406 : (2 : ℝ) * cp ≤ 2 * k * cs * Θ ^ 2 := by
      have h1 : (1 : ℝ) ≤ k * Θ ^ 2 := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hΘ)
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ cs)
      linarith
    have polynomial_rings_eq_lem_3516 : (0 : ℝ) ≤ k * cs * Θ ^ 2 := by positivity
    have polynomial_rings_exists_lem_690 : (0 : ℝ) ≤ c * Θ ^ 2 * cs * (hi * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996)) := mul_nonneg (by positivity) h_le_hyp_7788
    have core_arithmetic_le_lem_4402 := mul_le_mul_of_nonneg_right (by linarith : (676 : ℝ) ≤ c) polynomial_rings_eq_lem_3516
    linarith

end ArtinDedekindLSeries.PolynomialRingsNs34.CoreArithmeticNs3742
