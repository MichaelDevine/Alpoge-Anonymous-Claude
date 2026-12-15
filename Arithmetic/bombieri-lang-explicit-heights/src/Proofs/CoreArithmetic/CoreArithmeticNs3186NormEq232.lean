import Proofs.ConvexMeasure.HyperbolicMatrixNormSum

noncomputable section

open Complex

namespace Arithmetic2.Hyperbolic.CoreArithmeticNs3186

private lemma norm_eq_lem_232 (b₀ b₁ b₂ b₃ t : ℂ) :
    ‖b₀ + t * b₁ + t ^ 2 * b₂ + t ^ 3 * b₃‖ ^ 2 - (‖b₀‖ ^ 2 + 2 * (t * (star b₀ * b₁)).re +
      (‖t‖ ^ 2 * ‖b₁‖ ^ 2 + 2 * (t ^ 2 * (star b₀ * b₂)).re)) =
    2 * (t ^ 3 * (star b₀ * b₃)).re + 2 * (star (t * b₁) * (t ^ 2 * (b₂ + t * b₃))).re +
      ‖t‖ ^ 4 * ‖b₂ + t * b₃‖ ^ 2 := by
  have h4 : ‖t‖ ^ 4 = ‖t‖ ^ 2 * ‖t‖ ^ 2 := by ring
  rw [h4]
  simp only [Complex.sq_norm]
  simp only [Complex.normSq_apply, pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private lemma norm_abs_le_lem_66 (b₀ b₁ b₂ b₃ t : ℂ) (ht : ‖t‖ ≤ 1) :
    |‖b₀ + t * b₁ + t ^ 2 * b₂ + t ^ 3 * b₃‖ ^ 2 - (‖b₀‖ ^ 2 + 2 * (t * (star b₀ * b₁)).re +
      (‖t‖ ^ 2 * ‖b₁‖ ^ 2 + 2 * (t ^ 2 * (star b₀ * b₂)).re))| ≤
    8 * ‖t‖ ^ 3 * (‖b₀‖ ^ 2 + ‖b₁‖ ^ 2 + ‖b₂‖ ^ 2 + ‖b₃‖ ^ 2) := by
  rw [norm_eq_lem_232]
  set r := ‖t‖ with hr
  have h0 : 0 ≤ r := norm_nonneg t
  have e1 : |(t ^ 3 * (star b₀ * b₃)).re| ≤ r ^ 3 * (‖b₀‖ * ‖b₃‖) := by
    refine (abs_re_le_norm _).trans (le_of_eq ?_)
    simp [norm_pow, hr]
  have e2 : |(star (t * b₁) * (t ^ 2 * (b₂ + t * b₃))).re| ≤ r ^ 3 * (‖b₁‖ * (‖b₂‖ + ‖b₃‖)) := by
    refine (abs_re_le_norm _).trans ?_
    have : ‖b₂ + t * b₃‖ ≤ ‖b₂‖ + ‖b₃‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      nlinarith [norm_nonneg b₃]
    rw [norm_mul, norm_star, norm_mul, norm_mul, norm_pow, ← hr]
    have := mul_le_mul_of_nonneg_left this (mul_nonneg (mul_nonneg h0 (norm_nonneg b₁)) (pow_nonneg h0 2))
    calc r * ‖b₁‖ * (r ^ 2 * ‖b₂ + t * b₃‖) = r * ‖b₁‖ * r ^ 2 * ‖b₂ + t * b₃‖ := by ring
      _ ≤ r * ‖b₁‖ * r ^ 2 * (‖b₂‖ + ‖b₃‖) := this
      _ = r ^ 3 * (‖b₁‖ * (‖b₂‖ + ‖b₃‖)) := by ring
  have matrix_linear_eq_lem_9940 : ‖b₂ + t * b₃‖ ^ 2 ≤ (‖b₂‖ + ‖b₃‖) ^ 2 := by
    have : ‖b₂ + t * b₃‖ ≤ ‖b₂‖ + ‖b₃‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      nlinarith [norm_nonneg b₃]
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  have matrix_linear_le_lem_1950 : r ^ 4 ≤ r ^ 3 := by
    calc r ^ 4 = r ^ 3 * r := by ring
      _ ≤ r ^ 3 * 1 := mul_le_mul_of_nonneg_left ht (pow_nonneg h0 3)
      _ = r ^ 3 := by ring
  have n0 := norm_nonneg b₀
  have n1 := norm_nonneg b₁
  have polynomial_rings_not_lem_24 := norm_nonneg b₂
  have convexMeasureDef_106 := norm_nonneg b₃
  have matrix_linear_le_lem_238 : 0 ≤ r ^ 3 := pow_nonneg h0 3
  have hsq : 0 ≤ ‖b₂ + t * b₃‖ ^ 2 := sq_nonneg _
  calc _ ≤ |2 * (t ^ 3 * (star b₀ * b₃)).re| + |2 * (star (t * b₁) * (t ^ 2 * (b₂ + t * b₃))).re| +
        |r ^ 4 * ‖b₂ + t * b₃‖ ^ 2| := abs_add_three _ _ _
    _ ≤ 2 * (r ^ 3 * (‖b₀‖ * ‖b₃‖)) + 2 * (r ^ 3 * (‖b₁‖ * (‖b₂‖ + ‖b₃‖))) + r ^ 3 * (‖b₂‖ + ‖b₃‖) ^ 2 := by
        rw [abs_mul, abs_mul, abs_two, abs_of_nonneg (by positivity : (0:ℝ) ≤ r ^ 4 * ‖b₂ + t * b₃‖ ^ 2)]
        exact add_le_add (add_le_add (by linarith [e1]) (by linarith [e2])) (mul_le_mul matrix_linear_le_lem_1950 matrix_linear_eq_lem_9940 hsq matrix_linear_le_lem_238)
    _ ≤ 8 * r ^ 3 * (‖b₀‖ ^ 2 + ‖b₁‖ ^ 2 + ‖b₂‖ ^ 2 + ‖b₃‖ ^ 2) := by
        have : 2 * (‖b₀‖ * ‖b₃‖) + 2 * (‖b₁‖ * (‖b₂‖ + ‖b₃‖)) + (‖b₂‖ + ‖b₃‖) ^ 2 ≤
            8 * (‖b₀‖ ^ 2 + ‖b₁‖ ^ 2 + ‖b₂‖ ^ 2 + ‖b₃‖ ^ 2) := by
          nlinarith [sq_nonneg (‖b₀‖ - ‖b₃‖), sq_nonneg (‖b₁‖ - ‖b₂‖), sq_nonneg (‖b₁‖ - ‖b₃‖),
            sq_nonneg (‖b₂‖ - ‖b₃‖)]
        nlinarith [mul_le_mul_of_nonneg_left this matrix_linear_le_lem_238]

theorem norm_abs_le_lem_110 {N : ℕ} (a₀ a₁ a₂ a₃ : Fin N → ℂ) (t : ℂ) (ht : ‖t‖ ≤ 1) :
    |matrixNormSumDef (a₀ + t • a₁ + t ^ 2 • a₂ + t ^ 3 • a₃) - (matrixNormSumDef a₀ + 2 * (t * (star a₀ ⬝ᵥ a₁)).re +
      (‖t‖ ^ 2 * matrixNormSumDef a₁ + 2 * (t ^ 2 * (star a₀ ⬝ᵥ a₂)).re))| ≤ 8 * ‖t‖ ^ 3 * (matrixNormSumDef a₀ + matrixNormSumDef a₁ + matrixNormSumDef a₂ + matrixNormSumDef a₃) := by
  have key : matrixNormSumDef (a₀ + t • a₁ + t ^ 2 • a₂ + t ^ 3 • a₃) - (matrixNormSumDef a₀ + 2 * (t * (star a₀ ⬝ᵥ a₁)).re +
      (‖t‖ ^ 2 * matrixNormSumDef a₁ + 2 * (t ^ 2 * (star a₀ ⬝ᵥ a₂)).re)) = ∑ i, (‖a₀ i + t * a₁ i + t ^ 2 * a₂ i + t ^ 3 * a₃ i‖ ^ 2 -
        (‖a₀ i‖ ^ 2 + 2 * (t * (star (a₀ i) * a₁ i)).re +
          (‖t‖ ^ 2 * ‖a₁ i‖ ^ 2 + 2 * (t ^ 2 * (star (a₀ i) * a₂ i)).re))) := by
    simp only [matrixNormSumDef, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply, Finset.mul_sum,
      Complex.re_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [key]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => norm_abs_le_lem_66 (a₀ i) (a₁ i) (a₂ i) (a₃ i) t ht).trans (le_of_eq ?_)
  simp only [matrixNormSumDef, ← Finset.mul_sum, Finset.sum_add_distrib]

private lemma abs_exists_lem_292 {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

theorem abs_le_lem_296 {m K : ℝ} (hm : 0 < m) (hK : 0 ≤ K) : ∃ K' τ₀ : ℝ, 0 ≤ K' ∧ 0 < τ₀ ∧
    ∀ N₀ N₁ N₂ N₃ D₀ d₁ d₂ d₃ S τ : ℝ, 0 ≤ S → 0 ≤ τ → τ ≤ τ₀ → m ≤ D₀ → |N₀| ≤ K * S → |N₁| ≤ K * τ * S →
      |N₂| ≤ K * τ ^ 2 * S → |N₃| ≤ K * τ ^ 3 * S → |d₁| ≤ K * τ → |d₂| ≤ K * τ ^ 2 → |d₃| ≤ K * τ ^ 3 →
      0 < D₀ + d₁ + d₂ + d₃ ∧ |(N₀ + N₁ + N₂ + N₃) / (D₀ + d₁ + d₂ + d₃) - (N₀ / D₀ + (N₁ / D₀ - N₀ * d₁ / D₀ ^ 2) +
        (N₂ / D₀ - N₁ * d₁ / D₀ ^ 2 + N₀ * (d₁ ^ 2 / D₀ ^ 3 - d₂ / D₀ ^ 2)))| ≤ K' * τ ^ 3 * S := by
  refine ⟨K / m + 9 * K ^ 2 / m ^ 2 + 35 * K ^ 3 / m ^ 3 + 216 * K ^ 4 / m ^ 4, min 1 (m / (6 * K + 1)),
    by positivity, by positivity, ?_⟩
  intro N₀ N₁ N₂ N₃ D₀ d₁ d₂ d₃ S τ hS hτ h_step_hyp_15398 hD hN₀ hN₁ hN₂ hN₃ hd₁ hd₂ hd₃
  have hτ1 : τ ≤ 1 := h_step_hyp_15398.trans (min_le_left _ _)
  have h_step_hyp_49116 : τ * (6 * K + 1) ≤ m := (le_div_iff₀ (by positivity)).1 (h_step_hyp_15398.trans (min_le_right _ _))
  have h_eq_hyp_3386 : 0 < D₀ := hm.trans_le hD
  have hτ2 : τ ^ 2 ≤ τ := by nlinarith
  have h_step_hyp_23186 : τ ^ 3 ≤ τ ^ 2 := by nlinarith [sq_nonneg τ]
  have h_le_hyp_6608 : K * τ ^ 2 ≤ K * τ := mul_le_mul_of_nonneg_left hτ2 hK
  have h_le_hyp_11720 : K * τ ^ 3 ≤ K * τ ^ 2 := mul_le_mul_of_nonneg_left h_step_hyp_23186 hK
  have hS1 : K * τ * S ≤ K * S := by
    have := mul_le_mul_of_nonneg_left hτ1 hK
    nlinarith
  have hS2 : K * τ ^ 2 * S ≤ K * τ * S := mul_le_mul_of_nonneg_right h_le_hyp_6608 hS
  have val_fld_3972 : K * τ ^ 3 * S ≤ K * τ ^ 2 * S := mul_le_mul_of_nonneg_right h_le_hyp_11720 hS
  set δ := d₁ + d₂ + d₃ with h_step_hyp_59250
  have hδ : |δ| ≤ 3 * K * τ := by
    have := abs_add_three d₁ d₂ d₃
    linarith
  have h_abs_le_hyp_218 : |d₂ + d₃| ≤ 2 * K * τ ^ 2 := (abs_add_le _ _).trans (by linarith)
  have hδ1 : |δ + d₁| ≤ 4 * K * τ := (abs_add_le _ _).trans (by linarith)
  have h_step_hyp_46482 : 3 * K * τ ≤ m / 2 := by nlinarith
  have h_lt_hyp_780 : m / 2 ≤ D₀ + δ := by
    have := neg_abs_le δ
    linarith
  have h_eq_hyp_594 : 0 < D₀ + δ := by linarith
  refine ⟨by simpa [h_step_hyp_59250, add_assoc] using h_eq_hyp_594, ?_⟩
  have hsum : D₀ + d₁ + d₂ + d₃ = D₀ + δ := by rw [h_step_hyp_59250]; ring
  rw [hsum]
  have key : (N₀ + N₁ + N₂ + N₃) / (D₀ + δ) - (N₀ / D₀ + (N₁ / D₀ - N₀ * d₁ / D₀ ^ 2) +
      (N₂ / D₀ - N₁ * d₁ / D₀ ^ 2 + N₀ * (d₁ ^ 2 / D₀ ^ 3 - d₂ / D₀ ^ 2))) =
      N₃ / D₀ - (N₀ * d₃ + N₁ * (d₂ + d₃) + (N₂ + N₃) * δ) / D₀ ^ 2 +
        (N₀ * ((d₂ + d₃) * (δ + d₁)) + (N₁ + N₂ + N₃) * δ ^ 2) / D₀ ^ 3 -
        (N₀ + N₁ + N₂ + N₃) * δ ^ 3 / (D₀ ^ 3 * (D₀ + δ)) := by
    field_simp
    rw [h_step_hyp_59250]
    ring
  rw [key]
  have mvpoly_poly_eq_lem_1986 : |N₃ / D₀| ≤ K * τ ^ 3 * S / m := by
    rw [abs_div, abs_of_pos h_eq_hyp_3386]
    exact div_le_div₀ ((abs_nonneg _).trans hN₃) hN₃ hm hD
  have e2 : |N₀ * d₃ + N₁ * (d₂ + d₃) + (N₂ + N₃) * δ| ≤ 9 * K ^ 2 * τ ^ 3 * S := by
    have h1 := abs_exists_lem_292 hN₀ hd₃
    have h2 := abs_exists_lem_292 hN₁ h_abs_le_hyp_218
    have h_abs_le_hyp_82 : |N₂ + N₃| ≤ 2 * K * τ ^ 2 * S := (abs_add_le _ _).trans (by linarith)
    have h3 := abs_exists_lem_292 h_abs_le_hyp_82 hδ
    have := abs_add_three (N₀ * d₃) (N₁ * (d₂ + d₃)) ((N₂ + N₃) * δ)
    have witt_subspace_eq_lem_336 : K * S * (K * τ ^ 3) = K ^ 2 * τ ^ 3 * S := by ring
    have core_arithmetic_exists_lem_182 : K * τ * S * (2 * K * τ ^ 2) = 2 * (K ^ 2 * τ ^ 3 * S) := by ring
    have matrix_linear_ne_zero_lem_334 : 2 * K * τ ^ 2 * S * (3 * K * τ) = 6 * (K ^ 2 * τ ^ 3 * S) := by ring
    linarith
  have polynomial_rings_eq_lem_4406 : |(N₀ * d₃ + N₁ * (d₂ + d₃) + (N₂ + N₃) * δ) / D₀ ^ 2| ≤ 9 * K ^ 2 * τ ^ 3 * S / m ^ 2 := by
    rw [abs_div, abs_of_pos (pow_pos h_eq_hyp_3386 2)]
    exact div_le_div₀ ((abs_nonneg _).trans e2) e2 (by positivity) (pow_le_pow_left₀ hm.le hD 2)
  have matrix_linear_eq_lem_9940 : |N₀ * ((d₂ + d₃) * (δ + d₁)) + (N₁ + N₂ + N₃) * δ ^ 2| ≤ 35 * K ^ 3 * τ ^ 3 * S := by
    have h1 := abs_exists_lem_292 hN₀ (abs_exists_lem_292 h_abs_le_hyp_218 hδ1)
    have h_abs_le_hyp_228 : |N₁ + N₂ + N₃| ≤ 3 * K * τ * S := (abs_add_three _ _ _).trans (by linarith)
    have hδ2 : |δ ^ 2| ≤ (3 * K * τ) ^ 2 := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hδ 2
    have h2 := abs_exists_lem_292 h_abs_le_hyp_228 hδ2
    have := abs_add_le (N₀ * ((d₂ + d₃) * (δ + d₁))) ((N₁ + N₂ + N₃) * δ ^ 2)
    have witt_subspace_eq_lem_336 : K * S * (2 * K * τ ^ 2 * (4 * K * τ)) = 8 * (K ^ 3 * τ ^ 3 * S) := by ring
    have core_arithmetic_exists_lem_182 : 3 * K * τ * S * (3 * K * τ) ^ 2 = 27 * (K ^ 3 * τ ^ 3 * S) := by ring
    linarith
  have polynomial_rings_eq_lem_3516 : |(N₀ * ((d₂ + d₃) * (δ + d₁)) + (N₁ + N₂ + N₃) * δ ^ 2) / D₀ ^ 3| ≤ 35 * K ^ 3 * τ ^ 3 * S / m ^ 3 := by
    rw [abs_div, abs_of_pos (pow_pos h_eq_hyp_3386 3)]
    exact div_le_div₀ ((abs_nonneg _).trans matrix_linear_eq_lem_9940) matrix_linear_eq_lem_9940 (by positivity) (pow_le_pow_left₀ hm.le hD 3)
  have matrix_linear_eq_lem_662 : |(N₀ + N₁ + N₂ + N₃) * δ ^ 3| ≤ 108 * K ^ 4 * τ ^ 3 * S := by
    have hN : |N₀ + N₁ + N₂ + N₃| ≤ 4 * K * S := by
      have := abs_add_three (N₀ + N₁) N₂ N₃
      have := abs_add_le N₀ N₁
      linarith
    have h_abs_le_hyp_62 : |δ ^ 3| ≤ (3 * K * τ) ^ 3 := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hδ 3
    have := abs_exists_lem_292 hN h_abs_le_hyp_62
    have q : 4 * K * S * (3 * K * τ) ^ 3 = 108 * K ^ 4 * τ ^ 3 * S := by ring
    linarith
  have polynomial_rings_exists_lem_690 : |(N₀ + N₁ + N₂ + N₃) * δ ^ 3 / (D₀ ^ 3 * (D₀ + δ))| ≤ 216 * K ^ 4 * τ ^ 3 * S / m ^ 4 := by
    rw [abs_div, abs_of_pos (mul_pos (pow_pos h_eq_hyp_3386 3) h_eq_hyp_594)]
    have hden : m ^ 4 / 2 ≤ D₀ ^ 3 * (D₀ + δ) := by
      have := pow_le_pow_left₀ hm.le hD 3
      have h := mul_le_mul this h_lt_hyp_780 (by positivity) (pow_pos h_eq_hyp_3386 3).le
      calc m ^ 4 / 2 = m ^ 3 * (m / 2) := by ring
        _ ≤ _ := h
    calc _ ≤ 108 * K ^ 4 * τ ^ 3 * S / (m ^ 4 / 2) := div_le_div₀ ((abs_nonneg _).trans matrix_linear_eq_lem_662) matrix_linear_eq_lem_662 (by positivity) hden
      _ = 216 * K ^ 4 * τ ^ 3 * S / m ^ 4 := by field_simp; ring
  have hK' : (K / m + 9 * K ^ 2 / m ^ 2 + 35 * K ^ 3 / m ^ 3 + 216 * K ^ 4 / m ^ 4) * τ ^ 3 * S =
      K * τ ^ 3 * S / m + 9 * K ^ 2 * τ ^ 3 * S / m ^ 2 + 35 * K ^ 3 * τ ^ 3 * S / m ^ 3 +
        216 * K ^ 4 * τ ^ 3 * S / m ^ 4 := by ring
  rw [hK']
  have t1 := abs_sub (N₃ / D₀ - (N₀ * d₃ + N₁ * (d₂ + d₃) + (N₂ + N₃) * δ) / D₀ ^ 2 +
        (N₀ * ((d₂ + d₃) * (δ + d₁)) + (N₁ + N₂ + N₃) * δ ^ 2) / D₀ ^ 3)
      ((N₀ + N₁ + N₂ + N₃) * δ ^ 3 / (D₀ ^ 3 * (D₀ + δ)))
  have t2 := abs_add_le (N₃ / D₀ - (N₀ * d₃ + N₁ * (d₂ + d₃) + (N₂ + N₃) * δ) / D₀ ^ 2)
      ((N₀ * ((d₂ + d₃) * (δ + d₁)) + (N₁ + N₂ + N₃) * δ ^ 2) / D₀ ^ 3)
  have matrix_linear_le_lem_2088 := abs_sub (N₃ / D₀) ((N₀ * d₃ + N₁ * (d₂ + d₃) + (N₂ + N₃) * δ) / D₀ ^ 2)
  linarith

end Arithmetic2.Hyperbolic.CoreArithmeticNs3186
