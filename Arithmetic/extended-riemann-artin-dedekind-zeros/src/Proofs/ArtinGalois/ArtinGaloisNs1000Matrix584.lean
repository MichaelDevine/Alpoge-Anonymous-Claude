module

public import Proofs.CoreArithmetic.ArtinGaloisNs1000LogLe1046
public import Proofs.CoreArithmetic.ArtinGaloisNs1000CoreArithmeticLe

@[expose] public section

open scoped NumberField

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs1000

open ArtinDedekindLSeries ArtinDedekindLSeries.ArtinGaloisNs38 AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem matrixDef_584 (w₀ : CombinatoricsGraphNs232 L) (ϖ : 𝓞 L) {β₀ c₁ : ℝ} (hβ₀ : 0 < β₀) (h_step_hyp_11720 : β₀ ≤ 1 / 100) (hc₁ : 0 < c₁)
    (C : ℝ) {δ : ℝ} (hδ : 0 < δ) {A aQ c₀ : ℝ} (hA : 0 ≤ A) (hc₀ : 2 * A + |aQ| + 20 ≤ c₀) :
    ∃ x₂ : ℝ, ∀ x : ℝ, x₂ ≤ x → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) →
    ∀ N M : ℕ, 1 ≤ N → 1 ≤ M → ((N * n * M : ℕ) : ℝ) ≤ x ^ aQ →
    ∀ W : ℝ, ((N * n * M : ℕ) : ℝ) * (c₁ ^ 2 * n / (4 * β₀)) ≤ W → W ≤ ((N * n * M : ℕ) : ℝ) * n →
    ∀ h : ℝ, 1 ≤ h → (x ^ c₀) ^ 50 ≤ h → ∀ h_le_hyp_48 : ℝ, x ^ 2 ≤ h_le_hyp_48 →
    h_le_hyp_48 ≤ 2 * x ^ 2 + sum_iff_lem w₀ ϖ * n + Real.log x ^ 3 → ∀ ν : ℝ, 0 ≤ ν →
    ν ^ 2 ≤ 2000 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 4 → ∀ eL : ℝ, 0 ≤ eL → eL ≤ 1 →
      0 ≤ h * W * h_le_hyp_48 + ((N * n * M : ℕ) : ℝ) * h * n ^ 2 *
          (C * Real.log n + δ / (1000 * Fintype.card (L ≃ₐ[ℚ] L)) * Real.log x) ∧
      h * W * h_le_hyp_48 + ((N * n * M : ℕ) : ℝ) * h * n ^ 2 *
          (C * Real.log n + δ / (1000 * Fintype.card (L ≃ₐ[ℚ] L)) * Real.log x) ≤ h ^ 2 * x ^ (100 * c₀) ∧
      logDef_66 (Fintype.card (L ≃ₐ[ℚ] L)) n (card_le_lem_296 N n M)
          (h * W * h_le_hyp_48 + ((N * n * M : ℕ) : ℝ) * h * n ^ 2 *
            (C * Real.log n + δ / (1000 * Fintype.card (L ≃ₐ[ℚ] L)) * Real.log x))
          (x ^ c₀) h ν (IsArtinGaloisNePred22 w₀ ϖ) eL + combinatoricsGraphDef_260 A x * (x ^ c₀) ^ 46 ≤ h ^ 2 * x ^ (100 * c₀) ∧
      (2 : ℝ) ^ combinatoricsGraphDef_260 A x / (64 * n) *
          (logDef_66 (Fintype.card (L ≃ₐ[ℚ] L)) n (card_le_lem_296 N n M)
            (h * W * h_le_hyp_48 + ((N * n * M : ℕ) : ℝ) * h * n ^ 2 *
              (C * Real.log n + δ / (1000 * Fintype.card (L ≃ₐ[ℚ] L)) * Real.log x))
            (x ^ c₀) h ν (IsArtinGaloisNePred22 w₀ ϖ) eL + combinatoricsGraphDef_260 A x * (x ^ c₀) ^ 46) ≤ h ^ 2 * x ^ (100 * c₀) := by
  classical
  set d : ℕ := Fintype.card (L ≃ₐ[ℚ] L) with h_abs_hyp_130
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ d := by
    have : 0 < d := Fintype.card_pos
    exact_mod_cast this
  set CoreArithmeticNs966 := IsArtinGaloisNePred22 w₀ ϖ with h_compact_hyp_6
  set val_mem_lem_58 := sum_iff_lem w₀ ϖ with h_step_hyp_57428
  have h_le_hyp_4718 : 0 ≤ val_mem_lem_58 := by
    have : 0 ≤ Real.log (max (IsArtinGaloisNePred12 w₀ ϖ) 4) :=
      Real.log_nonneg (le_trans (by norm_num) (le_max_right _ _))
    simp only [h_step_hyp_57428, sum_iff_lem]
    linarith
  set CoreArithmeticNs3744 : ℝ := 3 + val_mem_lem_58 + |C| + δ with val_fld_2826
  set E2 : ℝ := 3000 * d * CoreArithmeticNs3744 + |CoreArithmeticNs966| * (4000 * d + 50) + 2 * |CoreArithmeticNs966| + 3 + (4 * A + 25) with val_fld_1674
  set B : ℝ := |C| / (25 * c₁ ^ 2) with hB
  have h_le_hyp_1326 : 0 ≤ CoreArithmeticNs3744 := by positivity
  have h_step_hyp_44968 : CoreArithmeticNs3744 ≤ E2 := by
    have : CoreArithmeticNs3744 ≤ 3000 * d * CoreArithmeticNs3744 := le_mul_of_one_le_left h_le_hyp_1326 (by linarith)
    have := abs_nonneg CoreArithmeticNs966
    have : 0 ≤ |CoreArithmeticNs966| * (4000 * d + 50) := by positivity
    linarith
  have hB0 : 0 ≤ B := by positivity
  refine ⟨max (max 32 E2) ((B + 1) ^ 5), ?_⟩
  intro x hx n hn1 hnx N M hN hM hK W val_fld_3716 val_fld_2744 h h_step_hyp_26740 h_poly_hyp_94 h_le_hyp_48 h_eq_hyp_3938 h_log_le_hyp_652 ν h_lt_hyp_468 hν eL h_le_hyp_442 h_le_hyp_7368
  have hx32 : 32 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have h_le_hyp_12480 : E2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxB : (B + 1) ^ 5 ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hK1 : (1 : ℝ) ≤ ((N * n * M : ℕ) : ℝ) := by
    have : 0 < N * n * M := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    exact_mod_cast this
  have h_padic_val_le_hyp_2 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have h_le_hyp_14454 : (n : ℝ) ≤ x ^ (9 / 10 : ℝ) := by
    have e : (0.9 : ℝ) = 9 / 10 := by norm_num
    rw [← e]
    exact hnx
  have h_step_hyp_45944 : (n : ℝ) ≤ x := by
    have := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (9 / 10 : ℝ) ≤ 1)
    rw [Real.rpow_one] at this
    linarith
  have hKP : ((N * n * M : ℕ) : ℝ) ≤ x ^ |aQ| :=
    le_trans hK (Real.rpow_le_rpow_of_exponent_le hx1 (le_abs_self aQ))
  have hP1 : 1 ≤ x ^ |aQ| := Real.one_le_rpow hx1 (abs_nonneg _)
  have h_abs_le_hyp_144 : x ^ |aQ| * x ^ 7 ≤ x ^ c₀ :=
    core_arithmetic_le_lem_860 hx1 (by linarith [abs_nonneg aQ])
  have hxS : x ≤ x ^ c₀ := by
    have := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [abs_nonneg aQ] : (1 : ℝ) ≤ c₀)
    rwa [Real.rpow_one] at this
  have hS1 : 1 ≤ x ^ c₀ := by linarith
  have infPlaceFinPlaceDiscrDef : 0 ≤ h := by linarith
  rw [core_arithmetic_le_lem_330 hx0.le]
  set S : ℝ := x ^ c₀ with h_step_hyp_43226
  set P : ℝ := x ^ |aQ| with h_step_hyp_50862
  set K : ℝ := ((N * n * M : ℕ) : ℝ) with h_step_hyp_26958
  have h_lt_hyp_1508 : S ^ 50 ≤ h := h_poly_hyp_94
  set δ' : ℝ := δ / (1000 * d) with prop_fld_1140
  have val_fld_4130 : 0 ≤ δ' := by positivity
  have h_step_hyp_56306 : δ' ≤ δ := div_le_self hδ.le (by linarith)
  have key : |C| * (n : ℝ) ^ 2 ≤ 25 * c₁ ^ 2 * x ^ 2 := by
    have h1 := core_arithmetic_le_lem_4426 hx1 hB0 (by linarith) h_le_hyp_14454 hxB
    have hc : 0 < 25 * c₁ ^ 2 := by positivity
    have e : |C| = 25 * c₁ ^ 2 * B := by
      simp only [hB]
      field_simp
    rw [e, mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 hc.le
  have h_prod_ne_zero_hyp_6 : 0 ≤ W := by
    have : 0 ≤ K * (c₁ ^ 2 * n / (4 * β₀)) := by positivity
    linarith
  have h_log_lt_hyp_62 : 0 ≤ h_le_hyp_48 := le_trans (by positivity) h_eq_hyp_3938
  have h_le_hyp_14486 := log_le_of_abs_lem_6 (by linarith) infPlaceFinPlaceDiscrDef h_padic_val_le_hyp_2 hx1 hβ₀ h_step_hyp_11720 val_fld_3716 h_eq_hyp_3938 val_fld_4130 key
  have h_eq_hyp_9160 := log_abs_le_lem_150 (C := C) (by linarith) hKP infPlaceFinPlaceDiscrDef h_padic_val_le_hyp_2 h_step_hyp_45944 h_prod_ne_zero_hyp_6 val_fld_2744 h_log_lt_hyp_62 h_log_le_hyp_652 h_le_hyp_4718 val_fld_4130 h_step_hyp_56306
  obtain ⟨ha0, polynomial_rings_lt_lem_106, h_val_hyp_160⟩ := core_arithmetic_le_lem_3428 hK1
  have hY := core_arithmetic_prop_of_abs_lem_36 (CoreArithmeticNs966 := CoreArithmeticNs966) (A := A) (eL := eL) core_arithmetic_eq_lem_3242 h_padic_val_le_hyp_2 h_step_hyp_45944 hx1 hxS h_abs_le_hyp_144 hP1 ha0 polynomial_rings_lt_lem_106
    (le_trans h_val_hyp_160 hKP) h_le_hyp_14486 h_eq_hyp_9160 h_le_hyp_1326 h_step_hyp_26740 h_lt_hyp_468 hν h_le_hyp_442 h_le_hyp_7368 hA h_le_hyp_12480
  have hfin : h * S ^ 50 ≤ h ^ 2 * S ^ 100 := by
    have l1 : h * S ^ 50 ≤ h * S ^ 150 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hS1 (by norm_num)) infPlaceFinPlaceDiscrDef
    have e : h * S ^ 150 = (h * S ^ 100) * S ^ 50 := by ring
    have sqrtNormIntegralDef : (h * S ^ 100) * S ^ 50 ≤ (h * S ^ 100) * h := mul_le_mul_of_nonneg_left h_lt_hyp_1508 (by positivity)
    have e2 : (h * S ^ 100) * h = h ^ 2 * S ^ 100 := by ring
    linarith
  have h_le_hyp_14136 : h * S ^ 48 ≤ h * S ^ 50 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hS1 (by norm_num)) infPlaceFinPlaceDiscrDef
  refine ⟨h_le_hyp_14486, ?_, by linarith, ?_⟩
  · have l1 : h * (P * x ^ 4) * CoreArithmeticNs3744 ≤ h * S * S := by
      have h_le_hyp_4742 : P * x ^ 4 ≤ S :=
        le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 (by norm_num)) (by linarith)) h_abs_le_hyp_144
      exact mul_le_mul (mul_le_mul_of_nonneg_left h_le_hyp_4742 infPlaceFinPlaceDiscrDef) (le_trans h_step_hyp_44968 (le_trans h_le_hyp_12480 hxS)) h_le_hyp_1326
        (by positivity)
    have sqrtNormIntegralDef : h * S * S ≤ h * S ^ 50 := by
      have e : h * S * S = h * S ^ 2 := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hS1 (by norm_num)) infPlaceFinPlaceDiscrDef
    linarith
  · set Y := logDef_66 d n (card_le_lem_296 N n M) (h * W * h_le_hyp_48 + K * h * n ^ 2 * (C * Real.log n + δ' * Real.log x))
      S h ν CoreArithmeticNs966 eL + combinatoricsGraphDef_260 A x * S ^ 46 with h_step_hyp_54166
    have linear_recurrence_eq_lem_96 : 0 ≤ (2 : ℝ) ^ combinatoricsGraphDef_260 A x / (64 * n) := by positivity
    have f1 : (2 : ℝ) ^ combinatoricsGraphDef_260 A x / (64 * n) ≤ S ^ 2 :=
      core_arithmetic_le_lem_2890 hA hx1 (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [abs_nonneg aQ]))
        (by linarith) h_padic_val_le_hyp_2
    rcases le_total Y 0 with h_mem_hyp_2608 | h_mem_hyp_2608
    · have l1 : (2 : ℝ) ^ combinatoricsGraphDef_260 A x / (64 * n) * Y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos linear_recurrence_eq_lem_96 h_mem_hyp_2608
      have sqrtNormIntegralDef : 0 ≤ h ^ 2 * S ^ 100 := by positivity
      linarith
    · have l1 : (2 : ℝ) ^ combinatoricsGraphDef_260 A x / (64 * n) * Y ≤ S ^ 2 * (h * S ^ 48) :=
        mul_le_mul f1 hY h_mem_hyp_2608 (by positivity)
      have e : S ^ 2 * (h * S ^ 48) = h * S ^ 50 := by ring
      linarith

end ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs1000
