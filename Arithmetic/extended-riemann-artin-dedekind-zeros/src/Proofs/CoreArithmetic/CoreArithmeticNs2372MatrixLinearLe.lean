module
public import Proofs.CoreArithmetic.AnalyticZeroFreePrimeSumLe

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.CoreArithmeticNs2372

theorem matrix_linear_le_lem_1056 {c n k : ℕ} {T G σ' hi MvpolyPolyStruct30 η δ₁ Λ Y p : ℝ} (hc : 6 ≤ c) (hT : 100 ≤ T) (h_step_hyp_47444 : T ≤ G)
    (hσ : 1 ≤ σ') (hn : (n : ℝ) ≤ T) (hk : (k : ℝ) ≤ T) (h_lt_hyp_202 : 0 ≤ hi) (hhi : 4 * hi ≤ k * σ')
    (h_le_hyp_776 : MvpolyPolyStruct30 ≤ 10 * (σ' + hi) * T) (hη : η ≤ 5 * (σ' + hi)) (hδ₁ : δ₁ ≤ 1)
    (hΛ : (σ' * G * T) ^ c ≤ Λ) (h_le_hyp_11624 : Λ ≤ Y ^ 2) (h_mem_hyp_2608 : 0 ≤ Y) (hY : Y ≤ 2 * p) :
    16 * (n : ℝ) ^ 2 * (k + 2) * hi ≤ p ∧ 8 * √(n : ℝ) * ((k + 1) * (MvpolyPolyStruct30 + η + (σ' + hi) * δ₁)) ≤ p := by
  have val_fld_2864 : (0 : ℝ) ≤ T := by linarith
  have h_le_hyp_11494 : (0 : ℝ) ≤ σ' := by linarith
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hs1 : σ' * T ^ 2 ≤ σ' * G * T := by
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_step_hyp_47444 val_fld_2864) h_le_hyp_11494
    nlinarith [h]
  have hA1 : 1 ≤ σ' * T ^ 2 := by nlinarith
  have h_lt_hyp_2168 : (σ' * T ^ 2) ^ 6 ≤ Λ := by
    calc (σ' * T ^ 2) ^ 6 ≤ (σ' * G * T) ^ 6 := pow_le_pow_left₀ (by linarith) hs1 6
      _ ≤ (σ' * G * T) ^ c := pow_le_pow_right₀ (by linarith) hc
      _ ≤ Λ := hΛ
  have h_step_hyp_39882 : (σ' * T ^ 2) ^ 3 ≤ Y := by
    by_contra hlt
    push_neg at hlt
    have h_ne_zero_hyp_1368 : 0 ≤ (σ' * T ^ 2) ^ 3 := by positivity
    have h2 : Y ^ 2 < ((σ' * T ^ 2) ^ 3) ^ 2 := by nlinarith
    have h3 : ((σ' * T ^ 2) ^ 3) ^ 2 = (σ' * T ^ 2) ^ 6 := by ring
    linarith
  have hp : (σ' * T ^ 2) ^ 3 / 2 ≤ p := by linarith
  have val_fld_2980 : (σ' * T ^ 2) ^ 3 = σ' ^ 3 * T ^ 6 := by ring
  have hσ2 : 1 ≤ σ' ^ 2 := by nlinarith
  have h_mem_hyp_2798 : σ' ≤ σ' ^ 3 := by
    have h := mul_le_mul_of_nonneg_left hσ2 h_le_hyp_11494
    have e : σ' * σ' ^ 2 = σ' ^ 3 := by ring
    linarith
  have val_fld_1694 : σ' * T ^ 6 ≤ σ' ^ 3 * T ^ 6 := mul_le_mul_of_nonneg_right h_mem_hyp_2798 (by positivity)
  have val_fld_6406 : 100 * T ≤ T ^ 2 := by nlinarith
  have h_step_hyp_55402 : (100 : ℝ) ≤ T ^ 2 := by nlinarith
  have h_le_hyp_8040 : σ' * T ^ 4 * 100 ≤ σ' * T ^ 4 * T ^ 2 := mul_le_mul_of_nonneg_left h_step_hyp_55402 (by positivity)
  have h_step_hyp_62028 : σ' * T ^ 4 * T ^ 2 = σ' * T ^ 6 := by ring
  have h_eq_hyp_6070 : 50 * (σ' * T ^ 4) ≤ (σ' * T ^ 2) ^ 3 / 2 := by linarith
  have h_le_hyp_4526 : (k : ℝ) * σ' ≤ T * σ' := mul_le_mul_of_nonneg_right hk h_le_hyp_11494
  have h_le_hyp_12334 : hi ≤ T * σ' / 4 := by linarith
  refine ⟨?_, ?_⟩
  · have hn2 : (n : ℝ) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ core_arithmetic_le_lem_1142 hn 2
    have e1 : (n : ℝ) ^ 2 * ((k : ℝ) + 2) ≤ T ^ 2 * (T + 2) :=
      mul_le_mul hn2 (by linarith) (by positivity) (by positivity)
    have e2 : (n : ℝ) ^ 2 * ((k : ℝ) + 2) * hi ≤ T ^ 2 * (T + 2) * (T * σ' / 4) :=
      mul_le_mul e1 h_le_hyp_12334 h_lt_hyp_202 (by positivity)
    have matrix_linear_eq_lem_9940 : σ' * T ^ 3 * 2 ≤ σ' * T ^ 3 * T :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have matrix_linear_eq_lem_662 : σ' * T ^ 3 * T = σ' * T ^ 4 := by ring
    have matrix_linear_eq_lem_8308 : T ^ 2 * (T + 2) * (T * σ' / 4) = (σ' * T ^ 3 * T + σ' * T ^ 3 * 2) / 4 := by ring
    have core_arithmetic_eq_lem_18972 : 16 * (n : ℝ) ^ 2 * (k + 2) * hi = 16 * ((n : ℝ) ^ 2 * ((k : ℝ) + 2) * hi) := by ring
    rw [core_arithmetic_eq_lem_18972]
    linarith
  · have hX1 : (σ' + hi) * δ₁ ≤ (σ' + hi) * 1 := mul_le_mul_of_nonneg_left hδ₁ (by linarith)
    have h_le_hyp_470 : hi * T ≤ T * σ' / 4 * T := mul_le_mul_of_nonneg_right h_le_hyp_12334 val_fld_2864
    have hX2 : σ' * T * 100 ≤ σ' * T * T := mul_le_mul_of_nonneg_left hT (by positivity)
    have h_le_hyp_8760 : σ' * 100 ≤ σ' * T := mul_le_mul_of_nonneg_left hT h_le_hyp_11494
    have h_le_hyp_8642 : MvpolyPolyStruct30 ≤ 10 * σ' * T + 10 * (hi * T) := by nlinarith [h_le_hyp_776]
    have hX : MvpolyPolyStruct30 + η + (σ' + hi) * δ₁ ≤ 3 * (σ' * T ^ 2) := by nlinarith
    have hsq : √(n : ℝ) ≤ T := by
      have h1 : (n : ℝ) ≤ T ^ 2 := by nlinarith
      calc √(n : ℝ) ≤ √(T ^ 2) := Real.sqrt_le_sqrt h1
        _ = T := Real.sqrt_sq val_fld_2864
    have hs0 : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg _
    have hc1 : 8 * √(n : ℝ) * ((k : ℝ) + 1) ≤ 8 * T * (2 * T) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    calc 8 * √(n : ℝ) * ((k + 1) * (MvpolyPolyStruct30 + η + (σ' + hi) * δ₁))
        = (8 * √(n : ℝ) * ((k : ℝ) + 1)) * (MvpolyPolyStruct30 + η + (σ' + hi) * δ₁) := by ring
      _ ≤ (8 * √(n : ℝ) * ((k : ℝ) + 1)) * (3 * (σ' * T ^ 2)) :=
          mul_le_mul_of_nonneg_left hX (by positivity)
      _ ≤ (8 * T * (2 * T)) * (3 * (σ' * T ^ 2)) :=
          mul_le_mul_of_nonneg_right hc1 (by positivity)
      _ = 48 * (σ' * T ^ 4) := by ring
      _ ≤ (σ' * T ^ 2) ^ 3 / 2 := by
        have h0 : 0 ≤ σ' * T ^ 4 := by positivity
        linarith
      _ ≤ p := hp

end ArtinDedekindLSeries.PolynomialRingsNs34.CoreArithmeticNs2372
