module
public import Proofs.Prime.PrimeLogNnrealEq

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs124.AuxNs4038

theorem aux_le_lem_4521 {c n k : ℕ} {T G σ' hi aux_sym_924 η δ₁ Λ Y p : ℝ} (hc : 6 ≤ c) (hT : 100 ≤ T) (h_step_41943 : T ≤ G)
    (hσ : 1 ≤ σ') (hn : (n : ℝ) ≤ T) (hk : (k : ℝ) ≤ T) (h_step_5248 : 0 ≤ hi) (hhi : 4 * hi ≤ k * σ')
    (h_step_2853 : aux_sym_924 ≤ 10 * (σ' + hi) * T) (hη : η ≤ 5 * (σ' + hi)) (hδ₁ : δ₁ ≤ 1)
    (hΛ : (σ' * G * T) ^ c ≤ Λ) (h_step_41788 : Λ ≤ Y ^ 2) (h_step_33655 : 0 ≤ Y) (hY : Y ≤ 2 * p) :
    16 * (n : ℝ) ^ 2 * (k + 2) * hi ≤ p ∧ 8 * √(n : ℝ) * ((k + 1) * (aux_sym_924 + η + (σ' + hi) * δ₁)) ≤ p := by
  have aux_sym_4786 : (0 : ℝ) ≤ T := by linarith
  have h_step_41279 : (0 : ℝ) ≤ σ' := by linarith
  have aux_sym_1930 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have aux_sym_6142 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hs1 : σ' * T ^ 2 ≤ σ' * G * T := by
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_step_41943 aux_sym_4786) h_step_41279
    nlinarith [h]
  have hA1 : 1 ≤ σ' * T ^ 2 := by nlinarith
  have h_step_52984 : (σ' * T ^ 2) ^ 6 ≤ Λ := by
    calc (σ' * T ^ 2) ^ 6 ≤ (σ' * G * T) ^ 6 := pow_le_pow_left₀ (by linarith) hs1 6
      _ ≤ (σ' * G * T) ^ c := pow_le_pow_right₀ (by linarith) hc
      _ ≤ Λ := hΛ
  have h_step_35208 : (σ' * T ^ 2) ^ 3 ≤ Y := by
    by_contra hlt
    push_neg at hlt
    have h_step_37854 : 0 ≤ (σ' * T ^ 2) ^ 3 := by positivity
    have h2 : Y ^ 2 < ((σ' * T ^ 2) ^ 3) ^ 2 := by nlinarith
    have h3 : ((σ' * T ^ 2) ^ 3) ^ 2 = (σ' * T ^ 2) ^ 6 := by ring
    linarith
  have hp : (σ' * T ^ 2) ^ 3 / 2 ≤ p := by linarith
  have aux_sym_5044 : (σ' * T ^ 2) ^ 3 = σ' ^ 3 * T ^ 6 := by ring
  have hσ2 : 1 ≤ σ' ^ 2 := by nlinarith
  have h_step_36236 : σ' ≤ σ' ^ 3 := by
    have h := mul_le_mul_of_nonneg_left hσ2 h_step_41279
    have e : σ' * σ' ^ 2 = σ' ^ 3 := by ring
    linarith
  have aux_sym_2979 : σ' * T ^ 6 ≤ σ' ^ 3 * T ^ 6 := mul_le_mul_of_nonneg_right h_step_36236 (by positivity)
  have aux_sym_10464 : 100 * T ≤ T ^ 2 := by nlinarith
  have h_step_49059 : (100 : ℝ) ≤ T ^ 2 := by nlinarith
  have h_step_28859 : σ' * T ^ 4 * 100 ≤ σ' * T ^ 4 * T ^ 2 := mul_le_mul_of_nonneg_left h_step_49059 (by positivity)
  have h_step_54911 : σ' * T ^ 4 * T ^ 2 = σ' * T ^ 6 := by ring
  have h_step_34892 : 50 * (σ' * T ^ 4) ≤ (σ' * T ^ 2) ^ 3 / 2 := by linarith
  have h_step_16452 : (k : ℝ) * σ' ≤ T * σ' := mul_le_mul_of_nonneg_right hk h_step_41279
  have h_step_44299 : hi ≤ T * σ' / 4 := by linarith
  refine ⟨?_, ?_⟩
  · have hn2 : (n : ℝ) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ aux_sym_1930 hn 2
    have e1 : (n : ℝ) ^ 2 * ((k : ℝ) + 2) ≤ T ^ 2 * (T + 2) :=
      mul_le_mul hn2 (by linarith) (by positivity) (by positivity)
    have e2 : (n : ℝ) ^ 2 * ((k : ℝ) + 2) * hi ≤ T ^ 2 * (T + 2) * (T * σ' / 4) :=
      mul_le_mul e1 h_step_44299 h_step_5248 (by positivity)
    have aux_sym_7858 : σ' * T ^ 3 * 2 ≤ σ' * T ^ 3 * T :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have aux_sym_755 : σ' * T ^ 3 * T = σ' * T ^ 4 := by ring
    have aux_sym_6595 : T ^ 2 * (T + 2) * (T * σ' / 4) = (σ' * T ^ 3 * T + σ' * T ^ 3 * 2) / 4 := by ring
    have aux_sym_8197 : 16 * (n : ℝ) ^ 2 * (k + 2) * hi = 16 * ((n : ℝ) ^ 2 * ((k : ℝ) + 2) * hi) := by ring
    rw [aux_sym_8197]
    linarith
  · have hX1 : (σ' + hi) * δ₁ ≤ (σ' + hi) * 1 := mul_le_mul_of_nonneg_left hδ₁ (by linarith)
    have h_step_1663 : hi * T ≤ T * σ' / 4 * T := mul_le_mul_of_nonneg_right h_step_44299 aux_sym_4786
    have hX2 : σ' * T * 100 ≤ σ' * T * T := mul_le_mul_of_nonneg_left hT (by positivity)
    have h_step_31342 : σ' * 100 ≤ σ' * T := mul_le_mul_of_nonneg_left hT h_step_41279
    have h_step_30926 : aux_sym_924 ≤ 10 * σ' * T + 10 * (hi * T) := by nlinarith [h_step_2853]
    have hX : aux_sym_924 + η + (σ' + hi) * δ₁ ≤ 3 * (σ' * T ^ 2) := by nlinarith
    have hsq : √(n : ℝ) ≤ T := by
      have h1 : (n : ℝ) ≤ T ^ 2 := by nlinarith
      calc √(n : ℝ) ≤ √(T ^ 2) := Real.sqrt_le_sqrt h1
        _ = T := Real.sqrt_sq aux_sym_4786
    have hs0 : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg _
    have hc1 : 8 * √(n : ℝ) * ((k : ℝ) + 1) ≤ 8 * T * (2 * T) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    calc 8 * √(n : ℝ) * ((k + 1) * (aux_sym_924 + η + (σ' + hi) * δ₁))
        = (8 * √(n : ℝ) * ((k : ℝ) + 1)) * (aux_sym_924 + η + (σ' + hi) * δ₁) := by ring
      _ ≤ (8 * √(n : ℝ) * ((k : ℝ) + 1)) * (3 * (σ' * T ^ 2)) :=
          mul_le_mul_of_nonneg_left hX (by positivity)
      _ ≤ (8 * T * (2 * T)) * (3 * (σ' * T ^ 2)) :=
          mul_le_mul_of_nonneg_right hc1 (by positivity)
      _ = 48 * (σ' * T ^ 4) := by ring
      _ ≤ (σ' * T ^ 2) ^ 3 / 2 := by
        have h0 : 0 ≤ σ' * T ^ 4 := by positivity
        linarith
      _ ≤ p := hp

end aux_sym_10207.AuxNs124.AuxNs4038
