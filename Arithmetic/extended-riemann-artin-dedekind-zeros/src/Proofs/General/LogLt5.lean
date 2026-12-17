module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs124.LogNs6

theorem lt_of_log_lem_5 {o T G σ' k aux_sym_5734 NF S K Λ h_step_46820 aux_decl_977 aux_sym_3413 sh : ℝ} (c₁ c : ℕ)
    (hT : 100 ≤ T) (h_step_41943 : T ≤ G) (hσ : 1 ≤ σ') (aux_sym_6142 : 0 ≤ k) (h_step_33949 : k ≤ T) (ho : o = (T ^ (c₁ + 10))⁻¹)
    (h_step_47087 : 0 ≤ aux_sym_5734) (h_step_10213 : aux_sym_5734 ≤ T * G ^ 7) (h_step_42400 : 0 ≤ NF) (hNF : NF ≤ k * (σ' * T + σ' + 4))
    (hS : S = aux_sym_5734 + NF + G ^ 4 + 2) (hK : K = o ^ 2 / (8 * S + 4 * aux_sym_5734 + 1))
    (h_step_50579 : 0 ≤ h_step_46820) (h_step_49687 : h_step_46820 ≤ k * (σ' * G ^ 20))
    (h_step_10121 : aux_decl_977 = 2 * aux_sym_5734 * (h_step_46820 + 2000 * aux_sym_5734 ^ 2 * (T ^ 2 + Real.log (2 * aux_sym_5734))))
    (hfH : aux_sym_3413 = h_step_46820 + aux_sym_5734 ^ 2 * T ^ 2 + 2000 * aux_sym_5734 ^ 2 * (T ^ 2 + Real.log (2 * aux_sym_5734)))
    (hc : 3 * c₁ + 100 ≤ c) (hΛ : (σ' * G * T) ^ c ≤ Λ)
    (h_step_45126 : sh ≤ (T ^ (c₁ + 10))⁻¹ + (T + 1) ^ 2 * (1 + T) / Λ) :
    sh + aux_decl_977 / (K * Λ) + (aux_sym_3413 + G ^ 20 + 2000 * S * (2 * S / o)) / (K * Λ) < 1 := by
  have aux_sym_4786 : 0 < T := by linarith
  have h_step_41509 : 0 < G := by linarith
  have aux_sym_4939 : 1 ≤ G := by linarith
  have h_step_41279 : 0 < σ' := by linarith
  set P : ℝ := T ^ (c₁ + 10) with h_step_27095
  have h_step_13802 : T ≤ P := le_self_pow₀ (by linarith) (by omega)
  have hP0 : 0 < P := by linarith
  have h_step_51441 : ∀ a b : ℕ, a ≤ b → G ^ a ≤ G ^ b := fun a b h => pow_le_pow_right₀ aux_sym_4939 h
  have h_step_51548 : ∀ a : ℕ, 0 < G ^ a := fun a => pow_pos h_step_41509 a
  have h_step_9794 : ∀ a : ℕ, G ^ a ≤ σ' * G ^ a := fun a => le_mul_of_one_le_left (h_step_51548 a).le hσ
  have h_step_515 : k ≤ G := h_step_33949.trans h_step_41943
  have aux_sym_1374 : 1 ≤ G ^ 8 := one_le_pow₀ aux_sym_4939
  have h_step_5843 : aux_sym_5734 ≤ G ^ 8 := by
    calc aux_sym_5734 ≤ T * G ^ 7 := h_step_10213
      _ ≤ G * G ^ 7 := mul_le_mul_of_nonneg_right h_step_41943 (h_step_51548 7).le
      _ = G ^ 8 := by ring
  have h_step_40177 : NF ≤ 6 * σ' * G ^ 2 := by
    have a1 : σ' * T ≤ σ' * G := mul_le_mul_of_nonneg_left h_step_41943 h_step_41279.le
    have a2 : σ' ≤ σ' * G := le_mul_of_one_le_right h_step_41279.le aux_sym_4939
    have a3 : 1 ≤ σ' * G := one_le_mul_of_one_le_of_one_le hσ aux_sym_4939
    have aux_sym_7472 : σ' * T + σ' + 4 ≤ 6 * σ' * G := by linarith
    calc NF ≤ k * (σ' * T + σ' + 4) := hNF
      _ ≤ G * (6 * σ' * G) := mul_le_mul h_step_515 aux_sym_7472 (by positivity) h_step_41509.le
      _ = 6 * σ' * G ^ 2 := by ring
  have aux_sym_5782 : S ≤ 10 * σ' * G ^ 8 := by
    have h1 := h_step_51441 2 8 (by norm_num)
    have h2 := h_step_51441 4 8 (by norm_num)
    have h4 : σ' * G ^ 2 ≤ σ' * G ^ 8 := mul_le_mul_of_nonneg_left h1 h_step_41279.le
    have h5 := h_step_9794 8
    rw [hS]
    linarith
  have hS2 : 2 ≤ S := by
    have := (h_step_51548 4).le
    rw [hS]
    linarith
  set den : ℝ := 8 * S + 4 * aux_sym_5734 + 1 with h_step_37460
  have h_step_31994 : 0 < den := by linarith
  have hden : den ≤ 85 * σ' * G ^ 8 := by
    have h5 := h_step_9794 8
    linarith
  have h_step_35914 : h_step_46820 ≤ σ' * G ^ 21 := by
    calc h_step_46820 ≤ k * (σ' * G ^ 20) := h_step_49687
      _ ≤ G * (σ' * G ^ 20) := mul_le_mul_of_nonneg_right h_step_515 (by positivity)
      _ = σ' * G ^ 21 := by ring
  have aux_sym_5417 : Real.log (2 * aux_sym_5734) ≤ 2 * G ^ 8 := (Real.log_le_self (by positivity)).trans (by linarith)
  have aux_sym_10464 : T ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ aux_sym_4786.le h_step_41943 2
  have hL : T ^ 2 + Real.log (2 * aux_sym_5734) ≤ 3 * G ^ 8 := by
    have := h_step_51441 2 8 (by norm_num)
    linarith
  have h_step_2260 : aux_sym_5734 ^ 2 ≤ G ^ 16 := by
    calc aux_sym_5734 ^ 2 ≤ (G ^ 8) ^ 2 := pow_le_pow_left₀ h_step_47087 h_step_5843 2
      _ = G ^ 16 := by ring
  have hW : 2000 * aux_sym_5734 ^ 2 * (T ^ 2 + Real.log (2 * aux_sym_5734)) ≤ 6000 * G ^ 24 := by
    calc 2000 * aux_sym_5734 ^ 2 * (T ^ 2 + Real.log (2 * aux_sym_5734)) ≤ 2000 * aux_sym_5734 ^ 2 * (3 * G ^ 8) :=
          mul_le_mul_of_nonneg_left hL (by positivity)
      _ ≤ 2000 * G ^ 16 * (3 * G ^ 8) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_step_2260 (by norm_num)) (by positivity)
      _ = 6000 * G ^ 24 := by ring
  have h_step_54616 : σ' * G ^ 21 ≤ σ' * G ^ 24 := mul_le_mul_of_nonneg_left (h_step_51441 21 24 (by norm_num)) h_step_41279.le
  have h_step_43846 := h_step_9794 24
  have h_step_42633 : aux_decl_977 ≤ 12002 * σ' * G ^ 32 := by
    rw [h_step_10121]
    have hY : h_step_46820 + 2000 * aux_sym_5734 ^ 2 * (T ^ 2 + Real.log (2 * aux_sym_5734)) ≤ 6001 * σ' * G ^ 24 := by linarith
    calc 2 * aux_sym_5734 * (h_step_46820 + 2000 * aux_sym_5734 ^ 2 * (T ^ 2 + Real.log (2 * aux_sym_5734))) ≤ 2 * aux_sym_5734 * (6001 * σ' * G ^ 24) :=
          mul_le_mul_of_nonneg_left hY (by positivity)
      _ ≤ 2 * G ^ 8 * (6001 * σ' * G ^ 24) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 12002 * σ' * G ^ 32 := by ring
  have h_step_21952 : aux_sym_3413 ≤ 6002 * σ' * G ^ 24 := by
    rw [hfH]
    have h1 : aux_sym_5734 ^ 2 * T ^ 2 ≤ G ^ 16 * G ^ 2 := mul_le_mul h_step_2260 aux_sym_10464 (by positivity) (by positivity)
    have h2 : G ^ 16 * G ^ 2 ≤ σ' * G ^ 24 := by
      calc G ^ 16 * G ^ 2 = G ^ 18 := by ring
        _ ≤ G ^ 24 := h_step_51441 18 24 (by norm_num)
        _ ≤ σ' * G ^ 24 := h_step_43846
    linarith
  have h_step_53135 : 2000 * S * (2 * S / o) = 4000 * S ^ 2 * P := by
    rw [ho, div_inv_eq_mul]; ring
  have h_step_1531 : S ^ 2 ≤ 100 * σ' ^ 2 * G ^ 16 := by
    calc S ^ 2 ≤ (10 * σ' * G ^ 8) ^ 2 := pow_le_pow_left₀ (by linarith) aux_sym_5782 2
      _ = 100 * σ' ^ 2 * G ^ 16 := by ring
  have h_step_3541 : 4000 * S ^ 2 * P ≤ 400000 * (σ' ^ 2 * G ^ 16 * P) := by
    have : 4000 * S ^ 2 ≤ 400000 * (σ' ^ 2 * G ^ 16) := by linarith
    calc 4000 * S ^ 2 * P ≤ 400000 * (σ' ^ 2 * G ^ 16) * P := mul_le_mul_of_nonneg_right this hP0.le
      _ = 400000 * (σ' ^ 2 * G ^ 16 * P) := by ring
  set Z : ℝ := σ' ^ 2 * G ^ 32 * P with h_step_35724
  have h_step_1054 : 0 ≤ Z := by positivity
  have h_step_26281 : σ' ≤ σ' ^ 2 := by nlinarith
  have aux_sym_7014 : σ' * G ^ 32 ≤ Z := by
    calc σ' * G ^ 32 ≤ σ' ^ 2 * G ^ 32 := mul_le_mul_of_nonneg_right h_step_26281 (h_step_51548 32).le
      _ ≤ σ' ^ 2 * G ^ 32 * P := le_mul_of_one_le_right (by positivity) (by linarith)
  have aux_sym_619 : σ' * G ^ 24 ≤ σ' * G ^ 32 := mul_le_mul_of_nonneg_left (h_step_51441 24 32 (by norm_num)) h_step_41279.le
  have aux_sym_2634 : G ^ 20 ≤ σ' * G ^ 32 := (h_step_51441 20 32 (by norm_num)).trans (h_step_9794 32)
  have aux_sym_6603 : σ' ^ 2 * G ^ 16 * P ≤ Z :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h_step_51441 16 32 (by norm_num)) (by positivity)) hP0.le
  have h_step_46287 : aux_decl_977 + (aux_sym_3413 + G ^ 20 + 2000 * S * (2 * S / o)) ≤ 500000 * Z := by
    rw [h_step_53135]
    linarith
  have h_step_10355 : 10 ^ 12 * (σ' ^ 3 * G ^ 40 * P ^ 3) ≤ Λ := by
    have hb1 : 1 ≤ σ' * G * T :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hσ aux_sym_4939) (by linarith)
    have h1 : (σ' * G * T) ^ (3 * c₁ + 100) ≤ Λ := le_trans (pow_le_pow_right₀ hb1 hc) hΛ
    rw [mul_pow, mul_pow] at h1
    have e1 : σ' ^ 3 ≤ σ' ^ (3 * c₁ + 100) := pow_le_pow_right₀ hσ (by omega)
    have e2 : G ^ 40 ≤ G ^ (3 * c₁ + 100) := h_step_51441 _ _ (by omega)
    have aux_sym_7858 : 10 ^ 12 * P ^ 3 ≤ T ^ (3 * c₁ + 100) := by
      have e : T ^ (3 * c₁ + 100) = T ^ 70 * P ^ 3 := by
        rw [h_step_27095, ← pow_mul, ← pow_add]
        congr 1
        ring
      rw [e]
      have h_step_48093 : (10 : ℝ) ^ 12 ≤ T ^ 70 :=
        calc (10 : ℝ) ^ 12 ≤ 100 ^ 70 := by norm_num
          _ ≤ T ^ 70 := pow_le_pow_left₀ (by norm_num) hT 70
      exact mul_le_mul_of_nonneg_right h_step_48093 (by positivity)
    calc 10 ^ 12 * (σ' ^ 3 * G ^ 40 * P ^ 3) = σ' ^ 3 * G ^ 40 * (10 ^ 12 * P ^ 3) := by ring
      _ ≤ σ' ^ (3 * c₁ + 100) * G ^ (3 * c₁ + 100) * T ^ (3 * c₁ + 100) :=
          mul_le_mul (mul_le_mul e1 e2 (by positivity) (by positivity)) aux_sym_7858 (by positivity) (by positivity)
      _ ≤ Λ := h1
  have h_step_54353 : 0 ≤ σ' ^ 3 * G ^ 40 * P ^ 3 := by positivity
  have h_step_24673 : 0 < Λ := lt_of_lt_of_le (by positivity) h_step_10355
  have aux_sym_6778 : aux_decl_977 / (K * Λ) + (aux_sym_3413 + G ^ 20 + 2000 * S * (2 * S / o)) / (K * Λ) ≤ 1 / 100 := by
    rw [← add_div]
    have h_step_416 : K * Λ = Λ / (den * P ^ 2) := by
      rw [hK, ho]
      field_simp
    rw [h_step_416, div_div_eq_mul_div, div_le_iff₀ h_step_24673]
    calc (aux_decl_977 + (aux_sym_3413 + G ^ 20 + 2000 * S * (2 * S / o))) * (den * P ^ 2)
        ≤ (500000 * Z) * (den * P ^ 2) := mul_le_mul_of_nonneg_right h_step_46287 (by positivity)
      _ ≤ (500000 * Z) * (85 * σ' * G ^ 8 * P ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hden (by positivity)) (by positivity)
      _ = 42500000 * (σ' ^ 3 * G ^ 40 * P ^ 3) := by rw [h_step_35724]; ring
      _ ≤ 1 / 100 * Λ := by linarith
  have h_step_46906 : sh ≤ 1 / 50 := by
    have h1 : P⁻¹ ≤ 1 / 100 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h2 : (T + 1) ^ 2 * (1 + T) / Λ ≤ 1 / 100 := by
      rw [div_le_iff₀ h_step_24673]
      have h3 : (T + 1) ^ 2 * (1 + T) ≤ 8 * T ^ 3 := by
        have h4 : (T + 1) ^ 3 ≤ (2 * T) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
        calc (T + 1) ^ 2 * (1 + T) = (T + 1) ^ 3 := by ring
          _ ≤ (2 * T) ^ 3 := h4
          _ = 8 * T ^ 3 := by ring
      have h5 : T ^ 3 ≤ σ' ^ 3 * G ^ 40 * P ^ 3 := by
        calc T ^ 3 ≤ P ^ 3 := pow_le_pow_left₀ aux_sym_4786.le h_step_13802 3
          _ ≤ σ' ^ 3 * G ^ 40 * P ^ 3 :=
            le_mul_of_one_le_left (by positivity)
              (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hσ) (one_le_pow₀ aux_sym_4939))
      linarith
    linarith
  linarith

end aux_sym_10207.AuxNs124.LogNs6
