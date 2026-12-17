module

public import Proofs.General.AuxLeLemmas196
public import Proofs.General.LogLe53

@[expose] public section

open scoped NumberField

noncomputable section

namespace aux_sym_10207.AuxNs214.AuxNs2327

open aux_sym_10207 aux_sym_10207.AuxNs214 aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_sym_6661 (w₀ : AuxNs1686 L) (ϖ : 𝓞 L) {β₀ c₁ : ℝ} (hβ₀ : 0 < β₀) (h_step_10314 : β₀ ≤ 1 / 100) (hc₁ : 0 < c₁)
    (C : ℝ) {δ : ℝ} (hδ : 0 < δ) {A aQ c₀ : ℝ} (hA : 0 ≤ A) (hc₀ : 2 * A + |aQ| + 20 ≤ c₀) :
    ∃ x₂ : ℝ, ∀ x : ℝ, x₂ ≤ x → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) →
    ∀ N M : ℕ, 1 ≤ N → 1 ≤ M → ((N * n * M : ℕ) : ℝ) ≤ x ^ aQ →
    ∀ W : ℝ, ((N * n * M : ℕ) : ℝ) * (c₁ ^ 2 * n / (4 * β₀)) ≤ W → W ≤ ((N * n * M : ℕ) : ℝ) * n →
    ∀ h : ℝ, 1 ≤ h → (x ^ c₀) ^ 50 ≤ h → ∀ h_step_225 : ℝ, x ^ 2 ≤ h_step_225 →
    h_step_225 ≤ 2 * x ^ 2 + aux_decl_411 w₀ ϖ * n + Real.log x ^ 3 → ∀ ν : ℝ, 0 ≤ ν →
    ν ^ 2 ≤ 2000 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 4 → ∀ eL : ℝ, 0 ≤ eL → eL ≤ 1 →
      0 ≤ h * W * h_step_225 + ((N * n * M : ℕ) : ℝ) * h * n ^ 2 *
          (C * Real.log n + δ / (1000 * Fintype.card (L ≃ₐ[ℚ] L)) * Real.log x) ∧
      h * W * h_step_225 + ((N * n * M : ℕ) : ℝ) * h * n ^ 2 *
          (C * Real.log n + δ / (1000 * Fintype.card (L ≃ₐ[ℚ] L)) * Real.log x) ≤ h ^ 2 * x ^ (100 * c₀) ∧
      logDef_116 (Fintype.card (L ≃ₐ[ℚ] L)) n (aux_sym_2818 N n M)
          (h * W * h_step_225 + ((N * n * M : ℕ) : ℝ) * h * n ^ 2 *
            (C * Real.log n + δ / (1000 * Fintype.card (L ≃ₐ[ℚ] L)) * Real.log x))
          (x ^ c₀) h ν (intermediateFieldAlgHomDef_23 w₀ ϖ) eL + aux_sym_3966 A x * (x ^ c₀) ^ 46 ≤ h ^ 2 * x ^ (100 * c₀) ∧
      (2 : ℝ) ^ aux_sym_3966 A x / (64 * n) *
          (logDef_116 (Fintype.card (L ≃ₐ[ℚ] L)) n (aux_sym_2818 N n M)
            (h * W * h_step_225 + ((N * n * M : ℕ) : ℝ) * h * n ^ 2 *
              (C * Real.log n + δ / (1000 * Fintype.card (L ≃ₐ[ℚ] L)) * Real.log x))
            (x ^ c₀) h ν (intermediateFieldAlgHomDef_23 w₀ ϖ) eL + aux_sym_3966 A x * (x ^ c₀) ^ 46) ≤ h ^ 2 * x ^ (100 * c₀) := by
  classical
  set d : ℕ := Fintype.card (L ≃ₐ[ℚ] L) with h_step_42880
  have aux_sym_1538 : (1 : ℝ) ≤ d := by
    have : 0 < d := Fintype.card_pos
    exact_mod_cast this
  set aux_sym_2428 := intermediateFieldAlgHomDef_23 w₀ ϖ with h_step_10688
  set aux_sym_7829 := aux_decl_411 w₀ ϖ with h_step_50830
  have h_step_17102 : 0 ≤ aux_sym_7829 := by
    have : 0 ≤ Real.log (max (intermediateFieldAlgHomDef_12 w₀ ϖ) 4) :=
      Real.log_nonneg (le_trans (by norm_num) (le_max_right _ _))
    simp only [h_step_50830, aux_decl_411]
    linarith
  set aux_sym_10280 : ℝ := 3 + aux_sym_7829 + |C| + δ with aux_sym_4735
  set E2 : ℝ := 3000 * d * aux_sym_10280 + |aux_sym_2428| * (4000 * d + 50) + 2 * |aux_sym_2428| + 3 + (4 * A + 25) with aux_sym_2947
  set B : ℝ := |C| / (25 * c₁ ^ 2) with hB
  have h_step_4854 : 0 ≤ aux_sym_10280 := by positivity
  have h_step_39701 : aux_sym_10280 ≤ E2 := by
    have : aux_sym_10280 ≤ 3000 * d * aux_sym_10280 := le_mul_of_one_le_left h_step_4854 (by linarith)
    have := abs_nonneg aux_sym_2428
    have : 0 ≤ |aux_sym_2428| * (4000 * d + 50) := by positivity
    linarith
  have hB0 : 0 ≤ B := by positivity
  refine ⟨max (max 32 E2) ((B + 1) ^ 5), ?_⟩
  intro x hx n hn1 hnx N M hN hM hK W aux_sym_6200 aux_sym_4620 h h_step_23650 h_step_52184 h_step_225 h_step_22283 h_step_34006 ν h_step_12390 hν eL h_step_1559 h_step_26331
  have hx32 : 32 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have h_step_44776 : E2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxB : (B + 1) ^ 5 ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hK1 : (1 : ℝ) ≤ ((N * n * M : ℕ) : ℝ) := by
    have : 0 < N * n * M := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    exact_mod_cast this
  have h_step_19161 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have h_step_52257 : (n : ℝ) ≤ x ^ (9 / 10 : ℝ) := by
    have e : (0.9 : ℝ) = 9 / 10 := by norm_num
    rw [← e]
    exact hnx
  have h_step_40561 : (n : ℝ) ≤ x := by
    have := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (9 / 10 : ℝ) ≤ 1)
    rw [Real.rpow_one] at this
    linarith
  have hKP : ((N * n * M : ℕ) : ℝ) ≤ x ^ |aQ| :=
    le_trans hK (Real.rpow_le_rpow_of_exponent_le hx1 (le_abs_self aQ))
  have hP1 : 1 ≤ x ^ |aQ| := Real.one_le_rpow hx1 (abs_nonneg _)
  have h_step_29058 : x ^ |aQ| * x ^ 7 ≤ x ^ c₀ :=
    aux_le_lem_1200 hx1 (by linarith [abs_nonneg aQ])
  have hxS : x ≤ x ^ c₀ := by
    have := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [abs_nonneg aQ] : (1 : ℝ) ≤ c₀)
    rwa [Real.rpow_one] at this
  have hS1 : 1 ≤ x ^ c₀ := by linarith
  have aux_sym_8602 : 0 ≤ h := by linarith
  rw [aux_eq_lem_712 hx0.le]
  set S : ℝ := x ^ c₀ with h_step_38171
  set P : ℝ := x ^ |aQ| with h_step_45036
  set K : ℝ := ((N * n * M : ℕ) : ℝ) with h_step_23840
  have h_step_36411 : S ^ 50 ≤ h := h_step_52184
  set δ' : ℝ := δ / (1000 * d) with aux_sym_5513
  have aux_sym_6898 : 0 ≤ δ' := by positivity
  have h_step_49836 : δ' ≤ δ := div_le_self hδ.le (by linarith)
  have key : |C| * (n : ℝ) ^ 2 ≤ 25 * c₁ ^ 2 * x ^ 2 := by
    have h1 := aux_le_lem_6829 hx1 hB0 (by linarith) h_step_52257 hxB
    have hc : 0 < 25 * c₁ ^ 2 := by positivity
    have e : |C| = 25 * c₁ ^ 2 * B := by
      simp only [hB]
      field_simp
    rw [e, mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 hc.le
  have h_step_30850 : 0 ≤ W := by
    have : 0 ≤ K * (c₁ ^ 2 * n / (4 * β₀)) := by positivity
    linarith
  have h_step_49658 : 0 ≤ h_step_225 := le_trans (by positivity) h_step_22283
  have h_step_52406 := log_le_lem_190 (by linarith) aux_sym_8602 h_step_19161 hx1 hβ₀ h_step_10314 aux_sym_6200 h_step_22283 aux_sym_6898 key
  have h_step_52502 := log_le_lem_634 (C := C) (by linarith) hKP aux_sym_8602 h_step_19161 h_step_40561 h_step_30850 aux_sym_4620 h_step_49658 h_step_34006 h_step_17102 aux_sym_6898 h_step_49836
  obtain ⟨ha0, aux_sym_4153, h_step_25762⟩ := aux_le_lem_5243 hK1
  have hY := aux_le_lem_7260 (aux_sym_2428 := aux_sym_2428) (A := A) (eL := eL) aux_sym_1538 h_step_19161 h_step_40561 hx1 hxS h_step_29058 hP1 ha0 aux_sym_4153
    (le_trans h_step_25762 hKP) h_step_52406 h_step_52502 h_step_4854 h_step_23650 h_step_12390 hν h_step_1559 h_step_26331 hA h_step_44776
  have hfin : h * S ^ 50 ≤ h ^ 2 * S ^ 100 := by
    have l1 : h * S ^ 50 ≤ h * S ^ 150 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hS1 (by norm_num)) aux_sym_8602
    have e : h * S ^ 150 = (h * S ^ 100) * S ^ 50 := by ring
    have aux_sym_1247 : (h * S ^ 100) * S ^ 50 ≤ (h * S ^ 100) * h := mul_le_mul_of_nonneg_left h_step_36411 (by positivity)
    have e2 : (h * S ^ 100) * h = h ^ 2 * S ^ 100 := by ring
    linarith
  have h_step_51076 : h * S ^ 48 ≤ h * S ^ 50 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hS1 (by norm_num)) aux_sym_8602
  refine ⟨h_step_52406, ?_, by linarith, ?_⟩
  · have l1 : h * (P * x ^ 4) * aux_sym_10280 ≤ h * S * S := by
      have h_step_17157 : P * x ^ 4 ≤ S :=
        le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 (by norm_num)) (by linarith)) h_step_29058
      exact mul_le_mul (mul_le_mul_of_nonneg_left h_step_17157 aux_sym_8602) (le_trans h_step_39701 (le_trans h_step_44776 hxS)) h_step_4854
        (by positivity)
    have aux_sym_1247 : h * S * S ≤ h * S ^ 50 := by
      have e : h * S * S = h * S ^ 2 := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hS1 (by norm_num)) aux_sym_8602
    linarith
  · set Y := logDef_116 d n (aux_sym_2818 N n M) (h * W * h_step_225 + K * h * n ^ 2 * (C * Real.log n + δ' * Real.log x))
      S h ν aux_sym_2428 eL + aux_sym_3966 A x * S ^ 46 with h_step_47949
    have aux_sym_1305 : 0 ≤ (2 : ℝ) ^ aux_sym_3966 A x / (64 * n) := by positivity
    have f1 : (2 : ℝ) ^ aux_sym_3966 A x / (64 * n) ≤ S ^ 2 :=
      aux_le_lem_4385 hA hx1 (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [abs_nonneg aQ]))
        (by linarith) h_step_19161
    rcases le_total Y 0 with h_step_33655 | h_step_33655
    · have l1 : (2 : ℝ) ^ aux_sym_3966 A x / (64 * n) * Y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos aux_sym_1305 h_step_33655
      have aux_sym_1247 : 0 ≤ h ^ 2 * S ^ 100 := by positivity
      linarith
    · have l1 : (2 : ℝ) ^ aux_sym_3966 A x / (64 * n) * Y ≤ S ^ 2 * (h * S ^ 48) :=
        mul_le_mul f1 hY h_step_33655 (by positivity)
      have e : S ^ 2 * (h * S ^ 48) = h * S ^ 50 := by ring
      linarith

end aux_sym_10207.AuxNs214.AuxNs2327
