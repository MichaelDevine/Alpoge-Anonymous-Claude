module
public import Proofs.Measure.MeasureLogSqrt9
public import Proofs.Measure.MeasureExpLogEq4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs5455.AuxNs2853
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs4777 aux_sym_10207.AuxNs5455

theorem exp_le_lem_33 {η : ℝ} (hη : 0 < η) (h_step_50033 : η ≤ 100⁻¹) : Real.exp (logDef_54 η * η) ≤ 1.9 := by
  have h1 : (logDef_54 η : ℝ) * η ≤ Real.log 1.8 + η := by
    unfold logDef_54
    have h3 := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (Real.log 1.8 / η)) hη
    have h2 : Real.log 1.8 / η * η = Real.log 1.8 := div_mul_cancel₀ _ hη.ne'
    nlinarith
  have h3 : Real.exp (logDef_54 η * η) ≤ 1.8 * Real.exp η := by
    calc Real.exp (logDef_54 η * η) ≤ Real.exp (Real.log 1.8 + η) := Real.exp_le_exp.mpr h1
      _ = 1.8 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
  have he : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
  have hA := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-η)) (Real.exp_pos η).le
  have hB := mul_le_mul_of_nonneg_left h_step_50033 (Real.exp_pos η).le
  norm_num at hA hB h3 ⊢
  nlinarith

theorem aux_lem_27397 {ω : AuxNs26} {h T : ℝ} (h_step_23650 : 1 ≤ h) (h_step_5649 : 10 ^ 9 ≤ T) (h_step_17508 : T ^ 15 ≤ h)
    (hΛ : (h * T) ^ 420 ≤ ω.Λ) : AuxNs207.AuxStruct74 ((h * T) ^ 3) (T ^ 2) (T ^ 2)⁻¹ := by
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith
  have aux_sym_4786 : (0 : ℝ) < T := by linarith
  have h_step_36435 : T ≤ h * T := le_mul_of_one_le_left aux_sym_4786.le h_step_23650
  have h_step_17128 : (1 : ℝ) ≤ h * T := one_le_mul_of_one_le_of_one_le h_step_23650 aux_sym_9572
  have h_step_19816 : T ^ 16 ≤ h * T := by rw [pow_succ]; exact mul_le_mul_of_nonneg_right h_step_17508 aux_sym_4786.le
  have h_step_48478 : h * T ≤ (h * T) ^ 3 := le_self_pow₀ h_step_17128 (by norm_num)
  have aux_sym_10464 : T ≤ T ^ 2 := le_self_pow₀ aux_sym_9572 (by norm_num)
  have h_step_47845 : T ^ 2 ≤ T ^ 16 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
  exact
    { fld_1307 := by linarith
      fld_2679 := by  linarith
      fld_526 := by  linarith
      fld_780 := by
        calc (T ^    2) ^ 8 = T ^ 16 := by ring
          _ ≤ _ :=   by linarith
      fld_1423 := by rw [one_div]
      fld_2776 := inv_le_one_of_one_le₀ (by linarith)
      aux_sym_7314 := ⟨ω, by
        calc ((h *   T) ^ 3) ^ 140 = (h * T) ^ 420 := by ring
          _ ≤ _ :=   hΛ⟩ }

theorem aux_le_lem_3170 {Θ k ϖ : ℝ} {aux_sym_9065 c : ℕ} (hΘ : 2 ≤ Θ) (aux_sym_6142 : 0 ≤ k)
    (hk : k ≤ 2 * ((Θ ^ 4) ^ aux_sym_9065 * Θ ^ 20)) (h_step_47700 : 0 ≤ ϖ) (hϖ : ϖ ≤ Θ ^ (-((c : ℝ) / 10)))
    (hc : (8 * aux_sym_9065 + 21) * 10 ≤ c) : k * (Θ ^ 4) ^ aux_sym_9065 * ϖ ≤ 1 := by
  have h_step_23845 : (0 : ℝ) < Θ := by linarith
  have hA : k * (Θ ^ 4) ^ aux_sym_9065 ≤ Θ ^ (8 * aux_sym_9065 + 21) := by
    calc k * (Θ ^ 4) ^ aux_sym_9065 ≤ 2 * ((Θ ^ 4) ^ aux_sym_9065 * Θ ^ 20) * (Θ ^ 4) ^ aux_sym_9065 := by gcongr
      _ = 2 * Θ ^ (8 * aux_sym_9065 + 20) := by rw [← pow_mul]; ring
      _ ≤ Θ * Θ ^ (8 * aux_sym_9065 + 20) := by gcongr
      _ = Θ ^ (8 * aux_sym_9065 + 21) := by ring
  have hB : Θ ^ (8 * aux_sym_9065 + 21) * Θ ^ (-((c : ℝ) / 10)) ≤ 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add h_step_23845]
    apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
    have : ((8 * aux_sym_9065 + 21 : ℕ) : ℝ) * 10 ≤ c := by exact_mod_cast hc
    push_cast at this ⊢
    linarith
  calc k * (Θ ^ 4) ^ aux_sym_9065 * ϖ ≤ Θ ^ (8 * aux_sym_9065 + 21) * Θ ^ (-((c : ℝ) / 10)) :=
        mul_le_mul hA hϖ h_step_47700 (by positivity)
    _ ≤ 1 := hB

theorem log_le_lem_685 {Θ k : ℝ} {K : ℕ} (hΘ : 2 ≤ Θ) (hk : 0 < k) (h_step_54400 : 2 * k ≤ Θ ^ K)
    (hK : (K : ℝ) ≤ 3 * Θ) : Real.log (2 * k) ≤ Θ ^ 4 := by
  have h_step_23845 : (0 : ℝ) < Θ := by linarith
  have h_step_38994 : Real.log Θ ≤ Θ := by have := Real.log_le_sub_one_of_pos h_step_23845; linarith
  have h_step_28520 : 0 ≤ Real.log Θ := Real.log_nonneg (by linarith)
  have h_step_8675 : (3 : ℝ) ≤ Θ ^ 2 := by nlinarith
  calc Real.log (2 * k) ≤ Real.log (Θ ^ K) := Real.log_le_log (by linarith) h_step_54400
    _ = (K : ℝ) * Real.log Θ := Real.log_pow _ _
    _ ≤ (3 * Θ) * Θ := mul_le_mul hK h_step_38994 h_step_28520 (by positivity)
    _ ≤ Θ ^ 4 := by nlinarith [mul_le_mul_of_nonneg_left h_step_8675 (sq_nonneg Θ)]

theorem aux_lem_10787 {aux_sym_9065 c : ℕ} {Θ : ℝ} {sc : AuxStruct286} {h η : ℝ} {M : ℕ} (h_step_36657 : 1 ≤ Θ) (hc : 4 * aux_sym_9065 ≤ c)
    (hE : aux_sym_6649 c Θ sc h η M) : aux_sym_6649 aux_sym_9065 (Θ ^ 4) sc h η M := by
  have h_step_23845 : (0 : ℝ) < Θ := by linarith
  have h_step_26633 : Θ ≤ Θ ^ 4 := le_self_pow₀ h_step_36657 (by norm_num)
  have aux_sym_10280 := aux_sym_10207.aux_sym_5838.aux_sym_6649.mono (show aux_sym_9065 ≤ c by omega) hE
  have aux_sym_6929 := aux_sym_10207.aux_sym_5838.aux_sym_6649.mono hc hE
  exact { aux_sym_10280 with
    fld_1300 := by rw [← pow_mul]; exact aux_sym_6929.fld_1300
    fld_1681 := by
      have h := aux_sym_6929.fld_1681
      have hh : (Θ ^ 4) ^ (-(aux_sym_9065 : ℝ)) = Θ ^ (-((4 * aux_sym_9065 : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast Θ 4, ← Real.rpow_mul h_step_23845.le]; congr 1; push_cast; ring
      rw [hh]; exact h
    aux_sym_10458 := aux_sym_10280.aux_sym_10458.trans h_step_26633
    log_fld_49 := aux_sym_10280.log_fld_49.trans h_step_26633
    log_fld_55 := aux_sym_10280.log_fld_55.trans h_step_26633 }

theorem log_sqrt_of_list_lem (aux_sym_9065 aux_sym_2847 cS : ℕ) (c₁ : ℝ) (hc₁ : (4 * aux_sym_9065 + 20 : ℝ) ≤ c₁) (c : ℕ)
    (hc : 10 ^ 6 * (aux_sym_9065 + aux_sym_2847 + cS + ⌈c₁⌉₊ + 1) ≤ c) {Θ : ℝ} {w : AuxNs1686} {sc : AuxStruct286} {h η : ℝ}
    {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {f : Λ → ℤ → ℕ} {e e' : ℕ → ℕ} {G : ℕ}
    {E ρ o ε lo U δ zc : ℝ} {L : List ℕ}
    (hm : 1 ≤ m) (H : LogCardStruct3 (c : ℝ) c Θ w sc h η m f e e' G E ρ o ε lo U δ zc)
    (F : LogStruct4 aux_sym_9065 c Θ sc h η m (Fintype.card (Λ × Fin (m + 1)) : ℝ) e e' G L.sum L.length) :
    ExpLogSqrtStruct2 aux_sym_9065 (Θ ^ 4) w sc h η m f (aux_sym_2703 Θ) (aux_sym_9580 (aux_sym_3824 aux_sym_9065 Θ)) (aux_sym_3824 aux_sym_9065 Θ) (aux_sym_5761 sc G (aux_sym_3824 aux_sym_9065 Θ))
    (logSqrtDef_4 (aux_sym_5761 sc G (aux_sym_3824 aux_sym_9065 Θ))) (auxDef_2730 h Θ) (aux_decl_425 aux_sym_9065 h Θ) lo U zc ((Θ + 2) * Real.log 2 + 1) ((h * sc.T) ^ 3)
    (sc.T ^ 2) (sc.T ^ 2)⁻¹ ((e 0 : ℝ) - 1) (Θ + 2) (Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) / 4) (o + sc.T⁻¹ / 4)
    (Θ ^ (-c₁) / 4) := by
  have h_step_16016 : (100 : ℝ) ≤ Θ := by have := F.aux_sym_1209; norm_num at this; linarith
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_23845 : (0 : ℝ) < Θ := by linarith
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_23650 : (1 : ℝ) ≤ h := by simpa using F.T_pow 0 (Nat.zero_le _)
  have aux_sym_8602 : (0 : ℝ) < h := by linarith
  have aux_sym_7601 : Θ ≤ sc.T := by simpa using F.fld_748 1 (by omega)
  have h_step_26633 : Θ ≤ Θ ^ 4 := le_self_pow₀ h_step_36657 (by norm_num)
  have h_step_7507 : (4 : ℝ) ≤ Θ ^ 3 := le_trans (by linarith) (le_self_pow₀ h_step_36657 (by norm_num))
  have h_step_15889 : 4 * Θ ≤ Θ ^ 4 := by nlinarith only [h_step_7507, h_step_23845]
  have h_step_11765 : (8 : ℝ) ≤ Θ ^ 10 := le_trans (by linarith) (le_self_pow₀ h_step_36657 (by norm_num))
  have hcR : (10 ^ 6 : ℝ) ≤ c := by exact_mod_cast (by omega : 10 ^ 6 ≤ c)
  have h_step_31917 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have h_step_2986 : 1 ≤ Real.log sc.T := by
    have h1 := Real.exp_one_lt_d9
    norm_num at h1
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log sc.T := Real.log_le_log (Real.exp_pos 1) (by linarith)
  have h_step_29595 : (c : ℝ) ≤ 3 * Θ := by
    linarith only [F.log_fld_2, mul_le_mul_of_nonneg_left h_step_2986 (Nat.cast_nonneg (α := ℝ) c)]
  have aux_sym_7560 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; norm_num at this; linarith
  have h_step_42120 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_step_10556 : (Θ + 2) * Real.log 2 + 1 ≤ 4 * Θ := by
    linarith only [mul_le_mul_of_nonneg_left aux_sym_7560.le (by linarith : (0 : ℝ) ≤ Θ + 2), h_step_16016]
  have hM2 : (2 : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) := F.fld_987
  have h_step_51316 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    simpa using Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num : (1 / 1000 : ℝ) ≤ 1)
  have h_step_26114 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ sc.T := by
    have h1 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) * (4 * Θ) :=
      le_mul_of_one_le_right (by linarith) (by linarith)
    linarith only [h1, F.aux_sym_2731, h_step_51316]
  have aux_sym_9068 : (3 : ℝ) ≤ (aux_sym_3824 aux_sym_9065 Θ : ℝ) := by
    have h1 : (1 : ℝ) ≤ (Θ ^ 4) ^ aux_sym_9065 := one_le_pow₀ (one_le_pow₀ h_step_36657)
    have h2 : Θ ≤ Θ ^ 20 := le_self_pow₀ h_step_36657 (by norm_num)
    have h3 := mul_le_mul h1 h2 h_step_23845.le (by positivity)
    linarith only [h3, F.aux_sym_4204, h_step_16016]
  have h_step_35319 : (Θ ^ 4) ^ aux_sym_9065 * Θ ^ 20 = Θ ^ (4 * aux_sym_9065 + 20) := by rw [← pow_mul, ← pow_add]
  have aux_sym_969 : (aux_sym_3824 aux_sym_9065 Θ : ℝ) ≤ 2 * Θ ^ (4 * aux_sym_9065 + 20) := h_step_35319 ▸ F.aux_sym_5500
  have h_step_54400 : 2 * (aux_sym_3824 aux_sym_9065 Θ : ℝ) ≤ Θ ^ (4 * aux_sym_9065 + 21) := by
    calc 2 * (aux_sym_3824 aux_sym_9065 Θ : ℝ) ≤ 4 * Θ ^ (4 * aux_sym_9065 + 20) := by linarith
      _ ≤ Θ * Θ ^ (4 * aux_sym_9065 + 20) := by gcongr; linarith
      _ = Θ ^ (4 * aux_sym_9065 + 21) := by ring
  have h_step_33949 : (aux_sym_3824 aux_sym_9065 Θ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hK : Θ ^ (4 * aux_sym_9065 + 21) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      calc Θ ^ (4 * aux_sym_9065 + 21) = Θ ^ (((1000 * (4 * aux_sym_9065 + 21) : ℕ) : ℝ) * (1 / 1000 : ℝ)) := by
            rw [← Real.rpow_natCast]; congr 1; push_cast; ring
        _ = (Θ ^ (1000 * (4 * aux_sym_9065 + 21))) ^ (1 / 1000 : ℝ) := by
            rw [Real.rpow_mul h_step_23845.le, Real.rpow_natCast]
        _ ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) (F.fld_748 _ (by omega)) (by norm_num)
    linarith
  have h_step_14367 : sc.T ^ aux_sym_9065 ≤ (aux_decl_425 aux_sym_9065 h Θ : ℝ) := by
    calc sc.T ^ aux_sym_9065 = sc.T ^ (aux_sym_9065 + 1) / sc.T := by rw [pow_succ]; field_simp
      _ ≤ h / Θ ^ (4 * aux_sym_9065 + 10) :=
          div_le_div₀ aux_sym_8602.le (F.T_pow _ (by omega))      (by positivity) (F.fld_748 _ (by omega))
      _ ≤ _ := F.fld_360
  have hθ : (aux_sym_2703 Θ : ℝ) = (Θ ^ 10)⁻¹ := by
    rw [aux_sym_2703, Real.coe_toNNReal _ (by positivity), Real.rpow_neg h_step_23845.le,
      show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have aux_sym_10873 : (4 : ℝ) ≤ aux_sym_5761 sc G (aux_sym_3824 aux_sym_9065 Θ) := by
    have h1 : Θ ^ (1 : ℝ) ≤ Θ ^ ((c : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le h_step_36657 (by linarith)
    rw [Real.rpow_one] at h1
    linarith [F.aux_sym_1946]
  have h_step_50033 : η ≤ 100⁻¹ := by
    have h1 : Θ ^ (-(c : ℝ)) ≤ Θ ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h_step_36657 (by linarith)
    rw [Real.rpow_neg_one] at h1
    exact F.fld_1681.trans (h1.trans (inv_anti₀ (by norm_num) h_step_16016))
  have h_step_35520 : Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
    have hsq : ∀ x : ℝ, 1 ≤ x → Real.sqrt x ≤ x := fun x hx =>
      (Real.sqrt_le_sqrt (by nlinarith only [hx] : x ≤ x ^ 2)).trans_eq (Real.sqrt_sq (by linarith))
    exact hsq _ (by linarith)
  have aux_sym_10464 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ aux_sym_9572 (by norm_num)
  have h_step_51115 : Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ sc.T ^ 2 := by
    calc Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ)
        ≤ Θ ^ 3 * (Fintype.card (Λ × Fin (m + 1)) : ℝ) := mul_le_mul_of_nonneg_left h_step_35520 (by positivity)
      _ ≤ sc.T * sc.T := mul_le_mul (F.fld_748 3 (by omega)) h_step_26114 (by positivity) (by positivity)
      _ = sc.T ^ 2 := by ring
  have h_step_39864 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (mul_le_mul_of_nonneg_left h_step_10556 (by positivity)).trans F.aux_sym_2731
  have h_step_5161 := H.log_fld_40 0 (Nat.zero_le _)
  rw [Real.log_pow] at h_step_5161
  have hcc : (aux_sym_9065 : ℝ) + 1 ≤ c := by exact_mod_cast (by omega : aux_sym_9065 + 1 ≤ c)
  have hl : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) (by linarith)
  exact {
    ne := inferInstance
    env := by rw [Fintype.card_prod, Fintype.card_fin]; exact aux_lem_10787 h_step_36657 (by omega) H.env
    fld_360 := h_step_14367
    aux_sym_8401 := H.aux_sym_8401
    aux_sym_3054 := H.aux_sym_3054
    aux_sym_1246 := H.aux_sym_1246
    ratio := exp_le_lem_33 F.fld_2681 h_step_50033
    fld_2609 := by
      have h_step_34578 : h ≠ 0 := aux_sym_8602.ne'
      have h_step_29057 : Θ ≠ 0 := h_step_23845.ne'
      rw [hθ, auxDef_2730]; exact le_of_eq (by field_simp)
    aux_sym_1580 := by
      have h_step_21241 : (aux_sym_2703 Θ : ℝ) ≤ 1 / 8 := by rw [hθ, one_div]; exact inv_anti₀ (by norm_num) h_step_11765
      exact_mod_cast h_step_21241
    aux_sym_4204 := by exact_mod_cast aux_sym_9068
    aux_sym_5500 := h_step_33949
    inj := by
      intro a b hab
      apply Fin.ext
      simp only [aux_sym_9580, add_left_inj] at hab
      exact_mod_cast hab
    nodes := by
      intro v
      refine ⟨?_, ?_⟩
      · simp only [aux_sym_9580]; omega
      · simp only [aux_sym_9580]; push_cast
        exact_mod_cast (by have := v.isLt; omega : (v : ℕ) + 1 ≤ aux_sym_3824 aux_sym_9065 Θ)
    log_fld_39 := by
      have h1 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < aux_sym_3824 aux_sym_9065 Θ)
      have h2 := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num : (1 / 1000 : ℝ) ≤ 1 / 100)
      linarith
    aux_sym_2130 := NNReal.coe_pos.mp (lt_of_lt_of_le (by positivity) h_step_14367)
    aux_sym_2466 := by rw [F.t_eq]; field_simp
    aux_sym_6560 := by rw [auxDef_2730]; nlinarith only [h_step_11765, aux_sym_8602]
    aux_sym_3801 := by
      have h2 : (2 : ℝ) ≤ Θ ^ (4 * aux_sym_9065 + 10) := le_trans (by linarith) (le_self_pow₀ h_step_36657 (by omega))
      calc (aux_decl_425 aux_sym_9065 h Θ : ℝ) ≤ 2 * h / Θ ^ (4 * aux_sym_9065 + 10) := F.aux_sym_3801
        _ ≤ h := by rw [div_le_iff₀ (by positivity)]; nlinarith only [h2, aux_sym_8602]
    aux_sym_1946 := aux_sym_10873
    aux_sym_5265 := F.aux_sym_5265
    log_fld_52 := by
      rw [logSqrtDef_4, Real.sq_sqrt]
      exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))) (by linarith)
    fld_717 := F.fld_717
    fld_788 := aux_le_lem_3170 (by linarith) (Nat.cast_nonneg _) F.aux_sym_5500 F.fld_717 F.fld_902 (by omega)
    m_le_n := H.aux_sym_2600
    fld_1283 := H.fld_1283
    aux_sym_4154 := H.aux_sym_4154
    floor := by linarith only [h_step_5161, hl, mul_le_mul_of_nonneg_right hcc h_step_31917]
    log_fld_65 := by
      have h2 : (aux_sym_9065 : ℝ) * Real.log sc.T ≤ c * Real.log sc.T :=
        mul_le_mul_of_nonneg_right (by linarith) h_step_31917
      linarith only [H.floor, h2]
    ceil := by linarith
    fld_935 := by
      have : 0 ≤ (Θ + 2) * Real.log 2 := mul_nonneg (by linarith) h_step_42120.le
      linarith
    aux_sym_7790 := h_step_39864
    aux_sym_2600 := by
      have h_step_53201 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith only [F.aux_sym_4482, h_step_53201, h_step_26633]
    fld_1827 := by linarith
    log_fld_59 := log_le_lem_685 (by linarith) (by linarith) h_step_54400
      (le_trans (by exact_mod_cast (by omega : 4 * aux_sym_9065 + 21 ≤ c)) h_step_29595)
    rat := aux_lem_27397 h_step_23650 (by have := F.aux_sym_1209; linarith) (F.T_pow 15 (by omega))
      ((pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le h_step_23650 aux_sym_9572) (by omega)).trans H.env.fld_1990)
    fld_2335 := inv_anti₀ aux_sym_4786 aux_sym_10464
    fld_2274 := by linarith only [h_step_51115, sq_nonneg sc.T]
    fld_2817 := by
      have aux_sym_6163 : sc.T ^ 5 ≤ sc.G ^ 5 := pow_le_pow_left₀ aux_sym_4786.le sc.aux_sym_10381 5
      have h_step_24191 : sc.T ^ 2 ≤ sc.T ^ 5 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
      linarith only [aux_sym_6163, h_step_24191, h_step_51115, aux_sym_10464, h_step_49552]
    sqrt_card_fld := by
      have hs : 0 < Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) := Real.sqrt_pos.mpr (by linarith)
      rw [mul_div_right_comm, mul_div_assoc, div_self hs.ne', mul_one]
      have h3 := mul_le_mul_of_nonneg_right h_step_36657 (by positivity : (0 : ℝ) ≤ Θ ^ 3)
      linarith only [h3, h_step_7507]
    card_fld_9 := by linarith only [h_step_39864, h_step_51316, aux_sym_10464]
    log_fld_57 := by
      rw [Real.log_pow]; push_cast
      linarith only [H.env.aux_sym_10458, h_step_15889, h_step_23845]
    fld_247 := by
      have h_step_47183 : sc.T⁻¹ ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      have : 0 ≤ sc.T ^ (-(1 / 2 : ℝ)) := by positivity
      linarith only [h_step_47183, H.aux_sym_3641, this]
    fld_1340 := by
      have : Θ ^ (-c₁) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h_step_36657
        (by have : (0 : ℝ) ≤ aux_sym_9065 := Nat.cast_nonneg _; linarith)
      linarith
    lo_le := by linarith [H.lo_le]
    aux_sym_2393 := H.aux_sym_2393 }

theorem log_sqrt_of_list_lem_2 (aux_sym_9065 aux_sym_2847 cS : ℕ) (c₁ : ℝ) (hc₁ : (4 * aux_sym_9065 + 20 : ℝ) ≤ c₁) (c : ℕ)
    (hc : 10 ^ 6 * (aux_sym_9065 + aux_sym_2847 + cS + ⌈c₁⌉₊ + 1) ≤ c) {Θ : ℝ} {w : AuxNs1686} {sc : AuxStruct286} {h η : ℝ}
    {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {f : Λ → ℤ → ℕ} {e e' : ℕ → ℕ} {G : ℕ}
    {E ρ o ε lo U δ zc : ℝ} {L : List ℕ}
    (hm : 1 ≤ m) (H : LogCardStruct3 (c : ℝ) c Θ w sc h η m f e e' G E ρ o ε lo U δ zc)
    (F : LogStruct4 aux_sym_9065 c Θ sc h η m (Fintype.card (Λ × Fin (m + 1)) : ℝ) e e' G L.sum L.length) :
    LogCardStruct aux_sym_2847 w sc h η m f lo U zc ((Θ + 2) * Real.log 2 + 1) ((h * sc.T) ^ 3) (sc.T ^ 2)
    (sc.T ^ 2)⁻¹ ((e 0 : ℝ) - 1) (Θ + 2) (Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) / 4) := by
  have h_step_16016 : (100 : ℝ) ≤ Θ := by have := F.aux_sym_1209; norm_num at this; linarith
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_23650 : (1 : ℝ) ≤ h := by simpa using F.T_pow 0 (Nat.zero_le _)
  have aux_sym_7560 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; norm_num at this; linarith
  have h_step_42120 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_step_10556 : (Θ + 2) * Real.log 2 + 1 ≤ 4 * Θ := by
    linarith only [mul_le_mul_of_nonneg_left aux_sym_7560.le (by linarith : (0 : ℝ) ≤ Θ + 2), h_step_16016]
  have hM2 : (2 : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) := F.fld_987
  have h_step_51316 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    simpa using Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num : (1 / 1000 : ℝ) ≤ 1)
  have h_step_26114 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ sc.T := by
    have h1 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) * (4 * Θ) :=
      le_mul_of_one_le_right (by linarith) (by linarith)
    linarith only [h1, F.aux_sym_2731, h_step_51316]
  have h_step_35520 : Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
    have hsq : ∀ x : ℝ, 1 ≤ x → Real.sqrt x ≤ x := fun x hx =>
      (Real.sqrt_le_sqrt (by nlinarith only [hx] : x ≤ x ^ 2)).trans_eq (Real.sqrt_sq (by linarith))
    exact hsq _ (by linarith)
  have aux_sym_10464 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ aux_sym_9572 (by norm_num)
  have h_step_51115 : Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ sc.T ^ 2 := by
    calc Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ)
        ≤ Θ ^ 3 * (Fintype.card (Λ × Fin (m + 1)) : ℝ) := mul_le_mul_of_nonneg_left h_step_35520 (by positivity)
      _ ≤ sc.T * sc.T := mul_le_mul (F.fld_748 3 (by omega)) h_step_26114 (by positivity) (by positivity)
      _ = sc.T ^ 2 := by ring
  have h_step_39864 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (mul_le_mul_of_nonneg_left h_step_10556 (by positivity)).trans F.aux_sym_2731
  have h_step_5161 := H.log_fld_40 0 (Nat.zero_le _)
  rw [Real.log_pow] at h_step_5161
  exact {
    fld_2681 := F.fld_2681
    fld_312 := H.fld_1283.trans H.aux_sym_4154
    aux_sym_4154 := H.aux_sym_4154
    aux_sym_4140 := H.env.aux_sym_4140
    aux_sym_2272 := H.env.aux_sym_2272.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 (by omega)))
    aux_sym_8401 := H.aux_sym_8401
    aux_sym_3054 := H.aux_sym_3054
    aux_sym_1246 := H.aux_sym_1246
    floor := by
      have : 0 ≤ (c : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg aux_sym_9572)
      linarith only [h_step_5161, this, h_step_42120]
    ceil := by linarith
    fld_935 := by
      have : 0 ≤ (Θ + 2) * Real.log 2 := mul_nonneg (by linarith) h_step_42120.le
      linarith
    aux_sym_7790 := h_step_39864
    rat := aux_lem_27397 h_step_23650 (by have := F.aux_sym_1209; have := F.fld_748 1 (by omega); simp at this; linarith)
      (F.T_pow 15 (by omega))
      ((pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le h_step_23650 aux_sym_9572) (by omega)).trans H.env.fld_1990)
    fld_2274 := by linarith only [h_step_51115, sq_nonneg sc.T]
    card_fld_9 := by linarith only [h_step_39864, h_step_51316, aux_sym_10464]
    aux_sym_2393 := H.aux_sym_2393 }

theorem log_sqrt_of_finset_lem (aux_sym_9065 aux_sym_2847 cS : ℕ) (c₁ : ℝ) (hc₁ : (4 * aux_sym_9065 + 20 : ℝ) ≤ c₁) (c : ℕ)
    (hc : 10 ^ 6 * (aux_sym_9065 + aux_sym_2847 + cS + ⌈c₁⌉₊ + 1) ≤ c) {Θ : ℝ} {w : AuxNs1686} {sc : AuxStruct286} {h η : ℝ}
    {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {f : Λ → ℤ → ℕ} {e e' : ℕ → ℕ} {G : ℕ}
    {E ρ o ε lo U δ zc : ℝ} {L : List ℕ}
    (hm : 1 ≤ m) (H : LogCardStruct3 (c : ℝ) c Θ w sc h η m f e e' G E ρ o ε lo U δ zc)
    (hL : ∀ S ∈ L, 1 ≤ S ∧ S ≤ m) (hN : L.sum ≤ m * ∑ s ∈ Finset.range (m + 1), (e' s - e s))
    (F : LogStruct4 aux_sym_9065 c Θ sc h η m (Fintype.card (Λ × Fin (m + 1)) : ℝ) e e' G L.sum L.length) :
    (ExpLogSqrtStruct2 aux_sym_9065 (Θ ^ 4) w sc h η m f (aux_sym_2703 Θ) (aux_sym_9580 (aux_sym_3824 aux_sym_9065 Θ)) (aux_sym_3824 aux_sym_9065 Θ) (aux_sym_5761 sc G (aux_sym_3824 aux_sym_9065 Θ))
    (logSqrtDef_4 (aux_sym_5761 sc G (aux_sym_3824 aux_sym_9065 Θ))) (auxDef_2730 h Θ) (aux_decl_425 aux_sym_9065 h Θ) lo U zc ((Θ + 2) * Real.log 2 + 1) ((h * sc.T) ^ 3)
    (sc.T ^ 2) (sc.T ^ 2)⁻¹ ((e 0 : ℝ) - 1) (Θ + 2) (Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) / 4) (o + sc.T⁻¹ / 4)
    (Θ ^ (-c₁) / 4)) ∧
    (LogCardStruct aux_sym_2847 w sc h η m f lo U zc ((Θ + 2) * Real.log 2 + 1) ((h * sc.T) ^ 3) (sc.T ^ 2)
    (sc.T ^ 2)⁻¹ ((e 0 : ℝ) - 1) (Θ + 2) (Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) / 4)) :=
  ⟨log_sqrt_of_list_lem aux_sym_9065 aux_sym_2847 cS c₁ hc₁ c hc hm H F, log_sqrt_of_list_lem_2 aux_sym_9065 aux_sym_2847 cS c₁ hc₁ c hc hm H F⟩

end aux_sym_10207.AuxNs5455.AuxNs2853
