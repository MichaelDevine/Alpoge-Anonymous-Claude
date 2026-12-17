module

public import Proofs.General.LogNnrealLe3

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1625.AuxNs3163

open aux_sym_9833

private theorem le_of_log_lem_56 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k m : ℕ)
    (h : (k : ℝ) * Real.log a ≤ (m : ℝ) * Real.log b) : a ^ k ≤ b ^ m := by
  rw [← Real.exp_log (pow_pos ha k), ← Real.exp_log (pow_pos hb m), Real.log_pow, Real.log_pow]
  exact Real.exp_le_exp.mpr h

set_option maxHeartbeats 800000 in
theorem log_sqrt_le_lem_18 : ∀ c' : ℕ, ∃ h_step_15061 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ c : ℕ,
    ∀ {B x h_step_41925 Θ : ℝ} {sc : AuxStruct286} {h η : ℝ} {σ : Type} [Fintype σ] [Nonempty σ] {e N : ℕ} {f : σ → ℕ}
      {D o ε : ℝ} {W : σ → ℝ},
    1 ≤ x → AuxNs3481 ce c C₀ B x h_step_41925 Θ sc h η (Fintype.card σ) → 0 ≤ D → D ≤ h * Θ → 0 ≤ o →
    o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε → ε ≤ 1 / 2 → 3 * sc.n * Real.log sc.Y ≤ e * Real.log 2 →
    (e : ℝ) * Real.log 2 ≤ h_step_41925 → (∀ α, 5 * sc.n ≤ f α) → (∀ α, f α + 2 * sc.n ≤ e) → Θ ^ 25 ≤ N →
    (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → (∀ α, 0 ≤ W α ∧ W α ≤ sc.n) →
    h_step_41925 ≤ sc.T / 4 ∧ (5 * sc.n : ℝ) * Real.log 2 ≤ sc.T / 4 ∧ 100 ≤ (e : ℝ) * Real.log 2 ∧ sc.n * Real.log sc.Y ≤ e * Real.log 2 ∧
      Θ ^ 20 ≤ N ∧ (N : ℝ) ≤ sc.T ^ (1 / 10 : ℝ) ∧
      (∀ α, (5 : ℝ) ^ sc.n * sc.T ^ c' ≤ ((2 ^ f α : ℕ) : ℝ)) ∧
      (∀ α, ((2 ^ f α : ℕ) : ℝ) * (h * sc.T) ^ (2 * c') ≤ ((2 ^ e : ℕ) : ℝ)) ∧
      1 ≤ Θ ^ 3 * Real.sqrt N ∧ Θ ^ 3 * Real.sqrt N ≤ sc.T ∧ N * D + h ≤ h * sc.T ∧
      Real.sqrt N * o + 1 / sc.T ≤ (Θ ^ 10)⁻¹ ∧ ε + η ≤ 1 ∧
      2 * (Θ ^ 3 * Real.sqrt N) + Θ ^ 11 * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * Real.log sc.T ≤
        Θ ^ 13 * Real.sqrt N ∧
      (N * D + h) - N * ∑ α, h * W α *
          ((e : ℝ) * Real.log 2 - Real.log ((2 ^ f α : ℕ) : ℝ) - (2 * c' + 1) * Real.log (h * sc.T)) +
        ((Fintype.card σ * N : ℕ) : ℝ) * h *
          (20 * (ε + η) * sc.n * ((e : ℝ) * Real.log 2) ^ 2 + 10 / ((e : ℝ) * Real.log 2)) ≤
        N * (D - h * (∑ α, W α * ((e : ℝ) - f α)) * Real.log 2) +
          C * h * Fintype.card σ * N * (sc.n ^ 2 + ε * sc.n * (e * Real.log 2) ^ 2) ∧
      (Real.sqrt N * o + 1 / sc.T) + 2 / sc.T ≤ Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ)) ∧
      (ε + η) + Θ ^ 10 * sc.T ^ (-(1 / 4 : ℝ)) ≤ ε + 2 * η := by
  intro c'
  refine ⟨0, 2, 30, by norm_num, fun ce _ => ⟨4000 * (c' + 12), ?_⟩⟩
  intro B x h_step_41925 Θ sc h η σ _ _ e N f D o ε W hx s hD0 h_step_22431 h_step_6475 h_step_52891 hε0 aux_sym_3785 h_step_55190 h_step_38040 h_step_4616 hf2 h_step_48188 h_step_38920 hW
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : 0 < sc.T := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_16016 : (100 : ℝ) ≤ Θ := s.step.ge
  have h_step_23845 : 0 < Θ := by linarith
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_41210 : Θ ^ (4000 * (c' + 12)) ≤ sc.T := s.step.pow_le
  have h_step_23650 : (1 : ℝ) ≤ h := (one_le_pow₀ aux_sym_9572).trans s.aux_sym_4392.fld_2143
  have aux_sym_8602 : 0 < h := by linarith
  have h_step_19523 : sc.T ≤ h * sc.T := le_mul_of_one_le_left aux_sym_4786.le h_step_23650
  have aux_sym_9303 : 1 ≤ Real.log (h * sc.T) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (h * sc.T) :=
        Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have h_step_14704 : 0 ≤ Real.log (h * sc.T) := by linarith
  have h_step_2454 := s.log_fld_44
  push_cast at h_step_2454
  have h_step_51377 : (0 : ℝ) ≤ c' := Nat.cast_nonneg c'
  have h_step_28220 : (48000 : ℝ) ≤ sc.n := by
    linarith [mul_le_mul_of_nonneg_left aux_sym_9303 (by positivity : (0 : ℝ) ≤ 4000 * ((c' : ℝ) + 12))]
  have aux_sym_1930 : (0 : ℝ) ≤ sc.n := by linarith
  have hn1 : (1 : ℝ) ≤ sc.n := by linarith
  have aux_sym_10160 : (2 * (c' : ℝ) + 1) * Real.log (h * sc.T) ≤ sc.n := by
    linarith [mul_le_mul_of_nonneg_right (by linarith : 2 * (c' : ℝ) + 1 ≤ 4000 * ((c' : ℝ) + 12)) h_step_14704]
  have h_step_38759 : Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log aux_sym_4786 h_step_19523
  have h_step_8625 : Real.log sc.T ≤ Θ := h_step_38759.trans s.step.hT
  have h_step_31917 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have h_step_11388 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have h_step_25706 : 1 ≤ Real.log 4 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  obtain ⟨α₀⟩ := ‹Nonempty σ›
  have h_step_46724 : 2 * sc.n ≤ e := by have := hf2 α₀; omega
  have h_step_44138 : 2 * (sc.n : ℝ) ≤ e := by exact_mod_cast h_step_46724
  have hnl : 2 * (sc.n : ℝ) * Real.log 2 ≤ e * Real.log 2 :=
    mul_le_mul_of_nonneg_right h_step_44138 (by linarith)
  have h_step_8678 : 48000 * Real.log 2 ≤ (sc.n : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_right h_step_28220 (by linarith)
  have h_step_49224 : 100 ≤ (e : ℝ) * Real.log 2 := by linarith
  have h_step_5602 : h_step_41925 ≤ Θ := s.fld_583
  have h_step_25833 : 0 < η := s.fld_2681
  have hM1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have h_step_45788 : (Fintype.card σ : ℝ) ≤ Θ := s.step.names
  have hN1 : (1 : ℝ) ≤ N := (one_le_pow₀ h_step_36657).trans h_step_48188
  have aux_sym_6804 : (0 : ℝ) ≤ N := by linarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = sc.T ^ (1 / 4000 : ℝ) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; exact Real.rpow_pos_of_pos aux_sym_4786 _
  have h_step_33229 : ∀ k : ℕ, u ^ k = sc.T ^ ((k : ℝ) / 4000) := by
    intro k
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]
    congr 1; ring
  have h_step_73 : sc.T = u ^ 4000 := by rw [h_step_33229]; norm_num
  have hN2 : (N : ℝ) ≤ u ^ 2 := by
    have h2 : ((2 : ℕ) : ℝ) / 4000 = 1 / 2000 := by norm_num
    rw [h_step_33229, h2]; exact h_step_38920
  have h_step_25658 : Real.sqrt sc.T = u ^ 2000 := by
    rw [Real.sqrt_eq_rpow, h_step_33229]; congr 1; norm_num
  have h_step_32386 : Θ ^ (c' + 12) ≤ u := by
    have h1 : (Θ ^ (c' + 12)) ^ 4000 ≤ u ^ 4000 := by
      rw [← pow_mul, ← h_step_73, show (c' + 12) * 4000 = 4000 * (c' + 12) by ring]; exact h_step_41210
    exact le_of_pow_le_pow_left₀ (by norm_num) hu0.le h1
  have h_step_6458 : ∀ k : ℕ, k ≤ 12 → Θ ^ k ≤ u := fun k hk =>
    (pow_le_pow_right₀ h_step_36657 (by omega)).trans h_step_32386
  have h_step_30770 : Θ ≤ u := by simpa using h_step_6458 1 (by norm_num)
  have h_step_47965 : (100 : ℝ) ≤ u := h_step_16016.trans h_step_30770
  have hu1 : (1 : ℝ) ≤ u := by linarith
  have h_step_29596 : u ^ 2 ≤ sc.T := by rw [h_step_73]; exact pow_le_pow_right₀ hu1 (by norm_num)
  have hu2 : 100 * u ≤ u ^ 2 := by nlinarith
  have aux_sym_10642 : 0 < u⁻¹ := inv_pos.2 hu0
  have hv1 : u⁻¹ ≤ 1 / 100 := by
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 100) h_step_47965; linarith
  have hsN : Real.sqrt N ≤ u := by
    calc Real.sqrt N ≤ Real.sqrt (u ^ 2) := Real.sqrt_le_sqrt hN2
      _ = u := Real.sqrt_sq hu0.le
  have h_step_29068 : 1 ≤ Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hN1
  have hTi : 1 / sc.T = u⁻¹ ^ 4000 := by rw [h_step_73, one_div, inv_pow]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    linarith
  ·
    linarith
  · exact h_step_49224
  ·
    by_cases h0 : 0 ≤ (sc.n : ℝ) * Real.log sc.Y
    · linarith
    · push_neg at h0; linarith
  · exact (pow_le_pow_right₀ h_step_36657 (by norm_num)).trans h_step_48188
  · exact h_step_38920.trans (Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num))
  ·
    intro α
    have h_step_13241 : sc.T ^ c' ≤ (4 : ℝ) ^ sc.n := by
      refine le_of_log_lem_56 aux_sym_4786 (by norm_num) c' sc.n ?_
      linarith [mul_le_mul_of_nonneg_left h_step_38759 h_step_51377, mul_nonneg h_step_51377 h_step_14704,
        mul_le_mul_of_nonneg_left h_step_25706 aux_sym_1930]
    calc (5 : ℝ) ^ sc.n * sc.T ^ c' ≤ 5 ^ sc.n * 4 ^ sc.n :=
          mul_le_mul_of_nonneg_left h_step_13241 (by positivity)
      _ = 20 ^ sc.n := by rw [← mul_pow]; norm_num
      _ ≤ 32 ^ sc.n := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = 2 ^ (5 * sc.n) := by rw [pow_mul]; norm_num
      _ ≤ 2 ^ f α := pow_le_pow_right₀ (by norm_num) (h_step_4616 α)
      _ = ((2 ^ f α : ℕ) : ℝ) := by push_cast; ring
  ·
    intro α
    have h4 : (h * sc.T) ^ (2 * c') ≤ (4 : ℝ) ^ sc.n := by
      refine le_of_log_lem_56 (by positivity) (by norm_num) (2 * c') sc.n ?_
      push_cast
      linarith [mul_le_mul_of_nonneg_left h_step_25706 aux_sym_1930, mul_nonneg h_step_51377 h_step_14704]
    calc ((2 ^ f α : ℕ) : ℝ) * (h * sc.T) ^ (2 * c') ≤ 2 ^ f α * 4 ^ sc.n := by
          push_cast; exact mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 2 ^ (f α + 2 * sc.n) := by rw [pow_add, pow_mul]; norm_num
      _ ≤ 2 ^ e := pow_le_pow_right₀ (by norm_num) (hf2 α)
      _ = ((2 ^ e : ℕ) : ℝ) := by push_cast; ring
  · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h_step_36657) h_step_29068
  ·
    calc Θ ^ 3 * Real.sqrt N ≤ u * u :=
          mul_le_mul (h_step_6458 3 (by norm_num)) hsN (Real.sqrt_nonneg _) hu0.le
      _ = u ^ 2 := by ring
      _ ≤ sc.T := h_step_29596
  ·
    have h_step_32482 : D ≤ h * u := h_step_22431.trans (mul_le_mul_of_nonneg_left h_step_30770 aux_sym_8602.le)
    have h_step_22190 : (N : ℝ) * D ≤ u ^ 2 * (h * u) := mul_le_mul hN2 h_step_32482 hD0 (by positivity)
    have hu3 : (1 : ℝ) ≤ u ^ 3 := one_le_pow₀ hu1
    have h_step_14865 : u ^ 4 ≤ u ^ 4000 := pow_le_pow_right₀ hu1 (by norm_num)
    have h_step_5894 : u ^ 3 + 1 ≤ u ^ 4000 := by
      linarith [mul_le_mul_of_nonneg_right h_step_47965 (by positivity : (0 : ℝ) ≤ u ^ 3)]
    rw [h_step_73]
    linarith [mul_le_mul_of_nonneg_left h_step_5894 aux_sym_8602.le]
  ·
    have h_step_1649 : o ≤ u⁻¹ ^ 2000 := by
      rw [inv_pow, ← h_step_25658, Real.sqrt_eq_rpow, ← Real.rpow_neg aux_sym_4786.le]; exact h_step_52891
    have h_step_31954 : Real.sqrt N * o ≤ u * u⁻¹ ^ 2000 := mul_le_mul hsN h_step_1649 h_step_6475 hu0.le
    have hw : u * u⁻¹ ^ 2000 = u⁻¹ ^ 1999 := by
      rw [show u * u⁻¹ ^ 2000 = u⁻¹ ^ 1999 * (u * u⁻¹) by ring, mul_inv_cancel₀ hu0.ne', mul_one]
    have h_step_27300 : u⁻¹ ≤ (Θ ^ 10)⁻¹ := inv_anti₀ (pow_pos h_step_23845 10) (h_step_6458 10 (by norm_num))
    have p1 : u⁻¹ ^ 1999 ≤ u⁻¹ ^ 2 := pow_le_pow_of_le_one aux_sym_10642.le (by linarith) (by norm_num)
    have p2 : u⁻¹ ^ 4000 ≤ u⁻¹ ^ 2 := pow_le_pow_of_le_one aux_sym_10642.le (by linarith) (by norm_num)
    have aux_sym_838 : u⁻¹ ^ 2 ≤ u⁻¹ * (1 / 100) := by rw [sq]; exact mul_le_mul_of_nonneg_left hv1 aux_sym_10642.le
    rw [hTi]
    linarith
  · linarith [s.step.aux_sym_6187]
  ·
    have h_step_35520 : Real.sqrt (Fintype.card σ : ℝ) ≤ Θ / 10 := by
      have h1 : Real.sqrt (Fintype.card σ : ℝ) ≤ Real.sqrt Θ := Real.sqrt_le_sqrt h_step_45788
      have h2 := Real.mul_self_sqrt h_step_23845.le
      have h3 := Real.sqrt_nonneg Θ
      nlinarith [sq_nonneg (Real.sqrt Θ - 10)]
    have hcast : Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) =
        Real.sqrt (Fintype.card σ : ℝ) * Real.sqrt N := by
      push_cast; exact Real.sqrt_mul (Nat.cast_nonneg _) _
    rw [hcast]
    have hs0 : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
    have h_step_25689 : 0 ≤ Θ ^ 11 := by positivity
    have aux_sym_5336 : Θ ^ 11 * (Real.sqrt (Fintype.card σ : ℝ) * Real.sqrt N) * Real.log sc.T ≤
        Θ ^ 11 * (Θ / 10 * Real.sqrt N) * Θ := by
      apply mul_le_mul _ h_step_8625 h_step_31917 (by positivity)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_step_35520 hs0) h_step_25689
    have aux_sym_5555 : 100 * Θ ^ 3 ≤ Θ ^ 13 := by
      have : 100 ≤ Θ ^ 10 := h_step_16016.trans (le_self_pow₀ h_step_36657 (by norm_num))
      linarith [mul_le_mul_of_nonneg_left this (pow_pos h_step_23845 3).le, show Θ ^ 13 = Θ ^ 3 * Θ ^ 10 by ring]
    linarith [mul_le_mul_of_nonneg_right aux_sym_5555 hs0, mul_nonneg (pow_pos h_step_23845 13).le hs0]
  ·
    have h_step_34304 : ∀ α, Real.log ((2 ^ f α : ℕ) : ℝ) = f α * Real.log 2 := by
      intro α; push_cast; exact Real.log_pow _ _
    have h_step_12338 : ∀ α, h * (W α * ((e : ℝ) - f α)) * Real.log 2 -
        h * ((2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) * sc.n ≤
        h * W α * ((e : ℝ) * Real.log 2 - Real.log ((2 ^ f α : ℕ) : ℝ) -
          (2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) := by
      intro α
      rw [h_step_34304]
      have aux_sym_8526 : h * W α * ((e : ℝ) * Real.log 2 - f α * Real.log 2 -
          (2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) -
          (h * (W α * ((e : ℝ) - f α)) * Real.log 2 -
            h * ((2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) * sc.n) =
          h * ((2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) * (sc.n - W α) := by ring
      have hnn : 0 ≤ h * ((2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) * (sc.n - W α) :=
        mul_nonneg (mul_nonneg aux_sym_8602.le (mul_nonneg (by positivity) h_step_14704)) (sub_nonneg.2 (hW α).2)
      linarith
    have key : h * (∑ α, W α * ((e : ℝ) - f α)) * Real.log 2 -
        (Fintype.card σ : ℝ) * (h * ((2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) * sc.n) ≤
        ∑ α, h * W α * ((e : ℝ) * Real.log 2 - Real.log ((2 ^ f α : ℕ) : ℝ) -
          (2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) := by
      calc _ = ∑ α, (h * (W α * ((e : ℝ) - f α)) * Real.log 2 -
            h * ((2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) * sc.n) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              ← Finset.sum_mul, ← Finset.mul_sum]
        _ ≤ _ := Finset.sum_le_sum fun α _ => h_step_12338 α
    have hK := mul_le_mul_of_nonneg_left key aux_sym_6804
    have h_step_39063 : ((Fintype.card σ * N : ℕ) : ℝ) = (Fintype.card σ : ℝ) * N := by push_cast; ring
    rw [h_step_39063]
    have h_step_16366 : 0 < h_step_41925 := by linarith [s.fld_1884]
    have h_step_29774 : η ≤ (h_step_41925 ^ 2)⁻¹ := by
      have := s.fld_1681
      simp only [Nat.cast_ofNat] at this
      rwa [Real.rpow_neg h_step_16366.le, Real.rpow_two] at this
    have h_step_4308 : 0 ≤ (e : ℝ) * Real.log 2 := by linarith
    have h_step_33375 : ((e : ℝ) * Real.log 2) ^ 2 ≤ h_step_41925 ^ 2 := pow_le_pow_left₀ h_step_4308 h_step_38040 2
    have h_step_37309 : η * ((e : ℝ) * Real.log 2) ^ 2 ≤ 1 := by
      calc η * ((e : ℝ) * Real.log 2) ^ 2 ≤ (h_step_41925 ^ 2)⁻¹ * h_step_41925 ^ 2 :=
            mul_le_mul h_step_29774 h_step_33375 (sq_nonneg _) (inv_nonneg.2 (sq_nonneg _))
        _ = 1 := inv_mul_cancel₀ (pow_ne_zero 2 h_step_16366.ne')
    have h_step_7428 : 1 ≤ (sc.n : ℝ) * sc.n := one_le_mul_of_one_le_of_one_le hn1 hn1
    have hP0 : 0 ≤ (Fintype.card σ : ℝ) * N * h := mul_nonneg (mul_nonneg (by positivity) aux_sym_6804) aux_sym_8602.le
    have hA : (Fintype.card σ : ℝ) * N * h * ((2 * (c' : ℝ) + 1) * Real.log (h * sc.T) * sc.n) ≤
        (Fintype.card σ : ℝ) * N * h * (sc.n * sc.n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right aux_sym_10160 aux_sym_1930) hP0
    have hB : (Fintype.card σ : ℝ) * N * h * (η * ((e : ℝ) * Real.log 2) ^ 2 * sc.n) ≤
        (Fintype.card σ : ℝ) * N * h * (sc.n * sc.n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h_step_37309.trans hn1) aux_sym_1930) hP0
    have h_step_42554 : 10 / ((e : ℝ) * Real.log 2) ≤ sc.n * sc.n := by
      rw [div_le_iff₀ (by linarith)]
      linarith [mul_le_mul_of_nonneg_right h_step_7428 h_step_4308]
    have hC : (Fintype.card σ : ℝ) * N * h * (10 / ((e : ℝ) * Real.log 2)) ≤
        (Fintype.card σ : ℝ) * N * h * (sc.n * sc.n) := mul_le_mul_of_nonneg_left h_step_42554 hP0
    have hMN : 1 ≤ (Fintype.card σ : ℝ) * N * (sc.n * sc.n) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM1 hN1) h_step_7428
    have hD := mul_le_mul_of_nonneg_left hMN aux_sym_8602.le
    have hE : 0 ≤ (Fintype.card σ : ℝ) * N * h * (ε * sc.n * ((e : ℝ) * Real.log 2) ^ 2) :=
      mul_nonneg hP0 (mul_nonneg (mul_nonneg hε0 aux_sym_1930) (sq_nonneg _))
    linarith [hK, hA, hB, hC, hD, hE]
  ·
    have h_step_33508 : sc.T ^ (-(9 / 10 : ℝ)) = u⁻¹ ^ 3600 := by
      rw [Real.rpow_neg aux_sym_4786.le, inv_pow]; congr 1; rw [h_step_33229]; congr 1; norm_num
    have h_step_44630 : 2 / sc.T = 2 * u⁻¹ ^ 4000 := by rw [div_eq_mul_inv, h_step_73, inv_pow]
    have q : u⁻¹ ^ 4000 = u⁻¹ ^ 3600 * u⁻¹ ^ 400 := by rw [← pow_add]
    have aux_sym_1492 : u⁻¹ ^ 400 ≤ u⁻¹ := pow_le_of_le_one aux_sym_10642.le (by linarith) (by norm_num)
    have aux_sym_4257 := mul_le_mul_of_nonneg_left (aux_sym_1492.trans hv1) (pow_nonneg aux_sym_10642.le 3600)
    rw [hTi, h_step_44630, h_step_33508, q]
    linarith [pow_nonneg aux_sym_10642.le 3600]
  ·
    have h_step_42261 : sc.T ^ (-(1 / 4 : ℝ)) = u⁻¹ ^ 1000 := by
      rw [Real.rpow_neg aux_sym_4786.le, inv_pow]; congr 1; rw [h_step_33229]; congr 1; norm_num
    have h_step_16228 : Θ⁻¹ ≤ η := (inv_le_comm₀ h_step_25833 h_step_23845).1 s.step.eta
    have r1 : u⁻¹ ^ 1000 ≤ (Θ ^ 11)⁻¹ :=
      (pow_le_of_le_one aux_sym_10642.le (by linarith) (by norm_num)).trans
        (inv_anti₀ (pow_pos h_step_23845 11) (h_step_6458 11 (by norm_num)))
    have h_step_19138 : Θ ^ 10 * (Θ ^ 11)⁻¹ = Θ⁻¹ := by
      rw [show Θ ^ 11 = Θ ^ 10 * Θ by ring, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero 10 h_step_23845.ne'), one_mul]
    have r2 : Θ ^ 10 * sc.T ^ (-(1 / 4 : ℝ)) ≤ Θ⁻¹ := by
      rw [h_step_42261, ← h_step_19138]; exact mul_le_mul_of_nonneg_left r1 (by positivity)
    linarith

end aux_sym_10207.AuxNs200.AuxNs1625.AuxNs3163
