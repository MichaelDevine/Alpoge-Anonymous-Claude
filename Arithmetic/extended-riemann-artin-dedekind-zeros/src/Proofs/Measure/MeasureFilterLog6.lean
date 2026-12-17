module

public import Proofs.Measure.MeasureZmodFilter11
public import Proofs.Measure.MeasureFilterDistLe30

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_86.AuxNs4733

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_86

variable {w : aux_sym_9833.AuxNs1686}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

theorem of_log_nnreal_lem_15 {sc : AuxStruct286} (aux_sym_9897 : aux_sym_7357.auxDef_12108 sc) (v : AuxNs269) (aux_sym_6589 : ∀ u : ℤ, v = some u → |u| ≤ 2)
    (c ρ₀ : ℝ≥0) (hc : (c : ℝ) + r + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.AuxNs3805 sc (Q α) (g α)) (hQ : ∀ α β, 3 ^ r * (r + 1) * (Q' β : ℝ) * sc.T ^ 10 ≤ Q α)
    (hQ' : ∀ α, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' α) (aux_sym_5417 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    AuxNs207.AuxNs243 (AuxStruct302.smul c (aux_sym_201 Q' v ρ₀ (zmodNnrealDef_29 ρ₀ J))) (sc.G ^ 4) (sc.G ^ 20) (1 / sc.T) := by
  have h_step_31198 := aux_sym_9897
  obtain ⟨h_step_962, -, -⟩ := h_step_31198
  set k : ℝ := sc.T ^ (1 / 1000 : ℝ) with hk
  set G : ℝ := sc.G with h_step_15761
  set N : ℕ := Fintype.card (Φ × Fin (r + 1)) with h_step_50861
  have aux_sym_4786 : 0 < sc.T := lt_of_lt_of_le (by norm_num) sc.aux_sym_5686
  have aux_sym_6142 : 0 ≤ k := Real.rpow_nonneg aux_sym_4786.le _
  have h_step_35489 : sc.T = k ^ 1000 := by
    rw [hk, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]; norm_num
  have h_step_49552 : sc.T ^ (1 / 100 : ℝ) = k ^ 10 := by
    rw [hk, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]; norm_num
  have h_step_45680 : (10 : ℝ) ^ 5 ≤ k := by
    have h := Real.rpow_le_rpow (by positivity) h_step_962 (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    have h2 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) = 10 ^ 5 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h2] at h; exact h
  clear h_step_962
  have aux_sym_6640 : 1 ≤ k := le_trans (by norm_num) h_step_45680
  have h_step_41943 : sc.T ≤ G := sc.aux_sym_10381
  have h_step_6115 : k ^ 20 ≤ sc.T := by rw [h_step_35489]; exact pow_le_pow_right₀ aux_sym_6640 (by norm_num)
  have h_step_16314 : k ^ 20 ≤ G := h_step_6115.trans h_step_41943
  have h_step_50364 : k ^ 10 ≤ G := (pow_le_pow_right₀ aux_sym_6640 (by norm_num)).trans h_step_16314
  have h_step_515 : k ≤ G := (le_self_pow₀ aux_sym_6640 (by norm_num)).trans h_step_16314
  have aux_sym_4939 : 1 ≤ G := aux_sym_6640.trans h_step_515
  have h_step_41509 : 0 < G := by linarith
  have h_step_26694 : (10 : ℝ) ^ 100 ≤ G := by
    have := pow_le_pow_left₀ (by norm_num) h_step_45680 20
    rw [← pow_mul] at this
    exact this.trans h_step_16314
  have aux_sym_7803 : G ≤ G ^ 2 := le_self_pow₀ aux_sym_4939 (by norm_num)
  have hc0 : (0 : ℝ) ≤ c := c.2
  have h_step_22640 : (0 : ℝ) ≤ ρ₀ := ρ₀.2
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have h_step_54076 : (c : ℝ) ≤ k := by linarith
  have hrk : (r : ℝ) + ρ₀ ≤ k := by linarith
  have hY := aux_sym_10207.MeasureFilterNs21.of_nnreal_card_lem_3 aux_sym_9897 ρ₀ hrk J hnm
  rw [h_step_49552] at hY
  obtain ⟨ω, hω⟩ := aux_sym_10207.MeasureFilterNs21.aux_le_lem_9213 ((G ^ 18) ^ 140)
  have h_step_10213 : AuxStruct74 (G ^ 18) (G ^ 2) (1 / G ^ 2) :=
    { fld_1307 := by linarith [le_self_pow₀ aux_sym_4939 (by norm_num : (18 : ℕ) ≠ 0)]
      fld_2679 := by  linarith
      fld_526 := pow_le_pow_right₀ aux_sym_4939 (by norm_num)
      fld_780 := by  rw [← pow_mul]; exact pow_le_pow_right₀ aux_sym_4939 (by norm_num)
      fld_1423 := le_rfl
      fld_2776 := (div_le_one (by positivity)).2 (one_le_pow₀ aux_sym_4939)
      aux_sym_7314 := ⟨ω, hω⟩ }
  have hH : Real.log (∏ α, (Q α : ℝ)) ≤ k ^ 2 := by
    rw [Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α)))]
    calc ∑ α, Real.log (Q α : ℝ) ≤ ∑ _α : Φ × Fin (r + 1), k := Finset.sum_le_sum fun α _ => aux_sym_5417 α
      _ = N * k := by simp [Finset.sum_const, Finset.card_univ, h_step_50861]
      _ ≤ k * k := mul_le_mul_of_nonneg_right hnm aux_sym_6142
      _ = k ^ 2 := by ring
  have h_step_46111 : Real.log G ≤ G := by linarith [Real.log_le_sub_one_of_pos h_step_41509]
  have hL : Real.log (k / (1 / G ^ 2)) ≤ 3 * G := by
    have h1 : k / (1 / G ^ 2) ≤ G ^ 3 := by
      rw [div_div_eq_mul_div, div_one, show G ^ 3 = G ^ 2 * G by ring, mul_comm]
      exact mul_le_mul_of_nonneg_left h_step_515 (by positivity)
    calc Real.log (k / (1 / G ^ 2)) ≤ Real.log (G ^ 3) := Real.log_le_log (by positivity) h1
      _ = 3 * Real.log G := by rw [Real.log_pow]; norm_num
      _ ≤ 3 * G := by linarith
  have h_step_27186 : Real.log (G ^ 18) ≤ 18 * G := by
    rw [Real.log_pow]; push_cast; linarith
  have h_step_42420 : 0 ≤ Real.log (G ^ 18) := Real.log_nonneg (one_le_pow₀ aux_sym_4939)
  have hA : 20 * ((r : ℝ) + ρ₀ + 1) * k * (1 + Real.log (k / (1 / G ^ 2))) ≤ 160 * k ^ 2 * G := by
    have h1 : (r : ℝ) + ρ₀ + 1 ≤ 2 * k := by linarith
    have h2 : 1 + Real.log (k / (1 / G ^ 2)) ≤ 4 * G := by linarith
    calc 20 * ((r : ℝ) + ρ₀ + 1) * k * (1 + Real.log (k / (1 / G ^ 2))) ≤ 20 * (2 * k) * k * (4 * G) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) aux_sym_6142) h2
          · linarith [Real.log_nonneg (show (1 : ℝ) ≤ k / (1 / G ^ 2) by
              rw [div_div_eq_mul_div, div_one]; exact one_le_mul_of_one_le_of_one_le aux_sym_6640 (one_le_pow₀ aux_sym_4939))]
          · positivity
      _ = 160 * k ^ 2 * G := by ring
  have aux_sym_969 : k ^ 2 * G ≤ k ^ 10 * G := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ aux_sym_6640 (by norm_num)) h_step_41509.le
  have h_step_3248 : k ≤ k ^ 10 * G := by
    have := mul_le_mul (le_self_pow₀ aux_sym_6640 (by norm_num : (10 : ℕ) ≠ 0)) aux_sym_4939 zero_le_one (by positivity)
    linarith
  have hR1 : k ^ 10 * G + 20 * ((r : ℝ) + ρ₀ + 1) * k * (1 + Real.log (k / (1 / G ^ 2))) + r + 2 ≤
      200 * k ^ 10 * G := by
    nlinarith
  have h_step_18002 : 200 * k ^ 10 * G ≤ G ^ 2 := by
    have h1 : 200 * k ^ 10 ≤ k ^ 11 := by
      rw [show k ^ 11 = k * k ^ 10 by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg aux_sym_6142 10)
    have h2 : k ^ 11 ≤ G := (pow_le_pow_right₀ aux_sym_6640 (by norm_num)).trans h_step_16314
    calc 200 * k ^ 10 * G ≤ G * G := mul_le_mul_of_nonneg_right (h1.trans h2) h_step_41509.le
      _ = G ^ 2 := by ring
  have h_step_46601 : 3 * k ≤ G := by
    have : 3 * k ≤ k * k := mul_le_mul_of_nonneg_right (by linarith) aux_sym_6142
    have h2 : k * k ≤ G := by rw [← pow_two]; exact (pow_le_pow_right₀ aux_sym_6640 (by norm_num)).trans h_step_16314
    linarith
  have h_step_7150 : (r : ℝ) + 2 ≤ G := by linarith
  have aux_sym_8433 : ((r : ℝ) + 2) * (G ^ 2) ^ 6 * Real.log (G ^ 18) ≤ 18 * G ^ 14 := by
    calc ((r : ℝ) + 2) * (G ^ 2) ^ 6 * Real.log (G ^ 18) ≤ G * (G ^ 2) ^ 6 * (18 * G) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h_step_7150 (by positivity)) h_step_27186 h_step_42420 (by positivity)
      _ = 18 * G ^ 14 := by ring
  have hD0 : k ^ 10 * G ^ 2 ≤ G ^ 14 := by
    calc k ^ 10 * G ^ 2 ≤ G * G ^ 2 := mul_le_mul_of_nonneg_right h_step_50364 (by positivity)
      _ = G ^ 3 := by ring
      _ ≤ G ^ 14 := pow_le_pow_right₀ aux_sym_4939 (by norm_num)
  have aux_sym_4670 : (19 : ℝ) * 10 ^ 9 ≤ G ^ 4 := by
    have := le_self_pow₀ aux_sym_4939 (by norm_num : (4 : ℕ) ≠ 0)
    linarith
  have hD : k ^ 10 * G ^ 2 + ((r : ℝ) + 2) * (G ^ 2) ^ 6 * Real.log (G ^ 18) ≤ G ^ 18 / 10 ^ 9 := by
    have h1 : 19 * G ^ 14 * 10 ^ 9 ≤ G ^ 18 := by
      calc 19 * G ^ 14 * 10 ^ 9 = (19 * 10 ^ 9) * G ^ 14 := by ring
        _ ≤ G ^ 4 * G ^ 14 := mul_le_mul_of_nonneg_right aux_sym_4670 (by positivity)
        _ = G ^ 18 := by ring
    rw [le_div_iff₀ (by norm_num)]
    linarith
  have hE := log_lem_4 (q' := Q') h_step_10213 v ρ₀ (hrk.trans (h_step_515.trans aux_sym_7803)) (σ := k) aux_sym_6640 (h_step_515.trans aux_sym_7803) hH
    (hR1.trans h_step_18002) hD hY
  have aux_sym_4071 : (c : ℝ) ≤ G ^ 2 := h_step_54076.trans (h_step_515.trans aux_sym_7803)
  have hM := aux_lem_31831 h_step_10213 c aux_sym_4071 (hR1.trans h_step_18002) hD hE
  refine aux_lem_32701 hM ?_ ?_ ?_
  ·
    have h1 : (c : ℝ) * (k ^ 10 * G + 20 * ((r : ℝ) + ρ₀ + 1) * k * (1 + Real.log (k / (1 / G ^ 2))) + r + 2) ≤
        k * (200 * k ^ 10 * G) :=
      (mul_le_mul_of_nonneg_left hR1 hc0).trans (mul_le_mul_of_nonneg_right h_step_54076 (by positivity))
    have h2 : k * (200 * k ^ 10 * G) ≤ G ^ 2 := by
      have h3 : k * (200 * k ^ 10) ≤ G := by
        have : 200 * k ^ 11 ≤ k ^ 12 := by
          rw [show k ^ 12 = k * k ^ 11 by ring]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have h12 : k ^ 12 ≤ G := (pow_le_pow_right₀ aux_sym_6640 (by norm_num)).trans h_step_16314
        calc k * (200 * k ^ 10) = 200 * k ^ 11 := by ring
          _ ≤ k ^ 12 := this
          _ ≤ G := h12
      calc k * (200 * k ^ 10 * G) = k * (200 * k ^ 10) * G := by ring
        _ ≤ G * G := mul_le_mul_of_nonneg_right h3 h_step_41509.le
        _ = G ^ 2 := by ring
    have h4 : 1 / G ^ 2 ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ aux_sym_4939)
    have h5 : 2 * G ^ 2 ≤ G ^ 4 := by
      have : 2 ≤ G ^ 2 := by linarith
      calc 2 * G ^ 2 ≤ G ^ 2 * G ^ 2 := mul_le_mul_of_nonneg_right this (by positivity)
        _ = G ^ 4 := by ring
    linarith
  ·
    have h1 : (c : ℝ) * (k ^ 10 * G ^ 2 + ((r : ℝ) + 2) * (G ^ 2) ^ 6 * Real.log (G ^ 18)) ≤
        G * (19 * G ^ 14) :=
      (mul_le_mul_of_nonneg_left (by linarith) hc0).trans
        (mul_le_mul_of_nonneg_right (h_step_54076.trans h_step_515) (by positivity))
    have h2 : (G ^ 2) ^ 6 * Real.log (G ^ 18) ≤ G ^ 12 * (18 * G) := by
      rw [← pow_mul]; exact mul_le_mul_of_nonneg_left h_step_27186 (by positivity)
    have h3 : 37 * G ^ 15 ≤ G ^ 20 := by
      have h5 : (37 : ℝ) ≤ G ^ 5 := by linarith [le_self_pow₀ aux_sym_4939 (by norm_num : (5 : ℕ) ≠ 0)]
      calc 37 * G ^ 15 ≤ G ^ 5 * G ^ 15 := mul_le_mul_of_nonneg_right h5 (by positivity)
        _ = G ^ 20 := by ring
    have h4 : G ^ 13 ≤ G ^ 15 := pow_le_pow_right₀ aux_sym_4939 (by norm_num)
    have e1 : G * (19 * G ^ 14) = 19 * G ^ 15 := by ring
    have e2 : G ^ 12 * (18 * G) = 18 * G ^ 13 := by ring
    linarith
  ·
    set u : ℝ := 1 / sc.T ^ 2 with hu
    have hu0 : 0 ≤ u := by positivity
    have h_step_38913 : 1 / G ^ 2 ≤ u := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ aux_sym_4786.le h_step_41943 2)
    have h2u : 2 / sc.T ^ 2 = 2 * u := by rw [hu]; ring
    have hw : 2 * ((r : ℝ) + ρ₀) + r + 3 ≤ 6 * k := by linarith
    have hw0 : 0 ≤ 2 * ((r : ℝ) + ρ₀) + r + 3 := by linarith
    have ho : 2 / sc.T ^ 2 + (2 * ((r : ℝ) + ρ₀) + r + 3) * (1 / G ^ 2) ≤ 8 * k * u := by
      have := mul_le_mul hw h_step_38913 (by positivity) (by linarith)
      have h_step_10441 : 2 * u ≤ 2 * k * u := mul_le_mul_of_nonneg_right (by linarith) hu0
      rw [h2u]; linarith
    have h1 : (c : ℝ) * (2 / sc.T ^ 2 + (2 * ((r : ℝ) + ρ₀) + r + 3) * (1 / G ^ 2)) ≤ k * (8 * k * u) :=
      (mul_le_mul_of_nonneg_left ho hc0).trans (mul_le_mul_of_nonneg_right h_step_54076 (by positivity))
    have h_step_256 : 9 * k ^ 2 ≤ sc.T := by
      have : 9 * k ^ 2 ≤ k ^ 3 := by
        rw [show k ^ 3 = k * k ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      exact this.trans (by rw [h_step_35489]; exact pow_le_pow_right₀ aux_sym_6640 (by norm_num))
    have h_step_42554 : 9 * k ^ 2 * u ≤ 1 / sc.T := by
      calc 9 * k ^ 2 * u ≤ sc.T * u := mul_le_mul_of_nonneg_right h_step_256 hu0
        _ = 1 / sc.T := by rw [hu]; field_simp
    have e1 : k * (8 * k * u) = 8 * k ^ 2 * u := by ring
    have h_step_11541 : u ≤ k ^ 2 * u := le_mul_of_one_le_left hu0 (one_le_pow₀ aux_sym_6640)
    linarith

end aux_sym_10207.aux_sym_86.AuxNs4733

