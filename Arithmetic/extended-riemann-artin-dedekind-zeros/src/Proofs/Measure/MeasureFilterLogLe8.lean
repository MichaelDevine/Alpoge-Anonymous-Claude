module
public import Proofs.Measure.MeasureLogSqrt5
public import Proofs.Measure.MeasureExpLogNeZero
public import Proofs.Measure.MeasureExpLogEq4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs4777
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455

set_option maxHeartbeats 800000 in
theorem log_card_le_lem_47 : ∀ (c₂ : ℝ) (cG cS : ℕ), logSqrtCardDef 1 c₂ cG →
    ∀ (ϑ A a₄ aux_sym_2312 : ℝ) (K aux_sym_5078 : ℕ), 0 < ϑ → 6 ≤ K → A + 1 ≤ K → 3 * K ≤ a₄ →
    1000 * (⌈a₄⌉₊ + cG + cS + 3 * K + 20) ≤ aux_sym_5078 →
    ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ η : ℝ, 0 < η → ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∀ (w : AuxNs1686) (sc : AuxStruct286) (h : ℝ), sc.n = n → x ^ aux_sym_5078 ≤ sc.T → 0 < Real.log sc.Y →
      Real.log sc.T ≤ Real.log sc.Y → Real.log sc.Y ≤ B * Real.log x → logDef_103 w sc h η cS →
    ∀ (q : ℕ) [NeZero q], x ^ 2 ≤ Real.log q → Real.log q ≤ x ^ 3 →
    ∀ (r N M' : ℕ) (g : Fin N → ℤ → ℕ) (e₀ G' : ℕ) (aux_sym_3322 : ℝ), r ≤ n → 1 ≤ N → 1 ≤ M' → AuxNs6111 η g → (∀ t k, g t k ≤ r) →
      ((N * M' : ℕ) : ℝ) ≤ x ^ a₄ →
      ((e₀ + (G' + 1) * r : ℕ) : ℝ) ≤ 2 * n * Real.log x ^ 3 → K * max c₂ 0 / Real.log 2 * Real.log x ≤ G' →
      (r + 1) * Real.log 5 + ((cG + cS : ℕ) : ℝ) * Real.log sc.T ≤ ((e₀ : ℝ) - 1) * Real.log 2 →
      aux_sym_3322 ≤ aux_sym_2312 * n ^ 3 →
      aux_sym_6649 cG (x ^ K) sc h η (Fintype.card (Fin N × Fin M') * (r + 1)) →
      sqrtCardDef_2 w sc h η r (Λ := Fin N × Fin M') (fun α => g α.1) (fun s => e₀ + (G' + 1) * s) aux_sym_3322 n
        (sc.T ^ (-(3 / 5 : ℝ))) (x ^ (-(K * c₂))) →
      ∃ (aux_sym_991 : ℕ) (E ρ o ε : ℝ), (q : ℝ) * sc.T ^ 10 ≤ 2 ^ aux_sym_991 ∧ (2 : ℝ) ^ aux_sym_991 ≤ 2 * q * sc.T ^ 10 ∧
        0 ≤ E ∧ E ≤ max aux_sym_3322 0 + 1 ∧ E ≤ x ^ 6 ∧ 0 ≤ ρ ∧ ρ ≤ x ^ a₄ ∧ 0 ≤ o ∧ o ≤ sc.T ^ (-(1 / 2 : ℝ)) ∧
        0 ≤ ε ∧ ε ≤ x ^ (-(A + 1)) ∧
        Nonempty (sqrtCardDef_2 w sc h η r (Λ := Fin N × Fin M') (fun α => g α.1) (auxDef_4550 e₀ aux_sym_991) E ρ o ε) := by
  intro c₂ cG cS hG ϑ A a₄ aux_sym_2312 K aux_sym_5078 aux_sym_4395 h_step_16383 hAK h_step_19746 h_step_36346 B
  obtain ⟨x₁, hx₁⟩ := log_le_lem_783
  obtain ⟨x₂, hx₂⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop aux_sym_4395).eventually_ge_atTop ((cG : ℝ) + cS + 2))
  refine ⟨max (max x₁ x₂) (max (10 ^ 9) (max (|aux_sym_2312| + 1) (10 * |B| + 1))), ?_⟩
  intro x hx η hη n hn1 hn2 w sc h hsn hT h_step_33655 hTY h_step_49671 hSup q _ aux_sym_5010 hq3 r N M' g e₀ G' aux_sym_3322 hr hN hM' h_step_38639 hg
    hNM aux_sym_3024 hG' he₀ h_step_7328 h_step_31412 S
  obtain ⟨⟨h_step_38438, hx₂'⟩, hxb, hxK, hxB⟩ :
      (x₁ ≤ x ∧ x₂ ≤ x) ∧ (10 : ℝ) ^ 9 ≤ x ∧ |aux_sym_2312| + 1 ≤ x ∧ 10 * |B| + 1 ≤ x := by
    simpa only [max_le_iff] using hx
  have hx1 : (1 : ℝ) ≤ x := by linarith only [hxb]
  have hx0 : (0 : ℝ) < x := by linarith only [hx1]
  have h_step_13038 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have h_step_13788 : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith only [])
  have h_step_25523 : (1000 : ℝ) * ((⌈a₄⌉₊ : ℝ) + cG + cS + 3 * K + 20) ≤ aux_sym_5078 := by exact_mod_cast h_step_36346
  have h_step_10393 : a₄ ≤ (⌈a₄⌉₊ : ℝ) := Nat.le_ceil a₄
  have h_step_45522 : (0 : ℝ) ≤ cG := Nat.cast_nonneg _
  have h_step_39594 : (0 : ℝ) ≤ cS := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have h_step_26181 : (20000 : ℝ) ≤ aux_sym_5078 := by
    linarith only [h_step_25523, (Nat.cast_nonneg ⌈a₄⌉₊ : (0 : ℝ) ≤ ⌈a₄⌉₊), h_step_45522, h_step_39594, hK0]
  have h_step_4200 : aux_sym_5078 ≠ 0 := by omega
  have h_step_17829 : x ≤ sc.T := (le_self_pow₀ hx1 h_step_4200).trans hT
  have aux_sym_4786 : 0 < sc.T := by linarith only [h_step_17829, hx0]
  have aux_sym_9572 : 1 ≤ sc.T := by linarith only [h_step_17829, hx1]
  have h_step_37385 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have h_step_6462 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have h_step_20083 : Real.log 5 ≤ Real.log sc.T := Real.log_le_log (by norm_num) (by linarith only [h_step_17829, hxb])
  have aux_sym_7560 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have h_step_24669 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h_step_26056 : 0 < Real.log 2 := by linarith only [aux_sym_7560]
  have h_step_39657 : Real.log sc.T ≤ |B| * x := by
    have h1 : B * Real.log x ≤ |B| * Real.log x := mul_le_mul_of_nonneg_right (le_abs_self B) h_step_13038
    have h2 : |B| * Real.log x ≤ |B| * x := mul_le_mul_of_nonneg_left h_step_13788 (abs_nonneg B)
    linarith only [h1, h2, h_step_49671, hTY]
  have hnx : (n : ℝ) ≤ x :=
    hn2.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hx1 (show (0.95 : ℝ) ≤ 1 by norm_num))
  have hrn : (r : ℝ) ≤ n := by exact_mod_cast hr
  have hrx : (r : ℝ) ≤ x := hrn.trans hnx
  have h_step_16900 : (cG : ℝ) + cS + 2 ≤ n := (hx₂ x hx₂').trans hn1
  have h_step_18917 : ∀ p y : ℝ, 0 ≤ y → p ≤ (aux_sym_5078 : ℝ) * y → x ^ p ≤ sc.T ^ y := by
    intro p y hy hp
    calc x ^ p ≤ x ^ ((aux_sym_5078 : ℝ) * y) := Real.rpow_le_rpow_of_exponent_le hx1 hp
      _ = (x ^ (aux_sym_5078 : ℝ)) ^ y := Real.rpow_mul hx0.le _ _
      _ = (x ^ aux_sym_5078) ^ y := by rw [Real.rpow_natCast]
      _ ≤ sc.T ^ y := Real.rpow_le_rpow (pow_nonneg hx0.le _) hT hy
  have h_step_30236 : ∀ (k : ℕ) (y : ℝ), 0 ≤ y → (k : ℝ) ≤ (aux_sym_5078 : ℝ) * y → x ^ k ≤ sc.T ^ y := by
    intro k y hy hk
    rw [← Real.rpow_natCast]
    exact h_step_18917 _ _ hy hk
  have h_step_33830 : ∀ y : ℝ, 0 ≤ y → 1 ≤ (aux_sym_5078 : ℝ) * y → x ≤ sc.T ^ y := by
    intro y hy hk
    simpa using h_step_30236 1 y hy (by simpa using hk)
  have h_step_4493 : x ≤ x ^ K := le_self_pow₀ hx1 (by omega)
  have h_step_25309 : x ^ 6 ≤ x ^ K := pow_le_pow_right₀ hx1 h_step_16383
  have h_step_6289 : 0 < x ^ K := pow_pos hx0 K
  have hΘ : (10 : ℝ) ^ 9 ≤ x ^ K := hxb.trans h_step_4493
  have hx3 : x ≤ x ^ 3 := le_self_pow₀ hx1 (by norm_num)
  have h_step_19104 : 0 ≤ x ^ 3 := pow_nonneg hx0.le 3
  have hxx : (10 * |B| + 1) * x ≤ x * x := mul_le_mul_of_nonneg_right hxB hx0.le
  have h_step_19718 : x * x ≤ x ^ 3 := by
    calc x * x = x * x * 1 := by ring
      _ ≤ x * x * x := mul_le_mul_of_nonneg_left hx1 (mul_self_nonneg x)
      _ = x ^ 3 := by ring
  have aux_sym_1386 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have aux_sym_2439 : (0 : ℝ) < q := by linarith only [aux_sym_1386]
  have h_step_53901 : (0 : ℝ) < sc.T ^ 10 := pow_pos aux_sym_4786 10
  have h_step_8187 : (1 : ℝ) ≤ q * sc.T ^ 10 := one_le_mul_of_one_le_of_one_le aux_sym_1386 (one_le_pow₀ aux_sym_9572)
  obtain ⟨aux_sym_991, h_step_12349, h_step_34357⟩ := exists_nat_pow_near (show (1 : ℝ) ≤ 2 * (q * sc.T ^ 10) by linarith only [h_step_8187])
    (show (1 : ℝ) < 2 by norm_num)
  have h_step_2346 : (q : ℝ) * sc.T ^ 10 ≤ 2 ^ aux_sym_991 := by rw [pow_succ (2 : ℝ) aux_sym_991] at h_step_34357; linarith only [h_step_34357]
  have h_step_15054 : (2 : ℝ) ^ aux_sym_991 ≤ 2 * q * sc.T ^ 10 := by rw [mul_assoc]; exact h_step_12349
  have h_step_21127 : Real.log ((2 : ℝ) ^ aux_sym_991) = aux_sym_991 * Real.log 2 := Real.log_pow _ _
  have h_step_33091 : (aux_sym_991 : ℝ) * Real.log 2 ≤ Real.log 2 + Real.log q + 10 * Real.log sc.T := by
    have h1 := Real.log_le_log (pow_pos two_pos aux_sym_991) h_step_15054
    rw [h_step_21127, Real.log_mul (mul_pos two_pos aux_sym_2439).ne' h_step_53901.ne', Real.log_mul two_ne_zero aux_sym_2439.ne',
      Real.log_pow] at h1
    push_cast at h1
    linarith only [h1]
  have h_step_34175 : Real.log q + 10 * Real.log sc.T ≤ (aux_sym_991 : ℝ) * Real.log 2 := by
    have h1 := Real.log_le_log (by linarith only [h_step_8187]) h_step_2346
    rw [h_step_21127, Real.log_mul aux_sym_2439.ne' h_step_53901.ne', Real.log_pow] at h1
    push_cast at h1
    linarith only [h1]
  have h_step_33092 : (aux_sym_991 : ℝ) * Real.log 2 ≤ 2 * x ^ 3 := by
    linarith only [h_step_33091, hq3, h_step_39657, hxx, h_step_19718, h_step_24669, hx1]
  have h_step_28863 : (aux_sym_991 : ℝ) ≤ 3 * x ^ 3 := by
    have := mul_le_mul_of_nonneg_left aux_sym_7560.le (Nat.cast_nonneg aux_sym_991 : (0 : ℝ) ≤ aux_sym_991)
    linarith only [this, h_step_33092, h_step_19104]
  have h_step_36818 : x ^ 2 ≤ aux_sym_991 := by
    have := mul_le_mul_of_nonneg_left (h_step_24669.le.trans (by norm_num) : Real.log 2 ≤ 1)
      (Nat.cast_nonneg aux_sym_991 : (0 : ℝ) ≤ aux_sym_991)
    linarith only [this, h_step_34175, aux_sym_5010, h_step_37385]
  have h_step_6978 : e₀ + (G' + 1) * r ≤ aux_sym_991 := by
    have : ((e₀ + (G' + 1) * r : ℕ) : ℝ) ≤ aux_sym_991 := aux_sym_3024.trans ((hx₁ x h_step_38438 n hn2).trans h_step_36818)
    exact_mod_cast this
  have h_step_39704 : e₀ ≤ aux_sym_991 := le_trans (Nat.le_add_right _ _) h_step_6978
  have hlast : ∀ s, auxDef_4550 e₀ aux_sym_991 s ≤ aux_sym_991 := by
    intro s
    unfold auxDef_4550
    split_ifs <;> omega
  have h_step_55483 : 2 * x ^ 3 ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have h1 : 2 * x ^ 3 ≤ x ^ 10 := by
      have h7 : x ≤ x ^ 7 := le_self_pow₀ hx1 (by norm_num)
      have e1 : x ^ 10 = x ^ 7 * x ^ 3 := by ring
      rw [e1]
      exact mul_le_mul_of_nonneg_right (by linarith only [h7, hxb]) h_step_19104
    exact h1.trans (h_step_30236 10 _ (by norm_num) (by push_cast; linarith only [h_step_26181]))
  have ha0 : 0 < sc.T ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos aux_sym_4786 _
  have hab : sc.T ^ (-(1 / 2 : ℝ)) ≤ sc.T ^ (-(1 / 10 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have hb : sc.T ^ (-(1 / 10 : ℝ)) ≤ 1 / 4 := by
    rw [Real.rpow_neg aux_sym_4786.le]
    have h_step_42554 : x ≤ sc.T ^ (1 / 10 : ℝ) := h_step_33830 _ (by norm_num) (by linarith only [h_step_26181])
    have h4 : (1 / 4 : ℝ)⁻¹ ≤ sc.T ^ (1 / 10 : ℝ) := by
      rw [show (1 / 4 : ℝ)⁻¹ = 4 by norm_num]
      linarith only [h_step_42554, hxb]
    exact inv_le_of_inv_le₀ (by norm_num) h4
  have h_step_22717 : sc.T ^ (-(3 / 5 : ℝ)) = sc.T ^ (-(1 / 2 : ℝ)) * sc.T ^ (-(1 / 10 : ℝ)) := by
    rw [← Real.rpow_add aux_sym_4786]
    congr 1
    norm_num
  have h_step_47335 : sc.T⁻¹ = sc.T ^ (-(1 / 2 : ℝ)) * sc.T ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add aux_sym_4786, ← Real.rpow_neg_one]
    congr 1
    norm_num
  have h_step_45814 := mul_le_mul_of_nonneg_left hb ha0.le
  have h_step_21922 := mul_le_mul_of_nonneg_left (hab.trans hb) ha0.le
  have h_step_6791 : sc.T ^ (-(3 / 5 : ℝ)) ≤ sc.T ^ (-(1 / 2 : ℝ)) / 2 := by
    rw [h_step_22717]
    linarith only [h_step_45814, ha0]
  have h_step_38745 : 2 * sc.T ^ (-(3 / 5 : ℝ)) + sc.T⁻¹ ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
    rw [h_step_22717, h_step_47335]
    linarith only [h_step_45814, h_step_21922, ha0]
  have aux_sym_10642 : 0 < sc.T ^ (1 / 2000 : ℝ) := Real.rpow_pos_of_pos aux_sym_4786 _
  have hvx : x ≤ sc.T ^ (1 / 2000 : ℝ) := h_step_33830 _ (by norm_num) (by linarith only [h_step_26181])
  have h_step_51869 : sc.T ^ (1 / 1000 : ℝ) = sc.T ^ (1 / 2000 : ℝ) * sc.T ^ (1 / 2000 : ℝ) := by
    rw [← Real.rpow_add aux_sym_4786]
    congr 1
    norm_num
  have hlv : Real.log sc.T = 2000 * Real.log (sc.T ^ (1 / 2000 : ℝ)) := by
    rw [Real.log_rpow aux_sym_4786]
    ring
  have h_step_42360 : Real.log (sc.T ^ (1 / 2000 : ℝ)) ≤ sc.T ^ (1 / 2000 : ℝ) :=
    (Real.log_le_sub_one_of_pos aux_sym_10642).trans (by linarith only [])
  have h_step_7507 : (x ^ K) ^ 3 ≤ sc.T ^ (1 / 2000 : ℝ) := by
    rw [← pow_mul]
    exact h_step_30236 _ _ (by norm_num) (by push_cast; linarith only [h_step_25523, h_step_10393, h_step_19746, h_step_45522, h_step_39594, hK0])
  have h_step_22678 : 10 ^ 9 * sc.T ^ (1 / 2000 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) * sc.T ^ (1 / 2000 : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith only [hvx, hxb]) aux_sym_10642.le
  have hw0 : 0 < sc.T ^ (1 / 1000 : ℝ) := Real.rpow_pos_of_pos aux_sym_4786 _
  have hsplit : sc.T = sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (999 / 1000 : ℝ) := by
    rw [← Real.rpow_add aux_sym_4786, show (1 / 1000 : ℝ) + 999 / 1000 = 1 by norm_num, Real.rpow_one]
  have h_step_24212 : x ≤ sc.T ^ (999 / 1000 : ℝ) := h_step_33830 _ (by norm_num) (by linarith only [h_step_26181])
  have h_step_18870 : sc.T ^ (1 / 1000 : ℝ) * 4 ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (999 / 1000 : ℝ) :=
    mul_le_mul_of_nonneg_left (by linarith only [h_step_24212, hxb]) hw0.le
  have hUT : sc.T ^ (1 / 1000 : ℝ) - 30 * Real.log sc.T + 30 * Real.log sc.T ≤ sc.T / 4 := by
    linarith only [hsplit, h_step_18870]
  have hU : 2 * sc.T ^ (1 / 2000 : ℝ) + (x ^ K) ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) - 30 * Real.log sc.T := by
    linarith only [h_step_51869, hlv, h_step_42360, h_step_7507, h_step_22678, aux_sym_10642]
  have h_step_56173 : (N : ℝ) * M' ≤ x ^ a₄ := by exact_mod_cast hNM
  have h_step_28230 : 8 * x ≤ x ^ 4 := by
    have e1 : x ^ 4 = x ^ 3 * x := by ring
    rw [e1]
    exact mul_le_mul_of_nonneg_right (by linarith only [hx3, hxb]) hx0.le
  have h_step_25567 : x ^ (a₄ + K + 4) = x ^ a₄ * x ^ K * x ^ 4 := by
    rw [Real.rpow_add hx0, Real.rpow_add hx0, Real.rpow_natCast,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hcard : (N : ℝ) * M' * ((r : ℝ) + 1) * (4 * x ^ K) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h_step_41586 : 0 ≤ x ^ a₄ := Real.rpow_nonneg hx0.le _
    have h1 : (N : ℝ) * M' * ((r : ℝ) + 1) ≤ x ^ a₄ * (2 * x) :=
      mul_le_mul h_step_56173 (by linarith only [hrx, hx1]) (by linarith only [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]) h_step_41586
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith only [h_step_6289] : (0 : ℝ) ≤ 4 * x ^ K)
    have h3 : x ^ a₄ * x ^ K * (8 * x) ≤ x ^ a₄ * x ^ K * x ^ 4 :=
      mul_le_mul_of_nonneg_left h_step_28230 (mul_nonneg h_step_41586 h_step_6289.le)
    have h4 : x ^ (a₄ + K + 4) ≤ sc.T ^ (1 / 1000 : ℝ) := h_step_18917 _ _ (by norm_num) (by linarith only [h_step_25523, h_step_10393, h_step_45522, h_step_39594, hK0])
    calc (N : ℝ) * M' * ((r : ℝ) + 1) * (4 * x ^ K) ≤ x ^ a₄ * (2 * x) * (4 * x ^ K) := h2
      _ = x ^ a₄ * x ^ K * (8 * x) := by ring
      _ ≤ x ^ a₄ * x ^ K * x ^ 4 := h3
      _ = x ^ (a₄ + K + 4) := h_step_25567.symm
      _ ≤ sc.T ^ (1 / 1000 : ℝ) := h4
  have aux_sym_8602 : 0 ≤ h := le_trans (pow_pos aux_sym_4786 cG).le h_step_31412.aux_sym_10381
  have hn3 : (n : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hnx 3
  have hKc : aux_sym_3322 ≤ |aux_sym_2312| * x ^ 3 :=
    h_step_7328.trans ((mul_le_mul_of_nonneg_right (le_abs_self aux_sym_2312) (pow_nonneg (Nat.cast_nonneg _) 3)).trans
      (mul_le_mul_of_nonneg_left hn3 (abs_nonneg _)))
  have hmax : max aux_sym_3322 0 ≤ |aux_sym_2312| * x ^ 3 := max_le hKc (mul_nonneg (abs_nonneg _) h_step_19104)
  have h_step_53591 : max aux_sym_3322 0 + 1 ≤ x ^ 6 := by
    have h1 := mul_le_mul_of_nonneg_right (hxK.trans hx3) h_step_19104
    have e1 : x ^ 6 = x ^ 3 * x ^ 3 := by ring
    rw [e1]
    linarith only [h1, hmax, hx3, hx1]
  have hinv : 1 / x ^ K ≤ 1 := (div_le_one h_step_6289).mpr (one_le_pow₀ hx1)
  have hD : logCardSumDef_2 h η r (fun α : Fin N × Fin M' => g α.1) (fun s => e₀ + (G' + 1) * s) aux_sym_3322 ≤
      logCardSumDef_2 h η r (fun α : Fin N × Fin M' => g α.1) (fun s => e₀ + (G' + 1) * s) (max aux_sym_3322 0) := by
    unfold logCardSumDef_2
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_left _ _)
      (mul_nonneg aux_sym_8602 (Nat.cast_nonneg _)))
  obtain ⟨S₁, -⟩ := aux_sym_10207.aux_sym_5838.AuxStruct23.mono
    (D' := logCardSumDef_2 h η r (fun α : Fin N × Fin M' => g α.1) (fun s => e₀ + (G' + 1) * s) (max aux_sym_3322 0))
    hD le_rfl le_rfl le_rfl S
  have : Nonempty (Fin N × Fin M') := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  have h_step_46039 : (K : ℝ) * max c₂ 0 * Real.log x ≤ G' * Real.log 2 := by
    have e1 : (K : ℝ) * max c₂ 0 / Real.log 2 * Real.log x = (K * max c₂ 0 * Real.log x) / Real.log 2 := by
      ring
    rw [e1, div_le_iff₀ h_step_26056] at hG'
    exact hG'
  have aux_sym_6327 : (x ^ K) ^ c₂ ≤ (2 : ℝ) ^ G' := by
    rw [Real.rpow_def_of_pos h_step_6289, Real.log_pow, ← Real.rpow_natCast (2 : ℝ) G', Real.rpow_def_of_pos two_pos]
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left (le_max_left c₂ 0) (mul_nonneg hK0 h_step_13038)
    linarith only [this, h_step_46039]
  have h_step_48278 : ((r : ℝ) + 1) * Real.log 5 + ((cG : ℝ) + cS) * Real.log sc.T ≤ ((e₀ : ℝ) - 1) * Real.log 2 := by
    push_cast at he₀
    linarith only [he₀]
  have aux_sym_10046 : ∀ s ≤ r, e₀ + (G' + 1) * s ≤ auxDef_4550 e₀ aux_sym_991 s := by
    intro s hs
    unfold auxDef_4550
    split_ifs with h0
    · subst h0
      simp
    · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left (G' + 1) hs) _) h_step_6978
  have aux_sym_4986 : ((r : ℝ) + 1) * Real.log 5 + (cG : ℝ) * Real.log sc.T ≤
      (((e₀ + (G' + 1) * 0 : ℕ) : ℝ) - 1) * Real.log 2 := by
    simp only [mul_zero, add_zero]
    linarith only [h_step_48278, mul_nonneg h_step_39594 h_step_37385]
  have aux_sym_9575 : ∀ s ≤ r, (r : ℝ) ^ 2 * (auxDef_4550 e₀ aux_sym_991 s : ℝ) ≤ x ^ K := by
    intro s _
    have h1 : ((auxDef_4550 e₀ aux_sym_991 s : ℕ) : ℝ) ≤ aux_sym_991 := by exact_mod_cast hlast s
    have h2 : (r : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hrx 2
    have h3 : (r : ℝ) ^ 2 * (auxDef_4550 e₀ aux_sym_991 s : ℝ) ≤ x ^ 2 * (3 * x ^ 3) :=
      mul_le_mul h2 (h1.trans h_step_28863) (Nat.cast_nonneg _) (pow_nonneg hx0.le 2)
    have h4 : x ^ 2 * (3 * x ^ 3) ≤ x ^ 6 := by
      have e1 : x ^ 6 = x * x ^ 5 := by ring
      have e2 : x ^ 2 * (3 * x ^ 3) = 3 * x ^ 5 := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_right (by linarith only [hxb]) (pow_nonneg hx0.le 5)
    linarith only [h3, h4, h_step_25309]
  have h_step_12742 : x ^ (-((K : ℝ) * c₂)) ≤ (x ^ K) ^ (-c₂) :=
    le_of_eq (by rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; congr 1; ring)
  have h_step_19698 : ∀ s ≤ r, Real.log ((2 : ℝ) ^ auxDef_4550 e₀ aux_sym_991 s) ≤ sc.T ^ (1 / 2000 : ℝ) := by
    intro s _
    rw [Real.log_pow]
    have h1 : ((auxDef_4550 e₀ aux_sym_991 s : ℕ) : ℝ) * Real.log 2 ≤ aux_sym_991 * Real.log 2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hlast s) h_step_26056.le
    linarith only [h1, h_step_33092, h_step_55483]
  have h_step_19068 : ∀ s ≤ r, (r : ℝ) * Real.log 5 + cS * Real.log sc.T + cG * Real.log sc.T + Real.log 2 ≤
      Real.log ((2 : ℝ) ^ (e₀ + (G' + 1) * s)) := by
    intro s _
    rw [Real.log_pow]
    have h1 : (e₀ : ℝ) ≤ ((e₀ + (G' + 1) * s : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 h_step_26056.le
    linarith only [h_step_48278, h2, h_step_6462]
  have h_step_6870 : (cG : ℝ) ≤ n := by linarith only [h_step_16900, h_step_39594]
  have h_step_29677 : (cS : ℝ) ≤ n := by linarith only [h_step_16900, h_step_45522]
  have h_step_55190 : 0 ≤ (n : ℝ) * Real.log sc.Y := mul_nonneg (Nat.cast_nonneg _) h_step_33655.le
  have h_step_1624 : 2 * (sc.n : ℝ) * Real.log sc.Y + cG * Real.log sc.T ≤ 3 * n * Real.log sc.Y := by
    rw [hsn]
    have h1 := mul_le_mul_of_nonneg_left hTY h_step_45522
    have h2 := mul_le_mul_of_nonneg_right h_step_6870 h_step_33655.le
    linarith only [h1, h2]
  have h_step_20451 : 3 * (n : ℝ) * Real.log sc.Y ≤ 3 * x ^ K := by
    have := h_step_31412.log_fld_55
    rw [hsn] at this
    linarith only [this]
  have h_step_8032 : (r : ℝ) * Real.log 5 + cS * Real.log sc.T ≤ 3 * n * Real.log sc.Y := by
    have h1 : (r : ℝ) * Real.log 5 ≤ n * Real.log sc.Y :=
      mul_le_mul hrn (h_step_20083.trans hTY) h_step_6462 (Nat.cast_nonneg _)
    have h2 : (cS : ℝ) * Real.log sc.T ≤ n * Real.log sc.Y := mul_le_mul h_step_29677 hTY h_step_37385 (Nat.cast_nonneg _)
    linarith only [h1, h2, h_step_55190]
  have hs1 : ((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T ≤ 3 * n * Real.log sc.Y := by
    rw [hsn]
    have h1 := mul_le_mul_of_nonneg_left hTY h_step_39594
    have h2 := mul_le_mul_of_nonneg_right (show (2 : ℝ) + cS ≤ 2 * n by linarith only [h_step_16900, h_step_45522]) h_step_33655.le
    linarith only [h1, h2]
  have hrs : r ≤ sc.n := by rw [hsn]; exact hr
  obtain ⟨S', -⟩ := hG (x ^ K) hΘ w sc h η r (Fin N × Fin M') (fun α => g α.1)
    (fun s => e₀ + (G' + 1) * s) (auxDef_4550 e₀ aux_sym_991) G' (max aux_sym_3322 0) (n : ℝ) (sc.T ^ (-(3 / 5 : ℝ)))
    (x ^ (-((K : ℝ) * c₂))) (3 * (n : ℝ) * Real.log sc.Y) (sc.T ^ (1 / 1000 : ℝ) - 30 * Real.log sc.T) 0
    ((r : ℝ) * Real.log 5 + cS * Real.log sc.T) hrs (fun ℓ k hk => h_step_38639 ℓ.1 k hk) (fun ℓ k => hg ℓ.1 k) aux_sym_10046
    (by simp [auxDef_4550]) aux_sym_6327
    (by
      intro s _
      show e₀ + (G' + 1) * s + G' + 1 ≤ e₀ + (G' + 1) * (s + 1)
      exact le_of_eq (by ring))
    aux_sym_4986 aux_sym_9575 (hnx.trans h_step_4493) (le_max_right _ _) (by linarith only [h_step_53591, h_step_25309]) h_step_12742 (Real.rpow_pos_of_pos aux_sym_4786 _).le h_step_6791 h_step_19698 h_step_19068
    h_step_1624 h_step_20451 (by linarith only []) le_rfl hU
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) h_step_6462) (mul_nonneg h_step_39594 h_step_37385)) h_step_8032
    (hSup r hrs _ _ hs1 hUT) h_step_31412
    (by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      push_cast
      linarith only [hcard])
    S₁
  refine ⟨aux_sym_991, max aux_sym_3322 0 + 1 / x ^ K, (x ^ K) ^ 3, 2 * sc.T ^ (-(3 / 5 : ℝ)) + sc.T⁻¹, (x ^ K) ^ (-(1 : ℝ)),
    h_step_2346, h_step_15054, add_nonneg (le_max_right _ _) (div_nonneg zero_le_one h_step_6289.le), by linarith only [hinv], by linarith only [hinv, h_step_53591],
    pow_nonneg h_step_6289.le 3, ?_, add_nonneg (mul_nonneg zero_le_two (Real.rpow_pos_of_pos aux_sym_4786 _).le)
      (inv_nonneg.mpr aux_sym_4786.le), h_step_38745, Real.rpow_nonneg h_step_6289.le _, ?_, ⟨S'⟩⟩
  · rw [← pow_mul, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith only [h_step_19746])
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hAK])

end aux_sym_10207.AuxNs4777
