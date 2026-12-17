module
public import Proofs.Measure.MeasureZmodExp5
public import Proofs.General.ExpLogSqrt10
public import Proofs.Metric.ZmodDistLogEq7
public import Proofs.Finset.NnrealFinsetCardEq4
public import Proofs.Measure.MeasureLogSqrt11
public import Proofs.Measure.MeasurableMeasureIntegrable100
public import Proofs.Measure.MeasureExpLogDefs
public import Proofs.Measure.MeasureLogSqrtDefs
public import Proofs.General.ExpLogSqrt9
public import Proofs.General.ExpLogSqrtEq
public import Proofs.General.LogNnrealLe3
public import Proofs.Finset.ExpLogNnreal7
public import Proofs.Measure.MeasureIntegrableIntegralLe47
public import Proofs.General.ExpLogSqrtLe23
public import Proofs.General.AuxLeLemmas174
public import Proofs.General.SqrtLe15
public import Proofs.General.SqrtLe7
public import Proofs.General.CardEq4

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs5531

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455 aux_sym_10207.AuxNs200.AuxNs386 aux_sym_10207.AuxNs200.AuxNs1625

open Classical

set_option maxHeartbeats 800000 in
theorem exp_log_le_lem_122 (hH : expNnrealDef_4) : ∃ (h_step_15061 C₀ : ℕ) (K : ℝ), 1 ≤ K ∧ ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ c : ℕ,
    ∀ {B x h_step_41925 Θ : ℝ} {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {h₀ N G eq eq₁ e'' : ℕ}
    {Φ : Type} [Fintype Φ] [DecidableEq Φ] [Nonempty Φ] {h_step_51540 : Φ × Fin (sc.n + 1) → aux_sym_2427} {k₀ : ℤ}
    {D R o ν U δ δ₁ aux_sym_8165 h_step_441 : ℝ},
    1 ≤ x → AuxNs3481 ce c C₀ B x h_step_41925 Θ sc h η (Fintype.card (Φ × Fin (sc.n + 1))) →
    aux_sym_25 h η (1 / 20) sc.n k₀ → k₀ ≤ 0 → Real.exp (-(k₀ * η)) ≤ h_step_41925 →
    AuxNs259.AuxNs5245 w sc h η (1 / 20) sc.n Φ (2 ^ eq) (2 ^ eq₁) h_step_51540 k₀ D R o ν (3 * sc.n * Real.log sc.Y) U δ δ₁
      (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ))) →
    sc.T ^ (1 / 1000 : ℝ) / 16 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ → 0 ≤ aux_sym_8165 → D ≤ h * Fintype.card (Φ × Fin (sc.n + 1)) * aux_sym_8165 →
    0 ≤ o → o ≤ sc.T ^ (-(3 / 5 : ℝ)) →
    0 ≤ ν → 0 ≤ h_step_441 → ν ^ 2 ≤ Fintype.card (Φ × Fin (sc.n + 1)) * h_step_441 → h_step_441 ≤ Θ →
    0 ≤ δ → δ ≤ 1 → 0 ≤ δ₁ → δ₁ ≤ 1 →
    (eq : ℝ) * Real.log 2 ≤ h_step_41925 → eq₁ ≤ eq → sc.n ≤ eq →
    e'' + 3 * aux_sym_637 (1 / 20) sc.n + 6 * sc.n ≤ eq₁ →
    sc.n * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤ e'' * Real.log 2 →
    6 * sc.n + (G + 1) * sc.n + 2 * sc.n ≤ e'' →
    10 ^ 5 * (eq : ℝ) * Real.log sc.T ^ 2 ≤ (sc.n : ℝ) ^ 2 →
    Θ ^ 1000 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) →
    (10 : ℝ) ^ 5 ≤ 2 ^ h₀ → (2 : ℝ) ^ h₀ ≤ h_step_41925 → 100 * (h₀ + 1) * Real.log (h * sc.T) ≤ sc.n →
    K * (2 ^ h₀ * Real.sqrt (sc.n * (δ + δ₁ + Real.sqrt η)) + Real.sqrt (sc.n / 2 ^ h₀)) ≤ 1 →
    K * 2 ^ h₀ * (δ + Real.sqrt η) ≤ 1 →
    auxDef_14228 w sc h η sc.n (Λ := Fin N × auxDef_13603 Φ (1 / 20) sc.n h₀) (fun α => auxDef_9186 η (1 / 20) sc.n h₀ α.2)
      (fun s => 6 * sc.n + (G + 1) * s) (K * (aux_sym_8165 + sc.n * h_step_441 + sc.n)) sc.n
      (Real.sqrt N * Θ ^ 200 * (o + sc.T ^ (-(9 / 10 : ℝ))))
      (K * (2 ^ h₀ * Real.sqrt (sc.n * (δ + δ₁ + Real.sqrt η)) + Real.sqrt (sc.n / 2 ^ h₀)))
      (3 * sc.n * Real.log sc.Y) (U - Θ ^ 500) (K * 2 ^ h₀ * (δ + Real.sqrt η)) := by
  obtain ⟨h_step_47002, C₁, C, aux_sym_9197, h_step_46538⟩ := exp_log_le_lem_107 hH
  obtain ⟨h_step_53793, C₂, h_step_16026⟩ := log_sqrt_le_lem_88 hH
  obtain ⟨aux_sym_3549, h_step_16045⟩ := log_card_le_lem_96
  obtain ⟨cf, h_step_20527⟩ := log_sqrt_le_lem_2
  obtain ⟨h_step_40920, C₃, hSup⟩ := exp_log_le_lem_86 hH
  obtain ⟨h_step_37877, C₄, h_step_6583⟩ := log_le_lem_850 hH
  obtain ⟨h_step_4014, h_step_49158⟩ := aux_le_lem_7664 (aux_sym_3549 + cf + 10 ^ 6)
  refine ⟨h_step_47002 + h_step_53793 + h_step_40920 + h_step_37877 + h_step_4014, C₁ + C₂ + C₃ + C₄ + (aux_sym_3549 + cf + 10 ^ 6), 10 ^ 12 * (C + 1),
    by linarith only [aux_sym_9197], ?_⟩
  intro ce hce
  obtain ⟨c₁, hE⟩ := h_step_46538 ce (by omega)
  obtain ⟨c₂, hS⟩ := h_step_16026 ce (by omega)
  obtain ⟨c₃, hU⟩ := hSup ce (by omega)
  obtain ⟨c₄, hW⟩ := h_step_6583 ce (by omega)
  obtain ⟨h_step_17870, hF⟩ := h_step_49158 ce (by omega)
  refine ⟨c₁ + c₂ * 40 + c₃ + c₄ + h_step_17870 + aux_sym_3549 + cf + (⌈C⌉₊ + 1) * 10 ^ 7, ?_⟩
  intro B x h_step_41925 Θ w sc h η h₀ N G eq eq₁ e'' Φ _ _ _ h_step_51540 k₀ D R o ν U δ δ₁ aux_sym_8165 h_step_441 hx hSt hN hk₀ hX h_step_5210
    aux_sym_8118 aux_sym_3777 h_step_12408 h_step_11209 hD0 h_step_22431 h_step_15973 h_step_36394 h_step_6475 h_step_52891 h_step_12390 h_step_35033 h_step_31467 h_step_34675 aux_sym_6035 hδ1 h_step_10635 h_step_21177 h_step_10765 h_step_12373 hneq he''
    aux_sym_1439 hG hnn hN1 hN2 h_step_23650 h_step_269 h_step_24058 h_step_21385 h_step_13652
  obtain ⟨h_step_50137, he, h_step_19523, h_step_33684, h_step_40926, -, h_step_5876, -, aux_sym_7601, h_step_6216⟩ :=
    hF hx (hSt.mono hx (by omega) (by omega) le_rfl)
  have aux_sym_8951 : (10 : ℝ) ^ 5000 ≤ sc.T := h_step_50137.1
  have aux_sym_4786 : 0 < sc.T := lt_of_lt_of_le (by positivity) aux_sym_8951
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) aux_sym_8951
  have h_step_10141 := AuxNs3152.log_le_lem_373 aux_sym_8951
  have hΘ : (100 : ℝ) ≤ Θ := hSt.step.ge
  have h_step_32248 : (1 : ℝ) ≤ Θ := by linarith only [hΘ]
  have h_step_5602 : h_step_41925 ≤ Θ := hSt.fld_583
  have h_step_49754 : Θ ^ (10 ^ 6 : ℕ) ≤ sc.T ^ (1 / 10 ^ 5 : ℝ) :=
    (pow_le_pow_right₀ h_step_32248 (by omega)).trans aux_sym_7601
  have hps := AuxNs3152.aux_le_lem_7374 hΘ h_step_49754
  have aux_sym_2202 := AuxNs3152.aux_le_lem_679 aux_sym_8951 hΘ h_step_49754
  have h_step_6458 : ∀ k ≤ 2000, Θ ^ k * 10 ^ 200 ≤ sc.T ^ (1 / 1000 : ℝ) := fun k hk =>
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h_step_32248 hk) (by positivity)) aux_sym_2202
  have aux_sym_9449 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg aux_sym_4786.le _
  have htT : sc.T ^ (1 / 1000 : ℝ) * 10 ^ 100 ≤ sc.T := by
    have h1 := AuxNs3152.aux_le_lem_5407 aux_sym_8951 (a := 999 / 1000) (by norm_num)
    have e : sc.T = sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (999 / 1000 : ℝ) := by
      rw [← Real.rpow_add aux_sym_4786]; norm_num
    have : (10 : ℝ) ^ 100 ≤ sc.T ^ (999 / 1000 : ℝ) := by
      linarith only [h1, hps, mul_le_mul_of_nonneg_right (one_le_pow₀ h_step_32248 : (1 : ℝ) ≤ Θ ^ 1000) (by norm_num : (0 : ℝ) ≤ 10 ^ 100)]
    calc _ ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (999 / 1000 : ℝ) := by gcongr
      _ = sc.T := e.symm
  have h_step_36435 : sc.T ^ (10 ^ 6 : ℕ) ≤ h := (pow_le_pow_right₀ aux_sym_9572 (by omega)).trans h_step_6216
  have h_step_24230 : (1 : ℝ) ≤ h := (one_le_pow₀ aux_sym_9572).trans h_step_36435
  have aux_sym_8602 : 0 < h := by linarith only [h_step_24230]
  have h_step_55520 : Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log aux_sym_4786 (le_mul_of_one_le_left aux_sym_4786.le h_step_24230)
  have h_step_47018 : Real.log sc.T ≤ h_step_41925 := h_step_55520.trans hSt.hT
  have h_step_5984 : Real.log sc.T ≤ Real.log sc.Y := Real.log_le_log aux_sym_4786 (by linarith only [h_step_19523, h_step_33684, h_step_40926])
  have hn2 : (2 : ℝ) ≤ sc.n := by exact_mod_cast hSt.step.fld_2754
  have h_step_4250 : (sc.n : ℝ) ≤ h_step_41925 := AuxNs3152.aux_le_lem_493 (by linarith only [h_step_10141, h_step_5984]) (by positivity) hSt.aux_sym_4386
  have aux_sym_7077 := AuxNs3152.aux_le_lem_493 (by linarith only [h_step_10141, h_step_55520]) (by positivity) hSt.log_fld_44
  push_cast at aux_sym_7077
  have h_step_9951 : C * 10 ^ 7 ≤ sc.n := by
    linarith only [aux_sym_7077, Nat.le_ceil C, Nat.cast_nonneg (α := ℝ) c₁, Nat.cast_nonneg (α := ℝ) c₂, Nat.cast_nonneg (α := ℝ) c₃,
      Nat.cast_nonneg (α := ℝ) c₄, Nat.cast_nonneg (α := ℝ) h_step_17870, Nat.cast_nonneg (α := ℝ) aux_sym_3549,
      Nat.cast_nonneg (α := ℝ) cf]
  have h_step_40526 : (aux_sym_3549 : ℝ) + cf ≤ sc.n := by
    linarith only [aux_sym_7077, Nat.cast_nonneg (α := ℝ) ⌈C⌉₊, Nat.cast_nonneg (α := ℝ) c₁, Nat.cast_nonneg (α := ℝ) c₂,
      Nat.cast_nonneg (α := ℝ) c₃, Nat.cast_nonneg (α := ℝ) c₄, Nat.cast_nonneg (α := ℝ) h_step_17870]
  have hM : (Fintype.card (Φ × Fin (sc.n + 1)) : ℝ) ≤ Θ := hSt.step.names
  have hM1 : (1 : ℝ) ≤ Fintype.card (Φ × Fin (sc.n + 1)) := by exact_mod_cast Fintype.card_pos
  have hη := hSt.fld_2681
  have h_step_52513 : η ≤ 1 / 10000 := hSt.step.aux_sym_6187
  have h_step_16228 : η⁻¹ ≤ Θ := hSt.step.eta
  have hP : (2 : ℝ) ^ h₀ ≤ Θ := h_step_269.trans h_step_5602
  have hP1 : (1 : ℝ) ≤ 2 ^ h₀ := one_le_pow₀ (by norm_num)
  have h_step_37944 := AuxNs3152.card_eq_lem_157 Φ sc.n
  have aux_sym_7560 := Real.log_two_gt_d9
  have h_step_24669 := Real.log_two_lt_d9
  have h_step_42165 : (eq : ℝ) * Real.log 2 ≤ Θ := h_step_10765.trans h_step_5602
  have hK0 : (10 : ℝ) ^ 12 ≤ 10 ^ 12 * (C + 1) := by linarith only [aux_sym_9197]
  have h_step_18188 := Real.sqrt_nonneg (sc.n * (δ + δ₁ + Real.sqrt η))
  have hsr := Real.sqrt_nonneg (sc.n / 2 ^ h₀)
  obtain ⟨hKs, hKr⟩ := AuxNs3152.aux_le_lem_2462 hK0 (mul_nonneg (by positivity) h_step_18188) hsr h_step_21385
  have h_step_24146 := Real.sqrt_nonneg η
  have h_step_42362 : 2 ^ h₀ * (δ + Real.sqrt η) * 10 ^ 12 ≤ 1 :=
    (AuxNs3152.aux_le_lem_2462 hK0 (mul_nonneg (by positivity) (add_nonneg aux_sym_6035 h_step_24146)) le_rfl
      (by rw [add_zero, ← mul_assoc]; exact h_step_13652)).1
  have h_step_6769 : 0 ≤ o₁ sc := Real.rpow_nonneg aux_sym_4786.le _
  have h_step_44988 : o₁ sc * (Θ * 10 ^ 10) ≤ 1 := AuxNs3152.aux_le_lem_1439 aux_sym_8951 hΘ h_step_49754
  have h_step_10768 : (0 : ℝ) ≤ Θ := by linarith only [hΘ]
  have h_step_52051 : Θ * 10 ^ 200 ≤ sc.T ^ (1 / 1000 : ℝ) := by simpa using h_step_6458 1 (by norm_num)
  have aux_sym_1930 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have h_step_33394 : (sc.n : ℝ) ≤ Θ := h_step_4250.trans h_step_5602
  have h_step_46871 : (sc.n : ℝ) * 1000 ≤ Θ := by
    linarith only [mul_le_mul_of_nonneg_left (h_step_10141.trans h_step_5984) aux_sym_1930, hSt.aux_sym_4386, h_step_5602]
  have h_step_33223 : (10 : ℝ) ^ 7 ≤ Θ := by linarith only [h_step_9951, aux_sym_9197, h_step_33394]
  have h_step_53901 : (10 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ (by norm_num) (by norm_num)) aux_sym_8951
  have h_step_3905 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ aux_sym_9572 (by norm_num)
  have h_step_37385 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have h_step_38994 : Real.log sc.T ≤ Θ := h_step_47018.trans h_step_5602
  have h_step_21851 : η ≤ 1 := by linarith only [h_step_52513]
  have h_step_42399 := AuxNs3152.sqrt_le_lem_21 hη.le h_step_21851
  have h_step_54353 : 0 ≤ δ + δ₁ + Real.sqrt η := by linarith only [aux_sym_6035, h_step_10635, h_step_24146]
  have h_step_50033 : η ≤ Real.sqrt (sc.n * (δ + δ₁ + Real.sqrt η)) := by
    refine h_step_42399.trans (Real.sqrt_le_sqrt ?_)
    exact le_trans (h_step_42399.trans (by linarith only [aux_sym_6035, h_step_10635])) (le_mul_of_one_le_left h_step_54353 (by linarith only [hn2]))
  have h_step_9121 : o₁ sc ≤ η := AuxNs3152.aux_le_lem_4516 hη h_step_16228 h_step_6769 h_step_44988
  have hOr : o₁ sc ≤ Real.sqrt (sc.n / 2 ^ h₀) :=
    AuxNs3152.sqrt_le_lem_94 h_step_32248 (by linarith only [hn2]) (by positivity) hP h_step_6769 h_step_44988
  have h_step_33471 : o₁ sc ≤ 1 := by linarith only [h_step_9121, h_step_21851]
  have h_step_56121 : 10 ^ 5 * Real.log sc.T ^ 2 ≤ sc.n := by
    have hq : (sc.n : ℝ) ≤ eq := by exact_mod_cast hneq
    have e1 : (sc.n : ℝ) * (10 ^ 5 * Real.log sc.T ^ 2) ≤ sc.n * sc.n := by
      calc (sc.n : ℝ) * (10 ^ 5 * Real.log sc.T ^ 2) ≤ eq * (10 ^ 5 * Real.log sc.T ^ 2) :=
            mul_le_mul_of_nonneg_right hq (by positivity)
        _ = 10 ^ 5 * eq * Real.log sc.T ^ 2 := by ring
        _ ≤ sc.n ^ 2 := hnn
        _ = sc.n * sc.n := by ring
    exact le_of_mul_le_mul_left e1 (by linarith only [hn2])
  obtain ⟨aux_sym_2961, h_step_8996, h_step_2181⟩ := AuxNs3152.card_le_lem_388 Φ sc.n h₀ h_step_23650
  obtain ⟨s₁, hA₁⟩ := hE hx (hSt.mono hx (by omega) (by omega) le_rfl) hN hX h_step_5210 aux_sym_8118 aux_sym_3777 h_step_12408 h_step_11209 hD0 h_step_22431
    h_step_6475 h_step_52891 aux_sym_6035 hδ1 h_step_10635 h_step_21177 h_step_12390 h_step_31467 h_step_34675 h_step_10765 h_step_12373 he'' aux_sym_1439
  have h_step_3046 : ((2 ^ (h₀ + 1) * Fintype.card (aux_sym_4585 Φ (1 / 20) sc.n) : ℕ) : ℝ) ≤ Θ ^ 40 := by
    push_cast; rw [h_step_37944, pow_succ]; exact AuxNs3152.aux_sym_5592 hΘ (by positivity) hP (by positivity) hM aux_sym_1930 h_step_33394
  have h_step_3752 := AuxNs3481.pow (j := 40) hx (by norm_num) h_step_3046
    (hSt.mono (c' := c₂ * 40) (C₀' := C₂) hx (by omega) (by omega) le_rfl)
  have h_step_54620 : sc.T ^ (1 / 1000 : ℝ) / 32 ≤ U - Θ ^ 20 := by
    linarith only [aux_sym_8118, h_step_6458 20 (by norm_num), pow_nonneg h_step_10768 20]
  have h_step_6286 : U - Θ ^ 20 ≤ sc.T ^ (1 / 1000 : ℝ) / 2 := by linarith only [aux_sym_3777, pow_nonneg h_step_10768 20]
  have h_step_46862 : 0 ≤ (aux_sym_637 (1 / 20) sc.n + 1) * D +
      C * h * Fintype.card (aux_sym_4585 Φ (1 / 20) sc.n) * aux_sym_3513 (1 / 20) sc.n * (h_step_441 + 1) :=
    add_nonneg (mul_nonneg (by positivity) hD0) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (by linarith only [aux_sym_9197]) aux_sym_8602.le) (by positivity)) (by positivity)) (by linarith only [h_step_35033]))
  have h_step_37949 : (aux_sym_637 (1 / 20) sc.n + 1) * D +
      C * h * Fintype.card (aux_sym_4585 Φ (1 / 20) sc.n) * aux_sym_3513 (1 / 20) sc.n * (h_step_441 + 1) ≤ h * Θ ^ 40 := by
    rw [AuxNs3152.aux_eq_lem_12079, AuxNs3152.aux_eq_lem_7211, h_step_37944]
    exact AuxNs3152.aux_decl_247 hΘ aux_sym_9197 h_step_9951 h_step_33394 (by positivity) hM aux_sym_8602.le hD0 h_step_22431 h_step_35033 h_step_34675
  have h_step_44402 : 0 ≤ Θ ^ 2 * o + 2 * sc.T ^ (-(9 / 10 : ℝ)) :=
    add_nonneg (mul_nonneg (by positivity) h_step_6475) (mul_nonneg (by norm_num) (Real.rpow_nonneg aux_sym_4786.le _))
  have h_step_25801 : Θ ^ 2 * o + 2 * sc.T ^ (-(9 / 10 : ℝ)) ≤ sc.T ^ (-(1 / 2 : ℝ)) := AuxNs3152.aux_le_lem_3459 aux_sym_8951 hΘ h_step_49754 h_step_6475 h_step_52891
  have h_step_25947 : 0 ≤ Real.sqrt (400 * sc.n * (δ + δ₁ + Real.sqrt η)) := Real.sqrt_nonneg _
  have h_step_18562 : Real.sqrt (400 * sc.n * (δ + δ₁ + Real.sqrt η)) ≤ 1 := AuxNs3152.aux_decl_880 hP1 hKs
  have h_step_29282 : e'' ≤ eq := by omega
  have h_step_13580 : (e'' : ℝ) * Real.log 2 ≤ h_step_41925 :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_29282) (Real.log_nonneg one_le_two)) h_step_10765
  obtain ⟨e', h_step_4642, h_step_43535, s₂, hA₂⟩ := hS hx h_step_3752 (fun α => aux_lem_15050 hN α) le_rfl h_step_54620 h_step_6286
    (by positivity) le_rfl h_step_46862 h_step_37949 h_step_44402 h_step_25801 h_step_25947 h_step_18562 h_step_13580 (by omega) h_step_24058 s₁
  have h_step_18216 : 7 * sc.n + (G + 1) * sc.n ≤ e' := by linarith only [hG, h_step_43535]
  have h_step_53361 : e' ≤ eq := le_trans h_step_4642 h_step_29282
  have hqz : Real.log ((2 ^ e' : ℕ) : ℝ) ≤ eq * Real.log 2 := by
    push_cast; rw [Real.log_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_53361) (Real.log_nonneg one_le_two)
  have aux_sym_2439 : (0 : ℝ) ≤ eq * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg one_le_two)
  have h_step_33183 := (hW (w := w) (M := 0) (m := sc.n) (U := U - Θ ^ 20 - Θ ^ 40 + 30 * Real.log sc.T) hx
    (hSt.mono hx (by omega) (by omega) (Nat.zero_le _)) le_rfl
    (by linarith only [aux_sym_3777, htT, h_step_38994, h_step_52051, pow_nonneg h_step_10768 20, pow_nonneg h_step_10768 40, aux_sym_9449]))
  have h_step_44514 : sc.e ≤ (sc.T ^ aux_sym_3549)⁻¹ := he.trans (inv_anti₀ (pow_pos aux_sym_4786 _) (pow_le_pow_right₀ aux_sym_9572 (by omega)))
  have h_step_35775 : 5 * sc.n * Real.log 2 ≤ Real.log ((2 ^ e' : ℕ) : ℝ) := by
    push_cast; rw [Real.log_pow]
    have h5 : 5 * sc.n ≤ e' := le_trans (by omega) (le_trans (Nat.le_add_right _ _) h_step_18216)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h5) (Real.log_nonneg one_le_two)
  have aux_sym_10234 : 1 ≤ (eq : ℝ) * Real.log 2 := by
    have h_step_54553 : (2 : ℝ) ≤ eq := by exact_mod_cast (le_trans hSt.step.fld_2754 hneq)
    linarith only [mul_le_mul h_step_54553 aux_sym_7560.le (by norm_num) (Nat.cast_nonneg eq)]
  have h_step_8098 : (Fintype.card (aux_sym_4585 Φ (1 / 20) sc.n × Fin (2 ^ h₀)) : ℝ) =
      Fintype.card (Φ × Fin (sc.n + 1)) * (1200 * sc.n + 1) * 2 ^ h₀ := by
    rw [Fintype.card_prod (aux_sym_4585 Φ (1 / 20) sc.n), Fintype.card_fin]; push_cast; rw [h_step_37944]
  have hct := AuxNs3152.aux_sym_1771 hΘ (by positivity) hM aux_sym_1930 h_step_33394 (by positivity) hP aux_sym_2439 h_step_42165
  have h_step_16653 : (Fintype.card (aux_sym_4585 Φ (1 / 20) sc.n × Fin (2 ^ h₀)) : ℝ) * (eq * Real.log 2) ≤
      sc.T ^ (1 / 1000 : ℝ) := by
    rw [h_step_8098]; linarith only [hct, h_step_6458 110 (by norm_num), aux_sym_9449]
  have h_step_55692 : (Fintype.card (aux_sym_4585 Φ (1 / 20) sc.n × Fin (2 ^ h₀)) : ℝ) * (eq * Real.log 2) ≤ sc.T :=
    le_trans h_step_16653 (by linarith only [htT, aux_sym_9449])
  have h_step_52766 : (Θ ^ 40) ^ 4 ≤ sc.T / 2 := by
    rw [← pow_mul]; linarith only [h_step_6458 160 (by norm_num), htT, aux_sym_9449]
  have hdk := AuxNs3152.aux_sym_6987 hΘ (by positivity) hP h_step_46862 h_step_37949 h_step_24230 (h_step_6458 41 (by norm_num))
  have h_step_43670 : h * sc.T ^ (1 / 1000 : ℝ) ≤ h * sc.T ^ 2 :=
    mul_le_mul_of_nonneg_left (by linarith only [htT, aux_sym_9449, h_step_3905]) aux_sym_8602.le
  have h_step_41247 : 2 ^ h₀ * ((aux_sym_637 (1 / 20) sc.n + 1) * D +
      C * h * Fintype.card (aux_sym_4585 Φ (1 / 20) sc.n) * aux_sym_3513 (1 / 20) sc.n * (h_step_441 + 1) + h) ≤
      h * sc.T ^ 2 / 10 ^ 10 := by
    have h_step_54353 : 0 ≤ 2 ^ h₀ * ((aux_sym_637 (1 / 20) sc.n + 1) * D +
      C * h * Fintype.card (aux_sym_4585 Φ (1 / 20) sc.n) * aux_sym_3513 (1 / 20) sc.n * (h_step_441 + 1) + h) :=
      mul_nonneg (by positivity) (add_nonneg h_step_46862 aux_sym_8602.le)
    linarith only [hdk, h_step_43670, h_step_54353]
  have h_step_51167 : Real.log ((2 ^ e' : ℕ) : ℝ) + 30 * Real.log sc.T ≤ U - Θ ^ 20 - Θ ^ 40 := by
    linarith only [hqz, h_step_42165, h_step_38994, aux_sym_8118, h_step_52051, h_step_6458 20 (by norm_num), h_step_6458 40 (by norm_num), aux_sym_9449]
  have hh₀ : (h₀ : ℝ) ≤ Θ := le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) hP
  have h_step_54076 : (aux_sym_3549 : ℝ) ≤ Θ := by linarith only [h_step_40526, h_step_33394, Nat.cast_nonneg (α := ℝ) cf]
  have aux_sym_8200 : ((aux_sym_3549 : ℝ) + 60 + 30 * h₀) * Real.log sc.T ≤ 91 * Θ ^ 2 := by
    calc ((aux_sym_3549 : ℝ) + 60 + 30 * h₀) * Real.log sc.T ≤ (91 * Θ) * Θ :=
          mul_le_mul (by linarith only [h_step_54076, hh₀, hΘ]) h_step_38994 h_step_37385 (by linarith only [hΘ])
      _ = 91 * Θ ^ 2 := by ring
  have h_step_15378 : 3 * sc.n * Real.log sc.Y + (aux_sym_3549 + 60 + 30 * h₀) * Real.log sc.T ≤ U - Θ ^ 20 - Θ ^ 40 := by
    linarith only [hSt.aux_sym_4386, h_step_5602, aux_sym_8200, aux_sym_8118, h_step_52051, h_step_6458 20 (by norm_num), h_step_6458 40 (by norm_num), h_step_6458 2 (by norm_num), aux_sym_9449]
  have hUt : U - Θ ^ 20 - Θ ^ 40 + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by
    linarith only [aux_sym_3777, h_step_38994, h_step_52051, pow_nonneg h_step_10768 20, pow_nonneg h_step_10768 40, aux_sym_9449]
  obtain ⟨s₃, h_step_6807⟩ := h_step_16045 h_step_50137 h_step_44514 h_step_33183.1 (fun α => aux_lem_27489 h₀ (fun x => aux_lem_15050 hN x) α)
    hN.h_pos hN.fld_2639 h_step_23650 h_step_35775 hqz aux_sym_10234 h_step_33183.2 h_step_16653 h_step_5876 h_step_52766 h_step_55692 h_step_41247 h_step_51167 h_step_15378 hUt s₂
  have h_step_27520 := hU (w := w) (M := 0) (m := sc.n) (k₀ := 0)
    (U := U - Θ ^ 20 - Θ ^ 40 - 10 * Real.log sc.T + 30 * Real.log sc.T) hx
    (hSt.mono hx (by omega) (by omega) (Nat.zero_le _)) le_rfl
    (by simp only [Int.cast_zero, zero_mul, neg_zero, Real.exp_zero]; linarith only [hSt.fld_1884]) le_rfl
    (by linarith only [aux_sym_3777, h_step_38994, h_step_52051, pow_nonneg h_step_10768 20, pow_nonneg h_step_10768 40, aux_sym_9449, h_step_37385])
  have hef : sc.e ≤ (sc.T ^ cf)⁻¹ := he.trans (inv_anti₀ (pow_pos aux_sym_4786 _) (pow_le_pow_right₀ aux_sym_9572 (by omega)))
  have h_step_21241 : Real.log (8 * Real.exp (-((0 : ℤ) * η))) = 3 * Real.log 2 := by
    simp only [Int.cast_zero, zero_mul, neg_zero, Real.exp_zero, mul_one]
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have h_step_46997 : (sc.n * Real.log (8 * Real.exp (-((0 : ℤ) * η))) + sc.n : ℝ) ≤ Real.log ((2 ^ e' : ℕ) : ℝ) := by
    rw [h_step_21241]; push_cast; rw [Real.log_pow]
    have h7 : ((7 * sc.n : ℕ) : ℝ) * Real.log 2 ≤ (e' : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast le_trans (Nat.le_add_right _ _) h_step_18216) (Real.log_nonneg one_le_two)
    push_cast at h7
    linarith only [h7, mul_le_mul_of_nonneg_left aux_sym_7560.le aux_sym_1930, aux_sym_1930]
  have aux_sym_2136 : ∀ s ≤ sc.n, (sc.n * Real.log (8 * Real.exp (-((0 : ℤ) * η))) + sc.n : ℝ) ≤
      ((6 * sc.n + (G + 1) * s : ℕ) : ℝ) * Real.log 2 := by
    intro s hs
    rw [h_step_21241]; push_cast
    have : (6 * sc.n : ℝ) * Real.log 2 ≤ (6 * sc.n + (G + 1) * s) * Real.log 2 :=
      mul_le_mul_of_nonneg_right (by have : (0 : ℝ) ≤ (G + 1) * s := by positivity
                                     linarith only [this]) (Real.log_nonneg one_le_two)
    linarith only [this, mul_le_mul_of_nonneg_left aux_sym_7560.le aux_sym_1930, aux_sym_1930]
  have aux_sym_2708 : sc.T ^ 4 ≤ (2 : ℝ) ^ sc.n := by
    have hq : 1000 * Real.log sc.T ≤ Real.log sc.T ^ 2 := by
      linarith only [mul_le_mul_of_nonneg_right h_step_10141 h_step_37385]
    have hl : Real.log (sc.T ^ 4) ≤ Real.log ((2 : ℝ) ^ sc.n) := by
      rw [Real.log_pow, Real.log_pow]; push_cast
      linarith only [h_step_56121, hq, h_step_37385, mul_le_mul_of_nonneg_left aux_sym_7560.le aux_sym_1930]
    exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hl
  have h_step_30995 : ∀ s ≤ sc.n, (2 : ℝ) ^ (6 * sc.n + (G + 1) * s) * sc.T ^ 4 ≤ ((2 ^ e' : ℕ) : ℝ) := by
    intro s hs
    rw [Nat.cast_pow, Nat.cast_ofNat]
    have h_step_22058 : (G + 1) * s ≤ (G + 1) * sc.n := Nat.mul_le_mul_left _ hs
    have hle : 6 * sc.n + (G + 1) * s + sc.n ≤ e' := by linarith only [h_step_22058, h_step_18216]
    calc (2 : ℝ) ^ (6 * sc.n + (G + 1) * s) * sc.T ^ 4 ≤ 2 ^ (6 * sc.n + (G + 1) * s) * 2 ^ sc.n :=
          mul_le_mul_of_nonneg_left aux_sym_2708 (by positivity)
      _ = 2 ^ (6 * sc.n + (G + 1) * s + sc.n) := (pow_add _ _ _).symm
      _ ≤ 2 ^ e' := pow_le_pow_right₀ (by norm_num) hle
  have h_step_35174 : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ h_step_32248) hN1
  have h_step_3412 : 1 ≤ N := by exact_mod_cast h_step_35174
  have h_step_30974 : (Fintype.card (auxDef_13603 Φ (1 / 20) sc.n h₀ × Fin (sc.n + 1)) : ℝ) * (eq * Real.log 2) ≤
      sc.T ^ (1 / 10 ^ 5 : ℝ) := by
    have e1 := mul_le_mul_of_nonneg_right h_step_8996 aux_sym_2439
    have e2 : Θ ^ 110 ≤ Θ ^ 1000 := pow_le_pow_right₀ h_step_32248 (by norm_num)
    linarith only [e1, hct, e2, hps, Real.rpow_nonneg aux_sym_4786.le (1 / 10 ^ 5 : ℝ)]
  have h_step_41961 : (N * Fintype.card (auxDef_13603 Φ (1 / 20) sc.n h₀ × Fin (sc.n + 1)) : ℝ) * (eq * Real.log 2) ≤
      sc.T ^ (1 / 1000 : ℝ) := by
    rw [mul_assoc]; exact AuxNs3152.aux_sym_4826 aux_sym_9572 (Nat.cast_nonneg _) hN2 (mul_nonneg (by positivity) aux_sym_2439) h_step_30974
  have h_step_38920 : (N * Fintype.card (auxDef_13603 Φ (1 / 20) sc.n h₀ × Fin (sc.n + 1)) : ℝ) * (eq * Real.log 2) ≤
      sc.T := le_trans h_step_41961 (by linarith only [htT, aux_sym_9449])
  have h_step_44574 : (N : ℝ) ≤ sc.T := by
    refine le_trans hN2 ?_
    have := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (show (1 / 2000 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have h_step_50920 : (Θ ^ 40) ^ 4 + sc.T⁻¹ ≤ sc.T / 2 := by
    rw [← pow_mul]; have := inv_le_one_of_one_le₀ aux_sym_9572
    linarith only [h_step_6458 160 (by norm_num), htT, aux_sym_9449, this, h_step_53901]
  have h_step_38831 : ((Θ ^ 40) ^ 4 + sc.T⁻¹) ^ 2 ≤ N := AuxNs3152.aux_le_lem_1505 hΘ aux_sym_9572 hN1
  have h_step_20808 : 0 ≤ 800 * (2 ^ h₀ * (Real.sqrt (400 * sc.n * (δ + δ₁ + Real.sqrt η)) + η) +
      Real.sqrt (sc.n / 2 ^ h₀)) + o₁ sc :=
    add_nonneg (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (by positivity)
      (add_nonneg (Real.sqrt_nonneg _) hη.le)) (Real.sqrt_nonneg _))) h_step_6769
  have h_step_28680 : 800 * (2 ^ h₀ * (Real.sqrt (400 * sc.n * (δ + δ₁ + Real.sqrt η)) + η) +
      Real.sqrt (sc.n / 2 ^ h₀)) + o₁ sc ≤ 2 := AuxNs3152.sqrt_le_lem_84 hP1 hη.le h_step_50033 hKs hsr hKr h_step_33471
  have h_step_23351 : 0 ≤ Θ ^ 40 * (Θ ^ 2 * o + 2 * sc.T ^ (-(9 / 10 : ℝ))) + sc.T ^ (-(9 / 10 : ℝ)) + 2 * sc.T⁻¹ :=
    add_nonneg (add_nonneg (mul_nonneg (by positivity) h_step_44402) (Real.rpow_nonneg aux_sym_4786.le _))
      (mul_nonneg (by norm_num) (inv_nonneg.mpr aux_sym_4786.le))
  have h_step_19487 : Θ ^ 40 * (Θ ^ 2 * o + 2 * sc.T ^ (-(9 / 10 : ℝ))) + sc.T ^ (-(9 / 10 : ℝ)) + 2 * sc.T⁻¹ ≤ 1 :=
    AuxNs3152.aux_le_lem_10050 aux_sym_8951 hΘ h_step_49754 h_step_44402 h_step_25801
  have h_step_14260 := MeasureIntegrableNs22.sqrt_card_le_lem_7 h_step_50137 h_step_24230 hSt.fld_2681 (hSt.step.aux_sym_6187.trans_eq (by norm_num)) h_step_20808 s₃
  have aux_sym_2854 : (Fintype.card (auxDef_13603 Φ (1 / 20) sc.n h₀ × Fin (sc.n + 1)) : ℝ) ≤ Θ ^ 4 := by
    have e1 : (Fintype.card (Φ × Fin (sc.n + 1)) : ℝ) * (1200 * sc.n + 1) * 2 ^ h₀ ≤ Θ * (1201 * Θ) * Θ := by
      gcongr; linarith only [h_step_33394, h_step_32248]
    have e2 : Θ * (1201 * Θ) * Θ ≤ Θ ^ 4 := by
      have h3 : 0 ≤ Θ ^ 3 := by positivity
      have : Θ * (1201 * Θ) * Θ = 1201 * Θ ^ 3 := by ring
      rw [this, show Θ ^ 4 = Θ ^ 3 * Θ by ring]
      linarith only [mul_le_mul_of_nonneg_left (show (1201 : ℝ) ≤ Θ by linarith only [h_step_33223]) h3]
    linarith only [h_step_8996, e1, e2]
  have h_step_47510 := AuxNs3152.aux_sym_2804 aux_sym_8951 hΘ hps htT h_step_35174 hN2 (Nat.cast_nonneg _) aux_sym_2854 aux_sym_1930
    (by linarith only [h_step_46871, hΘ]) h_step_20808 h_step_28680 h_step_23351 h_step_19487 h_step_37385 h_step_38994
  have hlg := AuxNs3152.log_lem_12 aux_sym_8951 h_step_36435
  have h_step_18960 : 0 ≤ Real.log (h * sc.T ^ 2) := Real.log_nonneg (one_le_mul_of_one_le_of_one_le h_step_24230 (one_le_pow₀ aux_sym_9572))
  have h_step_8961 : (N : ℝ) * (2 ^ h₀ * ((aux_sym_637 (1 / 20) sc.n + 1) * D +
      C * h * Fintype.card (aux_sym_4585 Φ (1 / 20) sc.n) * aux_sym_3513 (1 / 20) sc.n * (h_step_441 + 1) + h) +
      sc.T ^ 6 * Real.log (h * sc.T ^ 2)) + sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤ h * sc.T ^ 2 / 10 ^ 10 := by
    have h_step_54353 : 0 ≤ 2 ^ h₀ * ((aux_sym_637 (1 / 20) sc.n + 1) * D +
      C * h * Fintype.card (aux_sym_4585 Φ (1 / 20) sc.n) * aux_sym_3513 (1 / 20) sc.n * (h_step_441 + 1) + h) :=
      mul_nonneg (by positivity) (add_nonneg h_step_46862 aux_sym_8602.le)
    refine AuxNs3152.aux_le_lem_6589 aux_sym_9572 (Nat.cast_nonneg _) h_step_44574 h_step_54353 ?_ h_step_18960 hlg
    have h_step_23382 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by linarith only [htT, aux_sym_9449]
    calc _ ≤ (2 ^ h₀ * ((aux_sym_637 (1 / 20) sc.n + 1) * D +
          C * h * Fintype.card (aux_sym_4585 Φ (1 / 20) sc.n) * aux_sym_3513 (1 / 20) sc.n * (h_step_441 + 1) + h) * 10 ^ 150) * sc.T := by
          have := mul_le_mul_of_nonneg_left (show (10 : ℝ) ^ 20 ≤ 10 ^ 150 by norm_num) (mul_nonneg h_step_54353 aux_sym_4786.le)
          linarith only [this]
      _ ≤ (h * sc.T ^ (1 / 1000 : ℝ)) * sc.T := mul_le_mul_of_nonneg_right hdk aux_sym_4786.le
      _ ≤ (h * sc.T) * sc.T := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_step_23382 aux_sym_8602.le) aux_sym_4786.le
      _ = h * sc.T ^ 2 := by ring
  have h_step_39205 : 1 ≤ (800 * (2 ^ h₀ * (Real.sqrt (400 * sc.n * (δ + δ₁ + Real.sqrt η)) + η) +
      Real.sqrt (sc.n / 2 ^ h₀)) + o₁ sc) * Real.sqrt (Fintype.card (auxDef_13603 Φ (1 / 20) sc.n h₀ × Fin (sc.n + 1))) +
      Real.sqrt (Fintype.card (auxDef_13603 Φ (1 / 20) sc.n h₀ × Fin (sc.n + 1)) * (sc.n + 1)) +
      (Θ ^ 40 * (Θ ^ 2 * o + 2 * sc.T ^ (-(9 / 10 : ℝ))) + sc.T ^ (-(9 / 10 : ℝ)) + 2 * sc.T⁻¹) := by
    have hs1 : 1 ≤ Real.sqrt (Fintype.card (auxDef_13603 Φ (1 / 20) sc.n h₀ × Fin (sc.n + 1)) * (sc.n + 1)) := by
      rw [Real.one_le_sqrt]; exact one_le_mul_of_one_le_of_one_le aux_sym_2961 (by linarith only [aux_sym_1930])
    have := mul_nonneg h_step_20808 (Real.sqrt_nonneg (Fintype.card (auxDef_13603 Φ (1 / 20) sc.n h₀ × Fin (sc.n + 1)) : ℝ))
    linarith only [hs1, this, h_step_23351]
  have h_step_5119 : Real.log ((2 ^ e' : ℕ) : ℝ) + 40 * Real.log sc.T ≤ U - Θ ^ 20 - Θ ^ 40 - 10 * Real.log sc.T := by
    linarith only [hqz, h_step_42165, h_step_38994, aux_sym_8118, h_step_52051, h_step_6458 20 (by norm_num), h_step_6458 40 (by norm_num), aux_sym_9449]
  have h_step_17391 : 3 * sc.n * Real.log sc.Y + (cf + 60) * Real.log sc.T ≤
      U - Θ ^ 20 - Θ ^ 40 - 10 * Real.log sc.T := by
    have hcf : (cf : ℝ) ≤ Θ := by linarith only [h_step_40526, h_step_33394, Nat.cast_nonneg (α := ℝ) aux_sym_3549]
    have h_step_47187 : ((cf : ℝ) + 60) * Real.log sc.T ≤ 61 * Θ ^ 2 := by
      calc ((cf : ℝ) + 60) * Real.log sc.T ≤ (61 * Θ) * Θ :=
            mul_le_mul (by linarith only [hcf, hΘ]) h_step_38994 h_step_37385 (by linarith only [hΘ])
        _ = 61 * Θ ^ 2 := by ring
    linarith only [hSt.aux_sym_4386, h_step_5602, h_step_47187, aux_sym_8118, h_step_52051, h_step_38994, h_step_6458 20 (by norm_num), h_step_6458 40 (by norm_num),
      h_step_6458 2 (by norm_num), aux_sym_9449]
  have h_step_14538 : U - Θ ^ 20 - Θ ^ 40 - 10 * Real.log sc.T + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by
    linarith only [aux_sym_3777, h_step_38994, h_step_52051, pow_nonneg h_step_10768 20, pow_nonneg h_step_10768 40, aux_sym_9449, h_step_37385]
  have aux_sym_2979 : sc.T ^ 6 * Real.log (h * sc.T ^ 2) * 10 ^ 12 ≤ h := by
    have aux_sym_10464 : 0 < sc.T ^ 2 := by positivity
    have : sc.T ^ 6 * Real.log (h * sc.T ^ 2) * 10 ^ 12 * sc.T ^ 2 ≤ h * sc.T ^ 2 := by
      have e : sc.T ^ 6 * Real.log (h * sc.T ^ 2) * 10 ^ 12 * sc.T ^ 2 = sc.T ^ 8 * Real.log (h * sc.T ^ 2) * 10 ^ 12 := by ring
      rw [e]; exact hlg
    exact le_of_mul_le_mul_right this aux_sym_10464
  haveI := aux_nonempty_lem_7 (r := sc.n) h_step_23650
  haveI : Nonempty (auxDef_13603 Φ (1 / 20) sc.n h₀) := inferInstanceAs (Nonempty (Φ × _))
  obtain ⟨S', h_step_25145⟩ := h_step_20527 (e := fun s => 6 * sc.n + (G + 1) * s) N
    (E := 10 ^ 12 * (C + 1) * (aux_sym_8165 + sc.n * h_step_441 + sc.n)) (ρ := sc.n)
    (o' := Real.sqrt N * Θ ^ 200 * (o + sc.T ^ (-(9 / 10 : ℝ))))
    (ε' := 10 ^ 12 * (C + 1) * (2 ^ h₀ * Real.sqrt (sc.n * (δ + δ₁ + Real.sqrt η)) + Real.sqrt (sc.n / 2 ^ h₀)))
    h_step_50137 hef h_step_27520.1 (fun α => aux_lem_17260 hSt.fld_2681 (hSt.step.aux_sym_6187.trans_eq (by norm_num)) le_rfl α)
    hN.h_pos h_step_46997 hqz aux_sym_10234 h_step_27520.2 aux_sym_2136 h_step_30995 h_step_5876 h_step_3412 h_step_41961 h_step_38920 h_step_44574 h_step_50920 h_step_38831 h_step_47510 h_step_8961 h_step_39205 h_step_5119 h_step_17391 h_step_14538
    (by rw [AuxNs3152.aux_eq_lem_12079, AuxNs3152.aux_eq_lem_7211, h_step_37944]
        exact AuxNs3152.aux_le_lem_4722 hP1 h_step_35174 hM1 hn2 aux_sym_9197 aux_sym_8602 hD0 h_step_36394 h_step_15973 h_step_35033 h_step_2181 h_step_18960 aux_sym_2979)
    (AuxNs3152.sqrt_le_lem_28 h_step_35174 aux_sym_2961 hn2 (by exact_mod_cast hneq) aux_sym_2439 (by linarith only [mul_le_mul_of_nonneg_left h_step_24669.le (Nat.cast_nonneg (α := ℝ) eq), Nat.cast_nonneg (α := ℝ) eq])
      h_step_20808 h_step_28680 h_step_23351 h_step_19487 h_step_10141 hnn)
    (AuxNs3152.sqrt_le_lem_58 aux_sym_8951 hΘ h_step_49754 h_step_35174 h_step_6475)
    (AuxNs3152.sqrt_le_lem_32 hK0 hP1 hη.le h_step_50033 hsr h_step_6769 hOr) s₃ h_step_14260
  have h_step_12356 : o₁ sc ≤ Real.sqrt η := h_step_9121.trans h_step_42399
  have h_step_19018 : Θ ^ 499 * 100 ≤ Θ ^ 500 := by
    rw [show Θ ^ 500 = Θ ^ 499 * Θ by ring]; exact mul_le_mul_of_nonneg_left hΘ (by positivity)
  refine ⟨S', of_nnreal_lem_6 ?_ ?_ (h_step_25145 _ (h_step_6807 _ (hA₂ _ (by positivity) hA₁)))⟩
  · have a1 : Θ ^ 20 ≤ Θ ^ 499 := pow_le_pow_right₀ h_step_32248 (by norm_num)
    have a2 : Θ ^ 40 ≤ Θ ^ 499 := pow_le_pow_right₀ h_step_32248 (by norm_num)
    have a3 : Θ ≤ Θ ^ 499 := le_self_pow₀ h_step_32248 (by norm_num)
    linarith only [a1, a2, a3, h_step_19018, h_step_38994, pow_nonneg h_step_10768 499]
  · rw [pow_succ]
    exact AuxNs3152.sqrt_le_lem_78 hK0 hP1 aux_sym_6035 hη.le h_step_21851 h_step_6769 h_step_12356

end aux_sym_10207.AuxNs200.AuxNs5531
