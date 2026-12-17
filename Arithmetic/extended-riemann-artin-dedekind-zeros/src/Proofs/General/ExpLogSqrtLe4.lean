module

public import Proofs.Measure.MeasureZmodDist26
public import Proofs.General.LogSqrtLe11
public import Proofs.General.ExpLogSqrtLe16

@[expose] public section

open scoped NNReal

noncomputable section

namespace aux_sym_10207.aux_sym_5838.AuxNs5434

open aux_sym_10207.aux_sym_5838.AuxNs5434.AuxNs887

set_option maxHeartbeats 800000 in
theorem exp_log_le_lem_73 (C : ℝ) (aux_sym_6769 cN : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ {T Θ h η ϖ J o ε h_step_27043 R D z ℓ Hn aux_sym_9003 A h_step_4431 : ℝ} {t : ℝ≥0} {k M m a : ℕ},
    100 ≤ Real.log T → Real.log T ≤ Θ → Θ ^ c ≤ T → T ^ c ≤ h → T ^ c ≤ (t : ℝ) → (t : ℝ) ≤ h →
    16 * h ≤ k * (t : ℝ) → 3 ≤ k → (k : ℝ) ≤ T ^ (1 / 1000 : ℝ) →
    T ^ (-(1 / 2 : ℝ)) ≤ η → η ≤ Θ ^ (-(c : ℝ)) →
    4 ≤ J → J ≤ T → 0 ≤ ϖ → ϖ ^ 2 = 10 * Real.log J / J → (k : ℝ) * Θ ^ c * ϖ ≤ 1 →
    0 ≤ o → o ≤ T ^ (-(1 / 2 : ℝ)) → 0 ≤ h_step_27043 → h_step_27043 ≤ T⁻¹ → 0 ≤ ε → ε ≤ 1 →
    1 ≤ M → (M : ℝ) * z ≤ T ^ (1 / 1000 : ℝ) → 1 ≤ z → z ≤ Θ → (m : ℝ) ≤ Θ →
    0 ≤ R → R / Real.sqrt M ≤ Θ → 1 ≤ ℓ → ℓ ≤ Θ → 1 ≤ Hn → Real.log (2 * Hn) ≤ Θ →
    0 ≤ aux_sym_9003 → aux_sym_9003 ≤ 1 → 1 / 2 ≤ A → A ≤ 1 → 0 ≤ h_step_4431 → 1 ≤ a → a ≤ 2 →
    ∃ b R₀ : ℕ, 1 ≤ b ∧ b ∣ R₀ ∧
      (t : ℝ) * (R + 100 * Real.sqrt (M * z) * ℓ + 5) ≤ R₀ ∧
      (R₀ : ℝ) ≤ (t : ℝ) * (R + 200 * Real.sqrt (M * z) * ℓ + 6) ∧
      R₀ / (t : ℝ) + o + 3 * h_step_27043 + 5 / t + 300 * Real.sqrt (M * z) * ℓ ≤ R + 600 * Real.sqrt (M * z) * ℓ ∧
      ∀ (h_step_31792 aux_sym_10325 η' S S' h_step_49503 : ℝ),
        h_step_31792 ≤ k * t * (D + h_step_49503) →
        aux_sym_10325 ≤ (k * ((t : ℝ) * (Real.sqrt S + (ε + 2 * ϖ + aux_sym_9003) * Real.sqrt M)) - η') * η' +
          (k * ((t : ℝ) * (Real.sqrt S + (ε + 2 * ϖ + aux_sym_9003) * Real.sqrt M)) - η') ^ 2 / (2 * k) →
        0 ≤ η' →
        k * t * (Real.sqrt S' - (ε + Θ ^ cN * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt aux_sym_9003)) * Real.sqrt M) ≤ η' →
        3 / 4 * Real.sqrt S ≤ Real.sqrt S' → Real.sqrt S' ≤ Real.sqrt S → S ≤ m * M →
        k * t * (S - S') / 2 ≤ A * h * h_step_4431 + 2 * h * η * M →
        (h_step_31792 + Real.log a * aux_sym_10325 +
                 12 * R₀ * k ^ 2 * Real.log (2 * ⌈Hn⌉₊) *
                   (2 * ((t : ℝ) * (o + 3 * h_step_27043) + 4 + t * (ε + 9 * ϖ + 20 / T) * Real.sqrt M +
                     Real.sqrt (nnrealDef_210 aux_sym_6769 Θ M ⌊T ^ (1 / 100 : ℝ)⌋₊ h ϖ t T) / ⌊T ^ (1 / 100 : ℝ)⌋₊) + b) +
                 4 * R₀ * k ^ 2 * Real.log (2 * ⌈Hn⌉₊) * nnrealDef_210 aux_sym_6769 Θ M ⌊T ^ (1 / 100 : ℝ)⌋₊ h ϖ t T /
                   ((⌊T ^ (1 / 100 : ℝ)⌋₊ : ℝ) * b) +
                 C * k * (2 * R₀ : ℕ) ^ 2 * Real.log (Real.exp 1 * k) +
                 C * k ^ 2 * (2 * R₀ : ℕ) * Real.log (2 * a * ⌈Hn⌉₊ * k * (2 * R₀ : ℕ))) / (k * t) ≤
          D + h_step_49503 + A * h * h_step_4431 * Real.log a +
            M * Θ ^ c * (k * t * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt aux_sym_9003) + t + Real.sqrt (k * (k * t) * h * ϖ) +
              (k * t + h) * T ^ (-(1 / 300 : ℝ))) := by
  obtain ⟨aux_sym_1629, h_step_23429⟩ : ∃ n : ℕ, |C| ≤ n := ⟨⌈|C|⌉₊, Nat.le_ceil _⟩
  refine ⟨3000 * (aux_sym_6769 + cN + aux_sym_1629 + 20), fun c hc => ?_⟩
  intro T Θ h η ϖ J o ε h_step_27043 R D z ℓ Hn aux_sym_9003 A h_step_4431 t k M m a h_step_8625 hΘ h_step_41210 h_step_6216 h_step_23726 h_step_7003 hhk aux_sym_9068 h_step_33949 h_step_21851 h_step_29774
    aux_sym_10873 aux_sym_10182 h_step_47700 h_step_24495 h_step_48617 h_step_6475 ho aux_sym_6035 hδ hε0 aux_sym_3785 hM1 h_step_12873 aux_sym_10234 h_step_51072 h_step_22233 h_step_12408 h_step_14193 h_step_47870 h_step_506 h_step_12313 h_step_43533 h_step_3572 h_step_20455
    hA1 hA2 h_step_12383 aux_sym_4153 aux_sym_2090
  have h_step_55273 : (aux_sym_6769 + cN + aux_sym_1629 + 20) * 3000 ≤ c := (Nat.mul_comm _ _).trans_le hc
  have hc1 : aux_sym_6769 + cN + aux_sym_1629 + 20 ≤ c := le_trans (Nat.le_mul_of_pos_right _ (by norm_num)) h_step_55273
  clear hc
  have h_step_16016 : (100 : ℝ) ≤ Θ := le_trans h_step_8625 hΘ
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_23845 : (0 : ℝ) < Θ := by linarith
  have aux_sym_4786 : 0 < T := lt_of_lt_of_le (pow_pos h_step_23845 c) h_step_41210
  have h_step_7883 : ∀ j : ℕ, j ≤ c → Θ ^ j ≤ Θ ^ c := fun j hj => pow_le_pow_right₀ h_step_36657 hj
  have h_step_34892 : ∀ j : ℕ, j + 4 ≤ c → 10 ^ 8 * Θ ^ j ≤ Θ ^ c := by
    intro j hj
    have e1 : (10 : ℝ) ^ 8 ≤ Θ ^ 4 := by
      calc (10 : ℝ) ^ 8 = 100 ^ 4 := by norm_num
        _ ≤ Θ ^ 4 := pow_le_pow_left₀ (by norm_num) h_step_16016 4
    calc (10 : ℝ) ^ 8 * Θ ^ j ≤ Θ ^ 4 * Θ ^ j := mul_le_mul_of_nonneg_right e1 (pow_nonneg h_step_23845.le _)
      _ = Θ ^ (j + 4) := by ring
      _ ≤ Θ ^ c := h_step_7883 _ hj
  set u := T ^ (1 / 3000 : ℝ) with h_step_24134
  have hu0 : 0 < u := Real.rpow_pos_of_pos aux_sym_4786 _
  have h_step_51652 : ∀ n : ℕ, u ^ n = T ^ ((n : ℝ) / 3000) := by
    intro n
    rw [h_step_24134, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]
    congr 1
    ring
  have h_step_73 : T = u ^ 3000 := by rw [h_step_51652]; norm_num
  have h_step_47979 : T ^ (1 / 1000 : ℝ) = u ^ 3 := by rw [h_step_51652]; norm_num
  have h_step_40367 : T ^ (1 / 100 : ℝ) = u ^ 30 := by rw [h_step_51652]; norm_num
  have h_step_1006 : T ^ (-(1 / 300 : ℝ)) = (u ^ 10)⁻¹ := by rw [Real.rpow_neg aux_sym_4786.le, h_step_51652]; norm_num
  have h2 : T ^ (-(1 / 2 : ℝ)) = (u ^ 1500)⁻¹ := by rw [Real.rpow_neg aux_sym_4786.le, h_step_51652]; norm_num
  have h_step_32386 : Θ ^ (aux_sym_6769 + cN + aux_sym_1629 + 20) ≤ u := by
    have e1 : (Θ ^ (aux_sym_6769 + cN + aux_sym_1629 + 20)) ^ 3000 ≤ u ^ 3000 := by
      calc (Θ ^ (aux_sym_6769 + cN + aux_sym_1629 + 20)) ^ 3000 = Θ ^ ((aux_sym_6769 + cN + aux_sym_1629 + 20) * 3000) := (pow_mul Θ _ 3000).symm
        _ ≤ Θ ^ c := h_step_7883 _ h_step_55273
        _ ≤ T := h_step_41210
        _ = u ^ 3000 := h_step_73
    exact (pow_le_pow_iff_left₀ (pow_nonneg h_step_23845.le _) hu0.le (by norm_num)).1 e1
  clear h_step_55273
  have h_step_30770 : Θ ≤ u := le_trans (le_self_pow₀ h_step_36657 (by omega)) h_step_32386
  have h_step_47965 : (100 : ℝ) ≤ u := le_trans h_step_16016 h_step_30770
  have hu1 : (1 : ℝ) ≤ u := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ T := by rw [h_step_73]; exact one_le_pow₀ hu1
  have h_step_20352 : (4 : ℝ) ≤ u ^ 30 := le_trans (by norm_num) (le_trans h_step_47965 (le_self_pow₀ hu1 (by norm_num)))
  have aux_sym_9449 : (0 : ℝ) < t := lt_of_lt_of_le (pow_pos aux_sym_4786 c) h_step_23726
  have h_step_43628 : T ≤ (t : ℝ) := le_trans (by simpa using pow_le_pow_right₀ aux_sym_9572 (by omega : 1 ≤ c)) h_step_23726
  have aux_sym_6640 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hku : (k : ℝ) ≤ u ^ 3 := by rw [← h_step_47979]; exact h_step_33949
  have h_step_47676 : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have h_step_19339 : (M : ℝ) ≤ u ^ 3 := by
    rw [← h_step_47979]; exact le_trans (le_mul_of_one_le_right (by positivity) aux_sym_10234) h_step_12873
  have h_step_27297 : u ^ 3 ≤ T := by rw [h_step_73]; exact pow_le_pow_right₀ hu1 (by norm_num)
  have aux_sym_7550 : (k : ℝ) ≤ t := le_trans (le_trans hku h_step_27297) h_step_43628
  have aux_sym_8602 : 0 ≤ h := le_trans aux_sym_9449.le h_step_7003
  set s := Real.sqrt (t : ℝ) with h_step_18713
  have aux_sym_1270 : (t : ℝ) = s ^ 2 := (Real.sq_sqrt (NNReal.coe_nonneg t)).symm
  have hs : u ^ 3000 ≤ s := by
    rw [h_step_18713, ← h_step_73]
    calc T = Real.sqrt (T ^ 2) := (Real.sqrt_sq aux_sym_4786.le).symm
      _ ≤ Real.sqrt t := Real.sqrt_le_sqrt (le_trans (pow_le_pow_right₀ aux_sym_9572 (by omega)) h_step_23726)
  set aux_sym_4428 := ⌊T ^ (1 / 100 : ℝ)⌋₊ with hkp
  have h_step_36274 : (aux_sym_4428 : ℝ) ≤ u ^ 30 := by rw [hkp, h_step_40367]; exact Nat.floor_le (by positivity)
  have h_step_34856 : u ^ 30 / 4 ≤ (aux_sym_4428 : ℝ) := by
    have e := Nat.lt_floor_add_one (u ^ 30)
    rw [hkp, h_step_40367]
    linarith
  have h_step_29598 : (0 : ℝ) < aux_sym_4428 := lt_of_lt_of_le (by positivity) h_step_34856
  have h_step_23505 : (1 : ℝ) ≤ aux_sym_4428 := by linarith
  have aux_sym_1386 : (1 : ℝ) ≤ Θ ^ aux_sym_6769 := one_le_pow₀ h_step_36657
  have h_step_22354 : Θ ^ aux_sym_6769 ≤ u := le_trans (pow_le_pow_right₀ h_step_36657 (by omega)) h_step_32386
  have h_step_7823 : Θ ^ aux_sym_6769 * k * ϖ ≤ 1 := by
    calc Θ ^ aux_sym_6769 * k * ϖ ≤ Θ ^ c * k * ϖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h_step_7883 _ (by omega)) (Nat.cast_nonneg _)) h_step_47700
      _ = k * Θ ^ c * ϖ := by ring
      _ ≤ 1 := h_step_48617
  have h32 : (t : ℝ) ^ ((3 : ℝ) / 2) = s ^ 3 := by
    rw [h_step_18713, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (NNReal.coe_nonneg t)]
    norm_num
  set err := nnrealDef_210 aux_sym_6769 Θ M aux_sym_4428 h ϖ t T with h_step_35512
  have h_step_1806 : err = Θ ^ aux_sym_6769 * M * (aux_sym_4428 * h * t * ϖ + h ^ 2 + M * aux_sym_4428 ^ 2 * s ^ 3 + aux_sym_4428 ^ 2 * t ^ 2 / T) := by
    rw [h_step_35512, nnrealDef_210, h32]
  have h_step_45179 : 0 ≤ err := by
    rw [h_step_1806]
    apply mul_nonneg (mul_nonneg (pow_nonneg h_step_23845.le _) (Nat.cast_nonneg _))
    have a1 : 0 ≤ (aux_sym_4428 : ℝ) * h * t * ϖ :=
      mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg aux_sym_4428) aux_sym_8602) aux_sym_9449.le) h_step_47700
    have a3 : 0 ≤ (M : ℝ) * aux_sym_4428 ^ 2 * s ^ 3 := mul_nonneg (by positivity) (pow_nonneg (Real.sqrt_nonneg _) 3)
    have aux_sym_6438 : 0 ≤ (aux_sym_4428 : ℝ) ^ 2 * t ^ 2 / T := div_nonneg (by positivity) aux_sym_4786.le
    have a2 := sq_nonneg h
    linarith
  set w := Real.sqrt (err / aux_sym_4428) with h_step_1823
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  obtain ⟨aux_sym_6200, aux_sym_4620⟩ := sqrt_le_lem_64 (q := Θ ^ aux_sym_6769) (u := u) (M := (M : ℝ)) (k := (k : ℝ)) (k' := (aux_sym_4428 : ℝ))
    (T := T) (h := h) (ϖ := ϖ) (t := (t : ℝ)) (s := s) (pow_nonneg h_step_23845.le _) h_step_22354 h_step_7823 h_step_47700 h_step_47965 h_step_47676 h_step_19339
    aux_sym_6640 hku h_step_34856 h_step_36274 h_step_73 aux_sym_8602 hhk aux_sym_1270 hs
  rw [← h_step_1806, ← h_step_1823] at aux_sym_6200 aux_sym_4620
  set b : ℕ := max 1 ⌈w⌉₊ with h_step_42297
  have hb1 : 1 ≤ b := le_max_left _ _
  have aux_sym_989 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have h_step_8747 : (b : ℝ) ≠ 0 := aux_sym_989.ne'
  have h_step_25814 : (b : ℝ) ≤ w + 1 := by
    rw [h_step_42297, Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith) (Nat.ceil_lt_add_one hw0).le
  have hbw : w ≤ b := by
    have e : (⌈w⌉₊ : ℝ) ≤ b := by exact_mod_cast (le_max_right 1 ⌈w⌉₊ : ⌈w⌉₊ ≤ b)
    exact le_trans (Nat.le_ceil w) e
  have h_step_35554 := Real.sqrt_nonneg (M : ℝ)
  have h_step_46346 : Real.sqrt M ≤ Real.sqrt (M * z) :=
    Real.sqrt_le_sqrt (le_mul_of_one_le_right (Nat.cast_nonneg _) aux_sym_10234)
  have h_step_41537 : (1 : ℝ) ≤ Real.sqrt (M * z) := by
    have e := Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le h_step_47676 aux_sym_10234)
    rwa [Real.sqrt_one] at e
  have h_step_20362 : (1 : ℝ) ≤ Real.sqrt (M * z) * ℓ := one_le_mul_of_one_le_of_one_le h_step_41537 h_step_47870
  have h_step_9723 : Real.sqrt M ≤ 100 * Real.sqrt (M * z) * ℓ := by
    have := mul_le_mul_of_nonneg_left h_step_47870 (Real.sqrt_nonneg ((M : ℝ) * z))
    linarith
  have aux_sym_799 : (1 : ℝ) ≤ t := le_trans aux_sym_9572 h_step_43628
  have hbt : (b : ℝ) ≤ t * (100 * Real.sqrt (M * z) * ℓ + 1) := by
    have e := mul_le_mul_of_nonneg_left h_step_9723 aux_sym_9449.le
    linarith
  set F := (t : ℝ) * (R + 100 * Real.sqrt (M * z) * ℓ + 5) with h_step_23018
  have hF0 : 0 ≤ F := by
    have := Real.sqrt_nonneg ((M : ℝ) * z)
    have : 0 ≤ R + 100 * Real.sqrt (M * z) * ℓ + 5 := by linarith only [h_step_12408, h_step_20362]
    exact mul_nonneg aux_sym_9449.le this
  set R₀ : ℕ := b * ⌈F / b⌉₊ with h_step_11039
  have h_step_24024 : (R₀ : ℝ) = b * ⌈F / b⌉₊ := by rw [h_step_11039, Nat.cast_mul]
  have h_step_41516 : F ≤ R₀ := by
    rw [h_step_24024]
    calc F = b * (F / b) := by field_simp
      _ ≤ b * ⌈F / b⌉₊ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) aux_sym_989.le
  have h_step_47733 : (R₀ : ℝ) ≤ F + b := by
    rw [h_step_24024]
    have e := Nat.ceil_lt_add_one (div_nonneg hF0 aux_sym_989.le)
    calc (b : ℝ) * ⌈F / b⌉₊ ≤ b * (F / b + 1) := mul_le_mul_of_nonneg_left e.le aux_sym_989.le
      _ = F + b := by field_simp
  have h_step_54102 : (R₀ : ℝ) ≤ t * (R + 200 * Real.sqrt (M * z) * ℓ + 6) := by
    have : F + t * (100 * Real.sqrt (M * z) * ℓ + 1) = t * (R + 200 * Real.sqrt (M * z) * ℓ + 6) := by
      rw [h_step_23018]; ring
    linarith
  refine ⟨b, R₀, hb1, ⟨_, rfl⟩, h_step_41516, h_step_54102, ?_, ?_⟩
  · have h_step_17170 : (R₀ : ℝ) / t ≤ R + 200 * Real.sqrt (M * z) * ℓ + 6 := by
      rw [div_le_iff₀ aux_sym_9449]; linarith
    have h_step_6791 : o ≤ 1 := by
      have : T ^ (-(1 / 2 : ℝ)) ≤ 1 := by rw [h2]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hu1)
      linarith
    have hδ1 : h_step_27043 ≤ 1 := le_trans hδ (inv_le_one_of_one_le₀ aux_sym_9572)
    have h_step_4590 : 5 / (t : ℝ) ≤ 1 := by
      rw [div_le_one aux_sym_9449]
      have : (100 : ℝ) ≤ T := le_trans h_step_47965 (by rw [h_step_73]; exact le_self_pow₀ hu1 (by norm_num))
      linarith
    linarith
  · intro h_step_31792 aux_sym_10325 η' S S' h_step_49503 h_step_33768 h_step_46061 aux_sym_600 aux_sym_8976 aux_sym_4030 hle h_step_50624 h_step_8739
    have h_step_24571 : (0 : ℝ) < k * t := mul_pos (by linarith) aux_sym_9449
    rw [div_le_iff₀ h_step_24571]
    have h_step_46662 : 1 ≤ k := by omega
    have h_step_44170 : ϖ ≤ 1 := by
      have e1 : (1 : ℝ) ≤ k * Θ ^ c := one_le_mul_of_one_le_of_one_le aux_sym_6640 (one_le_pow₀ h_step_36657)
      have e2 := mul_le_mul_of_nonneg_right e1 h_step_47700
      linarith
    have h_step_6479 : 0 < η := lt_of_lt_of_le (by rw [h2]; exact inv_pos.2 (pow_pos hu0 _)) h_step_21851
    have h_step_10481 : η ≤ 1 := le_trans h_step_29774 (Real.rpow_le_one_of_one_le_of_nonpos h_step_36657 (by simp))
    have h_step_24842 : (1 : ℝ) ≤ a := by exact_mod_cast aux_sym_4153
    have h_step_56034 : (a : ℝ) ≤ 2 := by exact_mod_cast aux_sym_2090
    have h_step_25509 := log_sqrt_le_lem_3 (c := c) (a := (a : ℝ)) h_step_46662 aux_sym_9449 aux_sym_8602 hhk h_step_47700 h_step_44170 hε0 aux_sym_3785 h_step_3572 h_step_20455 h_step_6479 h_step_10481 h_step_36657
      (h_step_34892 (cN + 1) (by omega)) h_step_47676 h_step_22233 hA1 h_step_12383 h_step_24842 h_step_56034 aux_sym_600 aux_sym_8976 h_step_46061 aux_sym_4030 hle h_step_50624 h_step_8739
    have h_step_3871 : (⌈Hn⌉₊ : ℝ) < Hn + 1 := Nat.ceil_lt_add_one (by linarith)
    have h_step_25792 : Hn ≤ (⌈Hn⌉₊ : ℝ) := Nat.le_ceil Hn
    have h_step_25146 : (0 : ℝ) < 2 * ⌈Hn⌉₊ := by linarith
    have h_step_14704 : 0 ≤ Real.log (2 * ⌈Hn⌉₊) := Real.log_nonneg (by linarith)
    have h_step_11388 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have hL : Real.log (2 * ⌈Hn⌉₊) ≤ 2 * Θ := by
      have e1 : Real.log (2 * ⌈Hn⌉₊) ≤ Real.log (2 * (2 * Hn)) := Real.log_le_log h_step_25146 (by linarith)
      rw [Real.log_mul (x := 2) (y := 2 * Hn) (by norm_num) (ne_of_gt (by linarith))] at e1
      linarith
    have aux_sym_7333 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have h_step_7801 : Real.sqrt (M : ℝ) ≤ M := sqrt_le_lem_75 h_step_47676
    have h_step_11209 : R ≤ Θ * Real.sqrt M := by
      have h_step_35520 : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.2 (by linarith)
      have := (div_le_iff₀ h_step_35520).1 h_step_14193
      linarith
    have aux_sym_2965 : Real.sqrt z ≤ Θ := le_trans (sqrt_le_lem_75 aux_sym_10234) h_step_51072
    have h_step_54510 : Real.sqrt (M * z) * ℓ ≤ Θ ^ 2 * Real.sqrt M := by
      rw [Real.sqrt_mul aux_sym_7333]
      have := mul_le_mul (mul_le_mul_of_nonneg_left aux_sym_2965 h_step_35554) h_step_506 (by linarith) (mul_nonneg h_step_35554 h_step_23845.le)
      have e : Real.sqrt (M : ℝ) * Θ * Θ = Θ ^ 2 * Real.sqrt M := by ring
      linarith
    have hρ : (R₀ : ℝ) ≤ 207 * Θ ^ 2 * Real.sqrt M * t := by
      have h_step_37061 : (1 : ℝ) ≤ Real.sqrt M := by
        have e := Real.sqrt_le_sqrt h_step_47676
        rwa [Real.sqrt_one] at e
      have h_step_8675 : (1 : ℝ) ≤ Θ ^ 2 := one_le_pow₀ h_step_36657
      have i0 : Θ * Real.sqrt M ≤ Θ ^ 2 * Real.sqrt M :=
        mul_le_mul_of_nonneg_right (le_self_pow₀ h_step_36657 (by norm_num)) h_step_35554
      have aux_sym_7635 : (1 : ℝ) ≤ Θ ^ 2 * Real.sqrt M := one_le_mul_of_one_le_of_one_le h_step_8675 h_step_37061
      have aux_sym_4725 : R + 200 * Real.sqrt (M * z) * ℓ + 6 ≤ 207 * Θ ^ 2 * Real.sqrt M := by linarith
      have := mul_le_mul_of_nonneg_left aux_sym_4725 aux_sym_9449.le
      linarith
    have hτ : (R₀ : ℝ) * k ^ 2 * Real.log (2 * ⌈Hn⌉₊) ≤ 414 * Θ ^ 3 * Real.sqrt M * k ^ 2 * t := by
      have aux_sym_7635 := mul_le_mul hρ hL h_step_14704 (by positivity)
      have aux_sym_4725 := mul_le_mul_of_nonneg_left aux_sym_7635 (sq_nonneg (k : ℝ))
      have e : (k : ℝ) ^ 2 * (207 * Θ ^ 2 * Real.sqrt M * t * (2 * Θ)) =
          414 * Θ ^ 3 * Real.sqrt M * k ^ 2 * t := by ring
      linarith
    have h_step_33655 : 0 ≤ (t : ℝ) * (o + 3 * h_step_27043) + 4 + t * (ε + 9 * ϖ + 20 / T) * Real.sqrt M := by
      have := mul_nonneg aux_sym_9449.le (by linarith : 0 ≤ o + 3 * h_step_27043)
      have h_step_41701 : 0 ≤ 20 / T := div_nonneg (by norm_num) aux_sym_4786.le
      have := mul_nonneg (mul_nonneg aux_sym_9449.le (by linarith : 0 ≤ ε + 9 * ϖ + 20 / T)) h_step_35554
      linarith
    have he₁ : Real.sqrt err / aux_sym_4428 ≤ w := by
      rw [h_step_1823, Real.sqrt_div h_step_45179]
      exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_pos.2 h_step_29598) (sqrt_le_lem_75 h_step_23505)
    have he₂ : err / (aux_sym_4428 * b) ≤ w := by
      have e1 : err / (aux_sym_4428 * b) = w ^ 2 / b := by
        rw [h_step_1823, Real.sq_sqrt (div_nonneg h_step_45179 h_step_29598.le), div_div]
      rw [e1, div_le_iff₀ aux_sym_989]
      have := mul_le_mul_of_nonneg_left hbw hw0
      linarith
    have hV0 : 0 ≤ T ^ (-(1 / 300 : ℝ)) := by rw [h_step_1006]; exact inv_nonneg.2 (pow_nonneg hu0.le _)
    have h_step_11949 : ∀ n : ℕ, 10 ≤ n → (u ^ n)⁻¹ ≤ T ^ (-(1 / 300 : ℝ)) := fun n hn => by
      rw [h_step_1006]; exact inv_anti₀ (pow_pos hu0 10) (pow_le_pow_right₀ hu1 hn)
    have h_step_18509 : o + 3 * h_step_27043 ≤ 4 * T ^ (-(1 / 300 : ℝ)) := by
      have aux_sym_7635 : o ≤ T ^ (-(1 / 300 : ℝ)) := le_trans (by rw [← h2]; exact ho) (h_step_11949 1500 (by norm_num))
      have aux_sym_4725 : h_step_27043 ≤ T ^ (-(1 / 300 : ℝ)) := le_trans (by rw [← h_step_73]; exact hδ) (h_step_11949 3000 (by norm_num))
      linarith
    have h_step_52567 : 20 / T ≤ 20 * T ^ (-(1 / 300 : ℝ)) := by
      have e : T⁻¹ ≤ T ^ (-(1 / 300 : ℝ)) := by
        calc T⁻¹ = (u ^ 3000)⁻¹ := by rw [← h_step_73]
          _ ≤ _ := h_step_11949 3000 (by norm_num)
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left e (by norm_num)
    have h_step_26966 : ϖ ≤ Real.sqrt ϖ := sqrt_le_lem_14 h_step_47700 h_step_44170
    have h_step_52513 : 0 ≤ η ^ (1 / 4 : ℝ) := Real.rpow_nonneg h_step_6479.le _
    have hso := Real.sqrt_nonneg aux_sym_9003
    have h_step_4308 : 0 ≤ ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt aux_sym_9003 := by
      have := Real.sqrt_nonneg ϖ
      linarith
    have h_step_7187 : ε + 9 * ϖ ≤ 9 * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt aux_sym_9003) := by linarith
    have h_step_37705 : Real.sqrt (k * (k * t) * h * ϖ) = k * Real.sqrt (t * h * ϖ) := by
      rw [show (k : ℝ) * (k * t) * h * ϖ = k ^ 2 * (t * h * ϖ) by ring, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (Nat.cast_nonneg _)]
    have h_step_6002 : ((k : ℝ) * t + h) / u ^ 10 = (k * t + h) * T ^ (-(1 / 300 : ℝ)) := by
      rw [h_step_1006, div_eq_mul_inv]
    have h_step_15476 : (k : ℝ) * Real.sqrt M * w ≤ Real.sqrt (Θ ^ aux_sym_6769) * M *
        (Real.sqrt (k * (k * t) * h * ϖ) + 2 * ((k * t + h) * T ^ (-(1 / 300 : ℝ)))) := by
      rw [h_step_37705, ← h_step_6002]
      exact aux_sym_4620
    have h_step_8187 := sqrt_le_lem_49 h_step_46662 aux_sym_9449 aux_sym_8602 h_step_47676 h_step_36657 aux_sym_7550 hw0 hV0 h_step_6475 aux_sym_6035 h_step_18509 h_step_52567 h_step_7187 h_step_4308 h_step_15476
    have h_step_33836 : 0 ≤ ((k : ℝ) * t + h) * T ^ (-(1 / 300 : ℝ)) :=
      mul_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) aux_sym_9449.le) aux_sym_8602) hV0
    have h_step_43374 := sqrt_le_lem_19 (c := c) h_step_46662 aux_sym_9449 h_step_23845 aux_sym_7333 (Nat.cast_nonneg R₀) h_step_14704 h_step_33655 hw0 he₁ he₂ h_step_25814 hτ h_step_8187 h_step_4308
      (Real.sqrt_nonneg _) h_step_33836 (h_step_34892 (aux_sym_6769 + 3) (by omega))
    have h_step_32698 : C ≤ Θ ^ aux_sym_1629 := by
      have e1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ Θ - 1 by linarith) aux_sym_1629
      rw [show (1 : ℝ) + (Θ - 1) = Θ by ring] at e1
      have e2 : (0 : ℝ) ≤ aux_sym_1629 := Nat.cast_nonneg aux_sym_1629
      have aux_sym_7858 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ Θ - 1 by linarith) e2
      linarith [le_abs_self C]
    have aux_sym_2568 : (1 : ℝ) ≤ F := by
      rw [h_step_23018]
      have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ R + 100 * Real.sqrt (M * z) * ℓ + 5 by linarith) aux_sym_9449.le
      linarith
    have hs1 : (1 : ℝ) ≤ s := le_trans (one_le_pow₀ hu1) hs
    have aux_sym_1427 : (k : ℝ) ≤ s := le_trans (le_trans hku (pow_le_pow_right₀ hu1 (by norm_num))) hs
    have h_step_34656 : (k : ℝ) * (2 * (207 * Θ ^ 2 * Real.sqrt M)) ≤ t := by
      have a1 : Θ ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ h_step_23845.le h_step_30770 2
      have a2 : Real.sqrt M ≤ u ^ 3 := le_trans h_step_7801 h_step_19339
      have a3 : (414 : ℝ) ≤ u ^ 2 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_step_47965 2)
      have aux_sym_6438 : u ^ 10 ≤ T := by rw [h_step_73]; exact pow_le_pow_right₀ hu1 (by norm_num)
      have hu2 : (0 : ℝ) ≤ u ^ 2 := sq_nonneg u
      have hu3 : (0 : ℝ) ≤ u ^ 3 := pow_nonneg hu0.le 3
      calc (k : ℝ) * (2 * (207 * Θ ^ 2 * Real.sqrt M)) = 414 * (k * Θ ^ 2 * Real.sqrt M) := by ring
        _ ≤ u ^ 2 * (u ^ 3 * u ^ 2 * u ^ 3) :=
          mul_le_mul a3 (mul_le_mul (mul_le_mul hku a1 (sq_nonneg _) hu3) a2 h_step_35554
            (mul_nonneg hu3 hu2)) (by positivity) hu2
        _ = u ^ 10 := by ring
        _ ≤ T := aux_sym_6438
        _ ≤ t := h_step_43628
    obtain ⟨aux_sym_7299, aux_sym_2854⟩ := exp_log_le_of_sqrt_lem (c := c) (C := C) (a := (a : ℝ)) (H := (⌈Hn⌉₊ : ℝ)) h_step_46662 aux_sym_9449 aux_sym_1270 hs1 aux_sym_1427
      h_step_16016 h_step_47676 h_step_32698 (h_step_34892 (aux_sym_1629 + 3) (by omega)) (h_step_34892 (aux_sym_1629 + 5) (by omega)) (le_trans hku h_step_27297) hΘ hρ
      (le_trans aux_sym_2568 h_step_41516) h_step_24842 h_step_56034 (by linarith) hL h_step_34656
    have h_step_7402 : ((2 * R₀ : ℕ) : ℝ) = 2 * R₀ := by rw [Nat.cast_mul, Nat.cast_ofNat]
    rw [h_step_7402]
    have h_step_47716 : (D + h_step_49503 + A * h * h_step_4431 * Real.log a + M * Θ ^ c * (k * t * (ε + Real.sqrt ϖ +
        η ^ (1 / 4 : ℝ) + Real.sqrt aux_sym_9003) + t + Real.sqrt (k * (k * t) * h * ϖ) +
        (k * t + h) * T ^ (-(1 / 300 : ℝ)))) * (k * t) =
        k * t * (D + h_step_49503) + k * t * (A * h * h_step_4431 * Real.log a) +
          k * t * (M * Θ ^ c * (k * t * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt aux_sym_9003))) / 2 +
          k * t * (Θ ^ c * (M * (k * t * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt aux_sym_9003) / 2 + t / 2 +
            Real.sqrt (k * (k * t) * h * ϖ) + (k * t + h) * T ^ (-(1 / 300 : ℝ))))) +
          k * t * (M * Θ ^ c * t) / 4 + k * t * (M * Θ ^ c * t) / 4 := by ring
    rw [h_step_47716]
    linarith only [h_step_33768, h_step_25509, h_step_43374, aux_sym_7299, aux_sym_2854]

end aux_sym_10207.aux_sym_5838.AuxNs5434
