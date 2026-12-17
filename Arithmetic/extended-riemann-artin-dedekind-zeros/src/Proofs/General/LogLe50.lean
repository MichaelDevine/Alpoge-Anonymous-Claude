module
public import Mathlib

@[expose] public section

namespace aux_sym_9833.AuxNs6876

theorem aux_le_lem_3303 {X S : ℝ} (hX : 0 ≤ X) (h : X ^ 4 ≤ S) : X ≤ S ^ ((1 : ℝ) / 4) := by
  calc X = (X ^ 4) ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX]; norm_num
    _ ≤ S ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) h (by norm_num)

theorem le_of_log_lem_49 {m ℓ : ℝ} {h : ℕ} (hm0 : 0 < m) (hℓ : 1 ≤ ℓ) (hA : (2 : ℝ) ^ h ≤ 2 * m ^ 6)
    (h_step_27957 : Real.log m ≤ ℓ) : (h : ℝ) ≤ 10 * ℓ := by
  have h1 : (h : ℝ) * Real.log 2 ≤ Real.log 2 + 6 * Real.log m := by
    have := Real.log_le_log (by positivity) hA
    rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow] at this
    push_cast at this
    linarith
  have h2 := Real.log_two_gt_d9
  have h3 := Real.log_two_lt_d9
  have h4 : (h : ℝ) * 0.6931471803 ≤ h * Real.log 2 :=
    mul_le_mul_of_nonneg_left h2.le (Nat.cast_nonneg h)
  linarith

theorem log_le_lem_861 {Y : ℕ} {S ℓ : ℝ} (h_step_40752 : (1 : ℝ) ≤ Y) (hS : 100 ≤ S) (hℓ : 200 ≤ ℓ)
    (h_step_8188 : Real.log Y ≤ ℓ) (h_step_39578 : Real.log S ≤ ℓ) :
    ∃ b : ℕ, 0 < b ∧ 16 * (Y : ℝ) * S ^ 21 ≤ b ∧ (b : ℝ) ≤ 2 ^ 25 * Y * S ^ 21 ∧
      Real.log b ≤ 30 * (200 * ℓ) := by
  refine ⟨16 * Y * ⌈S⌉₊ ^ 21, ?_, ?_, ?_, ?_⟩
  · have : 0 < Y := by exact_mod_cast (show (0 : ℝ) < Y by linarith)
    have : 0 < ⌈S⌉₊ := Nat.ceil_pos.mpr (by linarith)
    positivity
  · push_cast
    have : S ≤ (⌈S⌉₊ : ℝ) := Nat.le_ceil _
    gcongr
  · push_cast
    have hc : (⌈S⌉₊ : ℝ) ≤ 2 * S := by
      have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ S)
      linarith
    calc 16 * (Y : ℝ) * (⌈S⌉₊ : ℝ) ^ 21 ≤ 16 * Y * (2 * S) ^ 21 := by gcongr
      _ = 2 ^ 25 * Y * S ^ 21 := by ring
  · have hc : (⌈S⌉₊ : ℝ) ≤ 2 * S := by
      have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ S)
      linarith
    have h_step_24545 : ((16 * Y * ⌈S⌉₊ ^ 21 : ℕ) : ℝ) ≤ 2 ^ 25 * Y * S ^ 21 := by
      push_cast
      calc 16 * (Y : ℝ) * (⌈S⌉₊ : ℝ) ^ 21 ≤ 16 * Y * (2 * S) ^ 21 := by gcongr
        _ = 2 ^ 25 * Y * S ^ 21 := by ring
    have hpos : (0 : ℝ) < ((16 * Y * ⌈S⌉₊ ^ 21 : ℕ) : ℝ) := by
      push_cast
      have : (1 : ℝ) ≤ (⌈S⌉₊ : ℝ) := le_trans (by linarith) (Nat.le_ceil S)
      positivity
    have h1 := Real.log_le_log hpos h_step_24545
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by linarith),
      Real.log_pow, Real.log_pow] at h1
    have := Real.log_two_lt_d9
    push_cast at h1 ⊢
    linarith

theorem log_le_lem_730 {q h : ℕ} {S ℓ : ℝ} (aux_sym_1386 : (1 : ℝ) ≤ q) (hS : 1 ≤ S) (hℓ : 1 ≤ ℓ)
    (h_step_39578 : Real.log S ≤ ℓ) (h_step_45765 : (h : ℝ) ≤ 10 * ℓ) :
    (q : ℝ) ≤ ((q * ⌈S ^ 20⌉₊ ^ (2 * h) : ℕ) : ℝ) ∧ ∃ D₁ : ℝ, 0 ≤ D₁ ∧ D₁ ≤ 420 * ℓ ^ 2 ∧
      Real.log ((q * ⌈S ^ 20⌉₊ ^ (2 * h) : ℕ) : ℝ) = Real.log q + D₁ := by
  have h_step_52582 : (1 : ℝ) ≤ (⌈S ^ 20⌉₊ : ℝ) := (one_le_pow₀ hS).trans (Nat.le_ceil _)
  have h_step_29780 : (⌈S ^ 20⌉₊ : ℝ) ≤ 2 * S ^ 20 := by
    have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ S ^ 20)
    have := one_le_pow₀ hS (n := 20)
    linarith
  have hR : ((q * ⌈S ^ 20⌉₊ ^ (2 * h) : ℕ) : ℝ) = q * (⌈S ^ 20⌉₊ : ℝ) ^ (2 * h) := by push_cast; ring
  refine ⟨?_, ((2 * h : ℕ) : ℝ) * Real.log (⌈S ^ 20⌉₊ : ℝ), ?_, ?_, ?_⟩
  · rw [hR]; exact le_mul_of_one_le_right (by linarith) (one_le_pow₀ h_step_52582)
  · have := Real.log_nonneg h_step_52582
    positivity
  · have h_step_47768 : Real.log (⌈S ^ 20⌉₊ : ℝ) ≤ 1 + 20 * ℓ :=
      calc Real.log (⌈S ^ 20⌉₊ : ℝ) ≤ Real.log (2 * S ^ 20) := Real.log_le_log (by linarith) h_step_29780
        _ = Real.log 2 + 20 * Real.log S := by
            rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
        _ ≤ 1 + 20 * ℓ := by have := Real.log_two_lt_d9; linarith
    have := Real.log_nonneg h_step_52582
    push_cast
    calc 2 * (h : ℝ) * Real.log (⌈S ^ 20⌉₊ : ℝ) ≤ 2 * (10 * ℓ) * (1 + 20 * ℓ) := by gcongr
      _ ≤ 420 * ℓ ^ 2 := by nlinarith only [hℓ]
  · rw [hR, Real.log_mul (ne_of_gt (by linarith)) (pow_pos (by linarith) _).ne', Real.log_pow]

theorem aux_le_lem_3634 {m ℓ S D Λ : ℝ} {h : ℕ} (hm : 10 ^ 6 ≤ m) (hS : m ^ 400 ≤ S) (h_step_20545 : ℓ ≤ m) (h_step_24673 : 0 ≤ Λ) (hΛ : Λ ≤ m) (hD0 : 0 ≤ D) (hD : D ≤ ℓ * m ^ 40)
    (hh : (2 : ℝ) ^ h ≤ 2 * m ^ 6) (h_step_45765 : (h : ℝ) ≤ 10 * ℓ) :
    (2 : ℝ) ^ h / 1 * (Λ * (D / S + (m ^ 40)⁻¹ / (1 / 20) * √(D * (m ^ 40)⁻¹ + 1)) + 3 * h / S) + 1 / S ≤
      (m ^ 30)⁻¹ := by
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hm
  have hm0 : (0 : ℝ) < m := by linarith
  have h_step_37308 : (0 : ℝ) < m ^ 40 := by positivity
  set x : ℝ := (m ^ 40)⁻¹ with hx
  have hx0 : 0 < x := by positivity
  have hxm : x * m ^ 40 = 1 := inv_mul_cancel₀ h_step_37308.ne'
  have hS0 : 0 < S := lt_of_lt_of_le (by positivity) hS
  have hxS : m ^ 360 ≤ x * S := by
    calc m ^ 360 = x * m ^ 40 * m ^ 360 := by rw [hxm, one_mul]
      _ = x * m ^ 400 := by ring
      _ ≤ x * S := mul_le_mul_of_nonneg_left hS hx0.le
  have aux_sym_3668 : 100 * m ≤ m ^ 2 := by
    calc 100 * m ≤ m * m := mul_le_mul_of_nonneg_right (by linarith) hm0.le
      _ = m ^ 2 := by ring
  have aux_sym_1068 : ∀ k : ℕ, 1 ≤ k → m ≤ m ^ k := fun k hk => le_self_pow₀ hm1 (by omega)
  have h1 : D / S ≤ x := by
    rw [div_le_iff₀ hS0]
    have : m ^ 41 ≤ m ^ 360 := pow_le_pow_right₀ hm1 (by norm_num)
    calc D ≤ ℓ * m ^ 40 := hD
      _ ≤ m * m ^ 40 := mul_le_mul_of_nonneg_right h_step_20545 h_step_37308.le
      _ = m ^ 41 := by ring
      _ ≤ x * S := this.trans hxS
  have h_step_14152 : D * x ≤ m := by
    calc D * x ≤ ℓ * m ^ 40 * x := mul_le_mul_of_nonneg_right hD hx0.le
      _ = ℓ := by rw [mul_assoc, mul_comm (m ^ 40), hxm, mul_one]
      _ ≤ m := h_step_20545
  have h2 : √(D * x + 1) ≤ 2 * m := by
    rw [Real.sqrt_le_iff]
    refine ⟨by linarith, ?_⟩
    nlinarith only [h_step_14152, hm1]
  have h3 : x / (1 / 20) = 20 * x := by ring
  have hA : Λ * (D / S + x / (1 / 20) * √(D * x + 1)) ≤ 41 * m ^ 2 * x := by
    rw [h3]
    have hnn : 0 ≤ D / S + 20 * x * √(D * x + 1) := by positivity
    calc Λ * (D / S + 20 * x * √(D * x + 1)) ≤ m * (x + 20 * x * (2 * m)) :=
          mul_le_mul hΛ (add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by positivity))) hnn hm0.le
      _ = (m + 40 * m ^ 2) * x := by ring
      _ ≤ 41 * m ^ 2 * x := by
          apply mul_le_mul_of_nonneg_right _ hx0.le
          nlinarith only [aux_sym_3668, hm1]
  have hB : 3 * h / S ≤ x := by
    rw [div_le_iff₀ hS0]
    have : m ^ 2 ≤ m ^ 360 := pow_le_pow_right₀ hm1 (by norm_num)
    nlinarith only [h_step_45765, h_step_20545, aux_sym_3668, this, hxS, hm1]
  have hC : 1 / S ≤ x := by
    rw [div_le_iff₀ hS0]
    have : 1 ≤ m ^ 360 := one_le_pow₀ hm1
    linarith
  have h_step_32365 : x ≤ m ^ 2 * x := le_mul_of_one_le_left hx0.le (one_le_pow₀ hm1)
  have h_step_2030 : (2 : ℝ) ^ h / 1 * (Λ * (D / S + x / (1 / 20) * √(D * x + 1)) + 3 * h / S) + 1 / S ≤
      85 * m ^ 8 * x := by
    rw [div_one]
    have aux_sym_7472 : Λ * (D / S + x / (1 / 20) * √(D * x + 1)) + 3 * h / S ≤ 42 * m ^ 2 * x := by linarith
    have h_step_5343 : 0 ≤ Λ * (D / S + x / (1 / 20) * √(D * x + 1)) + 3 * h / S := by positivity
    have h_step_38544 : x ≤ m ^ 8 * x := le_mul_of_one_le_left hx0.le (one_le_pow₀ hm1)
    calc (2 : ℝ) ^ h * (Λ * (D / S + x / (1 / 20) * √(D * x + 1)) + 3 * h / S) + 1 / S
        ≤ 2 * m ^ 6 * (42 * m ^ 2 * x) + x := by
          have := mul_le_mul hh aux_sym_7472 h_step_5343 (by positivity)
          linarith
      _ = 84 * m ^ 8 * x + x := by ring
      _ ≤ 85 * m ^ 8 * x := by linarith
  refine h_step_2030.trans ?_
  have h_step_42554 : 85 * m ^ 8 ≤ m ^ 10 := by
    calc 85 * m ^ 8 ≤ m ^ 2 * m ^ 8 := mul_le_mul_of_nonneg_right (by nlinarith only [aux_sym_3668, hm1]) (by positivity)
      _ = m ^ 10 := by ring
  have hx' : x = (m ^ 30)⁻¹ * (m ^ 10)⁻¹ := by rw [hx, ← mul_inv]; ring
  rw [hx']
  calc 85 * m ^ 8 * ((m ^ 30)⁻¹ * (m ^ 10)⁻¹) = (m ^ 30)⁻¹ * (85 * m ^ 8 / m ^ 10) := by ring
    _ ≤ (m ^ 30)⁻¹ * 1 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [div_le_one (by positivity)]
        exact h_step_42554
    _ = (m ^ 30)⁻¹ := mul_one _

theorem aux_le_lem_1853 {m ℓ S G T t z I Λ : ℝ} {h : ℕ} (hm : 10 ^ 6 ≤ m) (h_step_19773 : m ≤ S)
    (hS : 100 ≤ S) (h_step_50900 : S ^ 50 ≤ G) (hT : 2 ≤ T) (h_step_41943 : T ^ 4 ≤ G) (hI0 : 0 ≤ I) (h_step_55217 : I ≤ t)
    (htT : t ≤ T) (h_step_18726 : 0 ≤ z) (hz : z ≤ 2 * m ^ 3) (h_step_24673 : 0 ≤ Λ) (hΛ : Λ ≤ m) (h_step_20545 : ℓ ≤ m)
    (h_step_45765 : (h : ℝ) ≤ 10 * ℓ) :
    z * I + t * (500 * z * (m ^ 40)⁻¹ / (1 / 20) ^ 2 + Λ) + h * S ^ 46 ≤ G := by
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hm
  have hm0 : (0 : ℝ) < m := by linarith
  have h_step_37308 : (0 : ℝ) < m ^ 40 := by positivity
  have aux_sym_9449 : 0 ≤ t := hI0.trans h_step_55217
  have h_step_41736 : 500 * z * (m ^ 40)⁻¹ / (1 / 20) ^ 2 ≤ 1 := by
    have h_step_7205 : (10 : ℝ) ^ 6 ≤ m ^ 37 := hm.trans (le_self_pow₀ hm1 (by norm_num))
    have : 200000 * z ≤ m ^ 40 := by
      calc 200000 * z ≤ 200000 * (2 * m ^ 3) := by linarith
        _ = 400000 * m ^ 3 := by ring
        _ ≤ m ^ 37 * m ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = m ^ 40 := by ring
    calc 500 * z * (m ^ 40)⁻¹ / (1 / 20) ^ 2 = 200000 * z / m ^ 40 := by ring
      _ ≤ 1 := by rw [div_le_one h_step_37308]; exact this
  have aux_sym_6639 : m ^ 3 ≤ S ^ 3 := pow_le_pow_left₀ hm0.le h_step_19773 3
  have h1 : z * I ≤ 2 * S ^ 3 * T := by
    calc z * I ≤ (2 * m ^ 3) * T := mul_le_mul hz (h_step_55217.trans htT) hI0 (by positivity)
      _ ≤ 2 * S ^ 3 * T := by gcongr
  have h2 : t * (500 * z * (m ^ 40)⁻¹ / (1 / 20) ^ 2 + Λ) ≤ 2 * S ^ 3 * T := by
    have h_step_5343 : 0 ≤ 500 * z * (m ^ 40)⁻¹ / (1 / 20) ^ 2 + Λ := by positivity
    have aux_sym_1236 : 1 + m ≤ 2 * S ^ 3 := by
      have : m ≤ m ^ 3 := le_self_pow₀ hm1 (by norm_num)
      linarith
    calc t * (500 * z * (m ^ 40)⁻¹ / (1 / 20) ^ 2 + Λ) ≤ T * (1 + m) :=
          mul_le_mul htT (by linarith) h_step_5343 (by linarith)
      _ ≤ T * (2 * S ^ 3) := mul_le_mul_of_nonneg_left aux_sym_1236 (by linarith)
      _ = 2 * S ^ 3 * T := by ring
  have h3 : (h : ℝ) * S ^ 46 ≤ S ^ 48 := by
    have : (h : ℝ) ≤ S ^ 2 := by
      calc (h : ℝ) ≤ 10 * S := by linarith
        _ ≤ S * S := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        _ = S ^ 2 := by ring
    calc (h : ℝ) * S ^ 46 ≤ S ^ 2 * S ^ 46 := mul_le_mul_of_nonneg_right this (by positivity)
      _ = S ^ 48 := by ring
  have h4 : 4 * S ^ 3 * T ≤ 2 * S ^ 6 + 2 * T ^ 2 := by nlinarith only [sq_nonneg (S ^ 3 - T)]
  have h5 : 2 * (2 * S ^ 6 + S ^ 48) ≤ G := by
    have aux_sym_10106 : S ^ 6 ≤ S ^ 48 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h7 : 6 * S ^ 48 ≤ S ^ 50 := by
      calc 6 * S ^ 48 ≤ S ^ 2 * S ^ 48 := mul_le_mul_of_nonneg_right (by nlinarith only [hS]) (by positivity)
        _ = S ^ 50 := by ring
    linarith
  have h_step_21241 : 4 * T ^ 2 ≤ G := by
    have h_step_256 : 4 ≤ T ^ 2 := by nlinarith only [hT]
    have : 4 * T ^ 2 ≤ T ^ 4 :=
      calc 4 * T ^ 2 ≤ T ^ 2 * T ^ 2 := mul_le_mul_of_nonneg_right h_step_256 (sq_nonneg T)
        _ = T ^ 4 := by ring
    linarith
  linarith

theorem aux_le_lem_2008 {m ℓ S t z lq D₁ I Λ M : ℝ} {h : ℕ} (hm : 10 ^ 6 ≤ m) (h_step_19773 : m ≤ S)
    (hS : 100 ≤ S) (hℓ : 200 ≤ ℓ) (h_step_20545 : ℓ ≤ m) (ht : S ^ 50 / 2 ≤ t) (hI0 : 0 ≤ I) (h_step_55217 : I ≤ t)
    (h_step_43703 : z = lq + D₁) (h_step_41229 : D₁ ≤ 420 * ℓ ^ 2) (hz : z ≤ 2 * m ^ 3)
    (hΛ : 1 ≤ Λ) (hM : (200 * ℓ) ^ 2 ≤ M) (h_step_45765 : (h : ℝ) ≤ 10 * ℓ) :
    z * I + t * (500 * z * (m ^ 40)⁻¹ / (1 / 20) ^ 2 + Λ) + h * S ^ 46 ≤ lq * I + t * (Λ * M) := by
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hm
  have hm0 : (0 : ℝ) < m := by linarith
  have h_step_37308 : (0 : ℝ) < m ^ 40 := by positivity
  have aux_sym_9449 : 0 ≤ t := hI0.trans h_step_55217
  have h_step_41736 : 500 * z * (m ^ 40)⁻¹ / (1 / 20) ^ 2 ≤ 1 := by
    have h_step_7205 : (10 : ℝ) ^ 6 ≤ m ^ 37 := hm.trans (le_self_pow₀ hm1 (by norm_num))
    have : 200000 * z ≤ m ^ 40 := by
      calc 200000 * z ≤ 200000 * (2 * m ^ 3) := by linarith
        _ = 400000 * m ^ 3 := by ring
        _ ≤ m ^ 37 * m ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = m ^ 40 := by ring
    calc 500 * z * (m ^ 40)⁻¹ / (1 / 20) ^ 2 = 200000 * z / m ^ 40 := by ring
      _ ≤ 1 := by rw [div_le_one h_step_37308]; exact this
  have h1 : z * I ≤ lq * I + 420 * ℓ ^ 2 * t := by
    rw [h_step_43703, add_mul]
    have : D₁ * I ≤ 420 * ℓ ^ 2 * t := mul_le_mul h_step_41229 h_step_55217 hI0 (by positivity)
    linarith
  have h2 : t * (500 * z * (m ^ 40)⁻¹ / (1 / 20) ^ 2 + Λ) ≤ 2 * t * Λ := by
    have : 500 * z * (m ^ 40)⁻¹ / (1 / 20) ^ 2 + Λ ≤ 2 * Λ := by linarith
    calc t * (500 * z * (m ^ 40)⁻¹ / (1 / 20) ^ 2 + Λ) ≤ t * (2 * Λ) := mul_le_mul_of_nonneg_left this aux_sym_9449
      _ = 2 * t * Λ := by ring
  have h3 : (h : ℝ) * S ^ 46 ≤ t * Λ := by
    have h_step_269 : (h : ℝ) ≤ S ^ 2 / 2 := by
      calc (h : ℝ) ≤ 10 * S := by linarith
        _ ≤ S * S / 2 := by nlinarith only [hS]
        _ = S ^ 2 / 2 := by ring
    calc (h : ℝ) * S ^ 46 ≤ S ^ 2 / 2 * S ^ 46 := mul_le_mul_of_nonneg_right h_step_269 (by positivity)
      _ = S ^ 48 / 2 := by ring
      _ ≤ S ^ 50 / 2 := by
          have : S ^ 48 ≤ S ^ 50 := pow_le_pow_right₀ (by linarith) (by norm_num)
          linarith
      _ ≤ t := ht
      _ ≤ t * Λ := le_mul_of_one_le_right aux_sym_9449 hΛ
  have h4 : 420 * ℓ ^ 2 + 3 ≤ M := by nlinarith only [hM, hℓ]
  have h5 : t * Λ * (420 * ℓ ^ 2 + 3) ≤ t * (Λ * M) := by
    calc t * Λ * (420 * ℓ ^ 2 + 3) ≤ t * Λ * M := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = t * (Λ * M) := by ring
  have aux_sym_10106 : 420 * ℓ ^ 2 * t ≤ t * Λ * (420 * ℓ ^ 2) := by
    calc 420 * ℓ ^ 2 * t = t * 1 * (420 * ℓ ^ 2) := by ring
      _ ≤ t * Λ * (420 * ℓ ^ 2) := by gcongr
  nlinarith only [h1, h2, h3, h5, aux_sym_10106]

end aux_sym_9833.AuxNs6876
