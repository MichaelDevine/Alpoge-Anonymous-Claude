module
public import Proofs.General.LogSqrtLt2

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1625.AuxNs5500
namespace Base

variable {T h Y h_step_41925 Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y h_step_41925 Θ η s c K n)
include b

theorem aux_eq_lem_1613 : T ^ (1 / 1000 : ℝ) = s ^ 100 := by rw [b.aux_lem_6498]; norm_num
theorem aux_eq_lem_12259 : T ^ (1 / 2000 : ℝ) = s ^ 50 := by rw [b.aux_lem_6498]; norm_num
theorem aux_eq_lem_11020 : T ^ (1 / 4000 : ℝ) = s ^ 25 := by rw [b.aux_lem_6498]; norm_num

theorem aux_sym_7415 {U z M' : ℝ} (aux_sym_8118 : T ^ (1 / 1000 : ℝ) / 32 ≤ U) (aux_sym_3777 : U ≤ T ^ (1 / 1000 : ℝ) / 2)
    (hz : z ≤ h_step_41925) (hM' : M' ≤ Θ) :
    3 * (n : ℝ) * Real.log Y ≤ T ^ (1 / 2000 : ℝ) ∧ U + 30 * Real.log T ≤ T ^ (1 / 1000 : ℝ) ∧
      z + 20 * Real.log T + T ^ (1 / 2000 : ℝ) ≤ U ∧ Real.log h ≤ T ^ (1 / 4000 : ℝ) ∧
      3 * (n : ℝ) * Real.log Y + 2 * T ^ (1 / 4000 : ℝ) + 40 * Real.log T ≤ T ^ (1 / 1000 : ℝ) ∧
      M' ≤ T ^ (1 / 100000 : ℝ) ∧ 3 * (n : ℝ) * Real.log Y ≤ h_step_41925 ^ 2 := by
  rw [b.aux_eq_lem_1613] at aux_sym_8118 aux_sym_3777 ⊢
  rw [b.aux_eq_lem_12259, b.aux_eq_lem_11020, ← b.fld_894]
  have h_step_55190 := b.aux_sym_4386
  have hL := b.log_le_lem_407
  have h_step_44881 := b.fld_1884
  have h_step_5602 := b.fld_583
  have h_step_8675 : Θ ^ 2 ≤ s := b.aux_le_lem_8722 (by norm_num)
  have h_step_36657 : Θ ^ 1 ≤ s := b.aux_le_lem_8722 (by norm_num)
  have hs := b.aux_le_lem_3544
  have h_step_28278 : s ≤ s ^ 50 := b.aux_le_lem_1259 (by norm_num)
  have h_step_24191 : s ≤ s ^ 25 := b.aux_le_lem_1259 (by norm_num)
  have h_step_3268 : s ^ 100 = s ^ 50 * s ^ 50 := by ring
  have h_step_29213 : s ^ 100 = s ^ 25 * s ^ 75 := by ring
  have h_step_54583 : 100 * s ≤ s ^ 75 := b.aux_le_lem_9228 (by norm_num)
  have h_step_41644 : 100 * s ≤ s ^ 50 := b.aux_le_lem_9228 (by norm_num)
  have hsq : 43 * Θ ≤ s := by nlinarith
  have hlh : Real.log h ≤ h_step_41925 := b.aux_sym_1510.trans b.log_le_lem_474
  have p1 : 100 * s ^ 50 ≤ s ^ 100 := by rw [h_step_3268]; nlinarith
  have p2 : 100 * s ^ 25 ≤ s ^ 100 := by rw [h_step_29213]; nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

theorem aux_decl_373 {R o rr r M z aux_sym_3590 ρ : ℝ} (h_step_12408 : 0 ≤ R) (h_step_11209 : R ≤ Θ) (h_step_6475 : 0 ≤ o) (h_step_6791 : o ≤ 1) (h_step_53053 : 0 ≤ rr)
    (h_step_12771 : rr ≤ h_step_41925) (hr1 : 1 ≤ r) (hrn : r ≤ n) (hM1 : 1 ≤ M) (h_step_45788 : M ≤ Θ) (h_step_18726 : 0 ≤ z) (hz : z ≤ h_step_41925)
    (h_step_35176 : |aux_sym_3590| ≤ K) (hρ : ρ = rr + 2 * r) :
    aux_sym_3590 * (R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1) + aux_sym_3590 * Real.sqrt (rr + 1) * (o + 1) ≤
        12 * K * Θ ^ 4 ∧
      aux_sym_3590 * ρ * (R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1) ≤ T ∧ 1 ≤ ρ ∧ ρ ≤ 3 * Θ := by
  have h_step_44881 := b.fld_1884
  have h_step_5602 := b.fld_583
  have hΘ := b.aux_sym_1209
  have hL := b.log_le_lem_407
  have aux_sym_9303 := b.log_le_lem_547
  have hn := b.aux_sym_9024
  have hK := b.fld_568
  have h_step_32399 := b.aux_le_lem_687
  have h_step_50534 : Real.sqrt (M * z + 1) ≤ M * z + 1 := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ M) h_step_18726]
  have h_step_49918 : Real.sqrt (rr + 1) ≤ rr + 1 := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have h_step_12873 : M * z ≤ Θ * Θ := mul_le_mul h_step_45788 (hz.trans h_step_5602) h_step_18726 (by linarith)
  have hP0 : 0 ≤ R + 1 + Real.sqrt (M * z + 1) * Real.log T := by positivity
  have hP : R + 1 + Real.sqrt (M * z + 1) * Real.log T ≤ 4 * Θ ^ 3 := by
    have h1 : Real.sqrt (M * z + 1) * Real.log T ≤ (Θ * Θ + 1) * Θ :=
      mul_le_mul (h_step_50534.trans (by linarith)) (hL.trans h_step_5602) (by linarith) (by positivity)
    nlinarith
  have h_step_17208 : 0 ≤ Real.sqrt (rr + 1) * (o + 1) := by positivity
  have hQ : Real.sqrt (rr + 1) * (o + 1) ≤ 4 * Θ := by
    have := mul_le_mul (h_step_49918.trans (by linarith : rr + 1 ≤ 2 * Θ)) (by linarith : o + 1 ≤ 2) (by linarith)
      (by linarith)
    linarith
  have aux_sym_4352 : rr + 1 ≤ 2 * Θ := by linarith
  have h_step_36804 : 1 ≤ ρ := by rw [hρ]; linarith
  have h_step_33815 : ρ ≤ 3 * Θ := by
    rw [hρ]; have : (r : ℝ) ≤ h_step_41925 := hrn.trans hn
    linarith
  have hX := mul_le_mul hP aux_sym_4352 (by linarith) (by positivity)
  have h_step_10187 : aux_sym_3590 ≤ K := (le_abs_self aux_sym_3590).trans h_step_35176
  refine ⟨?_, ?_, h_step_36804, h_step_33815⟩
  · have e1 : aux_sym_3590 * (R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1) + aux_sym_3590 * Real.sqrt (rr + 1) * (o + 1) =
        aux_sym_3590 * ((R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1) + Real.sqrt (rr + 1) * (o + 1)) := by ring
    rw [e1]
    have h0 : 0 ≤ (R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1) + Real.sqrt (rr + 1) * (o + 1) := by
      positivity
    calc aux_sym_3590 * ((R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1) + Real.sqrt (rr + 1) * (o + 1))
        ≤ K * ((R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1) + Real.sqrt (rr + 1) * (o + 1)) :=
          mul_le_mul_of_nonneg_right h_step_10187 h0
      _ ≤ K * (4 * Θ ^ 3 * (2 * Θ) + 4 * Θ) := by gcongr
      _ ≤ 12 * K * Θ ^ 4 := by nlinarith [pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ Θ) (by norm_num : 1 ≤ 4)]
  · have e1 : aux_sym_3590 * ρ * (R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1) =
        aux_sym_3590 * (ρ * ((R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1))) := by ring
    rw [e1]
    have h0 : 0 ≤ ρ * ((R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1)) := by positivity
    have aux_sym_10106 : Θ ^ 7 ≤ T := (b.aux_le_lem_8722 (by norm_num)).trans b.aux_le_lem_9971
    calc aux_sym_3590 * (ρ * ((R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1)))
        ≤ K * (ρ * ((R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1))) := mul_le_mul_of_nonneg_right h_step_10187 h0
      _ ≤ Θ * (3 * Θ * (4 * Θ ^ 3 * (2 * Θ))) := by gcongr
      _ = 24 * Θ ^ 6 := by ring
      _ ≤ Θ ^ 7 := by nlinarith [pow_pos (by linarith : (0:ℝ) < Θ) 6]
      _ ≤ T := aux_sym_10106

theorem aux_le_lem_28 {A ρ : ℝ} (h_step_36804 : 1 ≤ ρ) (hρ : ρ ≤ 3 * Θ) (hA : A ≤ 7 / 5 * h * ρ * (12 * K * Θ ^ 4) + 2) :
    (⌈A⌉₊ : ℝ) ≤ 7 / 5 * h * ρ * (12 * K * Θ ^ 4) + 3 ∧ (⌈A⌉₊ : ℝ) ≤ h * T := by
  have hh := b.aux_le_lem_4314
  have hK := b.fld_568
  have h_step_32399 := b.aux_le_lem_687
  have hΘ := b.aux_sym_1209
  have h1 : (⌈A⌉₊ : ℝ) ≤ 7 / 5 * h * ρ * (12 * K * Θ ^ 4) + 3 := by
    rcases le_or_gt A 0 with h_step_37854 | h_step_37854
    · rw [Nat.ceil_eq_zero.mpr h_step_37854]; push_cast
      have h0 : 0 ≤ h * ρ * (K * Θ ^ 4) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (by positivity))
      nlinarith
    · linarith [Nat.ceil_lt_add_one h_step_37854.le]
  refine ⟨h1, h1.trans ?_⟩
  have h7 : Θ ^ 7 ≤ T := (b.aux_le_lem_8722 (by norm_num)).trans b.aux_le_lem_9971
  have h2 : 7 / 5 * ρ * (12 * K * Θ ^ 4) + 3 ≤ Θ ^ 7 := by
    have : 7 / 5 * ρ * (12 * K * Θ ^ 4) ≤ 7 / 5 * (3 * Θ) * (12 * Θ * Θ ^ 4) := by gcongr
    have h_step_33036 : Θ ^ 7 = Θ * Θ ^ 6 := by ring
    have aux_sym_10106 : 1 ≤ Θ ^ 6 := one_le_pow₀ (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hΘ (by positivity : (0:ℝ) ≤ Θ ^ 6)]
  nlinarith [mul_le_mul_of_nonneg_left (h2.trans h7) (by linarith : (0:ℝ) ≤ h)]

end Base

namespace Base

variable {T h Y h_step_41925 Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y h_step_41925 Θ η s c K n)
include b

theorem aux_le_lem_7183 {ρ rr D : ℝ} (h_step_36804 : 1 ≤ ρ) (hρ : ρ ≤ 3 * Θ) (h_step_53053 : 0 ≤ rr) (h_step_12771 : rr ≤ h_step_41925) (hD0 : 0 ≤ D)
    (hD : D ≤ h * Θ) : ρ * (rr + 1) ^ 2 * D ≤ h * T ^ 2 / 10 ^ 10 := by
  have hΘ := b.aux_sym_1209
  have h_step_5602 := b.fld_583
  have hh := b.aux_le_lem_4314
  have aux_sym_4352 : rr + 1 ≤ 2 * Θ := by linarith [b.fld_1884]
  have h1 : ρ * (rr + 1) ^ 2 ≤ 12 * Θ ^ 3 := by
    calc ρ * (rr + 1) ^ 2 ≤ (3 * Θ) * (2 * Θ) ^ 2 := by gcongr
      _ = 12 * Θ ^ 3 := by ring
  have h_step_42554 : Θ ^ 10 ≤ T := (b.aux_le_lem_8722 (by norm_num)).trans b.aux_le_lem_9971
  have aux_sym_10106 : (10 : ℝ) ^ 10 * 12 ≤ Θ ^ 6 := by
    calc (10 : ℝ) ^ 10 * 12 ≤ 100 ^ 6 := by norm_num
      _ ≤ Θ ^ 6 := by gcongr
  have h2 : 12 * Θ ^ 4 * 10 ^ 10 ≤ T ^ 2 := by
    have e : Θ ^ 10 = Θ ^ 4 * Θ ^ 6 := by ring
    have h3 : Θ ^ 10 * Θ ^ 10 ≤ T * T := mul_le_mul h_step_42554 h_step_42554 (by positivity) (by linarith [b.aux_sym_5686])
    have h4 : 12 * Θ ^ 4 * 10 ^ 10 ≤ Θ ^ 10 := by
      rw [e]; nlinarith [pow_pos (by linarith : (0:ℝ) < Θ) 4]
    have h5 : Θ ^ 10 ≤ Θ ^ 10 * Θ ^ 10 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))
    nlinarith
  have h0 : 0 ≤ ρ * (rr + 1) ^ 2 := by positivity
  calc ρ * (rr + 1) ^ 2 * D ≤ 12 * Θ ^ 3 * (h * Θ) := mul_le_mul h1 hD hD0 (by positivity)
    _ = h * (12 * Θ ^ 4 * 10 ^ 10) / 10 ^ 10 := by ring
    _ ≤ h * T ^ 2 / 10 ^ 10 := by gcongr

theorem aux_sym_3732 {z : ℝ} (hz : z ≤ h_step_41925) :
    z ≤ T ^ (1 / 1000 : ℝ) ∧ z + 2 * (n : ℝ) * Real.log 2 ≤ T ^ (1 / 1000 : ℝ) := by
  rw [b.aux_eq_lem_1613]
  have hn := b.aux_sym_9024
  have hl : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h_step_17229 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hΘ := b.aux_sym_1209
  have h_step_5602 := b.fld_583
  have h2 : Θ ^ 2 ≤ s := b.aux_le_lem_8722 (by norm_num)
  have h_step_40367 : s ≤ s ^ 100 := b.aux_le_lem_1259 (by norm_num)
  have hn2 : 2 * (n : ℝ) * Real.log 2 ≤ 2 * h_step_41925 := by
    have := mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ 2 * n)
    linarith
  constructor <;> nlinarith

theorem aux_le_lem_7869 {C : ℝ} {E : ℕ} (hC : |C| ≤ K) (hE : 2 * n ≤ E) : T ^ C ≤ (2 : ℝ) ^ E := by
  refine b.aux_le_lem_523 ?_
  have hl : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h_step_42058 : (2 * n : ℝ) ≤ E := by exact_mod_cast hE
  have h1 : C * Real.log T ≤ K * Real.log T :=
    mul_le_mul_of_nonneg_right ((le_abs_self C).trans hC) (by linarith [b.log_le_lem_547])
  have h2 := mul_le_mul h_step_42058 hl (by norm_num) (by positivity)
  linarith [b.log_le_lem_306]

theorem aux_le_lem_6320 {M' z : ℝ} (h_step_42814 : 0 ≤ M') (hM' : M' ≤ Θ) (h_step_18726 : 0 ≤ z) (hz : z ≤ h_step_41925) :
    M' * z ≤ T ^ (1 / 1000 : ℝ) ∧ M' * z ≤ T ^ (1 / 2000 : ℝ) := by
  rw [b.aux_eq_lem_1613, b.aux_eq_lem_12259]
  have h1 : M' * z ≤ Θ * Θ := mul_le_mul hM' (hz.trans b.fld_583) h_step_18726 (by linarith [b.aux_sym_1209])
  have h2 : Θ ^ 2 ≤ s := b.aux_le_lem_8722 (by norm_num)
  have e : Θ ^ 2 = Θ * Θ := by ring
  exact ⟨by nlinarith [b.aux_le_lem_1259 (k := 100) (by norm_num)], by nlinarith [b.aux_le_lem_1259 (k := 50) (by norm_num)]⟩

end Base

end aux_sym_10207.AuxNs200.AuxNs1625.AuxNs5500
