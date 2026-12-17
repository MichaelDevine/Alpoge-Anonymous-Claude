module

public import Proofs.General.ExpLog6

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs6602

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem log_sqrt_le_lem_59 (a : ℝ) (ha : 0 ≤ a) (cH d K₀ : ℕ) (hd : 1 ≤ d) (h_step_50520 B : ℝ) : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ (lo Y aux_sym_9065 q : ℝ) (q₀ : ℕ), 1 ≤ lo → lo ≤ Y → Real.log Y ≤ B * Real.log x → aux_sym_9065 ^ 10 ≤ Real.log x →
      x ^ 2 ≤ Real.log q → 0 < q → x ^ auxDef_8068 a cH ≤ q₀ → (q₀ : ℝ) ≤ 2 * x ^ auxDef_8068 a cH →
      auxDef_11631 d q₀ x a ≤ x ^ (40 * (d : ℝ) * ((a + 12) * cH + 11 * (a + 31))) ∧ 100 ≤ auxDef_11631 d q₀ x a ∧
      x ≤ auxDef_11631 d q₀ x a ∧ aux_sym_9065 ^ 10 ≤ auxDef_11631 d q₀ x a ∧ Real.log lo ≤ Real.sqrt (auxDef_11631 d q₀ x a) ∧
      Real.log Y ≤ Real.sqrt (auxDef_11631 d q₀ x a) ∧ 10 * |h_step_50520| * max aux_sym_9065 1 ≤ auxDef_11631 d q₀ x a ∧ (K₀ : ℝ) < q₀ ∧
      x ≤ q₀ ∧ (q₀ : ℝ) ^ 10 * x ^ (4 * (a + 30)) ≤ auxDef_11631 d q₀ x a ∧ ((q₀ : ℝ) ^ 2) ^ d ≤ auxDef_11631 d q₀ x a ∧
      (d : ℝ) * (q₀ : ℝ) ^ 2 ≤ auxDef_11631 d q₀ x a ∧ Real.log ((q₀ : ℝ) ^ 2) ≤ auxDef_11631 d q₀ x a ∧
      (q₀ : ℝ) ^ ⌈x⌉₊ * lo ^ 3 ≤ q := by
  set C := auxDef_8068 a cH with h_step_29206
  have h_step_54524 : 80 ≤ C := by
    have h0 : (0 : ℝ) ≤ (a + 12) * cH := mul_nonneg (by linarith) (Nat.cast_nonneg _)
    simp only [h_step_29206, auxDef_8068]
    linarith
  have hK0 : (0 : ℝ) ≤ K₀ := Nat.cast_nonneg _
  have hB0 := abs_nonneg B
  have hc0 := abs_nonneg h_step_50520
  set T : ℝ := 4 * |B| + 50 * |h_step_50520| + 4 * C + K₀ + 10 with hT
  refine ⟨T ^ 4, fun x hx lo Y aux_sym_9065 q q₀ hlo h_step_40926 hY aux_sym_10160 aux_sym_5010 hq h_step_39300 h_step_7175 => ?_⟩
  have h_step_53901 : 10 ≤ T := by linarith
  have h_step_23329 : T ≤ T ^ 4 := by
    calc T = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_step_17829 : T ≤ x := le_trans h_step_23329 hx
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have h_step_40367 : (100 : ℝ) ≤ x := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) h_step_53901 4
    norm_num at h
    linarith
  set t : ℝ := x ^ ((1 : ℝ) / 4) with ht
  have aux_sym_9449 : 0 ≤ t := Real.rpow_nonneg hx0.le _
  have aux_sym_4785 : t ^ 4 = x := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num
  have h_step_23726 : T ≤ t := by
    have h4 : T ^ 4 ≤ t ^ 4 := by rw [aux_sym_4785]; exact hx
    exact le_of_pow_le_pow_left₀ (by norm_num) aux_sym_9449 h4
  have h_step_6817 : 10 ≤ t := le_trans h_step_53901 h_step_23726
  have h_step_51966 : Real.log x ≤ 4 * t := by
    rw [← aux_sym_4785, Real.log_pow]
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < t)
    push_cast
    linarith
  have h_step_44688 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have h_step_15019 : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx0
  have h_step_49441 : Real.sqrt x = t ^ 2 := by
    rw [← aux_sym_4785, show t ^ 4 = (t ^ 2) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have hxC : x ≤ x ^ C := by
    calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ C := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hxq : x ≤ (q₀ : ℝ) := le_trans hxC h_step_39300
  have aux_sym_1386 : (1 : ℝ) ≤ q₀ := by linarith
  have h_step_45152 : (2 : ℝ) ≤ q₀ := by linarith
  have h_step_54865 : (0 : ℝ) < q₀ := by linarith
  have h_step_3352 : 0 ≤ x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
  have hxa : 1 ≤ x ^ (4 * (a + 30)) := Real.one_le_rpow hx1 (by linarith)
  have h_step_18079 : x ≤ x ^ (4 * (a + 30)) := by
    calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ (4 * (a + 30)) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have h_step_36372 : (1 : ℝ) ≤ (q₀ : ℝ) ^ (10 * d) := one_le_pow₀ aux_sym_1386
  have aux_sym_5944 : auxDef_11631 d q₀ x a = (q₀ : ℝ) ^ (10 * d) * x ^ (4 * (a + 30)) := rfl
  have h_step_48475 : x ≤ auxDef_11631 d q₀ x a :=
    le_trans h_step_18079 (by rw [aux_sym_5944]; exact le_mul_of_one_le_left h_step_3352 h_step_36372)
  have h_step_43684 : (q₀ : ℝ) ^ (10 * d) ≤ auxDef_11631 d q₀ x a := by
    rw [aux_sym_5944]; exact le_mul_of_one_le_right (by positivity) hxa
  have h_step_48637 : t ^ 2 ≤ Real.sqrt (auxDef_11631 d q₀ x a) := by
    rw [← h_step_49441]; exact Real.sqrt_le_sqrt h_step_48475
  have hBt : 4 * |B| ≤ t := by linarith
  have h_step_22886 : B * Real.log x ≤ t ^ 2 := by
    have h1 : B * Real.log x ≤ |B| * Real.log x := mul_le_mul_of_nonneg_right (le_abs_self B) h_step_44688
    have h2 : |B| * Real.log x ≤ |B| * (4 * t) := mul_le_mul_of_nonneg_left h_step_51966 hB0
    have h3 : 4 * |B| * t ≤ t * t := mul_le_mul_of_nonneg_right hBt aux_sym_9449
    linarith
  have h_step_41770 : Real.log lo ≤ Real.log Y := Real.log_le_log (by linarith) h_step_40926
  have h_step_54627 : 0 ≤ Real.log lo := Real.log_nonneg hlo
  have hE : auxDef_11631 d q₀ x a ≤ x ^ (40 * (d : ℝ) * ((a + 12) * cH + 11 * (a + 31))) := by
    have h_step_21123 : (q₀ : ℝ) ^ (10 * d) ≤ (2 * x ^ C) ^ (10 * d) := pow_le_pow_left₀ h_step_54865.le h_step_7175 _
    have h_step_53569 : (2 * x ^ C) ^ (10 * d) ≤ x ^ ((10 * d : ℕ) : ℝ) * x ^ (C * ((10 * d : ℕ) : ℝ)) := by
      rw [mul_pow, Real.rpow_natCast, Real.rpow_mul hx0.le, Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by linarith) _)
        (pow_nonneg (Real.rpow_nonneg hx0.le C) _)
    have hsum : x ^ ((10 * d : ℕ) : ℝ) * x ^ (C * ((10 * d : ℕ) : ℝ)) * x ^ (4 * (a + 30))
        = x ^ (((10 * d : ℕ) : ℝ) + C * ((10 * d : ℕ) : ℝ) + 4 * (a + 30)) := by
      rw [Real.rpow_add hx0, Real.rpow_add hx0]
    have aux_sym_4200 : ((10 * d : ℕ) : ℝ) + C * ((10 * d : ℕ) : ℝ) + 4 * (a + 30)
        ≤ 40 * (d : ℝ) * ((a + 12) * cH + 11 * (a + 31)) := by
      have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have h1 : 0 ≤ (d : ℝ) * ((a + 12) * cH) :=
        mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith) (Nat.cast_nonneg _))
      have h2 : 0 ≤ ((d : ℝ) - 1) * a := mul_nonneg (by linarith) ha
      simp only [h_step_29206, auxDef_8068]
      push_cast
      linarith
    calc auxDef_11631 d q₀ x a = (q₀ : ℝ) ^ (10 * d) * x ^ (4 * (a + 30)) := rfl
      _ ≤ (2 * x ^ C) ^ (10 * d) * x ^ (4 * (a + 30)) := mul_le_mul_of_nonneg_right h_step_21123 h_step_3352
      _ ≤ x ^ ((10 * d : ℕ) : ℝ) * x ^ (C * ((10 * d : ℕ) : ℝ)) * x ^ (4 * (a + 30)) :=
          mul_le_mul_of_nonneg_right h_step_53569 h_step_3352
      _ = _ := hsum
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1 aux_sym_4200
  have h_step_23129 : 10 * |h_step_50520| * max aux_sym_9065 1 ≤ auxDef_11631 d q₀ x a := by
    have hm : max aux_sym_9065 1 ≤ 1 + 4 * t := by
      rcases le_or_gt aux_sym_9065 1 with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h.le]
        have : aux_sym_9065 ≤ aux_sym_9065 ^ 10 := by
          calc aux_sym_9065 = aux_sym_9065 ^ 1 := (pow_one _).symm
            _ ≤ aux_sym_9065 ^ 10 := pow_le_pow_right₀ h.le (by norm_num)
        linarith
    have hct : 50 * |h_step_50520| ≤ t := by linarith
    have h1 : 10 * |h_step_50520| * max aux_sym_9065 1 ≤ 10 * |h_step_50520| * (1 + 4 * t) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    have h2 : |h_step_50520| * 1 ≤ |h_step_50520| * t := mul_le_mul_of_nonneg_left (by linarith) hc0
    have h3 : 50 * |h_step_50520| * t ≤ t * t := mul_le_mul_of_nonneg_right hct aux_sym_9449
    have h4 : t * t ≤ x := by
      rw [← aux_sym_4785]
      have h5 : (1 : ℝ) ≤ t * t := by nlinarith only [h_step_6817]
      have aux_sym_10106 := mul_le_mul_of_nonneg_left h5 (mul_nonneg aux_sym_9449 aux_sym_9449)
      linarith
    linarith
  have hlast : (q₀ : ℝ) ^ ⌈x⌉₊ * lo ^ 3 ≤ q := by
    have h_step_28869 : 0 < lo := by linarith
    have h_step_37854 : 0 < (q₀ : ℝ) ^ ⌈x⌉₊ := pow_pos h_step_54865 _
    have h_step_14704 : 0 < lo ^ 3 := pow_pos h_step_28869 3
    rw [← Real.log_le_log_iff (mul_pos h_step_37854 h_step_14704) hq, Real.log_mul h_step_37854.ne' h_step_14704.ne', Real.log_pow,
      Real.log_pow]
    have hn : (⌈x⌉₊ : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx0.le).le
    have hlq : Real.log q₀ ≤ 1 + C * (4 * t) := by
      have h1 : Real.log q₀ ≤ Real.log (2 * x ^ C) := Real.log_le_log h_step_54865 h_step_7175
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 C).ne', Real.log_rpow hx0] at h1
      have h2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
      have h3 : C * Real.log x ≤ C * (4 * t) := mul_le_mul_of_nonneg_left h_step_51966 (by linarith)
      linarith
    have h_step_49658 : 0 ≤ Real.log q₀ := Real.log_nonneg aux_sym_1386
    have h_step_50089 : Real.log lo ≤ t ^ 2 := by linarith
    have h_step_2179 : 1 + C * (4 * t) ≤ t ^ 2 := by
      have h4 : 4 * C + 10 ≤ t := by linarith
      have h5 : (4 * C + 10) * t ≤ t * t := mul_le_mul_of_nonneg_right h4 aux_sym_9449
      linarith
    have hA : (⌈x⌉₊ : ℝ) * Real.log q₀ ≤ (x + 1) * t ^ 2 := by
      calc (⌈x⌉₊ : ℝ) * Real.log q₀ ≤ (x + 1) * Real.log q₀ := mul_le_mul_of_nonneg_right hn h_step_49658
        _ ≤ (x + 1) * t ^ 2 := by
          have hlt : Real.log (q₀ : ℝ) ≤ t ^ 2 := by linarith
          have h_step_7377 : (0 : ℝ) ≤ x + 1 := by linarith
          exact mul_le_mul_of_nonneg_left hlt h_step_7377
    have hfin : (x + 1) * t ^ 2 + 3 * t ^ 2 ≤ x ^ 2 := by
      rw [← aux_sym_4785]
      have hs0 : (0 : ℝ) ≤ t ^ 2 := by positivity
      have hs : (100 : ℝ) ≤ t ^ 2 := by nlinarith only [h_step_6817]
      have e1 : 4 * t ^ 2 ≤ t ^ 2 * t ^ 2 := mul_le_mul_of_nonneg_right (by linarith) hs0
      have e2 : t ^ 2 * t ^ 2 ≤ t ^ 2 * t ^ 2 * t ^ 2 := by
        have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ t ^ 2) (mul_nonneg hs0 hs0)
        linarith
      have aux_sym_7858 : 2 * (t ^ 2 * t ^ 2 * t ^ 2) ≤ t ^ 2 * (t ^ 2 * t ^ 2 * t ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (mul_nonneg hs0 hs0) hs0)
      linarith
    push_cast
    linarith
  have h_step_42554 : (q₀ : ℝ) ^ 10 * x ^ (4 * (a + 30)) ≤ auxDef_11631 d q₀ x a := by
    rw [aux_sym_5944]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ aux_sym_1386 (by omega)) h_step_3352
  have h_step_11541 : ((q₀ : ℝ) ^ 2) ^ d ≤ auxDef_11631 d q₀ x a := by
    rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ aux_sym_1386 (by omega)) h_step_43684
  have h12 : (d : ℝ) * (q₀ : ℝ) ^ 2 ≤ auxDef_11631 d q₀ x a := by
    have hdn : d < 2 ^ d := by first | exact Nat.lt_two_pow_self | exact Nat.aux_lt_lem_1338 d
    have aux_sym_5488 : (d : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast hdn.le
    calc (d : ℝ) * (q₀ : ℝ) ^ 2 ≤ (q₀ : ℝ) ^ d * (q₀ : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_trans aux_sym_5488 (pow_le_pow_left₀ (by norm_num) h_step_45152 d)) (by positivity)
      _ = (q₀ : ℝ) ^ (d + 2) := by ring
      _ ≤ (q₀ : ℝ) ^ (10 * d) := pow_le_pow_right₀ aux_sym_1386 (by omega)
      _ ≤ auxDef_11631 d q₀ x a := h_step_43684
  have h13 : Real.log ((q₀ : ℝ) ^ 2) ≤ auxDef_11631 d q₀ x a := by
    have h1 := Real.log_le_sub_one_of_pos (pow_pos h_step_54865 2)
    have h2 : (q₀ : ℝ) ^ 2 ≤ (q₀ : ℝ) ^ (10 * d) := pow_le_pow_right₀ aux_sym_1386 (by omega)
    linarith
  refine ⟨hE, by linarith, h_step_48475, by linarith, by linarith, by linarith, h_step_23129, by linarith, hxq, h_step_42554, h_step_11541,
    h12, h13, hlast⟩

end aux_sym_10207.AuxNs6602
