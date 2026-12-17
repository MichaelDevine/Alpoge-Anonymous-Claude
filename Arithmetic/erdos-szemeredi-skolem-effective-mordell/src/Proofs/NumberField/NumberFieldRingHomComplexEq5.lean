module
public import Proofs.NumberField.NumberFieldFinrankLinIndep3

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField

variable {A : ℕ → ℕ → ℕ → ℕ → ℕ}

theorem aux_sym_6631 {F : Type} [Field F] (σ : F →+* ℂ) {n : ℕ} (α : Fin n → F) (x : Fin n → ℤ) :
    σ (∑ i, α i * (x i : F)) = ∑ i, σ (α i) * (x i : ℂ) := by
  simp [map_sum, map_mul, map_intCast]

theorem aux_lem_13920 (hL : numberFieldFinrankRingHomDef_35) (hB : numberFieldDef_204) (d t : ℕ) : auxDef_3491 1 d t d := by
  intro F _ _ hd σ α x aux_sym_8036
  have hsum : ∑ i, σ (α i) * (x i : ℂ) = σ (α 0) * (x 0 : ℂ) := Fin.sum_univ_one _
  rw [hsum] at aux_sym_8036 ⊢
  have hα : α 0 ≠ 0 := by intro h; apply aux_sym_8036; simp [h]
  have hx0 : x 0 ≠ 0 := by intro h; apply aux_sym_8036; simp [h]
  have hx : x ≠ 0 := fun h => hx0 (by simp [h])
  have hs1 : 1 ≤ aux_sym_7327 x := hB.2 1 x hx
  obtain ⟨_, h_step_3691⟩ := hB.1 F 1 α
  have h_step_55136 := hL F σ (α 0) hα
  rw [hd] at h_step_55136
  have aux_sym_7047 : (![α 0] : Fin 1 → F) = α := by ext i; fin_cases i; rfl
  rw [aux_sym_7047] at h_step_55136
  have h_step_47162 : (1 : ℝ) ≤ ‖((x 0 : ℤ) : ℂ)‖ := by
    rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hx0
  have he0 : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
  have aux_sym_5406 : aux_sym_7327 x ^ (-(((1 : ℕ) : ℝ) - 1 + 1 / ((t : ℝ) + 1))) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hs1 (by push_cast; linarith)
  have hD : 0 ≤ aux_sym_9179 α := (hB.1 F 1 α).1
  have hdm : (d : ℝ) * aux_sym_9179 α ≤ (d : ℝ) * logDef_125 α :=
    mul_le_mul_of_nonneg_left (show aux_sym_9179 α ≤ logDef_125 α by linarith) (Nat.cast_nonneg d)
  have aux_sym_4200 : Real.exp (-((d : ℝ) * logDef_125 α)) ≤ Real.exp (-((d : ℝ) * aux_sym_9179 α)) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [norm_mul]
  calc Real.exp (-((d : ℝ) * logDef_125 α)) * aux_sym_7327 x ^ (-(((1 : ℕ) : ℝ) - 1 + 1 / ((t : ℝ) + 1)))
      ≤ Real.exp (-((d : ℝ) * logDef_125 α)) * 1 := by gcongr
    _ ≤ Real.exp (-((d : ℝ) * aux_sym_9179 α)) := by rw [mul_one]; exact aux_sym_4200
    _ ≤ ‖σ (α 0)‖ := h_step_55136
    _ ≤ ‖σ (α 0)‖ * ‖((x 0 : ℤ) : ℂ)‖ := le_mul_of_one_le_right (norm_nonneg _) h_step_47162

theorem aux_lem_28357 (hQ : auxDef_3766 A) (hL : numberFieldFinrankRingHomDef_35) (hC : numberFieldLogSumDef_2) (hE : numberFieldLogSumDef_3)
    (hF : numberFieldLinIndepRingHomDef_2) (hB : numberFieldDef_204) (m d t : ℕ) (ih : auxDef_3491 (m + 1) d t (auxDef_7697 A (m + 1) d t)) :
    auxDef_3491 (m + 2) d t (auxDef_7697 A (m + 2) d t) := by
  intro F _ _ hd σ α x aux_sym_8036
  have h_step_47821 : auxDef_7697 A (m + 2) d t =
      max (d * (m + 3 + A (m + 2) (m + 3) d t)) (auxDef_7697 A (m + 1) d t * (2 + A (m + 2) (m + 3) d t)) := rfl
  set Q : ℕ := A (m + 2) (m + 3) d t with h_step_49587
  set a' : ℕ := auxDef_7697 A (m + 1) d t with ha'
  set e : ℝ := 1 / ((t : ℝ) + 1) with he
  have he0 : 0 ≤ e := by positivity
  have hx : x ≠ 0 := by rintro rfl; simp at aux_sym_8036
  have hs1 : 1 ≤ aux_sym_7327 x := hB.2 _ x hx
  obtain ⟨hα0, h_step_3691⟩ := hB.1 F _ α
  set hh := logDef_125 α with h_step_28323
  have h_step_23650 : 1 ≤ hh := by linarith
  obtain ⟨i₀, hi₀⟩ : ∃ i, α i ≠ 0 := by
    by_contra h; push_neg at h; apply aux_sym_8036; simp [h]
  obtain ⟨hind, h_step_48364, aux_sym_8200⟩ := hF F (m + 2) α i₀ hi₀
  set aux_sym_2152 := ‖∑ i, σ (α i) * (x i : ℂ)‖ with h_step_18414
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h_step_4308 : 0 ≤ ((m + 2 : ℕ) : ℝ) - 1 + e := by push_cast; linarith
  have hpowle : aux_sym_7327 x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hs1 (by linarith)
  have h_step_37633 : (0 : ℝ) ≤ (auxDef_7697 A (m + 2) d t : ℝ) * hh := by positivity
  by_cases h_step_41736 : aux_sym_7327 x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e)) ≤ aux_sym_2152
  · have h_step_34010 : Real.exp (-((auxDef_7697 A (m + 2) d t : ℝ) * hh)) ≤ 1 := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
    calc Real.exp (-((auxDef_7697 A (m + 2) d t : ℝ) * hh)) * aux_sym_7327 x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e))
        ≤ 1 * aux_sym_7327 x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e)) := by gcongr
      _ ≤ aux_sym_2152 := by rw [one_mul]; exact h_step_41736
  push_neg at h_step_41736
  have h_step_52047 : ∏ i : Fin (m + 2), ‖∑ j : Fin (m + 2), σ (auxDef_6719 α (auxDef_12819 i₀ i) j) * (x j : ℂ)‖ ≤
      aux_sym_7327 x ^ (-e) := by
    calc _ ≤ aux_sym_2152 * aux_sym_7327 x ^ (m + 2 - 1) := aux_sym_8200 σ x
      _ ≤ aux_sym_7327 x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e)) * aux_sym_7327 x ^ (m + 2 - 1) :=
          mul_le_mul_of_nonneg_right h_step_41736.le (by positivity)
      _ = aux_sym_7327 x ^ (-e) := by
          rw [show m + 2 - 1 = m + 1 from rfl, ← Real.rpow_natCast, ← Real.rpow_add (by linarith)]
          congr 1; push_cast; ring
  by_cases h_step_34892 : (Q : ℝ) * aux_sym_7731 (auxDef_6719 α) < Real.log (aux_sym_7327 x)
  · obtain ⟨y, hy0, hyx, h_step_44593⟩ :=
      hQ (m + 2) (m + 3) d t (by omega) F hd σ (auxDef_6719 α) (auxDef_12819 i₀) hind x hx h_step_52047 h_step_34892
    rw [h_step_48364] at h_step_44593
    obtain ⟨α', x', hsum', h_step_51814, hα'⟩ := hE F (m + 1) α y x hy0 hyx
    have aux_sym_1515 : ∑ i, σ (α' i) * (x' i : ℂ) = ∑ i, σ (α i) * (x i : ℂ) := by
      rw [← aux_sym_6631, ← aux_sym_6631, hsum']
    have hne' : ∑ i, σ (α' i) * (x' i : ℂ) ≠ 0 := aux_sym_1515 ▸ aux_sym_8036
    have hx' : x' ≠ 0 := by rintro rfl; simp at hne'
    have h_step_28023 : 1 ≤ aux_sym_7327 x' := hB.2 _ x' hx'
    have key := ih F hd σ α' x' hne'
    rw [aux_sym_1515] at key
    refine le_trans ?_ key
    obtain ⟨_, h_step_41386⟩ := hB.1 F _ α'
    have hy1 : 1 ≤ aux_sym_7327 y := hB.2 _ y hy0
    have h_step_11388 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    have h_step_49017 : Real.log (2 * aux_sym_7327 y) = Real.log 2 + Real.log (aux_sym_7327 y) :=
      Real.log_mul (by norm_num) (by linarith)
    have hhh' : logDef_125 α' ≤ (2 + (Q : ℝ)) * hh := by
      have hdiff : logDef_125 α' = hh + (aux_sym_9179 α' - aux_sym_9179 α) := by simp only [h_step_28323, logDef_125]; ring
      rw [hdiff]
      have h_step_14648 : (0 : ℝ) ≤ Q * hh := by positivity
      nlinarith
    have hmax : (a' : ℝ) * (2 + Q) ≤ auxDef_7697 A (m + 2) d t := by
      rw [h_step_47821]; exact_mod_cast le_max_right _ _
    have aux_sym_4200 : Real.exp (-((auxDef_7697 A (m + 2) d t : ℝ) * hh)) ≤ Real.exp (-((a' : ℝ) * logDef_125 α')) := by
      apply Real.exp_le_exp.mpr
      have h1 : (a' : ℝ) * logDef_125 α' ≤ (a' : ℝ) * ((2 + Q) * hh) :=
        mul_le_mul_of_nonneg_left hhh' (by positivity)
      have h2 : (a' : ℝ) * (2 + Q) * hh ≤ (auxDef_7697 A (m + 2) d t : ℝ) * hh :=
        mul_le_mul_of_nonneg_right hmax (by linarith)
      nlinarith
    have aux_sym_5406 : aux_sym_7327 x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e)) ≤ aux_sym_7327 x' ^ (-(((m + 1 : ℕ) : ℝ) - 1 + e)) := by
      calc aux_sym_7327 x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e)) ≤ aux_sym_7327 x ^ (-(((m + 1 : ℕ) : ℝ) - 1 + e)) :=
            Real.rpow_le_rpow_of_exponent_le hs1 (by push_cast; linarith)
        _ ≤ aux_sym_7327 x' ^ (-(((m + 1 : ℕ) : ℝ) - 1 + e)) :=
            Real.rpow_le_rpow_of_nonpos (by linarith) h_step_51814 (by push_cast; linarith)
    exact mul_le_mul aux_sym_4200 aux_sym_5406 (by positivity) (by positivity)
  · push_neg at h_step_34892
    rw [h_step_48364] at h_step_34892
    have hβ : (∑ i, α i * (x i : F)) ≠ 0 := by
      intro h; apply aux_sym_8036; rw [← aux_sym_6631, h, map_zero]
    have h_step_55136 := hL F σ _ hβ
    rw [aux_sym_6631, hd] at h_step_55136
    have h_step_31245 := hC F (m + 2) α x hx
    have h_step_31351 : Real.log (((m + 2 : ℕ) : ℝ) * aux_sym_7327 x) =
        Real.log ((m + 2 : ℕ) : ℝ) + Real.log (aux_sym_7327 x) := Real.log_mul (by positivity) (by linarith)
    rw [h_step_31351] at h_step_31245
    have h_step_27957 : Real.log ((m + 2 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have h_step_20972 : ((m + 2 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) * hh := le_mul_of_one_le_right (by positivity) h_step_23650
    have hmax : ((d * (m + 3 + Q) : ℕ) : ℝ) ≤ auxDef_7697 A (m + 2) d t := by
      rw [h_step_47821]; exact_mod_cast le_max_left _ _
    push_cast at hmax h_step_27957 h_step_20972 h_step_31245
    have h1 : aux_sym_9179 ![∑ i, α i * (x i : F)] ≤ ((m : ℝ) + 3 + Q) * hh := by nlinarith
    have hb : (d : ℝ) * aux_sym_9179 ![∑ i, α i * (x i : F)] ≤ (auxDef_7697 A (m + 2) d t : ℝ) * hh := by
      calc (d : ℝ) * aux_sym_9179 ![∑ i, α i * (x i : F)] ≤ d * (((m : ℝ) + 3 + Q) * hh) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (d * ((m : ℝ) + 3 + Q)) * hh := by ring
        _ ≤ (auxDef_7697 A (m + 2) d t : ℝ) * hh := mul_le_mul_of_nonneg_right hmax (by linarith)
    calc Real.exp (-((auxDef_7697 A (m + 2) d t : ℝ) * hh)) * aux_sym_7327 x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e))
        ≤ Real.exp (-((auxDef_7697 A (m + 2) d t : ℝ) * hh)) * 1 := by gcongr
      _ ≤ Real.exp (-((d : ℝ) * aux_sym_9179 ![∑ i, α i * (x i : F)])) := by
          rw [mul_one]; exact Real.exp_le_exp.mpr (by linarith)
      _ ≤ aux_sym_2152 := h_step_55136

theorem aux_lem_5400 (hQ : auxDef_3766 A) (hL : numberFieldFinrankRingHomDef_35) (hC : numberFieldLogSumDef_2) (hE : numberFieldLogSumDef_3)
    (hF : numberFieldLinIndepRingHomDef_2) (hB : numberFieldDef_204) : auxDef_8820 (auxDef_7697 A) := by
  intro n d t
  cases n with
  | zero => intro F _ _ _ σ α x aux_sym_8036; simp at aux_sym_8036
  | succ m =>
    induction m with
    | zero => exact aux_lem_13920 hL hB d t
    | succ m ih => exact aux_lem_28357 hQ hL hC hE hF hB m d t ih

end aux_sym_5167.AuxNs191.AuxNs380
