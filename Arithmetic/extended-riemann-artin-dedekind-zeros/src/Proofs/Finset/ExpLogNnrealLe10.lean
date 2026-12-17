module
public import Proofs.Measure.MeasureNnrealLe4

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

namespace AuxNs4322

theorem aux_le_lem_9191 (hN : aux_sym_25 h η β r k₀) {k : ℤ} (hk : expDef_20 h η β k) :
    (0 ≤ k ∧ k < logDef_79 η) ∧ AuxNs259.expDef_28 η β k := by
  have hh := hN.h_pos; have hη := hN.fld_2681; have hβ := hN.fld_2271; have hβ' := hN.fld_1526
  obtain ⟨h1, h2⟩ := hk
  unfold aux_sym_9400 at h1 h2
  unfold aux_sym_8062 at h2
  have e0 : Real.exp (k * η) < Real.exp ((k + 1) * η) := Real.exp_lt_exp.2 (by linarith)
  have e1 : 7 / 5 * (1 - β) ≤ Real.exp (k * η) := by
    by_contra hc
    push_neg at hc
    have := mul_lt_mul_of_pos_left hc hh
    linarith
  have e2 : Real.exp ((k + 1) * η) ≤ 7 / 5 * (1 + β) := by
    by_contra hc
    push_neg at hc
    have := mul_lt_mul_of_pos_left hc hh
    linarith
  refine ⟨⟨?_, ?_⟩, ⟨by linarith, by linarith⟩⟩
  · by_contra hc
    push_neg at hc
    have hk : (k : ℝ) ≤ 0 := by exact_mod_cast hc.le
    have : Real.exp (k * η) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.2 (mul_nonpos_of_nonpos_of_nonneg hk hη.le)
    linarith
  · have h3 : (k + 1) * η < Real.log 2 := (Real.lt_log_iff_exp_lt (by norm_num)).2 (by linarith)
    have h4 : (k : ℝ) + 1 < Real.log 2 / η := by rw [lt_div_iff₀ hη]; exact h3
    unfold logDef_79
    rw [Int.lt_ceil]
    linarith

theorem aux_le_lem_10188 (hN : aux_sym_25 h η β r k₀) {k : ℤ} (hk : ¬expDef_20 h η β k) {l : ℕ} {b : ℝ} (aux_sym_989 : 0 ≤ b)
    (hb1 : b ≤ 1) : auxDef_8924 h β r b (r * b) l (aux_sym_8062 h η k) ≤ auxDef_7852 β r := by
  have hh := hN.h_pos; have hr := hN.fld_2639; have hβ := hN.fld_2271; have hβ' := hN.fld_1526
  have hη := hN.fld_2681; have aux_sym_600 := hN.fld_1681
  have ha := aux_lt_lem_1059 hh
  have hρ := aux_lt_lem_514 (β := β) hr
  have hD : 0 < 3 * aux_sym_9400 h * (aux_sym_3513 β r : ℝ) := mul_pos (mul_pos (by norm_num) ha) hρ
  have h_step_12408 : (0 : ℝ) ≤ aux_sym_637 β r := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have h_step_17229 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have h_step_33797 : 60 * (r : ℝ) ≤ β * aux_sym_637 β r := by
    have := Nat.le_ceil (60 * (r : ℝ) / β)
    rw [div_le_iff₀ hβ] at this
    unfold aux_sym_637
    linarith
  have hab : aux_sym_9400 h * b ≤ aux_sym_9400 h := mul_le_of_le_one_right ha.le hb1
  have hm1 := min_le_left (aux_sym_9400 h * b) (aux_sym_8062 h η k)
  have aux_sym_3668 := min_le_right (aux_sym_9400 h * b) (aux_sym_8062 h η k)
  have h_step_49023 : 6 * min (aux_sym_9400 h * b) (aux_sym_8062 h η k) - 2 * aux_sym_8062 h η k ≤ 4 * aux_sym_9400 h - 2 * aux_sym_9400 h * β := by
    unfold expDef_20 at hk
    rcases not_and_or.1 hk with aux_sym_8976 | h_step_30432
    · push_neg at aux_sym_8976
      have aux_sym_4200 : Real.exp η ≤ 1 + 2 * η := by
        have := Real.abs_exp_sub_one_le (x := η) (by rw [abs_of_pos hη]; linarith)
        rw [abs_of_pos hη] at this
        linarith [le_abs_self (Real.exp η - 1)]
      have hμ1 : aux_sym_8062 h η k ≤ h * Real.exp (k * η) * (1 + 2 * η) := by
        unfold aux_sym_8062
        rw [show ((k : ℝ) + 1) * η = k * η + η by ring, Real.exp_add, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left aux_sym_4200 (mul_pos hh (Real.exp_pos _)).le
      have h_step_55639 : h * Real.exp (k * η) * (1 + 2 * η) ≤ aux_sym_9400 h * (1 - β) * (1 + 2 * η) :=
        mul_le_mul_of_nonneg_right aux_sym_8976.le (by linarith)
      have e1 := mul_le_mul_of_nonneg_left aux_sym_600 ha.le
      have e2 : 0 ≤ aux_sym_9400 h * β * η := mul_nonneg (mul_nonneg ha.le hβ.le) hη.le
      nlinarith [mul_nonneg ha.le hβ.le]
    · push_neg at h_step_30432
      linarith
  have h_step_2030 : 3 * aux_sym_9400 h * b + max 0 (6 * min (aux_sym_9400 h * b) (aux_sym_8062 h η k) - 3 * aux_sym_9400 h * b - 2 * aux_sym_8062 h η k) ≤
      4 * aux_sym_9400 h - 2 * aux_sym_9400 h * β := by
    have := mul_le_mul_of_nonneg_left hβ' ha.le
    rcases le_total 0 (6 * min (aux_sym_9400 h * b) (aux_sym_8062 h η k) - 3 * aux_sym_9400 h * b - 2 * aux_sym_8062 h η k) with hc | hc
    · rw [max_eq_right hc]; linarith
    · rw [max_eq_left hc]; linarith
  have aux_sym_4786 := le_max_left (0 : ℝ) (6 * min (aux_sym_9400 h * b) (aux_sym_8062 h η k) - 3 * aux_sym_9400 h * b - 2 * aux_sym_8062 h η k)
  unfold auxDef_8924 auxDef_7852
  rw [div_le_div_iff₀ hD (by linarith)]
  generalize max 0 (6 * min (aux_sym_9400 h * b) (aux_sym_8062 h η k) - 3 * aux_sym_9400 h * b - 2 * aux_sym_8062 h η k) = T at h_step_2030 aux_sym_4786 ⊢
  have e1 : T * ((aux_sym_637 β r : ℝ) / 2 - l) ≤ T * ((aux_sym_637 β r : ℝ) / 2) := mul_le_mul_of_nonneg_left (by linarith) aux_sym_4786
  have e2 : (aux_sym_637 β r : ℝ) / 2 * (3 * aux_sym_9400 h * b + T) ≤ (aux_sym_637 β r : ℝ) / 2 * (4 * aux_sym_9400 h - 2 * aux_sym_9400 h * β) :=
    mul_le_mul_of_nonneg_left h_step_2030 (by linarith)
  have aux_sym_7858 : aux_sym_9400 h * r * b ≤ aux_sym_9400 h * r := mul_le_of_le_one_right (mul_nonneg ha.le hr0) hb1
  have aux_sym_755 : aux_sym_9400 h * (60 * r) ≤ aux_sym_9400 h * (β * aux_sym_637 β r) := mul_le_mul_of_nonneg_left h_step_33797 ha.le
  have aux_sym_6595 : 0 ≤ aux_sym_9400 h * β * aux_sym_637 β r := mul_nonneg (mul_nonneg ha.le hβ.le) h_step_12408
  have hN' : 3 * aux_sym_9400 h * (r * b + aux_sym_637 β r * b / 2) + T * ((aux_sym_637 β r : ℝ) / 2 - l) ≤
      (2 - β / 2) * aux_sym_637 β r * aux_sym_9400 h := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hN' (by positivity : (0 : ℝ) ≤ 3 * aux_sym_3513 β r)]

theorem aux_le_lem_7440 (hN : aux_sym_25 h η β r k₀) :
    Real.toNNReal ((2 - 4 / 5 * β) * aux_sym_637 β r / (3 * aux_sym_3513 β r)) ≤ 1 := by
  have hρ := aux_lt_lem_514 (β := β) hN.fld_2639
  have h_step_10896 : (aux_sym_3513 β r : ℝ) = aux_sym_637 β r + 2 * r := by unfold aux_sym_3513; push_cast; ring
  have h_step_12408 : (0 : ℝ) ≤ aux_sym_637 β r := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have h_step_37646 := mul_nonneg hN.fld_2271.le h_step_12408
  calc _ ≤ Real.toNNReal 1 :=
        Real.toNNReal_le_toNNReal ((div_le_one (by linarith)).2 (by rw [h_step_10896]; linarith))
    _ = 1 := Real.toNNReal_one

theorem aux_le_lem_9220 (hN : aux_sym_25 h η β r k₀) :
    (2 - 4 / 5 * β) * aux_sym_637 β r / (3 * aux_sym_3513 β r) ≤ auxDef_7852 β r := by
  have h_step_37646 := mul_nonneg hN.fld_2271.le (Nat.cast_nonneg (α := ℝ) (aux_sym_637 β r))
  unfold auxDef_7852
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem aux_lem_29277 (hN : aux_sym_25 h η β r k₀) (i : ℕ) : (AuxNs259.auxDef_13334 r η k₀ i).AuxNs149 r k₀ (logDef_79 η) := by
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 (by have := hN.fld_2639; omega)
  have hE : (0 : ℤ) ≤ logDef_79 η := by
    unfold logDef_79
    exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hN.fld_2681.le)
  refine ⟨fun k j₁ j₂ hj => ?_, fun j k => ?_, fun j k hj => ?_, fun j k aux_sym_8036 => ?_⟩
  · have hj' : (j₁ : ℝ) ≤ j₂ := by exact_mod_cast hj
    simp only [AuxNs259.auxDef_13334, AuxNs259.aux_sym_165]
    split_ifs <;> first
      | exact le_rfl
      | exact zero_le _
      | exact zero_le_one
      | (exfalso; omega)
      | (apply Real.toNNReal_le_toNNReal; gcongr)
      | norm_num
  · simp only [AuxNs259.auxDef_13334, AuxNs259.aux_sym_165]
    split_ifs <;> first
      | exact zero_le_one
      | exact le_rfl
      | (calc _ ≤ Real.toNNReal 1 := Real.toNNReal_le_toNNReal
                (by have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
                    linarith)
            _ = 1 := Real.toNNReal_one)
  · have h_step_39101 : (r : ℝ) ≤ j := by exact_mod_cast hj
    have aux_sym_8999 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    simp only [AuxNs259.auxDef_13334, AuxNs259.aux_sym_165]
    split_ifs <;> first
      | (rw [Real.toNNReal_eq_zero,   sub_nonpos, one_le_div hr0]; linarith)
      | (exfalso; omega)
      | rfl
  · simp only [AuxNs259.auxDef_13334] at aux_sym_8036
    split_ifs at aux_sym_8036 with h1 h2 h3
    all_goals first
      | exact absurd rfl aux_sym_8036
      | exact ⟨le_trans hN.fld_2185 h1.1, h1.2⟩
      | exact ⟨h2.1, lt_of_lt_of_le h2.2 hE⟩

theorem sum_lem_164 (hh : 0 < h) (hr : 1 ≤ r) (b μ : ℝ) :
    ∑ l : Fin (aux_sym_637 β r + 1), auxDef_8924 h β r b (r * b) l μ =
      ∑ l : Fin (aux_sym_637 β r + 1), ((aux_sym_637 β r : ℝ) - (l : ℕ) + r) / aux_sym_3513 β r * b := by
  have ha := (aux_lt_lem_1059 hh).ne'
  have hρ := (aux_lt_lem_514 (β := β) hr).ne'
  have hs : ∑ l : Fin (aux_sym_637 β r + 1), ((aux_sym_637 β r : ℝ) / 2 - (l : ℕ)) = 0 := by
    have hG := Finset.sum_range_id_mul_two (aux_sym_637 β r + 1)
    rw [Nat.add_sub_cancel] at hG
    have hF := Fin.sum_univ_eq_sum_range (fun l => (l : ℝ)) (aux_sym_637 β r + 1)
    have hG' : (∑ l : Fin (aux_sym_637 β r + 1), ((l : ℕ) : ℝ)) * 2 = ((aux_sym_637 β r : ℝ) + 1) * aux_sym_637 β r := by
      rw [hF]
      have hc := congrArg (Nat.cast (R := ℝ)) hG
      push_cast at hc
      linear_combination hc
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linarith
  simp only [auxDef_8924]
  generalize max 0 (6 * min (aux_sym_9400 h * b) μ - 3 * aux_sym_9400 h * b - 2 * μ) = T
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  calc _ = ∑ l : Fin (aux_sym_637 β r + 1),
        (T / (3 * aux_sym_9400 h * aux_sym_3513 β r) - b / aux_sym_3513 β r) * ((aux_sym_637 β r : ℝ) / 2 - (l : ℕ)) :=
        Finset.sum_congr rfl fun l _ => by field_simp; ring
    _ = 0 := by rw [← Finset.mul_sum, hs, mul_zero]

end AuxNs4322

end aux_sym_10207.AuxNs200

