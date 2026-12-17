module
public import Proofs.MvPolynomial.MvpolySubmoduleIdeal30

@[expose] public section

namespace aux_sym_5167.AuxNs191
open MvPolynomial

private theorem aux_lem_27360 {d : ℕ} (hd : 1 ≤ d) (t : ℕ) : auxDef_6390 (logDef_85 d t) d (2 + 5 / (6 * ((t : ℝ) + 1))) := by
  unfold auxDef_6390
  have aux_sym_9572 : (1 : ℝ) ≤ (t : ℝ) + 1 := by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  have aux_sym_4786 : (t : ℝ) + 1 ≠ 0 := by linarith
  have aux_sym_6035 : 0 < 5 / (6 * ((t : ℝ) + 1)) := by positivity
  have h_step_4734 : 5 / (6 * ((t : ℝ) + 1)) ≤ 5 / 6 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  refine ⟨by linarith, ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 5 / (6 * ((t : ℝ) + 1)) := ⟨_, rfl⟩
  rw [← hδ] at aux_sym_6035 h_step_4734 ⊢
  have h_step_18868 : (2 + δ) ≠ 0 := by linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = δ ^ 2 / (2 + δ) ^ 2 := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by
    rw [hx]
    positivity
  have hq : 4 * (2 + δ - 1) = (2 + δ) ^ 2 * (1 - x) := by
    rw [hx]
    field_simp
    ring
  have aux_sym_2439 : 0 ≤ 1 - x := by
    have h1x : 1 - x = 4 * (2 + δ - 1) / (2 + δ) ^ 2 := by
      rw [hq]
      field_simp
    rw [h1x]
    exact div_nonneg (by linarith) (by positivity)
  have h_step_54988 : 1 ≤ 12 * ((t : ℝ) + 1) ^ 2 * x := by
    have h_step_24191 : 12 * ((t : ℝ) + 1) ^ 2 * x = 25 / (3 * (2 + δ) ^ 2) := by
      rw [hx, hδ]
      field_simp
      ring
    rw [h_step_24191, le_div_iff₀ (by positivity)]
    nlinarith
  have aux_sym_4200 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have aux_sym_5187 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have h_step_53201 : ((12 * (t + 1) ^ 2 : ℕ) : ℝ) = 12 * ((t : ℝ) + 1) ^ 2 := by
    push_cast
    ring
  have aux_sym_6094 : (1 - x) ^ (12 * (t + 1) ^ 2) ≤ 1 / 2 :=
    calc (1 - x) ^ (12 * (t + 1) ^ 2) ≤ Real.exp (-x) ^ (12 * (t + 1) ^ 2) := pow_le_pow_left₀ aux_sym_2439 aux_sym_4200 _
      _ = Real.exp (((12 * (t + 1) ^ 2 : ℕ) : ℝ) * (-x)) := (Real.exp_nat_mul (-x) _).symm
      _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by rw [h_step_53201]; linarith)
      _ ≤ 1 / 2 := aux_sym_5187
  have hdk : (d : ℝ) < 2 ^ (Nat.log 2 d + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) d
  have hn : logDef_85 d t = 12 * (t + 1) ^ 2 * (Nat.log 2 d + 1) + 2 := by
    unfold logDef_85
    ring
  have hpn : (1 - x) ^ logDef_85 d t ≤ (1 / 2) ^ (Nat.log 2 d + 1) :=
    calc (1 - x) ^ logDef_85 d t ≤ (1 - x) ^ (12 * (t + 1) ^ 2 * (Nat.log 2 d + 1)) :=
          pow_le_pow_of_le_one aux_sym_2439 (by linarith) (by omega)
      _ = ((1 - x) ^ (12 * (t + 1) ^ 2)) ^ (Nat.log 2 d + 1) := pow_mul _ _ _
      _ ≤ (1 / 2) ^ (Nat.log 2 d + 1) := pow_le_pow_left₀ (pow_nonneg aux_sym_2439 _) aux_sym_6094 _
  have aux_sym_1538 : (d : ℝ) * (1 - x) ^ logDef_85 d t ≤ 1 :=
    calc (d : ℝ) * (1 - x) ^ logDef_85 d t ≤ d * (1 / 2) ^ (Nat.log 2 d + 1) :=
          mul_le_mul_of_nonneg_left hpn (Nat.cast_nonneg d)
      _ ≤ 2 ^ (Nat.log 2 d + 1) * (1 / 2) ^ (Nat.log 2 d + 1) :=
          mul_le_mul_of_nonneg_right hdk.le (by positivity)
      _ = 1 := by
          rw [← mul_pow]
          norm_num
  rw [hq, mul_pow, pow_mul]
  calc (d : ℝ) * (((2 + δ) ^ 2) ^ logDef_85 d t * (1 - x) ^ logDef_85 d t)
      = ((2 + δ) ^ 2) ^ logDef_85 d t * ((d : ℝ) * (1 - x) ^ logDef_85 d t) := by ring
    _ ≤ ((2 + δ) ^ 2) ^ logDef_85 d t * 1 := mul_le_mul_of_nonneg_left aux_sym_1538 (by positivity)
    _ = ((2 + δ) ^ 2) ^ logDef_85 d t := mul_one _

private theorem aux_lem_4081 (d t : ℕ) :
    (d : ℝ) - (2 + 5 / (6 * ((t : ℝ) + 1))) - 2 * (1 / (((auxDef_2416 t : ℕ) : ℝ) + 1)) =
      (d : ℝ) - 2 - 2 * (1 / (2 * ((t : ℝ) + 1))) := by
  unfold auxDef_2416
  push_cast
  have hT : (t : ℝ) + 1 ≠ 0 := by positivity
  have hT' : 12 * (t : ℝ) + 11 + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem aux_lem_1185 : auxDef_7740 := by
  intro C hT hS
  refine ⟨fun d t hd F hF => ?_, fun d t hd F hF => ?_⟩
  · unfold mvpolyLogDef
    intro x y hxy aux_sym_8036 hC
    have h := hT (logDef_85 d t) d (auxDef_2416 t) (by unfold logDef_85; omega) hd _
      (Or.inl (aux_lem_27360 (by omega) t)) F hF x y hxy aux_sym_8036 hC
    rw [← aux_lem_4081 d t]
    exact h
  · unfold mvpolyPrimeLogDef_4
    intro S hSp x y hxy aux_sym_8036 hC
    have h := hS (logDef_85 d t) d (auxDef_2416 t) (by unfold logDef_85; omega) hd _
      (Or.inl (aux_lem_27360 (by omega) t)) F hF S hSp x y hxy aux_sym_8036 hC
    rw [← aux_lem_4081 d t]
    exact h

end aux_sym_5167.AuxNs191
