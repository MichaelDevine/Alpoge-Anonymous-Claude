module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxStruct21.LogNs2

theorem aux_sym_3255 {β h_step_2797 B C' x Y : ℝ} {n r G' eq eq₁ w : ℕ} (hβ : 0 < β) (h_step_34606 : 0 < h_step_2797)
    (hPL : 3 * |B| + |C'| + h_step_2797 + 300 / β + 30 ≤ Real.log x) (aux_sym_2854 : 10 ^ 4 ≤ Real.log x)
    (hn : 1 ≤ n) (hrn : r ≤ n) (hw : (w : ℝ) ≤ 60 * n / β + 1) (hG : (G' : ℝ) ≤ |C'| * Real.log x)
    (heq : (n : ℝ) * Real.log x ^ 3 / 2 ≤ eq) (h_step_12373 : eq₁ ≤ eq) (h_step_21753 : (eq : ℝ) - eq₁ ≤ h_step_2797 * n)
    (hY : Real.log Y ≤ B * Real.log x) :
    3 * (n : ℝ) * Real.log Y + (h_step_2797 + 20) * n + 4 * w ≤ eq * Real.log 2 ∧
      6 * n + (G' + 1) * r + 3 * n ≤ eq₁ - 3 * w - 9 * n ∧
      3 * (n : ℝ) * Real.log Y + n ≤ ((eq₁ - 3 * w - 9 * n : ℕ) : ℝ) * Real.log 2 := by
  set L := Real.log x
  have aux_sym_989 : 0 ≤ 300 / β := by positivity
  have h_step_37978 := abs_nonneg B
  have h_step_43722 := abs_nonneg C'
  have h_step_14704 : (0 : ℝ) < L := by linarith
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have aux_sym_1930 : (0 : ℝ) ≤ n := by linarith
  have h_step_42534 : (r : ℝ) ≤ n := by exact_mod_cast hrn
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h_step_41509 : (0 : ℝ) ≤ G' := Nat.cast_nonneg G'
  have h_step_55077 : (0 : ℝ) ≤ eq := Nat.cast_nonneg eq
  have hw' : (w : ℝ) ≤ n * L / 5 + n := by
    have h1 : 60 * (n : ℝ) / β = n * (300 / β) / 5 := by ring
    have h2 : (n : ℝ) * (300 / β) ≤ n * L := mul_le_mul_of_nonneg_left (by linarith) aux_sym_1930
    linarith
  have e1 : (n : ℝ) * 10 ^ 4 ≤ n * L := mul_le_mul_of_nonneg_left aux_sym_2854 aux_sym_1930
  have e2 : (n : ℝ) * (L * 10 ^ 4) ≤ n * (L * L) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left aux_sym_2854 h_step_14704.le) aux_sym_1930
  have aux_sym_7858 : (n : ℝ) * (L * L * 10 ^ 4) ≤ n * (L * L * L) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left aux_sym_2854 (by positivity)) aux_sym_1930
  have h_step_55190 : (n : ℝ) * Real.log Y ≤ n * (|B| * L) := by
    apply mul_le_mul_of_nonneg_left _ aux_sym_1930
    exact hY.trans (mul_le_mul_of_nonneg_right (le_abs_self B) h_step_14704.le)
  have hnB : (n : ℝ) * (L * (3 * |B|)) ≤ n * (L * L) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) h_step_14704.le) aux_sym_1930
  have h_step_40859 : (n : ℝ) * h_step_2797 ≤ n * L := mul_le_mul_of_nonneg_left (by linarith) aux_sym_1930
  have h_step_7931 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    linarith
  have h_step_36061 : (eq : ℝ) * (1 / 2) ≤ eq * Real.log 2 := mul_le_mul_of_nonneg_left h_step_7931 h_step_55077
  have ha : 3 * (n : ℝ) * Real.log Y + (h_step_2797 + 20) * n + 4 * w ≤ eq * Real.log 2 := by
    linarith
  have h_step_44704 : ((G' : ℝ) + 1) * r ≤ (|C'| * L + 1) * n :=
    mul_le_mul (by linarith) h_step_42534 hr0 (by positivity)
  have aux_sym_10309 : (n : ℝ) * (L * |C'|) ≤ n * (L * L) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) h_step_14704.le) aux_sym_1930
  have h_step_38824 : (6 * n + (G' + 1) * r + 3 * n + (3 * w + 9 * n) : ℝ) ≤ eq₁ := by
    linarith
  have aux_sym_1276 : 6 * n + (G' + 1) * r + 3 * n + (3 * w + 9 * n) ≤ eq₁ := by exact_mod_cast h_step_38824
  have hle : 3 * w + 9 * n ≤ eq₁ := le_trans (Nat.le_add_left _ _) aux_sym_1276
  have hb : 6 * n + (G' + 1) * r + 3 * n ≤ eq₁ - 3 * w - 9 * n := by
    rw [Nat.sub_sub]
    exact Nat.le_sub_of_add_le aux_sym_1276
  have hcast : ((eq₁ - 3 * w - 9 * n : ℕ) : ℝ) = eq₁ - (3 * w + 9 * n) := by
    rw [Nat.sub_sub, Nat.cast_sub hle]
    push_cast
    ring
  have hle' : (3 * w + 9 * n : ℝ) ≤ eq₁ := by exact_mod_cast hle
  have hD0 : (0 : ℝ) ≤ eq₁ - (3 * w + 9 * n) := by linarith
  have hD : ((eq₁ : ℝ) - (3 * w + 9 * n)) * (1 / 2) ≤ (eq₁ - (3 * w + 9 * n)) * Real.log 2 :=
    mul_le_mul_of_nonneg_left h_step_7931 hD0
  refine ⟨ha, hb, ?_⟩
  rw [hcast]
  linarith

end aux_sym_10207.AuxNs200.AuxStruct21.LogNs2
