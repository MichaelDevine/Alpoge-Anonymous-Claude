import Proofs.AbelianHeights.CoreArithmeticNs750AbelianHeightsStruct220

noncomputable section
namespace Arithmetic2.V.SharpForm.CoreArithmeticNs1890.CoreArithmeticNs750
open Arithmetic2.V.SharpForm

private lemma core_arithmetic_le_lem_4536 (h : IsMatrixLinearLePred154) (a β : ℕ) :
    a ≤ absDef_278 a β ∧ 2 ^ (β + 1) ≤ absDef_278 a β ∧ 1 ≤ absDef_278 a β := by
  have hR : wittSubspaceDef_326 a β ≤ absDef_278 a β := by
    have h1 : wittSubspaceDef_326 a β ≤ polynomialRingsDef_442 0 (wittSubspaceDef_326 a β) :=
      (h.1 0 0 (wittSubspaceDef_326 a β) (wittSubspaceDef_326 a β) le_rfl le_rfl).2.2.1
    exact h1.trans (Nat.le_self_pow (by norm_num) _)
  have hk : ∀ k, k ≤ (a + 11) ^ 163 * (β + 1) → 2 ^ k ≤ absDef_278 a β := by
    intro k hk
    refine le_trans (b := wittSubspaceDef_326 a β) ?_ hR
    rw [wittSubspaceDef_326]
    exact Nat.pow_le_pow_right (by norm_num) hk
  have hpos : 0 < (a + 11) ^ 163 := pow_pos (by omega) 163
  refine ⟨?_, ?_, ?_⟩
  · refine (Nat.lt_two_pow_self).le.trans (hk a ?_)
    calc a ≤ a + 11 := by omega
      _ ≤ (a + 11) ^ 163 := Nat.le_self_pow (by norm_num) _
      _ ≤ (a + 11) ^ 163 * (β + 1) := Nat.le_mul_of_pos_right _ (by omega)
  · exact hk _ (Nat.le_mul_of_pos_left _ hpos)
  · exact (Nat.one_le_two_pow).trans (hk 0 (Nat.zero_le _))

private lemma core_arithmetic_le_lem_6016 (h : IsMatrixLinearLePred154) (a β L d : ℕ) (hd : d ≤ a) :
    4 * absDef_278 a β ^ 2 * (d + 2) * 2 ^ (β + 3) * a ^ 2 ≤
      size (L + sumDef_256 (absDef_278 a β) 1 + sumDef_256 (absDef_278 a β) 6) := by
  obtain ⟨ha, hb, h1⟩ := core_arithmetic_le_lem_4536 h a β
  set A := absDef_278 a β
  set L' := L + sumDef_256 A 1 + sumDef_256 A 6
  have hb' : 2 ^ (β + 3) ≤ 4 * A := by
    rw [show β + 3 = β + 1 + 2 by omega, pow_add]; omega
  calc 4 * A ^ 2 * (d + 2) * 2 ^ (β + 3) * a ^ 2 ≤ 4 * A ^ 2 * (3 * A) * (4 * A) * A ^ 2 := by
        gcongr; omega
    _ ≤ (1000 * (A + 1)) ^ 6 := by
        have : A ≤ 1000 * (A + 1) := by omega
        calc 4 * A ^ 2 * (3 * A) * (4 * A) * A ^ 2 = 48 * A ^ 6 := by ring
          _ ≤ 1000 * (A + 1) ^ 6 := by gcongr <;> omega
          _ ≤ (1000 * (A + 1)) ^ 6 := by rw [mul_pow]; gcongr; norm_num
    _ ≤ L' := by simp only [L', sumDef_256]; omega
    _ ≤ 2 ^ L' := (Nat.lt_two_pow_self).le
    _ ≤ size L' := Nat.pow_le_pow_right (by norm_num) (Nat.lt_two_pow_self).le

private lemma core_arithmetic_le_lem_1848 (h : IsMatrixLinearLePred154) (a β L : ℕ) (hL : absDef_278 a β ≤ L) :
    L + sumDef_256 (absDef_278 a β) 1 + sumDef_256 (absDef_278 a β) 6 + 1 ≤ depth a β * L := by
  obtain ⟨-, -, h1⟩ := core_arithmetic_le_lem_4536 h a β
  set A := absDef_278 a β
  have hm : 1 ≤ sumDef_10 (a ^ 2 + 1) A := (h.1 (a ^ 2 + 1) (a ^ 2 + 1) A A le_rfl le_rfl).2.2.2.2.1
  have hc : 2 ≤ 1000 * (A + 1) := by omega
  have val_fld_5668 : 1 ≤ L := h1.trans hL
  set c := 1000 * (A + 1)
  have h_lin_indep_not_hyp : c ^ 9 ≤ depth a β := by
    simp only [depth, sumDef_256]; exact Nat.le_mul_of_pos_right _ hm
  have core_arithmetic_eq_lem_23628 : c + c ^ 6 + 1 ≤ c ^ 9 - 1 := by
    have e1 : c ≤ c ^ 6 := Nat.le_self_pow (by norm_num) c
    have e2 : 4 * c ^ 6 ≤ c ^ 9 := by
      calc 4 * c ^ 6 ≤ c ^ 3 * c ^ 6 := by
            gcongr; calc 4 ≤ 2 ^ 3 := by norm_num
              _ ≤ c ^ 3 := Nat.pow_le_pow_left hc 3
        _ = c ^ 9 := by ring
    have matrix_linear_eq_lem_9940 : 1 ≤ c ^ 6 := Nat.one_le_pow _ _ (by omega)
    omega
  calc L + sumDef_256 A 1 + sumDef_256 A 6 + 1 = L + (c + c ^ 6 + 1) := by simp only [sumDef_256, c, pow_one]; ring
    _ ≤ L + (c ^ 9 - 1) * L := by
        have := Nat.le_mul_of_pos_right (c ^ 9 - 1) val_fld_5668; omega
    _ = c ^ 9 * L := by
        have : 1 ≤ c ^ 9 := Nat.one_le_pow _ _ (by omega)
        zify [this]; ring
    _ ≤ depth a β * L := Nat.mul_le_mul_right _ h_lin_indep_not_hyp

private lemma core_arithmetic_le_lem_1556 (h : IsMatrixLinearLePred154) (a β L m d : ℕ) (hd : d ≤ a) (hL : absDef_278 a β ≤ L) :
    4 * absDef_278 a β ^ 2 * (d + 2) * 2 ^ (β + 3) * a ^ 2 *
        size (L + sumDef_256 (absDef_278 a β) 1 + sumDef_256 (absDef_278 a β) 6) ≤
      (m + 2) ^ size (depth a β * L) := by
  set L' := L + sumDef_256 (absDef_278 a β) 1 + sumDef_256 (absDef_278 a β) 6
  set D := depth a β * L
  have hD : L' + 1 ≤ D := core_arithmetic_le_lem_1848 h a β L hL
  calc _ ≤ size L' * size L' := Nat.mul_le_mul_right _ (core_arithmetic_le_lem_6016 h a β L d hd)
    _ = size (L' + 1) := by simp only [size, pow_succ, pow_mul]; ring
    _ ≤ size D := Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hD)
    _ ≤ 2 ^ size D := (Nat.lt_two_pow_self).le
    _ ≤ (m + 2) ^ size D := Nat.pow_le_pow_left (by omega) _

theorem core_arithmetic_eq_lem_10674 : IsLogLePred74 := by
  intro h a β X L m d J ha hd hX hL matrix_eq_zero_lem_168
  dsimp only
  have log_height_abs_le_lem := core_arithmetic_le_lem_1556 h a β L m d hd hL
  obtain ⟨-, -, hA⟩ := core_arithmetic_le_lem_4536 h a β
  generalize depth a β * L = D at matrix_eq_zero_lem_168 log_height_abs_le_lem
  generalize absDef_278 a β = A at hA log_height_abs_le_lem ⊢
  generalize L + sumDef_256 A 1 + sumDef_256 A 6 = K at log_height_abs_le_lem ⊢
  have h_step_hyp_15620 : 0.6931471803 < Real.log X :=
    Real.log_two_gt_d9.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hX))
  have hM : Real.log ((X ^ size K : ℕ) : ℝ) = (size K : ℝ) * Real.log X := by
    push_cast; exact Real.log_pow _ _
  generalize Real.log ((X ^ size K : ℕ) : ℝ) = MvpolyPolyCardStruct14 at hM ⊢
  have hsize : (2 : ℝ) ≤ size K := by
    have : 2 ≤ size K := by
      simp only [size]; exact Nat.le_self_pow (by positivity) 2
    exact_mod_cast this
  have h_le_hyp_3986 : 1 ≤ MvpolyPolyCardStruct14 := by rw [hM]; nlinarith
  have h_eq_hyp_1326 : ((4 * A ^ 2 * (d + 2) * 2 ^ (β + 3) * a ^ 2 * size K : ℕ) : ℝ) * Real.log X ≤ J :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast log_height_abs_le_lem) (by linarith)).trans matrix_eq_zero_lem_168
  push_cast at h_eq_hyp_1326
  clear log_height_abs_le_lem
  have hc : (0 : ℝ) < 2 ^ (β + 3) * a ^ 2 := by
    have : (1 : ℝ) ≤ a := by exact_mod_cast ha
    positivity
  have h2 : 4 * (A : ℝ) ^ 2 * (d + 2) * MvpolyPolyCardStruct14 ≤ J / (2 ^ (β + 3) * a ^ 2) := by
    rw [le_div_iff₀ hc, hM]; linarith
  refine ⟨?_, h2, ?_⟩
  · have deriv_coeff_nat_deg_le_lem_6 : (2 : ℕ) ≤ (m + 2) ^ size D :=
      (show 2 ≤ m + 2 by omega).trans (Nat.le_self_pow (by simp [size]) _)
    have : (2 : ℝ) ≤ ((m + 2) ^ size D : ℕ) := by exact_mod_cast deriv_coeff_nat_deg_le_lem_6
    have := mul_le_mul_of_nonneg_right this (show 0 ≤ Real.log X by linarith)
    linarith
  · have e2 : J / (2 ^ (β + 2) * a ^ 2) = 2 * (J / (2 ^ (β + 3) * a ^ 2)) := by
      rw [show β + 3 = β + 2 + 1 by omega, pow_succ]; field_simp; ring
    have e1 : J / (2 ^ (β + 1) * a ^ 2) = 4 * (J / (2 ^ (β + 3) * a ^ 2)) := by
      rw [show β + 3 = β + 1 + 2 by omega, pow_add]; field_simp; ring
    have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hA
    have h_eq_hyp_6070 : 8 * MvpolyPolyCardStruct14 ≤ 4 * (A : ℝ) ^ 2 * (d + 2) * MvpolyPolyCardStruct14 := by
      have h_dvd_hyp_98 : (8 : ℝ) ≤ 4 * (A : ℝ) ^ 2 * (d + 2) := by
        have h1 : (1 : ℝ) ≤ (A : ℝ) ^ 2 := one_le_pow₀ hA1
        have h0 : (0 : ℝ) ≤ d := by positivity
        calc (8 : ℝ) = 4 * 1 * (0 + 2) := by norm_num
          _ ≤ 4 * (A : ℝ) ^ 2 * (d + 2) := by gcongr
      exact mul_le_mul_of_nonneg_right h_dvd_hyp_98 (by linarith)
    rw [e1, e2]; linarith

end Arithmetic2.V.SharpForm.CoreArithmeticNs1890.CoreArithmeticNs750
