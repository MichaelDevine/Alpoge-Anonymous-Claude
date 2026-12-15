module
public import Proofs.WittSubspace.WittSubspaceNs344WittSubspaceNs12

@[expose] public section

namespace Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344

theorem log_le_lem_608 {x : ℤ} (h : 1 ≤ x) : Arithmetic2.artinGaloisDef x = Real.log x := by
  have hx : (1 : ℝ) ≤ x := by exact_mod_cast h
  unfold Arithmetic2.artinGaloisDef
  rw [abs_of_pos (by linarith), max_eq_right hx]

theorem log_le_lem_892 (x : ℤ) : Arithmetic2.artinGaloisDef (-x) = Arithmetic2.artinGaloisDef x := by
  unfold Arithmetic2.artinGaloisDef
  push_cast
  rw [abs_neg]

theorem abs_le_lem_1210 (x : ℤ) : Arithmetic2.artinGaloisDef |x| = Arithmetic2.artinGaloisDef x := by
  unfold Arithmetic2.artinGaloisDef
  push_cast
  rw [abs_abs]

theorem abs_le_lem_2358 {d : ℤ} (hd : d ≠ 0) (E : ℕ) : Arithmetic2.artinGaloisDef (d ^ E) = E * Arithmetic2.artinGaloisDef d := by
  have h1 : (1 : ℝ) ≤ |(d : ℝ)| := by
    have : (1 : ℤ) ≤ |d| := Int.one_le_abs hd
    exact_mod_cast this
  have h2 : (1 : ℝ) ≤ |(d : ℝ)| ^ E := one_le_pow₀ h1
  unfold Arithmetic2.artinGaloisDef
  push_cast
  rw [abs_pow, max_eq_right h1, max_eq_right h2, Real.log_pow]

theorem core_arithmetic_le_lem_6224 {m : ℤ} (hm : 1 ≤ m) {X : ℝ} (hX : 0 ≤ X) :
    ∃ n : ℤ, 1 ≤ n ∧ X ≤ Arithmetic2.artinGaloisDef (1 + n * m) ∧ Arithmetic2.artinGaloisDef (1 + n * m) ≤ X + Arithmetic2.artinGaloisDef m + 2 ∧
      Arithmetic2.artinGaloisDef n ≤ X + 1 := by
  set y := Real.exp X with hy
  have hy1 : 1 ≤ y := by have := Real.add_one_le_exp X; linarith
  have hN1 : y ≤ (⌈y⌉₊ : ℝ) := Nat.le_ceil y
  have hN2 : (⌈y⌉₊ : ℝ) < y + 1 := Nat.ceil_lt_add_one (by linarith)
  have he1 : 2 ≤ Real.exp 1 := by have := Real.add_one_le_exp 1; linarith
  have matrix_linear_eq_lem_6442 : 3 ≤ Real.exp 2 := by have := Real.add_one_le_exp 2; linarith
  have h_abs_hyp_162 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h_le_hyp_11796 : (1 : ℝ) ≤ (⌈y⌉₊ : ℝ) := le_trans hy1 hN1
  have hNN : 1 ≤ ⌈y⌉₊ := by exact_mod_cast h_le_hyp_11796
  have h_step_hyp_28710 : (1 : ℤ) ≤ (⌈y⌉₊ : ℤ) := by exact_mod_cast hNN
  have core_arithmetic_eq_lem_15176 : (1 : ℤ) ≤ 1 + (⌈y⌉₊ : ℤ) * m := by nlinarith
  refine ⟨⌈y⌉₊, h_step_hyp_28710, ?_, ?_, ?_⟩
  · rw [log_le_lem_608 core_arithmetic_eq_lem_15176]
    push_cast
    calc X = Real.log y := (Real.log_exp X).symm
      _ ≤ Real.log (1 + (⌈y⌉₊ : ℝ) * m) := Real.log_le_log (by linarith) (by nlinarith)
  · rw [log_le_lem_608 core_arithmetic_eq_lem_15176, log_le_lem_608 hm]
    push_cast
    have ha : 1 + (⌈y⌉₊ : ℝ) * m ≤ (y + 2) * m := by nlinarith
    have hb : (y + 2) * m ≤ y * m * Real.exp 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hy1) (by linarith : (0 : ℝ) ≤ m),
        mul_nonneg (sub_nonneg.2 matrix_linear_eq_lem_6442) (mul_nonneg (by linarith : (0 : ℝ) ≤ y) (by linarith : (0 : ℝ) ≤ m))]
    have hc : 1 + (⌈y⌉₊ : ℝ) * m ≤ Real.exp (X + Real.log m + 2) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log (by linarith)]
      linarith
    calc Real.log (1 + (⌈y⌉₊ : ℝ) * m) ≤ Real.log (Real.exp (X + Real.log m + 2)) :=
          Real.log_le_log (by nlinarith) hc
      _ = X + Real.log m + 2 := Real.log_exp _
  · rw [log_le_lem_608 h_step_hyp_28710]
    push_cast
    have hc : (⌈y⌉₊ : ℝ) ≤ Real.exp (X + 1) := by
      rw [Real.exp_add]
      nlinarith [mul_nonneg (sub_nonneg.2 he1) (by linarith : (0 : ℝ) ≤ y)]
    calc Real.log (⌈y⌉₊ : ℝ) ≤ Real.log (Real.exp (X + 1)) := Real.log_le_log (by linarith) hc
      _ = X + 1 := Real.log_exp _

end Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344

theorem Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344.core_arithmetic_ne_zero_lem_704 : Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344.IsWittSubspaceExistsPred194 := by
  unfold Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344.IsWittSubspaceExistsPred194
  intro d E X hd hX
  have hM : d ^ E ≠ 0 := pow_ne_zero E hd
  have hm : (1 : ℤ) ≤ |d ^ E| := Int.one_le_abs hM
  obtain ⟨n, hn, h1, h2, h3⟩ := Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344.core_arithmetic_le_lem_6224 hm hX
  rw [Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344.abs_le_lem_1210, Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344.abs_le_lem_2358 hd] at h2
  rcases lt_or_gt_of_ne hM with hneg | hpos
  · rw [abs_of_neg hneg] at h1 h2
    refine ⟨-n, ?_, ?_, ?_, ?_⟩
    · nlinarith
    · have : 1 + -n * d ^ E = 1 + n * -d ^ E := by ring
      rw [this]; exact h1
    · have : 1 + -n * d ^ E = 1 + n * -d ^ E := by ring
      rw [this]; exact h2
    · rw [Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344.log_le_lem_892]; exact h3
  · rw [abs_of_pos hpos] at h1 h2
    exact ⟨n, by nlinarith, h1, h2, h3⟩
