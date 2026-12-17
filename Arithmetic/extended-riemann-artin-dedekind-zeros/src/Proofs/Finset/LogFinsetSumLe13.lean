module

public import Proofs.Measure.MeasureMatrixEventually3
public import Proofs.Matrix.MatrixLogFinsetLe4
public import Proofs.Finset.LogFinsetLe3

@[expose] public section

noncomputable section
namespace aux_sym_9833.AuxNs263
open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_10020

variable {A : aux_sym_279} (d : AuxNs273 A)

theorem log_le_lem_535 (n : ℕ) : 0 ≤ Real.log (2 * (n : ℝ)) := by
  have h : (2 * (n : ℝ)) = ((2 * n : ℕ) : ℝ) := by push_cast; ring
  rw [h]; exact Real.log_natCast_nonneg _

theorem aux_sym_6339 (p : ℤ × ℤ) : 0 ≤ ht p := Real.log_natCast_nonneg _

theorem log_le_lem_167 {H m : ℝ} (hH : 1 ≤ H) (hm : 1 ≤ m) :
    Real.log (2 * H * (2 * m)) ≤ 2 * Real.log (2 * H * m) := by
  have h2 : 2 ≤ 2 * H * m := by nlinarith
  rw [← Real.log_rpow (by positivity)]
  apply Real.log_le_log (by positivity)
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  nlinarith

theorem log_le_lem_320 {H m : ℝ} (hH : 1 ≤ H) (hm : 1 ≤ m) : Real.log (2 * m) ≤ Real.log (2 * H * m) := by
  apply Real.log_le_log (by positivity)
  nlinarith

theorem log_sum_le_lem_16 {k : ℕ} (E : AuxNs3693 A k) (ν : AuxNs3 A) :
    ∑ v, -d.aux_sym_7532 ν (E.z v) - 360 * E.aux_sym_5734 ^ 2 * (2 * Real.log (2 * E.H * E.aux_sym_5734)) ≤
      d.logSumDef_23 ν (E.aux_decl_973 (2 * E.aux_sym_5734)) := by
  have h := AuxNs6798.log_sum_le_lem_60 E d ν (le_refl (2 * E.aux_sym_5734))
  rcases Nat.eq_zero_or_pos E.aux_sym_5734 with h0 | hR
  · simp only [h0, Nat.cast_zero, mul_zero] at h ⊢
    simpa using h
  · have hR1 : (1 : ℝ) ≤ E.aux_sym_5734 := by exact_mod_cast hR
    have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast AuxNs6798.aux_sym_6723 E hR
    have hl := log_le_lem_167 hH hR1
    push_cast at h
    nlinarith

theorem aux_lem_683 {C : ℝ} (hC : 920 ≤ C) : d.logSumDef_9 C := by
  intro k E p hc hp
  have hpe := (aux_lem_25186 d (le_refl 200) E p (AuxNs3.triv A) (fun _ => ∅) hc hp
    (fun _ _ _ => Finset.disjoint_empty_left _) (fun _ => Finset.disjoint_empty_left _)).1
  simp only [logFinsetSumDef_25, Finset.sum_empty, mul_zero, Finset.sum_const_zero, add_zero, zero_sub,
    d.aux_eq_lem_12969, d.aux_eq_lem_2290] at hpe
  have hg := log_sum_le_lem_16 d E (AuxNs3.triv A)
  simp only [d.aux_eq_lem_12969, d.aux_eq_lem_2290, Finset.sum_neg_distrib] at hg
  have h_step_43670 := aux_sym_6339 p
  have hn : 0 ≤ ht p * aux_sym_2804 (E.aux_sym_347 (aux_sym_154 p)) ^ 2 := mul_nonneg h_step_43670 (sq_nonneg _)
  rcases Nat.eq_zero_or_pos E.aux_sym_5734 with h0 | hR
  · simp only [h0, Nat.cast_zero] at hpe hg ⊢
    nlinarith
  · have hR1 : (1 : ℝ) ≤ E.aux_sym_5734 := by exact_mod_cast hR
    have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast AuxNs6798.aux_sym_6723 E hR
    have hl := log_le_lem_320 hH hR1
    have h_step_17229 : 0 ≤ Real.log (2 * E.H  * E.aux_sym_5734) := Real.log_nonneg (by nlinarith)
    have hsq : (1 : ℝ) ≤ (E.aux_sym_5734 : ℝ) ^ 2 := by nlinarith
    have h1 : 200 * (E.aux_sym_5734 : ℝ) ^ 2 * Real.log (2 * E.aux_sym_5734) ≤ 200 * E.aux_sym_5734 ^ 2 * Real.log (2 * E.H * E.aux_sym_5734) := by
      have := mul_le_mul_of_nonneg_left   hl (by positivity : (0 : ℝ) ≤ 200 * E.aux_sym_5734 ^ 2)
      linarith
    have h2 : 920 * ((E.aux_sym_5734 : ℝ) ^ 2 * Real.log (2 * E.H * E.aux_sym_5734)) ≤ C * ((E.aux_sym_5734 : ℝ) ^ 2 * Real.log (2 * E.H * E.aux_sym_5734)) :=
      mul_le_mul_of_nonneg_right hC (by   positivity)
    nlinarith

end aux_sym_9833.AuxNs263
