module
public import Proofs.WittSubspace.Subspace2WittSubspace726
public import Proofs.WittSubspace.Subspace2InfPlaceFinPart6

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField

theorem combinatorics_graph_prop_lem_1094 {A : ℕ → ℕ → ℕ → ℕ} (hN : IsWittSubspaceLePred118 A) (hU : FinPlaceFinrankLogStruct)
    (h1 : WittSubspaceStruct302) (hB : AbsStruct104) (h_step_hyp_23480 : FinPlaceDiscrLogStruct) : IsWittSubspaceEqPred934 (wittSubspaceDef_566 A) := by
  intro n d K _ _ hd T a x hx hsum h_eq_hyp_8556
  obtain ⟨h_ne_zero_hyp_1368, hAD⟩ := hB.1 K n a
  obtain ⟨_, _, val_fld_4070, _⟩ := h_step_hyp_23480 K n 0 (fun _ => 0) T
  have hD0 : 0 ≤ Real.log |(discr K : ℝ)| := by simp only [discrLogAbsDef_12] at hAD; linarith
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hcast : (wittSubspaceDef_566 A n d : ℝ) =
      (A n d 0 : ℝ) + ((n.choose 2 : ℝ) + 1) * (2 * n + 1) + n + 1 := by
    simp only [wittSubspaceDef_566]; push_cast; ring
  rw [hcast]
  have h_le_hyp_11056 : (0 : ℝ) ≤ A n d 0 := Nat.cast_nonneg _
  have polynomial_rings_eq_lem_496 : (0 : ℝ) ≤ n.choose 2 := Nat.cast_nonneg _
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  match n, a, x, hx, hsum, h_eq_hyp_8556, h_ne_zero_hyp_1368, hAD, hcast, h_le_hyp_11056, polynomial_rings_eq_lem_496, core_arithmetic_le_lem_1142 with
  | 0, a, x, _, hsum, _, _, _, _, _, _, _ => simp at hsum
  | 1, a, x, _, hsum, _, h_ne_zero_hyp_1368, _, _, h_le_hyp_11056, polynomial_rings_eq_lem_496, core_arithmetic_le_lem_1142 =>
    have matrix_linear_le_lem_796 := h1 K a x (by simpa using hsum)
    have hpos : 0 ≤ formHeight a + Real.log |(discr K : ℝ)| + Real.log (finPlaceIdealNormIdealDef_4 T) := by positivity
    have h_step_hyp_40776 : (1 : ℝ) ≤ (A 1 d 0 : ℝ) + ((Nat.choose 1 2 : ℕ) + 1) * (2 * ((1 : ℕ) : ℝ) + 1) + ((1 : ℕ) : ℝ) + 1 := by
      push_cast; nlinarith
    have := mul_le_mul_of_nonneg_right h_step_hyp_40776 (by positivity : (0 : ℝ) ≤ 1 + formHeight a + Real.log |(discr K : ℝ)| + Real.log (finPlaceIdealNormIdealDef_4 T))
    nlinarith
  | m + 2, a, x, hx, hsum, h_eq_hyp_8556, h_ne_zero_hyp_1368, _, _, h_le_hyp_11056, polynomial_rings_eq_lem_496, core_arithmetic_le_lem_1142 =>
    obtain ⟨h_step_hyp_19564, hN1, h_le_hyp_15230⟩ := hU K (m + 2) T a x hx hsum h_eq_hyp_8556
    have hs : ∑ i, wittSubspaceDef_726 a x i = 0 := by
      rw [Fin.sum_univ_succ]; simp only [wittSubspaceDef_726, Fin.cons_zero, Fin.cons_succ]; rw [hsum]; ring
    have key := hN (m + 2) d 0 (by omega) K hd (wittSubspaceDef_726 a x) hs h_step_hyp_19564
    simp only [Nat.cast_zero, zero_add, div_one] at key
    have h_eq_hyp_562 : Real.log (finPlaceIdealNormIdealDef_4 T) / (Module.finrank ℚ K : ℝ) ≤ Real.log (finPlaceIdealNormIdealDef_4 T) := div_le_self val_fld_4070 core_arithmetic_eq_lem_3242
    have hc0 : (0 : ℝ) ≤ (((m + 2).choose 2 : ℕ) : ℝ) + 1 := by positivity
    have prop_fld_1538 : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have h2 : IsFinPlaceIdealNormIdealExistsPred4 (wittSubspaceDef_726 a x) ≤ Real.log (finPlaceIdealNormIdealDef_4 T) + 2 * ((m + 2 : ℕ) : ℝ) * formHeight a := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hc0
    have h_le_hyp_9800 : Real.log (finPlaceIdealNormIdealDef_4 T) + 2 * ((m + 2 : ℕ) : ℝ) * formHeight a ≤ (2 * ((m + 2 : ℕ) : ℝ) + 1) *
        (1 + formHeight a + Real.log |(discr K : ℝ)| + Real.log (finPlaceIdealNormIdealDef_4 T)) := by
      nlinarith [mul_nonneg prop_fld_1538 hD0, mul_nonneg prop_fld_1538 val_fld_4070]
    have core_arithmetic_le_lem_4728 := mul_le_mul_of_nonneg_left h_le_hyp_9800 hc0
    have core_arithmetic_le_lem_2850 : (A (m + 2) d 0 : ℝ) * (1 + Real.log |(discr K : ℝ)|) ≤
        (A (m + 2) d 0 : ℝ) * (1 + formHeight a + Real.log |(discr K : ℝ)| + Real.log (finPlaceIdealNormIdealDef_4 T)) :=
      mul_le_mul_of_nonneg_left (by linarith) h_le_hyp_11056
    have core_arithmetic_le_lem_3670 : ((m + 2 : ℕ) : ℝ) * formHeight a ≤
        ((m + 2 : ℕ) : ℝ) * (1 + formHeight a + Real.log |(discr K : ℝ)| + Real.log (finPlaceIdealNormIdealDef_4 T)) :=
      mul_le_mul_of_nonneg_left (by linarith) prop_fld_1538
    have hS0 : 0 ≤ 1 + formHeight a + Real.log |(discr K : ℝ)| + Real.log (finPlaceIdealNormIdealDef_4 T) := by linarith
    linarith

theorem combinatorics_graph_prop_lem_888 {A : ℕ → ℕ → ℕ → ℕ} (hN : IsWittSubspaceLePred118 A) (IsConvexMeasureExistsPred82 : IsLogAbsProdNeZeroPred)
    (h2 : IsDiscrLogAbsEqZeroPred) : IsWittSubspaceEqPred1262 (wittSubspaceDef_700 A) := by
  intro n a hsum hgcd h_eq_hyp_8556 i
  have h_discr_le_hyp_2 : ∀ m : ℕ, (1 : ℝ) ≤ 2 * (prodDef_30 m : ℝ) → (1 : ℝ) ≤ (2 * (prodDef_30 m : ℝ)) ^ wittSubspaceDef_700 A n :=
    fun m h => one_le_pow₀ h
  match n, a, hsum, hgcd, h_eq_hyp_8556, i with
  | 0, a, hsum, hgcd, _, _ =>
    exfalso
    have h0 : a 0 = 0 := by simpa using hsum
    have : Finset.univ.gcd a = 0 := Finset.gcd_eq_zero_iff.mpr (by intro j _; fin_cases j; exact h0)
    rw [this] at hgcd; exact zero_ne_one hgcd
  | 1, a, hsum, hgcd, h_eq_hyp_8556, i =>
    have coeff_ne_zero_of_val_lem : ∀ j, a j ≠ 0 := by
      intro j hj
      have := h_eq_hyp_8556 {j} (Finset.singleton_nonempty j) (by
        intro h; have := congrArg Finset.card h; simp at this)
      simp [hj] at this
    obtain ⟨_, hR, _⟩ := IsConvexMeasureExistsPred82 1 a hgcd coeff_ne_zero_of_val_lem
    have matrix_linear_le_lem_662 : a 0 + a 1 = 0 := by simpa [Fin.sum_univ_two] using hsum
    have hi := h2.1 a matrix_linear_le_lem_662 hgcd i
    have : |(a i : ℝ)| = 1 := by exact_mod_cast hi
    rw [this]
    exact h_discr_le_hyp_2 _ (by linarith)
  | m + 2, a, hsum, hgcd, h_eq_hyp_8556, i =>
    have coeff_ne_zero_of_val_lem : ∀ j, a j ≠ 0 := by
      intro j hj
      have := h_eq_hyp_8556 {j} (Finset.singleton_nonempty j) (by
        intro h; have := congrArg Finset.card h; simp at this)
      simp [hj] at this
    obtain ⟨hH, hU, hR, hle⟩ := IsConvexMeasureExistsPred82 (m + 2) a hgcd coeff_ne_zero_of_val_lem
    have h_sum_hyp_250 : ∑ j, (a j : ℚ) = 0 := by exact_mod_cast hsum
    have h_step_hyp_56590 : IsSumNeZeroPred34 (fun j => (a j : ℚ)) := by
      intro I hI h_step_hyp_37866 h
      apply h_eq_hyp_8556 I hI h_step_hyp_37866
      simp only at h
      exact_mod_cast h
    have key := hN (m + 2) 1 0 (by omega) ℚ (Module.finrank_self ℚ) (fun j => (a j : ℚ)) h_sum_hyp_250 h_step_hyp_56590
    rw [hH, h2.2] at key
    push_cast at key
    have hai : (1 : ℝ) ≤ |(a i : ℝ)| := by exact_mod_cast Int.one_le_abs (coeff_ne_zero_of_val_lem i)
    have h_log_eq_hyp_6 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have h_prod_lt_hyp_4 : (0 : ℝ) < prodDef_30 (∏ j, (a j).natAbs) := by linarith
    have h_log_le_hyp_772 : 0 ≤ Real.log (prodDef_30 (∏ j, (a j).natAbs) : ℝ) := Real.log_nonneg hR
    rw [← Real.log_le_log_iff (by linarith) (by positivity), Real.log_pow,
      Real.log_mul (by norm_num) (by linarith)]
    have h_log_abs_hyp_2 : Real.log |(a i : ℝ)| ≤ Real.log (absDef_380 a) := Real.log_le_log (by linarith) (hle i)
    have h_ne_zero_hyp_1368 : (0 : ℝ) ≤ A (m + 2) 1 0 := Nat.cast_nonneg _
    have hcast : ((wittSubspaceDef_700 A (m + 2) : ℕ) : ℝ) =
        2 * (A (m + 2) 1 0 : ℝ) + (((m + 2).choose 2 : ℕ) : ℝ) + 1 := by
      simp only [wittSubspaceDef_700]; push_cast; ring
    rw [hcast]
    have polynomial_rings_eq_lem_496 : (0 : ℝ) ≤ (((m + 2).choose 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    push_cast at polynomial_rings_eq_lem_496 ⊢
    have hU' := mul_le_mul_of_nonneg_left hU (by positivity : (0 : ℝ) ≤ ((m + 2 : ℕ).choose 2 : ℝ) + 1)
    push_cast at hU'
    nlinarith [mul_nonneg h_ne_zero_hyp_1368 h_log_le_hyp_772, mul_nonneg polynomial_rings_eq_lem_496 h_log_le_hyp_772, mul_le_mul_of_nonneg_left h_log_eq_hyp_6 h_ne_zero_hyp_1368]

end Arithmetic2.Roth.Subspace2
