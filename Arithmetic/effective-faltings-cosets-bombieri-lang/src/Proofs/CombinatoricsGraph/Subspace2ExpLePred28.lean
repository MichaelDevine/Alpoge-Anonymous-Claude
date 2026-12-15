module
public import Proofs.WittSubspace.Subspace2WittSubspace726
public import Proofs.PolynomialRings.CorollariesSumNeZero

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField

def IsExpLePred28 : Prop := ∀ κ C : ℝ, κ < 3 → ¬ Corollaries.IsAbsSumProdEqZeroPred 4 κ C

theorem exp_prop_lem_18 {A : ℕ → ℕ → ℕ → ℕ} (hN : IsWittSubspaceLePred118 A) (IsConvexMeasureExistsPred82 : IsLogAbsProdNeZeroPred)
    (h2 : IsDiscrLogAbsEqZeroPred) (n t : ℕ) (hn : 2 ≤ n) :
    Corollaries.IsAbsSumProdEqZeroPred (n + 1) ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) (Real.exp (A n 1 t)) := by
  intro a hsum hgcd h_eq_hyp_8556 i
  have coeff_ne_zero_of_val_lem : ∀ j, a j ≠ 0 := by
    intro j hj
    have := h_eq_hyp_8556 {j} (Finset.singleton_nonempty j) (by
      intro h; have := congrArg Finset.card h; simp at this <;> omega)
    simp [hj] at this
  obtain ⟨hH, hU, hR, hle⟩ := IsConvexMeasureExistsPred82 n a hgcd coeff_ne_zero_of_val_lem
  have h_sum_hyp_250 : ∑ j, (a j : ℚ) = 0 := by exact_mod_cast hsum
  have h_step_hyp_56590 : IsSumNeZeroPred34 (fun j => (a j : ℚ)) := by
    intro I hI h_step_hyp_37866 h
    apply h_eq_hyp_8556 I hI h_step_hyp_37866
    simp only at h
    exact_mod_cast h
  have key := hN n 1 t hn ℚ (Module.finrank_self ℚ) (fun j => (a j : ℚ)) h_sum_hyp_250 h_step_hyp_56590
  rw [hH, h2.2] at key
  have h_integral_hyp_2 : AbcStatement.naturalRadical ((∏ j, a j).natAbs) = prodDef_30 (∏ j, (a j).natAbs) := by
    have : (∏ j, a j).natAbs = ∏ j, (a j).natAbs := map_prod Int.natAbsHom a Finset.univ
    rw [this]; rfl
  rw [h_integral_hyp_2]
  have hr0 : (0 : ℝ) < prodDef_30 (∏ j, (a j).natAbs) := by linarith
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ (n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1) := by positivity
  have hai : (1 : ℝ) ≤ |(a i : ℝ)| := by exact_mod_cast Int.one_le_abs (coeff_ne_zero_of_val_lem i)
  have hsup : 0 < absDef_380 a := lt_of_lt_of_le (by linarith) (hle i)
  have hU' := mul_le_mul_of_nonneg_left hU core_arithmetic_exists_lem_758
  calc |(a i : ℝ)| ≤ absDef_380 a := hle i
    _ = Real.exp (Real.log (absDef_380 a)) := (Real.exp_log hsup).symm
    _ ≤ Real.exp ((A n 1 t : ℝ) + ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) *
          Real.log (prodDef_30 (∏ j, (a j).natAbs) : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (A n 1 t) * (prodDef_30 (∏ j, (a j).natAbs) : ℝ) ^ ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) := by
          rw [Real.exp_add, Real.rpow_def_of_pos hr0, mul_comm (Real.log _)]

end Arithmetic2.Roth.Subspace2
