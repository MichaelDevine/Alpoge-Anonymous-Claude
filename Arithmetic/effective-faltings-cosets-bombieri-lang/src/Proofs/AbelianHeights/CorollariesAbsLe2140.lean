module
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart3

@[expose] public section

namespace Corollaries

private lemma abs_le_lem_2140 (z : ℤ) {n : ℕ} (hn : n ≠ 0) : |z| ≤ |z| ^ n := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [hn]
  · exact le_self_pow₀ (Int.one_le_abs hz) hn

private lemma abelian_heights_eq_lem_2054 (x : ℝ) :
    x ^ (6 + 1 / (((0 : ℕ) : ℝ) + 1)) = x ^ (7 : ℕ) := by
  rw [← Real.rpow_natCast]
  norm_num

private lemma abs_le_lem_614 (K : ℕ → ℕ) (h_step_hyp_20206 : IsAbsNeZeroPred68 (abelianHeightsDef_658 K))
    {X : ℕ} {W : WeierstrassCurve ℤ} (hΔ : W.Δ ≠ 0) (artin_galois_exists_of_submodule_matrix_lem : IsGloballyMinimal W)
    (hX : abelianHeightsDef_422 W ≤ X) :
    max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) |W.Δ| ≤ (abelianHeightsDef_478 K X : ℤ) := by
  have h := h_step_hyp_20206 0 W hΔ artin_galois_exists_of_submodule_matrix_lem
  rw [abelian_heights_eq_lem_2054] at h
  have hN : (abelianHeightsDef_422 W : ℝ) ^ 7 ≤ (X : ℝ) ^ 7 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hX) 7
  have h' : ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) |W.Δ| : ℤ) : ℝ) ≤
      ((abelianHeightsDef_478 K X : ℕ) : ℝ) := by
    rw [abelianHeightsDef_478, Nat.cast_mul, Nat.cast_pow]
    exact h.trans (mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg _))
  exact_mod_cast h'

theorem abelian_heights_eq_lem_834 : IsCoreArithmeticEqPred1684 := by
  intro h_step_hyp_20206
  refine ⟨fun K hK m W hΔ artin_galois_exists_of_submodule_matrix_lem => ?_, fun K hK X W hΔ artin_galois_exists_of_submodule_matrix_lem hX => ?_⟩
  · refine le_trans ?_ (h_step_hyp_20206 K hK m W hΔ artin_galois_exists_of_submodule_matrix_lem)
    rw [← Int.cast_abs]
    exact_mod_cast le_max_right _ _
  · have hB := abs_le_lem_614 K (h_step_hyp_20206 K hK) hΔ artin_galois_exists_of_submodule_matrix_lem hX
    refine ⟨?_, ?_, ?_⟩ <;> apply (Nat.cast_le (α := ℤ)).mp <;> rw [Int.natCast_natAbs]
    · exact (abs_le_lem_2140 W.c₄ three_ne_zero).trans
        ((le_max_left _ _).trans ((le_max_left _ _).trans hB))
    · refine (abs_le_lem_2140 W.c₆ two_ne_zero).trans ?_
      rw [sq_abs]
      exact (le_max_right _ _).trans ((le_max_left _ _).trans hB)
    · exact (le_max_right _ _).trans hB

end Corollaries
