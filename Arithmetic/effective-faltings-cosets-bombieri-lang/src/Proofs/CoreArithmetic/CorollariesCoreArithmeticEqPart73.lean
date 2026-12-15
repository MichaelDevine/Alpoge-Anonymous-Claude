module

public import Proofs.CoreArithmetic.CorollariesCoreArithmeticField

@[expose] public section

namespace Corollaries

private lemma core_arithmetic_eq_lem_20078 {M : ℕ}
    (hM : ∀ x y : ℤ, y = x ^ 2 ↔ ∃ u : ℕ → ℤ, IsCoreArithmeticLtPred86 M x u ∧ u 0 = y) (x : ℤ) :
    ∃ u : ℕ → ℤ, IsCoreArithmeticLtPred86 M x u ∧ u 0 = x ^ 2 :=
  (hM x (x ^ 2)).1 rfl

private lemma core_arithmetic_eq_lem_9690 {M : ℕ}
    (hM : ∀ x y : ℤ, y = x ^ 2 ↔ ∃ u : ℕ → ℤ, IsCoreArithmeticLtPred86 M x u ∧ u 0 = y) {x : ℤ}
    {u : ℕ → ℤ} (hu : IsCoreArithmeticLtPred86 M x u) : u 0 = x ^ 2 :=
  (hM x (u 0)).2 ⟨u, hu, rfl⟩

theorem core_arithmetic_eq_lem_20452 : IsCoreArithmeticEqPred182 := by
  intro M₀ h_step_hyp_8892
  have hM := h_step_hyp_8892 M₀ le_rfl
  intro x y z
  constructor
  · rintro rfl
    obtain ⟨u, hu, hu0⟩ := core_arithmetic_eq_lem_20078 hM (x + y)
    obtain ⟨v, core_arithmetic_eq_lem_15176, abs_sum_le_lem_246⟩ := core_arithmetic_eq_lem_20078 hM x
    obtain ⟨w, hw, hw0⟩ := core_arithmetic_eq_lem_20078 hM y
    exact ⟨u, v, w, hu, core_arithmetic_eq_lem_15176, hw, by rw [hu0, abs_sum_le_lem_246, hw0]; ring⟩
  · rintro ⟨u, v, w, hu, core_arithmetic_eq_lem_15176, hw, h⟩
    rw [core_arithmetic_eq_lem_9690 hM hu,
      core_arithmetic_eq_lem_9690 hM core_arithmetic_eq_lem_15176,
      core_arithmetic_eq_lem_9690 hM hw] at h
    have h2 : 2 * (x * y) = 2 * z := by linear_combination h
    exact mul_left_cancel₀ two_ne_zero h2

end Corollaries
