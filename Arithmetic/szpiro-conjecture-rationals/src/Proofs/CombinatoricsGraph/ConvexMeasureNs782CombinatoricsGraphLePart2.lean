module
public import Proofs.CoreArithmetic.ConvexMeasureNs782CoprimeNeZero

@[expose] public section

namespace Corollaries.ConvexMeasureNs782

private lemma combinatorics_graph_le_lem_1500 {X : ℝ} (hX : 1 ≤ X) {a : ℝ} (ha : a ≤ 5 / 6)
    (ε : ℝ) : X ^ (a + ε) ≤ X ^ ((5 : ℝ) / 6 + ε) :=
  Real.rpow_le_rpow_of_exponent_le hX (by linarith)

private lemma combinatorics_graph_eq_lem_2850 {X : ℝ} (hX : 0 < X) (ε : ℝ) :
    X ^ (1 + ε) * X ^ (-(1 : ℝ) / 6) = X ^ ((5 : ℝ) / 6 + ε) := by
  rw [← Real.rpow_add hX]
  ring_nf

theorem combinatorics_graph_lt_lem_268 : IsCoreArithmeticEqPred2116 := by
  intro C h_step_hyp_45532 hAx h_step_hyp_29370 n X hX S hS
  classical
  have h_step_hyp_40824 : (0 : ℝ) < X := by linarith
  have hε : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  let h_step_hyp_38842 : ℤ × ℤ → Prop := fun q => q.1 = 0 ∨ q.2 = 0
  let low : ℤ × ℤ → Prop := fun q => (artin_galois_eq_lem_3504 q.1 q.2 : ℝ) ≤ X
  let R := S.filter fun q => ¬ h_step_hyp_38842 q
  have hcard : (S.card : ℝ) =
      (S.filter h_step_hyp_38842).card + (R.filter low).card + (R.filter fun q => ¬ low q).card := by
    rw [← Finset.card_filter_add_card_filter_not (s := S) h_step_hyp_38842,
      ← Finset.card_filter_add_card_filter_not (s := R) low]
    push_cast
    ring
  have h₁ : ((S.filter h_step_hyp_38842).card : ℝ) ≤
      convexMeasureDef_114 n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) := by
    refine (hAx n X hX _ fun q hq => ?_).trans ?_
    · obtain ⟨h_mem_hyp_2486, hq⟩ := Finset.mem_filter.mp hq
      obtain ⟨hr, hd, hc⟩ := hS q h_mem_hyp_2486
      exact ⟨hr, hq, hd, hc⟩
    · exact mul_le_mul_of_nonneg_left
        (combinatorics_graph_le_lem_1500 hX (by norm_num) _) (Nat.cast_nonneg _)
  have h₂ : ((R.filter low).card : ℝ) ≤ 9 * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) := by
    refine (h_step_hyp_29370 X hX _ fun q hq => (Finset.mem_filter.mp hq).2).trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hX (by linarith)) (by norm_num)
  have h₃ : ((R.filter fun q => ¬ low q).card : ℝ) ≤
      C n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) := by
    refine (h_step_hyp_45532 n X X hX hX _ fun q hq => ?_).trans_eq ?_
    · obtain ⟨h_step_hyp_16228, hh⟩ := Finset.mem_filter.mp hq
      obtain ⟨h_mem_hyp_2486, hq⟩ := Finset.mem_filter.mp h_step_hyp_16228
      obtain ⟨hr, hd, hc⟩ := hS q h_mem_hyp_2486
      simp only [h_step_hyp_38842, not_or] at hq
      exact ⟨hr, hq.1, hq.2, hd, hc, (not_le.mp hh).le⟩
    · rw [mul_assoc, combinatorics_graph_eq_lem_2850 h_step_hyp_40824]
  rw [hcard]
  push_cast [coreArithmeticDef_2294]
  linarith

end Corollaries.ConvexMeasureNs782
