module
public import Proofs.Computability.CoprimeComputableFinset2

@[expose] public section

namespace AuxNs3019.AuxNs2509

private lemma aux_le_lem_5136 {X : ℝ} (hX : 1 ≤ X) {a : ℝ} (ha : a ≤ 5 / 6)
    (ε : ℝ) : X ^ (a + ε) ≤ X ^ ((5 : ℝ) / 6 + ε) :=
  Real.rpow_le_rpow_of_exponent_le hX (by linarith)

private lemma aux_eq_lem_7643 {X : ℝ} (hX : 0 < X) (ε : ℝ) :
    X ^ (1 + ε) * X ^ (-(1 : ℝ) / 6) = X ^ ((5 : ℝ) / 6 + ε) := by
  rw [← Real.rpow_add hX]
  ring_nf

theorem aux_lem_11221 : auxDef_10067 := by
  intro C h_step_40194 hAx h_step_25942 n X hX S hS
  classical
  have h_step_36059 : (0 : ℝ) < X := by linarith
  have hε : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  let h_step_34313 : ℤ × ℤ → Prop := fun q => q.1 = 0 ∨ q.2 = 0
  let low : ℤ × ℤ → Prop := fun q => (aux_sym_3874 q.1 q.2 : ℝ) ≤ X
  let R := S.filter fun q => ¬ h_step_34313 q
  have hcard : (S.card : ℝ) =
      (S.filter h_step_34313).card + (R.filter low).card + (R.filter fun q => ¬ low q).card := by
    rw [← Finset.card_filter_add_card_filter_not (s := S) h_step_34313,
      ← Finset.card_filter_add_card_filter_not (s := R) low]
    push_cast
    ring
  have h₁ : ((S.filter h_step_34313).card : ℝ) ≤
      auxDef_1678 n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) := by
    refine (hAx n X hX _ fun q hq => ?_).trans ?_
    · obtain ⟨h_step_32101, hq⟩ := Finset.mem_filter.mp hq
      obtain ⟨hr, hd, hc⟩ := hS q h_step_32101
      exact ⟨hr, hq, hd, hc⟩
    · exact mul_le_mul_of_nonneg_left
        (aux_le_lem_5136 hX (by norm_num) _) (Nat.cast_nonneg _)
  have h₂ : ((R.filter low).card : ℝ) ≤ 9 * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) := by
    refine (h_step_25942 X hX _ fun q hq => (Finset.mem_filter.mp hq).2).trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hX (by linarith)) (by norm_num)
  have h₃ : ((R.filter fun q => ¬ low q).card : ℝ) ≤
      C n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) := by
    refine (h_step_40194 n X X hX hX _ fun q hq => ?_).trans_eq ?_
    · obtain ⟨h_step_14299, hh⟩ := Finset.mem_filter.mp hq
      obtain ⟨h_step_32101, hq⟩ := Finset.mem_filter.mp h_step_14299
      obtain ⟨hr, hd, hc⟩ := hS q h_step_32101
      simp only [h_step_34313, not_or] at hq
      exact ⟨hr, hq.1, hq.2, hd, hc, (not_le.mp hh).le⟩
    · rw [mul_assoc, aux_eq_lem_7643 h_step_36059]
  rw [hcard]
  push_cast [auxDef_11053]
  linarith

end AuxNs3019.AuxNs2509
