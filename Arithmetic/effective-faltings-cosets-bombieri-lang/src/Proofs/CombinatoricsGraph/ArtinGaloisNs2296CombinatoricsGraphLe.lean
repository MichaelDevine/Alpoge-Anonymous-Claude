module
public import Proofs.LinearRecurrence.ArtinGaloisNs2296SeparableCoeffNat

@[expose] public section

namespace Corollaries.ArtinGaloisNs2296

open Finset Real

private theorem combinatorics_graph_le_lem_1384 (K : ℕ → ℕ → ℕ → ℕ) (a b : ℕ) :
    1 ≤ coreArithmeticDef_2700 K a b := by
  unfold coreArithmeticDef_2700 coreArithmeticDef_1662 coreArithmeticDef_652
  exact le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)

private theorem combinatorics_graph_lt_lem_426 : (1 : ℝ) / 2 < 6 / π ^ 2 := by
  have hpi := Real.pi_lt_d2
  have hpos := Real.pi_pos
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

theorem combinatorics_graph_eq_lem_4420 : IsLinearRecurrenceEqPred166 := by
  intro h_card_hyp_132 K hK a N L hN h_ne_zero_hyp_354 h_step_hyp_54414
  have hbound := h_card_hyp_132 K hK a 1 N L hN h_ne_zero_hyp_354 h_step_hyp_54414
  have hN1 : 1 ≤ N := le_trans (combinatorics_graph_le_lem_1384 K a 1) hN
  have hL : 0 < L := by
    rcases Nat.eq_zero_or_pos L with h0 | h0
    · subst h0
      rw [zero_pow (Nat.succ_ne_zero a)] at h_ne_zero_hyp_354
      omega
    · exact h0
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  by_contra coeff_ne_zero_of_val_lem
  push Not at coeff_ne_zero_of_val_lem
  have hempty : {m ∈ Ioc N (N + L) | Squarefree m} = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun m hm hsq => coeff_ne_zero_of_val_lem m hm hsq
  rw [hempty, Finset.card_empty, Nat.cast_zero, zero_sub, abs_neg,
    abs_of_pos (by positivity)] at hbound
  have hlt : (1 : ℝ) / 2 * L < 6 / π ^ 2 * L :=
    mul_lt_mul_of_pos_right combinatorics_graph_lt_lem_426 hLr
  have hb : (L : ℝ) / ((1 : ℕ) + 1) = 1 / 2 * L := by norm_num; ring
  rw [hb] at hbound
  linarith

end Corollaries.ArtinGaloisNs2296
