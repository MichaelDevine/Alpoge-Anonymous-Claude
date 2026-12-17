module
public import Proofs.Polynomial.PolyPrimeComputable4

@[expose] public section

namespace AuxNs3019.AuxNs5030

open Finset Real

private theorem aux_le_lem_4802 (K : ℕ → ℕ → ℕ → ℕ) (a b : ℕ) :
    1 ≤ auxDef_13088 K a b := by
  unfold auxDef_13088 auxDef_7861 auxDef_2961
  exact le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)

private theorem aux_lt_lem_709 : (1 : ℝ) / 2 < 6 / π ^ 2 := by
  have hpi := Real.pi_lt_d2
  have hpos := Real.pi_pos
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

theorem aux_lem_23511 : auxDef_9416 := by
  intro h_step_40890 K hK a N L hN h_step_10567 h_step_48183
  have hbound := h_step_40890 K hK a 1 N L hN h_step_10567 h_step_48183
  have hN1 : 1 ≤ N := le_trans (aux_le_lem_4802 K a 1) hN
  have hL : 0 < L := by
    rcases Nat.eq_zero_or_pos L with h0 | h0
    · subst h0
      rw [zero_pow (Nat.succ_ne_zero a)] at h_step_10567
      omega
    · exact h0
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  by_contra aux_sym_8036
  push Not at aux_sym_8036
  have hempty : {m ∈ Ioc N (N + L) | Squarefree m} = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun m hm hsq => aux_sym_8036 m hm hsq
  rw [hempty, Finset.card_empty, Nat.cast_zero, zero_sub, abs_neg,
    abs_of_pos (by positivity)] at hbound
  have hlt : (1 : ℝ) / 2 * L < 6 / π ^ 2 * L :=
    mul_lt_mul_of_pos_right aux_lt_lem_709 hLr
  have hb : (L : ℝ) / ((1 : ℕ) + 1) = 1 / 2 * L := by norm_num; ring
  rw [hb] at hbound
  linarith

end AuxNs3019.AuxNs5030
