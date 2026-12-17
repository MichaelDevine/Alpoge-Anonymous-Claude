import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace56
import Proofs.NumberField.NumberFieldPlaceDerivationEq3

noncomputable section

namespace aux_sym_5167.AuxNs436
namespace AuxNs509

open MvPolynomial Matrix aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs105.AuxNs2938.Field.AuxNs57

theorem aux_sym_1658 (N : ℕ) : AuxNs1934.aux_sym_127 ((Finset.range (N + 1)).subtype Nat.Prime) ≤ (N + 1) * N := by
  unfold AuxNs1934.aux_sym_127
  calc ∑ q ∈ (Finset.range (N + 1)).subtype Nat.Prime, Real.log ((q : ℕ) : ℝ)
      ≤ ∑ q ∈ (Finset.range (N + 1)).subtype Nat.Prime, (N : ℝ) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have h_step_23624 : (q : ℕ) ≤ N := by
          have h := Finset.mem_subtype.1 hq
          rw [Finset.mem_range] at h
          omega
        have aux_sym_2439 : (0 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.pos
        have h_step_17831 : ((q : ℕ) : ℝ) ≤ N := by exact_mod_cast h_step_23624
        linarith [Real.log_le_sub_one_of_pos aux_sym_2439]
    _ = ((Finset.range (N + 1)).subtype Nat.Prime).card * N := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N + 1) * N := by
        have h : ((Finset.range (N + 1)).subtype Nat.Prime).card ≤ N + 1 := by
          rw [Finset.card_subtype]
          exact (Finset.card_filter_le _ _).trans (by simp)
        have h' : (((Finset.range (N + 1)).subtype Nat.Prime).card : ℝ) ≤ N + 1 := by exact_mod_cast h
        exact mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg N)

theorem aux_le_lem_2856 {J A : ℝ} {g g₂ : ℕ} (hg : g + 1 ≤ g₂) (h_step_37854 : 0 ≤ A)
    (hA : ((g + 1) * (g + 2) : ℝ) * A ≤ J) : A + J / (g₂ + 1) ≤ J / (g + 1) := by
  have aux_sym_5952 : 0 ≤ J := le_trans (by positivity) hA
  have hg' : ((g + 1 : ℕ) : ℝ) ≤ g₂ := by exact_mod_cast hg
  push_cast at hg'
  have h1 : J / (g₂ + 1) ≤ J / (g + 2) := div_le_div_of_nonneg_left aux_sym_5952 (by positivity) (by linarith)
  have h2 : A ≤ J / ((g + 1) * (g + 2)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_comm (((g : ℝ) + 1) * (g + 2)) A]
  have h3 : J / (g + 1) = J / (g + 2) + J / ((g + 1) * (g + 2)) := by
    field_simp
    ring
  linarith

theorem aux_lem_208 {G G' : ℕ → ℕ} (hL : Lift G G') {g g' N c : ℕ} (hg : g ≤ g') (hN : N ≤ G^[3] g)
    (hc : c ≤ G^[3] g) : (g + 1) * (g + 2) * ((N + 1) * N + 2 * N + c) ≤ G' g' := by
  have hG := hL.1
  have h0 : g + 3 ≤ G^[3] g := hG.aux_le_lem_9459 3 g
  have h1 : N + 1 ≤ G^[4] g := hG.aux_sym_266 hN (by omega)
  have h2 : (N + 1) * N ≤ G^[5] g := hG.aux_sym_351 h1 (hG.up hN (by norm_num))
  have h3 : 2 * N ≤ G^[4] g := by rw [two_mul]; exact hG.aux_sym_266 hN hN
  have h4 : (N + 1) * N + 2 * N ≤ G^[6] g := hG.aux_sym_266 h2 (hG.up h3 (by norm_num))
  have h5 : (N + 1) * N + 2 * N + c ≤ G^[7] g := hG.aux_sym_266 h4 (hG.up hc (by norm_num))
  have aux_sym_10106 : (g + 1) * (g + 2) ≤ G^[4] g := hG.aux_sym_351 (by omega) (by omega)
  have h7 : (g + 1) * (g + 2) * ((N + 1) * N + 2 * N + c) ≤ G^[8] g := hG.aux_sym_351 (hG.up aux_sym_10106 (by norm_num)) h5
  exact hL.le (h7.trans (hG.aux_sym_3857 le_rfl hg)) (by norm_num)

end AuxNs509
end aux_sym_5167.AuxNs436
