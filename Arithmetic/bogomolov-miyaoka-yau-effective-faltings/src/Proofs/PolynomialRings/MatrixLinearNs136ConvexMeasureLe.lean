import Proofs.PolynomialRings.MatrixLinearNs136ArtinGalois50
import Proofs.WittSubspace.TensorLiouvilleTellNsPointArtinGaloisMem

noncomputable section

namespace Arithmetic2.MatrixLinearNs136
namespace PolynomialRingsNs130

open MvPolynomial Matrix Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.Variants.PolynomialRingsNs966.Field.CoreArithmeticNs24

theorem convex_measure_le_lem_568 (N : ℕ) : MatrixLinearNs768.mass_2 ((Finset.range (N + 1)).subtype Nat.Prime) ≤ (N + 1) * N := by
  unfold MatrixLinearNs768.mass_2
  calc ∑ q ∈ (Finset.range (N + 1)).subtype Nat.Prime, Real.log ((q : ℕ) : ℝ)
      ≤ ∑ q ∈ (Finset.range (N + 1)).subtype Nat.Prime, (N : ℝ) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have h_dvd_hyp_110 : (q : ℕ) ≤ N := by
          have h := Finset.mem_subtype.1 hq
          rw [Finset.mem_range] at h
          omega
        have polynomial_rings_eq_lem_1442 : (0 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.pos
        have h_le_hyp_4956 : ((q : ℕ) : ℝ) ≤ N := by exact_mod_cast h_dvd_hyp_110
        linarith [Real.log_le_sub_one_of_pos polynomial_rings_eq_lem_1442]
    _ = ((Finset.range (N + 1)).subtype Nat.Prime).card * N := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N + 1) * N := by
        have h : ((Finset.range (N + 1)).subtype Nat.Prime).card ≤ N + 1 := by
          rw [Finset.card_subtype]
          exact (Finset.card_filter_le _ _).trans (by simp)
        have h' : (((Finset.range (N + 1)).subtype Nat.Prime).card : ℝ) ≤ N + 1 := by exact_mod_cast h
        exact mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg N)

theorem polynomial_rings_le_lem_522 {J A : ℝ} {g g₂ : ℕ} (hg : g + 1 ≤ g₂) (h_ne_zero_hyp_1368 : 0 ≤ A)
    (hA : ((g + 1) * (g + 2) : ℝ) * A ≤ J) : A + J / (g₂ + 1) ≤ J / (g + 1) := by
  have matrix_eq_zero_lem_168 : 0 ≤ J := le_trans (by positivity) hA
  have hg' : ((g + 1 : ℕ) : ℝ) ≤ g₂ := by exact_mod_cast hg
  push_cast at hg'
  have h1 : J / (g₂ + 1) ≤ J / (g + 2) := div_le_div_of_nonneg_left matrix_eq_zero_lem_168 (by positivity) (by linarith)
  have h2 : A ≤ J / ((g + 1) * (g + 2)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_comm (((g : ℝ) + 1) * (g + 2)) A]
  have h3 : J / (g + 1) = J / (g + 2) + J / ((g + 1) * (g + 2)) := by
    field_simp
    ring
  linarith

theorem combinatorics_graph_le_lem_8 {G G' : ℕ → ℕ} (hL : Lift G G') {g g' N c : ℕ} (hg : g ≤ g') (hN : N ≤ G^[3] g)
    (hc : c ≤ G^[3] g) : (g + 1) * (g + 2) * ((N + 1) * N + 2 * N + c) ≤ G' g' := by
  have hG := hL.1
  have h0 : g + 3 ≤ G^[3] g := hG.artin_galois_le_lem_3310 3 g
  have h1 : N + 1 ≤ G^[4] g := hG.log_le_lem_14 hN (by omega)
  have h2 : (N + 1) * N ≤ G^[5] g := hG.tensor_liouville_le_lem_8 h1 (hG.up hN (by norm_num))
  have h3 : 2 * N ≤ G^[4] g := by rw [two_mul]; exact hG.log_le_lem_14 hN hN
  have h4 : (N + 1) * N + 2 * N ≤ G^[6] g := hG.log_le_lem_14 h2 (hG.up h3 (by norm_num))
  have h5 : (N + 1) * N + 2 * N + c ≤ G^[7] g := hG.log_le_lem_14 h4 (hG.up hc (by norm_num))
  have core_arithmetic_eq_lem_23628 : (g + 1) * (g + 2) ≤ G^[4] g := hG.tensor_liouville_le_lem_8 (by omega) (by omega)
  have h7 : (g + 1) * (g + 2) * ((N + 1) * N + 2 * N + c) ≤ G^[8] g := hG.tensor_liouville_le_lem_8 (hG.up core_arithmetic_eq_lem_23628 (by norm_num)) h5
  exact hL.le (h7.trans (hG.core_arithmetic_le_lem_2330 le_rfl hg)) (by norm_num)

end PolynomialRingsNs130
end Arithmetic2.MatrixLinearNs136
