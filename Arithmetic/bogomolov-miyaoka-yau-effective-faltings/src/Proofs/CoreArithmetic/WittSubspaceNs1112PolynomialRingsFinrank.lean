module
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.WittSubspaceNs1112
open Arithmetic2.V.EffectiveForm

theorem polynomial_rings_prop_of_finrank_lem {G G' : ℕ → ℕ} (matrix_eq_zero_lem_168 : CoreArithmeticNs78 1 G G') (g d : ℕ) :
    g ≤ G g ∧ G g ≤ G^[3] g ∧ G^[3] g ≤ G^[4] g ∧ G (G^[3] g) ≤ G^[4] g ∧ g + 1 ≤ G^[4] g ∧
      (g + 1) * (g + 1) ≤ G^[3] g + 1 ∧ 1 + 2 * G^[5] g ≤ G^[6] g ∧ g + 1 ≤ G^[6] g ∧
      (g + 2) * G^[4] g ≤ G' g ∧ g * G^[7] g ≤ G' g ∧
      (g + 1) * (G^[4] g * G g * d + G (G^[3] g + d)) ≤ G' (g + d) ∧ g * G (G^[6] g + d) ≤ G' (g + d) := by
  have h : CoreArithmeticNs3170 G := matrix_eq_zero_lem_168.1
  have hL : Lift G G' := CoreArithmeticNs78.lift (i := 0) matrix_eq_zero_lem_168
  have hmono : ∀ i, G^[i] g ≤ G^[i] (g + d) := fun i => h.core_arithmetic_le_lem_2330 le_rfl (by omega)
  have complex_analytic_lt_lem_12 : G^[3] g ≤ G^[4] g := h.core_arithmetic_le_lem_2330 (by norm_num) le_rfl
  refine ⟨(h.core_arithmetic_le_lem_36 g).le, h.core_arithmetic_le_lem_2330 (i := 1) (by norm_num) le_rfl, complex_analytic_lt_lem_12, h.abelian_heights_le_lem_2 le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := h.artin_galois_le_lem_3310 4 g; omega
  · have h1 : g + 1 ≤ G^[1] g := by have := h.artin_galois_le_lem_3310 1 g; omega
    have := h.up (h.tensor_liouville_le_lem_8 h1 h1) (show 2 ≤ 3 by norm_num); omega
  · have core_arithmetic_eq_lem_23628 : (G^[5] g + 1) ^ 2 ≤ G^[5 + 1] g := h.core_arithmetic_le_lem_5132 (by omega) (by omega)
    have : 1 + 2 * G^[5] g ≤ (G^[5] g + 1) ^ 2 := by nlinarith
    exact this.trans core_arithmetic_eq_lem_23628
  · have := h.artin_galois_le_lem_3310 6 g; omega
  · have h2 : g + 2 ≤ G^[4] g := by have := h.artin_galois_le_lem_3310 4 g; omega
    exact hL.le (h.tensor_liouville_le_lem_8 h2 le_rfl) (by norm_num)
  · exact hL.le (h.tensor_liouville_le_lem_8 (h.core_arithmetic_le_lem_262 7 g) le_rfl) (by norm_num)
  · have hA : G^[4] g ≤ G^[4] (g + d) := hmono 4
    have hB : G g ≤ G^[4] (g + d) := (hmono 1).trans (h.core_arithmetic_le_lem_2330 (by norm_num) le_rfl)
    have hd : ∀ i, d ≤ G^[i] (g + d) := fun i => le_trans (by omega) (h.core_arithmetic_le_lem_262 i (g + d))
    have hAB : G^[4] g * G g ≤ G^[5] (g + d) := h.tensor_liouville_le_lem_8 hA hB
    have h_step_hyp_40644 : G^[4] g * G g * d ≤ G^[6] (g + d) := h.tensor_liouville_le_lem_8 hAB (hd 5)
    have hS : G^[3] g + d ≤ G^[4] (g + d) := h.log_le_lem_14 (hmono 3) (hd 3)
    have h_step_hyp_45194 : G (G^[3] g + d) ≤ G^[6] (g + d) := h.up (h.abelian_heights_le_lem_2 hS) (by norm_num)
    have hsum : G^[4] g * G g * d + G (G^[3] g + d) ≤ G^[7] (g + d) := h.log_le_lem_14 h_step_hyp_40644 h_step_hyp_45194
    have hg : g + 1 ≤ G^[7] (g + d) := by have := h.artin_galois_le_lem_3310 7 (g + d); omega
    exact hL.le (h.tensor_liouville_le_lem_8 hg hsum) (by norm_num)
  · have hd : d ≤ G^[6] (g + d) := le_trans (by omega) (h.core_arithmetic_le_lem_262 6 (g + d))
    have hS : G^[6] g + d ≤ G^[7] (g + d) := h.log_le_lem_14 (hmono 6) hd
    have h_step_hyp_45194 : G (G^[6] g + d) ≤ G^[8] (g + d) := h.abelian_heights_le_lem_2 hS
    have hg : g ≤ G^[8] (g + d) := le_trans (by omega) (h.core_arithmetic_le_lem_262 8 (g + d))
    exact hL.le (h.tensor_liouville_le_lem_8 hg h_step_hyp_45194) (by norm_num)

end Corollaries.LogCotangent.WittSubspaceNs1112
