module
public import Proofs.AbelianHeights.CoreArithmeticNs2862Zmod362

@[expose] public section

namespace Corollaries.CoreArithmeticNs3564.CoreArithmeticNs2862

open AbcStatement

theorem norm_abs_le_lem_74 : IsAbelianHeightsEqPred898 := by
  intro h_eq_zero_hyp_4 p _ Λ l Y S S' G G' c t s hp hΛ hY hG hG' ht primeSpectrumIdealPrimeDef
  have h_step_hyp_15028 : ∀ u : ℂ, ‖u‖ ≤ 1 / 4 → |u.im| ≤ Y + 1 := fun u hu =>
    (Complex.abs_im_le_norm u).trans (hu.trans (by linarith))
  unfold mvpolyPolySumDef_24 matrixSumMatrixDef_6
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h0 := h_eq_zero_hyp_4 p Λ 0 t (m 0) hp hΛ ht
  have h1 := h_eq_zero_hyp_4 p Λ 1 (t + s) (m 1) hp hΛ primeSpectrumIdealPrimeDef
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  rw [((hG.2.2 (m 0)).2 t (h_step_hyp_15028 t ht)).2 h0,
    ((hG'.2.2 (m 1)).2 (t + s) (h_step_hyp_15028 _ primeSpectrumIdealPrimeDef)).2 h1]
  simp only [Fin.prod_univ_two, zmodDef_362, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

end Corollaries.CoreArithmeticNs3564.CoreArithmeticNs2862
