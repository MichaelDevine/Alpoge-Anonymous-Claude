module
public import Proofs.Weierstrass.WeierstrassMatrixZmod

@[expose] public section

namespace AuxNs3019.AuxNs6114.AuxNs4897

open aux_sym_4157

theorem aux_lem_13983 : auxDef_10866 := by
  intro h_step_208 p _ Λ l Y S S' G G' c t s hp hΛ hY hG hG' ht aux_sym_1270
  have h_step_13266 : ∀ u : ℂ, ‖u‖ ≤ 1 / 4 → |u.im| ≤ Y + 1 := fun u hu =>
    (Complex.abs_im_le_norm u).trans (hu.trans (by linarith))
  unfold sumDef_71 matrixComplexSumDef_6
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h0 := h_step_208 p Λ 0 t (m 0) hp hΛ ht
  have h1 := h_step_208 p Λ 1 (t + s) (m 1) hp hΛ aux_sym_1270
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  rw [((hG.2.2 (m 0)).2 t (h_step_13266 t ht)).2 h0,
    ((hG'.2.2 (m 1)).2 (t + s) (h_step_13266 _ aux_sym_1270)).2 h1]
  simp only [Fin.prod_univ_two, complexDef_570, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

end AuxNs3019.AuxNs6114.AuxNs4897
