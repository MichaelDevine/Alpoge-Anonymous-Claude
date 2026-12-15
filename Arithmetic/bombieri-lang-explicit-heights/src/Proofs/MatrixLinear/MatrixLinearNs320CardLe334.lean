import Proofs.AbelianHeights.MatrixLinearNs320MvpolyPolyStruct152

noncomputable section

namespace Arithmetic2.AbelianHeightsStateNs.MatrixLinearNs320

open Module

namespace MatrixLinearNs762

theorem card_le_lem_334 {F τ : Type} [Field F] [Fintype τ] {q : ℕ} (z : τ → F) (y : Fin q → τ → F)
    (hind : LinearIndependent F (Fin.cons z y : Fin (q + 1) → τ → F)) : q < Fintype.card τ := by
  have h := hind.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  omega

theorem abelian_heights_le_lem_614 {x c d A q m n : ℝ} (hd : 0 ≤ d) (hA : q / m * A ≤ 8 * (n + 1) ^ 3) :
    x + q / m * (c + d * A) ≤ x + q / m * c + 8 * (n + 1) ^ 3 * d := by
  have : q / m * (c + d * A) = q / m * c + d * (q / m * A) := by ring
  rw [this]
  nlinarith [mul_le_mul_of_nonneg_left hA hd]

end MatrixLinearNs762

theorem abs_eq_lem_1478 : MatrixLinearNs762 := by
  intro h_step_hyp_56286 h_step_hyp_31798 h_step_hyp_59918 h_step_hyp_42394 n ι τ F _ _ _ Λ ρ s z q y hcard hm hW hΛ h_step_hyp_61262 htan hind
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have h0 := h_step_hyp_56286 F τ Λ z y
    have hd : (0 : ℝ) ≤ 8 * (n + 1) ^ 3 * finrank ℚ F := by positivity
    simp only [Nat.cast_zero, zero_add, zero_mul, zero_div]
    linarith
  · obtain ⟨N₀, hN⟩ := h_step_hyp_31798 F ι τ n Λ ρ s z q y hq hcard hm hW hΛ h_step_hyp_61262 htan hind
    have hlim := h_step_hyp_59918 q s.k s.m N₀ _ _ _ _ s.pos hN
    have matrix_linear_lt_lem_254 : q ≤ n := by have := MatrixLinearNs762.card_le_lem_334 z y hind; omega
    have hC := h_step_hyp_42394 n q s.m s.pos matrix_linear_lt_lem_254 hm
    exact hlim.trans (MatrixLinearNs762.abelian_heights_le_lem_614 (by positivity) hC)

end Arithmetic2.AbelianHeightsStateNs.MatrixLinearNs320
