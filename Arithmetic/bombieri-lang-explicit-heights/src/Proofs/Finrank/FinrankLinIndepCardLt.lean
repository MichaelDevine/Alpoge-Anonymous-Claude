import Proofs.NumberField.NumberFieldMvpolyDet2

noncomputable section

namespace aux_sym_5167.AuxNs409.AuxNs952

open Module

namespace AuxNs1913

theorem card_lt_lem_9 {F τ : Type} [Field F] [Fintype τ] {q : ℕ} (z : τ → F) (y : Fin q → τ → F)
    (hind : LinearIndependent F (Fin.cons z y : Fin (q + 1) → τ → F)) : q < Fintype.card τ := by
  have h := hind.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  omega

theorem aux_le_lem_5683 {x c d A q m n : ℝ} (hd : 0 ≤ d) (hA : q / m * A ≤ 8 * (n + 1) ^ 3) :
    x + q / m * (c + d * A) ≤ x + q / m * c + 8 * (n + 1) ^ 3 * d := by
  have : q / m * (c + d * A) = q / m * c + d * (q / m * A) := by ring
  rw [this]
  nlinarith [mul_le_mul_of_nonneg_left hA hd]

end AuxNs1913

theorem aux_lem_31802 : AuxNs1913 := by
  intro h_step_49823 h_step_28045 h_step_53029 h_step_37416 n ι τ F _ _ _ Λ ρ s z q y hcard hm hW hΛ h_step_54202 htan hind
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have h0 := h_step_49823 F τ Λ z y
    have hd : (0 : ℝ) ≤ 8 * (n + 1) ^ 3 * finrank ℚ F := by positivity
    simp only [Nat.cast_zero, zero_add, zero_mul, zero_div]
    linarith
  · obtain ⟨N₀, hN⟩ := h_step_28045 F ι τ n Λ ρ s z q y hq hcard hm hW hΛ h_step_54202 htan hind
    have hlim := h_step_53029 q s.k s.m N₀ _ _ _ _ s.pos hN
    have aux_sym_5980 : q ≤ n := by have := AuxNs1913.card_lt_lem_9 z y hind; omega
    have hC := h_step_37416 n q s.m s.pos aux_sym_5980 hm
    exact hlim.trans (AuxNs1913.aux_le_lem_5683 (by positivity) hC)

end aux_sym_5167.AuxNs409.AuxNs952
