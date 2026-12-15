import Proofs.CoreArithmetic.WittSubspaceNs696CoreArithmeticLe
section

namespace ExplicitBounds.WittSubspaceNs696
open Arithmetic2 Arithmetic2.Roth Arithmetic2.Roth.Subspace2
theorem sum_le_lem_1092 {N r : ℕ} (hr : 2 ≤ r) (a : Fin N → ℕ) {l s₃ matrixLinearDef_900 : ℝ}
    (hl : 0 ≤ l) (hs : 0 ≤ s₃) (hlg : 0 ≤ matrixLinearDef_900) :
    l * (((∑ i, a i : ℕ) : ℝ) - 1) * matrixLinearDef_900 - (l * ((N : ℝ) + 1) / r + s₃) * (((∑ i, a i : ℕ) : ℝ) *
        matrixLinearDef_900) ≤
      max 0 (l * (((∑ i, wittSubspaceDef_778 r a i : ℕ) : ℝ) - 1) - s₃) * (IsWittSubspaceLePred32 r a : ℝ) * matrixLinearDef_900 := by
  obtain ⟨-, h_le_hyp_464, -, h_step_hyp_62032⟩ := core_arithmetic_eq_lem_890 N r a hr
  have h_finrank_lt_hyp_28 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ IsWittSubspaceLePred32 r a := Nat.cast_nonneg _
  have hR : 0 ≤ max 0 (l * (((∑ i, wittSubspaceDef_778 r a i : ℕ) : ℝ) - 1) - s₃) * (IsWittSubspaceLePred32 r a : ℝ) * matrixLinearDef_900 :=
    mul_nonneg (mul_nonneg (le_max_left _ _) core_arithmetic_exists_lem_758) hlg
  rcases Nat.eq_zero_or_pos (∑ i, a i) with h0 | hpos
  · rw [h0, Nat.cast_zero]
    have e0 : l * (0 - 1) * matrixLinearDef_900 - (l * ((N : ℝ) + 1) / r + s₃) * (0 * matrixLinearDef_900) = -(l * matrixLinearDef_900) := by ring
    rw [e0]
    linarith [mul_nonneg hl hlg]
  · have h_sum_le_hyp_74 : (IsWittSubspaceLePred32 r a : ℝ) ≤ ((∑ i, a i : ℕ) : ℝ) := by exact_mod_cast h_step_hyp_62032 hpos
    set A : ℝ := ((∑ i, a i : ℕ) : ℝ)
    set E : ℝ := ((∑ i, wittSubspaceDef_778 r a i : ℕ) : ℝ)
    set k : ℝ := (IsWittSubspaceLePred32 r a : ℝ)
    have h1 : (l * (E - 1) - s₃) * k * matrixLinearDef_900 ≤ max 0 (l * (E - 1) - s₃) * k * matrixLinearDef_900 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) core_arithmetic_exists_lem_758) hlg
    have h2 : l * (A - 1 - ((N : ℝ) + 1) * A / r) * matrixLinearDef_900 ≤ l * (k * (E - 1)) * matrixLinearDef_900 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_le_hyp_464 hl) hlg
    have h3 : s₃ * k * matrixLinearDef_900 ≤ s₃ * A * matrixLinearDef_900 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_sum_le_hyp_74 hs) hlg
    have e1 : (l * (E - 1) - s₃) * k * matrixLinearDef_900 = l * (k * (E - 1)) * matrixLinearDef_900 - s₃ * k * matrixLinearDef_900 := by ring
    have e2 : l * (A - 1) * matrixLinearDef_900 - (l * ((N : ℝ) + 1) / r + s₃) * (A * matrixLinearDef_900) =
        l * (A - 1 - ((N : ℝ) + 1) * A / r) * matrixLinearDef_900 - s₃ * A * matrixLinearDef_900 := by ring
    rw [e2]
    linarith

theorem core_arithmetic_lt_lem_366 : IsSumLePred92 := by
  intro N d r l s₃ Δ J ι _ a matrixLinearDef_900 hr hl hs hΔ matrix_eq_zero_lem_168 hlg h_step_hyp_49404 hS
  have h_finrank_lt_hyp_28 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hc : 0 ≤ l * ((N : ℝ) + 1) / r + s₃ := by positivity
  have hsum := Finset.sum_le_sum fun P (_ : P ∈ Finset.univ) =>
    sum_le_lem_1092 hr (a P) hl hs (hlg P)
  have e : ∑ P, (l * (((∑ i, a P i : ℕ) : ℝ) - 1) * matrixLinearDef_900 P -
        (l * ((N : ℝ) + 1) / r + s₃) * (((∑ i, a P i : ℕ) : ℝ) * matrixLinearDef_900 P)) =
      l * ∑ P, (((∑ i, a P i : ℕ) : ℝ) - 1) * matrixLinearDef_900 P -
        (l * ((N : ℝ) + 1) / r + s₃) * ∑ P, ((∑ i, a P i : ℕ) : ℝ) * matrixLinearDef_900 P := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun P _ => by ring
  rw [e] at hsum
  have h_mem_hyp_1054 := mul_le_mul_of_nonneg_left hS hc
  have h_eq_hyp_322 : ((N : ℝ) + 1) * (6 * N) / r ≤ Δ / 4 := by
    rw [div_le_iff₀ h_finrank_lt_hyp_28]
    nlinarith
  have h_le_hyp_8718 : 0 ≤ l * d * J := by positivity
  have h4 : ((N : ℝ) + 1) * (6 * N) / r * (l * d * J) ≤ Δ / 4 * (l * d * J) :=
    mul_le_mul_of_nonneg_right h_eq_hyp_322 h_le_hyp_8718
  have matrix_linear_eq_lem_9940 : (l * ((N : ℝ) + 1) / r + s₃) * (6 * (d : ℝ) * N * J) =
      ((N : ℝ) + 1) * (6 * N) / r * (l * d * J) + 6 * (d : ℝ) * N * s₃ * J := by ring
  have matrix_linear_eq_lem_662 : Δ / 4 * (l * d * J) = l * d * Δ * J / 4 := by ring
  linarith

end ExplicitBounds.WittSubspaceNs696
