import Proofs.Finset.FinsetSumLe27
section

namespace aux_sym_4781.AuxNs4098
open aux_sym_5167 aux_sym_5167.AuxNs191 aux_sym_5167.AuxNs191.AuxNs380
theorem sum_le_lem_325 {N r : ℕ} (hr : 2 ≤ r) (a : Fin N → ℕ) {l s₃ aux_sym_6360 : ℝ}
    (hl : 0 ≤ l) (hs : 0 ≤ s₃) (hlg : 0 ≤ aux_sym_6360) :
    l * (((∑ i, a i : ℕ) : ℝ) - 1) * aux_sym_6360 - (l * ((N : ℝ) + 1) / r + s₃) * (((∑ i, a i : ℕ) : ℝ) *
        aux_sym_6360) ≤
      max 0 (l * (((∑ i, auxDef_10247 r a i : ℕ) : ℝ) - 1) - s₃) * (finsetDef_64 r a : ℝ) * aux_sym_6360 := by
  obtain ⟨-, h_step_1651, -, h_step_54914⟩ := aux_lem_1310 N r a hr
  have h_step_54435 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have aux_sym_6142 : (0 : ℝ) ≤ finsetDef_64 r a := Nat.cast_nonneg _
  have hR : 0 ≤ max 0 (l * (((∑ i, auxDef_10247 r a i : ℕ) : ℝ) - 1) - s₃) * (finsetDef_64 r a : ℝ) * aux_sym_6360 :=
    mul_nonneg (mul_nonneg (le_max_left _ _) aux_sym_6142) hlg
  rcases Nat.eq_zero_or_pos (∑ i, a i) with h0 | hpos
  · rw [h0, Nat.cast_zero]
    have e0 : l * (0 - 1) * aux_sym_6360 - (l * ((N : ℝ) + 1) / r + s₃) * (0 * aux_sym_6360) = -(l * aux_sym_6360) := by ring
    rw [e0]
    linarith [mul_nonneg hl hlg]
  · have h_step_28701 : (finsetDef_64 r a : ℝ) ≤ ((∑ i, a i : ℕ) : ℝ) := by exact_mod_cast h_step_54914 hpos
    set A : ℝ := ((∑ i, a i : ℕ) : ℝ)
    set E : ℝ := ((∑ i, auxDef_10247 r a i : ℕ) : ℝ)
    set k : ℝ := (finsetDef_64 r a : ℝ)
    have h1 : (l * (E - 1) - s₃) * k * aux_sym_6360 ≤ max 0 (l * (E - 1) - s₃) * k * aux_sym_6360 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) aux_sym_6142) hlg
    have h2 : l * (A - 1 - ((N : ℝ) + 1) * A / r) * aux_sym_6360 ≤ l * (k * (E - 1)) * aux_sym_6360 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_step_1651 hl) hlg
    have h3 : s₃ * k * aux_sym_6360 ≤ s₃ * A * aux_sym_6360 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_step_28701 hs) hlg
    have e1 : (l * (E - 1) - s₃) * k * aux_sym_6360 = l * (k * (E - 1)) * aux_sym_6360 - s₃ * k * aux_sym_6360 := by ring
    have e2 : l * (A - 1) * aux_sym_6360 - (l * ((N : ℝ) + 1) / r + s₃) * (A * aux_sym_6360) =
        l * (A - 1 - ((N : ℝ) + 1) * A / r) * aux_sym_6360 - s₃ * A * aux_sym_6360 := by ring
    rw [e2]
    linarith

theorem aux_lem_14327 : sumDef_195 := by
  intro N d r l s₃ Δ J ι _ a aux_sym_6360 hr hl hs hΔ aux_sym_5952 hlg h_step_43737 hS
  have h_step_54435 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hc : 0 ≤ l * ((N : ℝ) + 1) / r + s₃ := by positivity
  have hsum := Finset.sum_le_sum fun P (_ : P ∈ Finset.univ) =>
    sum_le_lem_325 hr (a P) hl hs (hlg P)
  have e : ∑ P, (l * (((∑ i, a P i : ℕ) : ℝ) - 1) * aux_sym_6360 P -
        (l * ((N : ℝ) + 1) / r + s₃) * (((∑ i, a P i : ℕ) : ℝ) * aux_sym_6360 P)) =
      l * ∑ P, (((∑ i, a P i : ℕ) : ℝ) - 1) * aux_sym_6360 P -
        (l * ((N : ℝ) + 1) / r + s₃) * ∑ P, ((∑ i, a P i : ℕ) : ℝ) * aux_sym_6360 P := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun P _ => by ring
  rw [e] at hsum
  have h_step_13127 := mul_le_mul_of_nonneg_left hS hc
  have h_step_2030 : ((N : ℝ) + 1) * (6 * N) / r ≤ Δ / 4 := by
    rw [div_le_iff₀ h_step_54435]
    nlinarith
  have h_step_31182 : 0 ≤ l * d * J := by positivity
  have h4 : ((N : ℝ) + 1) * (6 * N) / r * (l * d * J) ≤ Δ / 4 * (l * d * J) :=
    mul_le_mul_of_nonneg_right h_step_2030 h_step_31182
  have aux_sym_7858 : (l * ((N : ℝ) + 1) / r + s₃) * (6 * (d : ℝ) * N * J) =
      ((N : ℝ) + 1) * (6 * N) / r * (l * d * J) + 6 * (d : ℝ) * N * s₃ * J := by ring
  have aux_sym_755 : Δ / 4 * (l * d * J) = l * d * Δ * J / 4 := by ring
  linarith

end aux_sym_4781.AuxNs4098
