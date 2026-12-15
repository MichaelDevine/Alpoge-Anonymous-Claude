module

public import Proofs.AbelianHeights.CoreArithmeticNs3868Log30

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open NumberField IsDedekindDomain Module Height CoreArithmeticNs3868

theorem abelian_heights_eq_lem_2024 : IsAbelianHeightsEqPred910 := by
  intro M₁ C₁ D ArtinGaloisNs842 hT hA hB g n
  obtain ⟨hM₁, h_step_hyp_8726⟩ := hT (8 * g) n
  refine ⟨by positivity, dvd_mul_right 8 _, fun M hM hdvd d => ?_⟩
  have h_dvd_hyp_98 : 8 ∣ M := (dvd_mul_right 8 _).trans hdvd
  have h1 : M₁ (8 * g) n ∣ M := (dvd_mul_left _ 8).trans hdvd
  intro K _ X S σ U t u hK hX h_step_hyp_58940 matrix_linear_eq_lem_5150
  obtain ⟨L, _, i, τ, y, N, R, hKL, hτ, hy, h_le_hyp_1704, hfac, core_arithmetic_prop_lem_2620⟩ :=
    hA g M hM h_dvd_hyp_98 d K X S σ U t u hK hX h_step_hyp_58940 matrix_linear_eq_lem_5150
  refine ⟨L, inferInstance, inferInstance, i, τ, y, N, R, hτ, hy, h_le_hyp_1704, hfac, ?_⟩
  have hθ := h_step_hyp_8726 M hM h1 (finrank ℚ L) τ hτ L i y rfl hy
  have hdisc := hB (D g M d) d K L hKL hK h_le_hyp_1704 S core_arithmetic_prop_lem_2620
  have hpos : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have matrix_linear_le_lem_796 : (1 : ℝ) ≤ finrank ℚ L := by exact_mod_cast Module.finrank_pos
  set IsMatrixLinearEqPred1664 : ℕ → ℝ := fun k => (C₁ (8 * g) n M k : ℝ) with h_step_hyp_23234
  have h_step_hyp_53510 : IsMatrixLinearEqPred1664 (finrank ℚ L) / finrank ℚ L ≤ ∑ k ∈ Finset.range (D g M d + 1), IsMatrixLinearEqPred1664 k := by
    have b : IsMatrixLinearEqPred1664 (finrank ℚ L) / finrank ℚ L ≤ IsMatrixLinearEqPred1664 (finrank ℚ L) :=
      div_le_self (Nat.cast_nonneg _) matrix_linear_le_lem_796
    have c : IsMatrixLinearEqPred1664 (finrank ℚ L) ≤ ∑ k ∈ Finset.range (D g M d + 1), IsMatrixLinearEqPred1664 k :=
      Finset.single_le_sum (f := IsMatrixLinearEqPred1664) (fun _ _ => Nat.cast_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le h_le_hyp_1704))
    linarith
  have IsSumExistsPred28 : (0 : ℝ) ≤ 8 * g + 1 / (n + 1 : ℝ) := by positivity
  have h_step_hyp_27092 : 2 * logHeight y / finrank ℚ L ≤
      (8 * g + 1 / (n + 1 : ℝ)) * (Real.log |(discr L : ℝ)| / finrank ℚ L) +
        IsMatrixLinearEqPred1664 (finrank ℚ L) / finrank ℚ L := by
    rw [mul_div_assoc', ← add_div]
    apply div_le_div_of_nonneg_right _ hpos.le
    push_cast at hθ
    simpa [h_step_hyp_23234] using hθ
  have hmul := mul_le_mul_of_nonneg_left hdisc IsSumExistsPred28
  unfold abelianHeightsDef_728
  simp only [h_step_hyp_23234] at h_step_hyp_53510 h_step_hyp_27092
  nlinarith

end Arithmetic2.AbelianHeights
