import Proofs.MatrixLinear.WittSubspaceNs2MatrixLinearPred22

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceNs2

open Module CoreArithmeticNs3662 NumberField DynamicalSetting Polynomial Val
open scoped NNReal Classical

theorem core_arithmetic_eq_lem_18746 : IsMatrixLinearEqPred958 := by
  intro h_step_hyp_21180 prop_fld_480 F K _ _ _ _ _ _ n C X Y g ν l hX hY hC
  obtain ⟨G, T, h1, h2⟩ := hC
  obtain ⟨hc0, hD, hw⟩ := (prop_fld_480 K X).2.2 Y
  have hcR : C.WittSubspaceNs42 F (Y.D X.x) := fun γ hγ => by rw [(h_step_hyp_21180 F K n C).1 Y hY γ X.x, hX γ hγ]
  refine ⟨fun w j => G w j * Y.D X.x ^ w, T, fun w core_arithmetic_exists_lem_718 => ⟨(hw w).2.2 _ (G w) (h1 w core_arithmetic_exists_lem_718).1, fun j γ hγ => by
    rw [map_mul, map_pow, (h1 w core_arithmetic_exists_lem_718).2 j γ hγ, hcR γ hγ]⟩, fun v core_arithmetic_eq_lem_15176 => ?_⟩
  obtain ⟨hA, hB⟩ := h2 v core_arithmetic_eq_lem_15176
  refine ⟨fun w core_arithmetic_exists_lem_718 a U ha polynomial_rings_lt_lem_106 => ?_, fun V hV => ?_⟩
  · obtain ⟨V, hV, hU⟩ := hA w core_arithmetic_exists_lem_718 a U ha polynomial_rings_lt_lem_106
    refine ⟨V, hV, fun u hu => ?_⟩
    have hs : ∑ j, a j • (G w j * Y.D X.x ^ w) = (∑ j, a j • G w j) * Y.D X.x ^ w := by
      rw [Finset.sum_mul]; congr 1; funext j; rw [smul_mul_assoc]
    have e : (Y.D u / u) ^ w / ∑ j, a j • (G w j * Y.D X.x ^ w) = (X.D u / u) ^ w / ∑ j, a j • G w j := by
      rw [hD u, hs, mul_div_assoc, mul_pow, mul_comm (Y.D X.x ^ w),
        mul_div_mul_right _ _ (pow_ne_zero w hc0)]
    rw [e]; exact hU u hu
  · obtain ⟨θ, h_ne_zero_hyp_2022, h_mem_hyp_1158, h_le_hyp_9408, h_step_hyp_27948⟩ := hB V hV
    have val_fld_5668 := (hw 1).2.1 _ θ h_mem_hyp_1158
    rw [pow_one] at val_fld_5668
    refine ⟨θ * Y.D X.x, mul_ne_zero h_ne_zero_hyp_2022 hc0, val_fld_5668, fun w core_arithmetic_exists_lem_718 j => ?_, fun hT => ?_⟩
    · rw [mul_pow, mul_div_mul_right _ _ (pow_ne_zero w hc0)]; exact h_le_hyp_9408 w core_arithmetic_exists_lem_718 j
    · obtain ⟨h3, h4⟩ := h_step_hyp_27948 hT
      refine ⟨fun w core_arithmetic_exists_lem_718 j => ?_, fun j hj => (hw 2).2.1 _ _ (h4 j hj)⟩
      rw [mul_pow, mul_div_mul_right _ _ (pow_ne_zero w hc0)]; exact h3 w core_arithmetic_exists_lem_718 j

end Arithmetic2.Parshin.WittSubspaceNs2
