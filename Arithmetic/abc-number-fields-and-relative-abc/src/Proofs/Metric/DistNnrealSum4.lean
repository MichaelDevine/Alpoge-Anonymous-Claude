import Proofs.General.AuxLemmas296

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.aux_sym_96.aux_sym_8188.DistNnrealNs
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E aux_sym_5167.E.aux_sym_96

theorem aux_lem_5708 : auxDef_12601 := by
  intro _ _ hT
  intro A d n S σ _ _ Z a y e p m h
  obtain ⟨B, hB, hq⟩ := hT S Z _ y e p m h
  refine ⟨B, hB, fun P hP h_step_55255 E hE => ?_⟩
  have h1 := hq P hP h_step_55255 E hE
  have hm : (S.ζ P E a).aux_sym_181 = 0 := (S.aux_sym_9699 P hP).mean E a hE.1
  have hc : (S.ζ P E a).aux_sym_2728 = S.ζ P E a := by
    simp only [aux_sym_6440.aux_sym_2728, hm, neg_zero, aux_sym_6440.aux_eq_lem_6083]
  dsimp only at h1 ⊢
  rwa [hc] at h1

theorem aux_lem_30001 : auxDef_11791 := by
  intro hV _
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hComp, -, -,
      -⟩ := hV
  intro A d n S σ _ _ τ _ _ i Z a y e p m h ha
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB, fun P hP h_step_55255 E hE => ?_⟩
  have h_step_42058 := hComp _ Z E p hE i
  have h1 := hq P hP h_step_55255 (E ∘ i) h_step_42058
  dsimp only at h1 ⊢
  rwa [(S.aux_sym_9699 P hP).sub E i a hE.1 ha]

theorem aux_lem_2989 : auxDef_6444 := by
  intro _ _
  intro A d n S σ _ _ Z a y e p m ξ h
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB, fun P hP h_step_55255 E hE => ?_⟩
  have h1 := hq P hP h_step_55255 E hE
  dsimp only at h1 ⊢
  rw [aux_sym_279.eq_of_nnreal_lem_449, (S.aux_sym_9699 P hP).smul E ξ a hE.1, aux_sym_10020.dist_eq_of_nnreal_lem]
  exact mul_le_mul_of_nonneg_left h1 ξ.coe_nonneg

theorem aux_lem_19282 : auxDef_866 := by
  intro _ _
  intro A d n S σ _ _ Z a y e p m h
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB, fun P hP h_step_55255 E hE => ?_⟩
  have h1 := hq P hP h_step_55255 E hE
  have h2 := S.aux_sym_3679 P hP E a hE.1
  dsimp only at h1 ⊢
  calc dist (A.auxDef_6224 P y) (S.ζ' P E a)
      ≤ dist (A.auxDef_6224 P y) (S.ζ P E a) + dist (S.ζ P E a) (S.ζ' P E a) := dist_triangle _ _ _
    _ ≤ e + S.aux_sym_4936 * ∑ x, (a x : ℝ) := by rw [dist_comm (S.ζ P E a)]; linarith

end aux_sym_5167.E.aux_sym_96.aux_sym_8188.DistNnrealNs
