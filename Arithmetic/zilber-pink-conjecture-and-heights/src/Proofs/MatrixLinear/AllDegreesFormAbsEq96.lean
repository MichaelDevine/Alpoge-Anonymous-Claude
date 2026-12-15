import Proofs.MatrixLinear.AllDegreesFormLawsIdealFinrankLog
import Proofs.MatrixLinear.AllDegreesFormNormLe1156

namespace Arithmetic2.AllDegreesForm
open InnerProductSpace Module Submodule

theorem abs_eq_lem_96 : IsMatrixLinearEqPred1184 := by
  intro matrix_le_lem_204 upper lower _ E _ _ n b ρ ρ' hb artin_galois_exists_of_submodule_matrix_lem h_sum_hyp_218
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨b, rfl, fun j => j.elim0, fun _ i => i.elim0⟩
  obtain ⟨b₁, hb₁, h_mem_hyp_2074, h_step_hyp_56120⟩ := matrix_le_lem_204 E n b hb
  have h_step_hyp_54386 : span ℝ (Set.range b₁) = span ℝ (Set.range b) := by
    rw [← span_span_of_tower ℤ ℝ (Set.range b₁), h_mem_hyp_2074, span_span_of_tower]
  have mvpoly_poly_ideal_exists_lem_42 : ∀ k, ‖gramSchmidt ℝ b₁ k‖ ≤ n * ρ' :=
    upper E n b₁ ρ' hb₁ h_step_hyp_56120 fun y hy hy0 hy' => h_sum_hyp_218 y (h_step_hyp_54386 ▸ hy) hy0 (h_mem_hyp_2074 ▸ hy')
  set Λ := Real.exp (Real.log n * (1 + Real.log n / 2))
  have h_lt_hyp_2188 : 0 < Λ := Real.exp_pos _
  have h0 := gramSchmidt_def'' ℝ b₁ ⟨0, hn⟩
  rw [Finset.sum_eq_zero fun i hi => absurd (Fin.lt_def.1 (Finset.mem_Iio.1 hi)) (Nat.not_lt_zero _), add_zero] at h0
  have h1 : 1 ≤ ρ * ‖gramSchmidt ℝ b₁ ⟨0, hn⟩‖ := by
    rw [← h0]
    exact artin_galois_exists_of_submodule_matrix_lem _ (h_mem_hyp_2074 ▸ subset_span ⟨⟨0, hn⟩, rfl⟩) (hb₁.ne_zero _)
  have hρ : 0 < ρ := by
    by_contra h
    nlinarith [norm_nonneg (gramSchmidt ℝ b₁ ⟨0, hn⟩)]
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ k, 1 / (ρ * Λ) ≤ ‖gramSchmidt ℝ b₁ k‖ := by
    intro k
    have h2 := lower E n b₁ hb₁ h_step_hyp_56120 ⟨0, hn⟩ k (Fin.le_def.2 (Nat.zero_le _))
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h2 hρ.le]
  obtain ⟨U, hU, artin_galois_le_lem_3434, h_step_hyp_46074⟩ := matrix_norm_abs_le_lem_4 b₁ (by positivity) mvpoly_poly_ideal_exists_lem_42 polynomial_rings_le_of_mvpoly_poly_lem_152
  set L := span ℤ (Set.range b₁)
  have IsConvexMeasureExistsPred82 : LinearIndependent ℤ b₁ := hb₁.restrict_scalars' ℤ
  obtain ⟨ω, hω⟩ := sum_eq_of_lin_indep_submodule_lem_6 L.subtype.toAddMonoidHom Subtype.val_injective
    (Basis.span IsConvexMeasureExistsPred82) b₁ hb₁ (by congr 2; funext i; exact (Basis.coe_span_apply IsConvexMeasureExistsPred82 i).symm) U hU
  have hrows : (fun i => ∑ j, (U i j : ℝ) • b₁ j) = L.subtype ∘ ω := funext fun i => (hω i).symm
  refine ⟨fun i => ∑ j, (U i j : ℝ) • b₁ j, ?_, fun j => ?_, fun c i => ?_⟩
  · rw [hrows, Set.range_comp, ← map_span, ω.span_eq, map_subtype_top, h_mem_hyp_2074]
  · calc ‖∑ k, (U j k : ℝ) • b₁ k‖ ≤ n * (n : ℝ) ^ Nat.clog 2 n * (n * ρ') := artin_galois_le_lem_3434 j
      _ = (n : ℝ) ^ (Nat.clog 2 n + 2) * ρ' := by ring
  · calc |c i| ≤ n * (n : ℝ) ^ Nat.clog 2 n * ‖∑ k, c k • ∑ j, (U k j : ℝ) • b₁ j‖ / (1 / (ρ * Λ)) := h_step_hyp_46074 c i
      _ = (n : ℝ) ^ (Nat.clog 2 n + 1) * Λ * ρ * ‖∑ k, c k • ∑ j, (U k j : ℝ) • b₁ j‖ := by
        field_simp
        ring

end Arithmetic2.AllDegreesForm
