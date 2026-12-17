import Proofs.NumberField.NumberFieldPlaceMatrix6
import Proofs.NumberField.NumberFieldPlaceFinrankLe13

namespace aux_sym_5167.aux_sym_10058
open InnerProductSpace Module Submodule

theorem aux_lem_1792 : auxDef_8562 := by
  intro aux_sym_8706 upper lower _ E _ _ n b ρ ρ' hb aux_sym_2099 h_step_35907
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨b, rfl, fun j => j.elim0, fun _ i => i.elim0⟩
  obtain ⟨b₁, hb₁, h_step_26873, h_step_49685⟩ := aux_sym_8706 E n b hb
  have h_step_48158 : span ℝ (Set.range b₁) = span ℝ (Set.range b) := by
    rw [← span_span_of_tower ℤ ℝ (Set.range b₁), h_step_26873, span_span_of_tower]
  have aux_sym_10764 : ∀ k, ‖gramSchmidt ℝ b₁ k‖ ≤ n * ρ' :=
    upper E n b₁ ρ' hb₁ h_step_49685 fun y hy hy0 hy' => h_step_35907 y (h_step_48158 ▸ hy) hy0 (h_step_26873 ▸ hy')
  set Λ := Real.exp (Real.log n * (1 + Real.log n / 2))
  have h_step_53572 : 0 < Λ := Real.exp_pos _
  have h0 := gramSchmidt_def'' ℝ b₁ ⟨0, hn⟩
  rw [Finset.sum_eq_zero fun i hi => absurd (Fin.lt_def.1 (Finset.mem_Iio.1 hi)) (Nat.not_lt_zero _), add_zero] at h0
  have h1 : 1 ≤ ρ * ‖gramSchmidt ℝ b₁ ⟨0, hn⟩‖ := by
    rw [← h0]
    exact aux_sym_2099 _ (h_step_26873 ▸ subset_span ⟨⟨0, hn⟩, rfl⟩) (hb₁.ne_zero _)
  have hρ : 0 < ρ := by
    by_contra h
    nlinarith [norm_nonneg (gramSchmidt ℝ b₁ ⟨0, hn⟩)]
  have aux_sym_8976 : ∀ k, 1 / (ρ * Λ) ≤ ‖gramSchmidt ℝ b₁ k‖ := by
    intro k
    have h2 := lower E n b₁ hb₁ h_step_49685 ⟨0, hn⟩ k (Fin.le_def.2 (Nat.zero_le _))
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h2 hρ.le]
  obtain ⟨U, hU, aux_sym_10077, h_step_40667⟩ := matrix_norm_le_of_inner_prod_lem b₁ (by positivity) aux_sym_10764 aux_sym_8976
  set L := span ℤ (Set.range b₁)
  have aux_sym_5944 : LinearIndependent ℤ b₁ := hb₁.restrict_scalars' ℤ
  obtain ⟨ω, hω⟩ := sum_eq_of_matrix_submodule_lem L.subtype.toAddMonoidHom Subtype.val_injective
    (Basis.span aux_sym_5944) b₁ hb₁ (by congr 2; funext i; exact (Basis.coe_span_apply aux_sym_5944 i).symm) U hU
  have hrows : (fun i => ∑ j, (U i j : ℝ) • b₁ j) = L.subtype ∘ ω := funext fun i => (hω i).symm
  refine ⟨fun i => ∑ j, (U i j : ℝ) • b₁ j, ?_, fun j => ?_, fun c i => ?_⟩
  · rw [hrows, Set.range_comp, ← map_span, ω.span_eq, map_subtype_top, h_step_26873]
  · calc ‖∑ k, (U j k : ℝ) • b₁ k‖ ≤ n * (n : ℝ) ^ Nat.clog 2 n * (n * ρ') := aux_sym_10077 j
      _ = (n : ℝ) ^ (Nat.clog 2 n + 2) * ρ' := by ring
  · calc |c i| ≤ n * (n : ℝ) ^ Nat.clog 2 n * ‖∑ k, c k • ∑ j, (U k j : ℝ) • b₁ j‖ / (1 / (ρ * Λ)) := h_step_40667 c i
      _ = (n : ℝ) ^ (Nat.clog 2 n + 1) * Λ * ρ * ‖∑ k, c k • ∑ j, (U k j : ℝ) • b₁ j‖ := by
        field_simp
        ring

end aux_sym_5167.aux_sym_10058
