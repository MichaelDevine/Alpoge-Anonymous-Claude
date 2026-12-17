module

public import Proofs.Measure.MeasureGaloisNumberField204

@[expose] public section

noncomputable section
open scoped BigOperators NNReal
namespace aux_sym_10207.AuxNs4780
open aux_sym_10207.AuxNs3964

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (E : AuxNs3964 L) [DecidableEq (L ≃ₐ[ℚ] L)]

theorem indicator_eq_of_alg_hom_lem {F F' : AuxNs2220 L} {τ : L ≃ₐ[ℚ] L} {j₁ : ℕ} (hj : j₁ < E.aux_sym_7328)
    (hF : F' = Function.update F τ (Function.update (F τ) j₁ (F τ j₁ + 1))) (k : ℕ) (μ : ℝ) :
    E.aux_sym_205 F' τ k μ = E.aux_sym_205 F τ k μ + if k = F τ j₁ then (E.aux_sym_3794 j₁).indicator 1 μ else 0 := by
  subst hF
  unfold AuxNs3964.aux_sym_205
  have hsum : (∑ j ∈ Finset.range E.aux_sym_7328, if j = j₁ then
      (if k = F τ j₁ then (E.aux_sym_3794 j₁).indicator (1 : ℝ → ℝ≥0) μ else 0) else 0) =
      if k = F τ j₁ then (E.aux_sym_3794 j₁).indicator (1 : ℝ → ℝ≥0) μ else 0 := by
    rw [Finset.sum_ite_eq']
    simp [hj]
  rw [← hsum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Function.update_self]
  by_cases h_step_34372 : j = j₁
  · subst h_step_34372
    rw [Function.update_self, if_pos rfl]
    split_ifs <;> first | (exfalso; omega) | ring
  · rw [Function.update_of_ne h_step_34372, if_neg h_step_34372, add_zero]

theorem aux_sym_3196 {F F' : AuxNs2220 L} {τ τ' : L ≃ₐ[ℚ] L} {j₁ : ℕ}
    (hF : F' = Function.update F τ (Function.update (F τ) j₁ (F τ j₁ + 1))) (h : τ' ≠ τ) :
    E.aux_sym_205 F' τ' = E.aux_sym_205 F τ' := by
  subst hF
  funext k μ
  unfold AuxNs3964.aux_sym_205
  rw [Function.update_of_ne h]

theorem aux_sym_1115 {F F' : AuxNs2220 L} {τ : L ≃ₐ[ℚ] L} {j₁ : ℕ} (hj : j₁ < E.aux_sym_7328)
    (hF : F' = Function.update F τ (Function.update (F τ) j₁ (F τ j₁ + 1))) (k : ℕ) (μ : ℝ) :
    E.aux_sym_205 F τ k μ ≤ E.aux_sym_205 F' τ k μ ∧ E.aux_sym_205 F' τ (k + 1) μ ≤ E.aux_sym_205 F τ k μ := by
  refine ⟨?_, ?_⟩
  · rw [indicator_eq_of_alg_hom_lem E hj hF]
    exact le_self_add
  · subst hF
    unfold AuxNs3964.aux_sym_205
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Function.update_self]
    by_cases h_step_34372 : j = j₁
    · subst h_step_34372
      rw [Function.update_self]
      split_ifs <;> first | (exfalso; omega) | exact le_rfl | positivity
    · rw [Function.update_of_ne h_step_34372]
      split_ifs <;> first | (exfalso; omega) | exact le_rfl | positivity

theorem eq_of_alg_hom_lem_53 {F F' : AuxNs2220 L} {τ : L ≃ₐ[ℚ] L} {j₁ : ℕ} (hj : j₁ < E.aux_sym_7328)
    (hF : F' = Function.update F τ (Function.update (F τ) j₁ (F τ j₁ + 1))) {k : ℕ} {μ : ℝ}
    (h : (E.aux_sym_205 F' τ k μ : ℝ) - E.aux_sym_205 F τ k μ ≠ 0) :
    μ ∈ E.aux_sym_3794 j₁ ∧ (E.aux_sym_205 F' τ k μ : ℝ) - E.aux_sym_205 F τ k μ = 1 := by
  rw [indicator_eq_of_alg_hom_lem E hj hF] at h ⊢
  by_cases hk : k = F τ j₁
  · rw [if_pos hk] at h ⊢
    by_cases hμ : μ ∈ E.aux_sym_3794 j₁
    · refine ⟨hμ, ?_⟩
      rw [Set.indicator_of_mem hμ]
      simp
    · exfalso
      apply h
      simp [hμ]
  · exfalso
    apply h
    rw [if_neg hk]
    simp

theorem exp_le_lem_330 {j : ℕ} {μ : ℝ} (h : μ ∈ E.aux_sym_3794 j) :
    E.expDef_32 j ≤ μ ∧ μ ≤ E.expDef_32 j * Real.exp E.auxDef_5233 := by
  simp only [AuxNs3964.aux_sym_3794, Set.mem_iUnion, exists_prop] at h
  obtain ⟨t, ht, hμ⟩ := h
  simp only [AuxNs3964.aux_decl_89, Finset.mem_Ico] at ht
  have hη := E.g.fld_2681
  have hβ := E.g.fld_2271
  obtain ⟨h1, h2⟩ := hμ
  refine ⟨le_trans ?_ h1.le, le_trans h2 ?_⟩
  · unfold AuxNs3964.expDef_32
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hβ.le
    have h_step_15035 : ((j : ℝ) * E.N₁) ≤ t := by exact_mod_cast ht.1
    exact mul_le_mul_of_nonneg_right h_step_15035 hη.le
  · have hM : t + 2 ≤ (j + 1) * E.N₁ := by
      have h' := ht.2
      generalize (j + 1) * E.N₁ = M at h' ⊢
      omega
    have hM' : (t : ℝ) + 2 ≤ ((j : ℝ) + 1) * E.N₁ := by exact_mod_cast hM
    unfold AuxNs3964.expDef_32 AuxNs3964.auxDef_5233
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hβ.le
    nlinarith [mul_le_mul_of_nonneg_right hM' hη.le]

end aux_sym_10207.AuxNs4780

end
