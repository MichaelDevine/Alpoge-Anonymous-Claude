module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGalois328

@[expose] public section

noncomputable section
open scoped BigOperators NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs2196
open ArtinDedekindLSeries.SchemesCurvesNs564

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (E : SchemesCurvesNs564 L) [DecidableEq (L ≃ₐ[ℚ] L)]

theorem artin_galois_eq_lem_2854 {F F' : ArtinGaloisNs950 L} {τ : L ≃ₐ[ℚ] L} {j₁ : ℕ} (hj : j₁ < E.CoreArithmeticNs2718)
    (hF : F' = Function.update F τ (Function.update (F τ) j₁ (F τ j₁ + 1))) (k : ℕ) (μ : ℝ) :
    E.IsSubmoduleIffPred F' τ k μ = E.IsSubmoduleIffPred F τ k μ + if k = F τ j₁ then (E.artinGaloisDef_566 j₁).indicator 1 μ else 0 := by
  subst hF
  unfold SchemesCurvesNs564.IsSubmoduleIffPred
  have hsum : (∑ j ∈ Finset.range E.CoreArithmeticNs2718, if j = j₁ then
      (if k = F τ j₁ then (E.artinGaloisDef_566 j₁).indicator (1 : ℝ → ℝ≥0) μ else 0) else 0) =
      if k = F τ j₁ then (E.artinGaloisDef_566 j₁).indicator (1 : ℝ → ℝ≥0) μ else 0 := by
    rw [Finset.sum_ite_eq']
    simp [hj]
  rw [← hsum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Function.update_self]
  by_cases h_step_hyp_38906 : j = j₁
  · subst h_step_hyp_38906
    rw [Function.update_self, if_pos rfl]
    split_ifs <;> first | (exfalso; omega) | ring
  · rw [Function.update_of_ne h_step_hyp_38906, if_neg h_step_hyp_38906, add_zero]

theorem artin_galois_eq_lem_2786 {F F' : ArtinGaloisNs950 L} {τ τ' : L ≃ₐ[ℚ] L} {j₁ : ℕ}
    (hF : F' = Function.update F τ (Function.update (F τ) j₁ (F τ j₁ + 1))) (h : τ' ≠ τ) :
    E.IsSubmoduleIffPred F' τ' = E.IsSubmoduleIffPred F τ' := by
  subst hF
  funext k μ
  unfold SchemesCurvesNs564.IsSubmoduleIffPred
  rw [Function.update_of_ne h]

theorem artin_galois_le_lem_266 {F F' : ArtinGaloisNs950 L} {τ : L ≃ₐ[ℚ] L} {j₁ : ℕ} (hj : j₁ < E.CoreArithmeticNs2718)
    (hF : F' = Function.update F τ (Function.update (F τ) j₁ (F τ j₁ + 1))) (k : ℕ) (μ : ℝ) :
    E.IsSubmoduleIffPred F τ k μ ≤ E.IsSubmoduleIffPred F' τ k μ ∧ E.IsSubmoduleIffPred F' τ (k + 1) μ ≤ E.IsSubmoduleIffPred F τ k μ := by
  refine ⟨?_, ?_⟩
  · rw [artin_galois_eq_lem_2854 E hj hF]
    exact le_self_add
  · subst hF
    unfold SchemesCurvesNs564.IsSubmoduleIffPred
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Function.update_self]
    by_cases h_step_hyp_38906 : j = j₁
    · subst h_step_hyp_38906
      rw [Function.update_self]
      split_ifs <;> first | (exfalso; omega) | exact le_rfl | positivity
    · rw [Function.update_of_ne h_step_hyp_38906]
      split_ifs <;> first | (exfalso; omega) | exact le_rfl | positivity

theorem artin_galois_mem_lem_282 {F F' : ArtinGaloisNs950 L} {τ : L ≃ₐ[ℚ] L} {j₁ : ℕ} (hj : j₁ < E.CoreArithmeticNs2718)
    (hF : F' = Function.update F τ (Function.update (F τ) j₁ (F τ j₁ + 1))) {k : ℕ} {μ : ℝ}
    (h : (E.IsSubmoduleIffPred F' τ k μ : ℝ) - E.IsSubmoduleIffPred F τ k μ ≠ 0) :
    μ ∈ E.artinGaloisDef_566 j₁ ∧ (E.IsSubmoduleIffPred F' τ k μ : ℝ) - E.IsSubmoduleIffPred F τ k μ = 1 := by
  rw [artin_galois_eq_lem_2854 E hj hF] at h ⊢
  by_cases hk : k = F τ j₁
  · rw [if_pos hk] at h ⊢
    by_cases hμ : μ ∈ E.artinGaloisDef_566 j₁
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

theorem exp_le_lem_632 {j : ℕ} {μ : ℝ} (h : μ ∈ E.artinGaloisDef_566 j) :
    E.expDef_24 j ≤ μ ∧ μ ≤ E.expDef_24 j * Real.exp E.artinGaloisDef_610 := by
  simp only [SchemesCurvesNs564.artinGaloisDef_566, Set.mem_iUnion, exists_prop] at h
  obtain ⟨t, ht, hμ⟩ := h
  simp only [SchemesCurvesNs564.card_le_lem_4, Finset.mem_Ico] at ht
  have hη := E.g.val_fld_6058
  have hβ := E.g.val_fld_5168
  obtain ⟨h1, h2⟩ := hμ
  refine ⟨le_trans ?_ h1.le, le_trans h2 ?_⟩
  · unfold SchemesCurvesNs564.expDef_24
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hβ.le
    have h_step_hyp_17044 : ((j : ℝ) * E.N₁) ≤ t := by exact_mod_cast ht.1
    exact mul_le_mul_of_nonneg_right h_step_hyp_17044 hη.le
  · have hM : t + 2 ≤ (j + 1) * E.N₁ := by
      have h' := ht.2
      generalize (j + 1) * E.N₁ = M at h' ⊢
      omega
    have hM' : (t : ℝ) + 2 ≤ ((j : ℝ) + 1) * E.N₁ := by exact_mod_cast hM
    unfold SchemesCurvesNs564.expDef_24 SchemesCurvesNs564.artinGaloisDef_610
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hβ.le
    nlinarith [mul_le_mul_of_nonneg_right hM' hη.le]

end ArtinDedekindLSeries.ArtinGaloisNs2196

end
