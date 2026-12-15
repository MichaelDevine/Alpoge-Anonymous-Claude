module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs618Zmod344
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureInj
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegralsConvexMeasureLe
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLogPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime]

theorem convex_measure_prop_lem_1274 (hW : IsConvexMeasureIffPred8) {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ β, ConvexMeasureNs1910 n (A β)) {α γ : σ} (hαγ : α ≠ γ) {k : ℕ} (hk : 3 ≤ k)
    (hsupp : ∀ β m μ, A β m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hac : ∀ i, ∀ μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p, A γ i μ ≤ A α i μ ∧ A α (i + 1) μ ≤ A γ i μ)
    (hd : ∀ m, ∀ μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p, A α m μ = A γ m μ ∨ (2 * μ / k ≤ (A α m μ : ℝ) - A γ m μ ∧ (A α m μ : ℝ) - A γ m μ ≤ μ)) :
    ∀ β, ConvexMeasureNs1910 n ((Function.update (Function.update A α (A α - Cone.IsCardLePred66 k (A α) (A γ))) γ
        (A γ + Cone.IsCardLePred66 k (A α) (A γ))) β) := by
  have h_step_hyp_47430 : PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p = Set.Ioo 1 (p : ℝ) := hW.1 p
  have hoff : ∀ β m μ, μ ∉ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p → A β m μ = 0 := by
    intro β m μ hμ
    by_contra h
    exact hμ (h_step_hyp_47430 ▸ hsupp β m μ h)
  set t := Cone.IsCardLePred66 k (A α) (A γ) with ht
  have h_step_hyp_47964 : ∀ m μ, μ ∉ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p → t m μ = 0 := by
    intro m μ hμ
    simp [ht, Cone.IsCardLePred66, hoff α m μ hμ, hoff γ m μ hμ]
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have val_iff_lem_104 : ∀ m μ, (t m μ : ℝ) + t m μ ≤ (A α m μ : ℝ) - A γ m μ := by
    intro m μ
    by_cases hμ : μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p
    · rcases hd m μ hμ with h | ⟨h1, _⟩
      · simp [ht, Cone.IsCardLePred66, h]
      · have coeff_ne_zero_of_val_lem : A α m μ ≠ A γ m μ := by
          intro h; rw [h, sub_self] at h1
          have : (0 : ℝ) < 2 * μ / k := by
            have : (1 : ℝ) < μ := by rw [h_step_hyp_47430] at hμ; exact hμ.1
            positivity
          linarith
        have hμ0 : 0 ≤ μ := by rw [h_step_hyp_47430] at hμ; linarith [hμ.1]
        simp only [ht, Cone.IsCardLePred66, coeff_ne_zero_of_val_lem, if_false]
        rw [NNReal.coe_div, Real.coe_toNNReal _ hμ0]
        have : μ / k + μ / k = 2 * μ / k := by ring
        push_cast
        linarith
    · simp [h_step_hyp_47964 m μ hμ, hoff α m μ hμ, hoff γ m μ hμ]
  have hmeas : ∀ m, Measurable (t m) := by
    intro m
    have h1 : MeasurableSet {μ | A α m μ = A γ m μ} :=
      measurableSet_eq_fun ((hA α).1 m) ((hA γ).1 m)
    exact Measurable.ite h1 measurable_const (measurable_real_toNNReal.div_const _)
  have h_step_hyp_25220 : ∀ m μ, (0 : ℝ) ≤ t m μ := fun m μ => (t m μ).2
  have card_le_lem_1042 : ∀ m μ, t m μ ≤ A α m μ := by
    intro m μ
    have := val_iff_lem_104 m μ
    have h2 := h_step_hyp_25220 m μ
    have h3 : (0 : ℝ) ≤ A γ m μ := (A γ m μ).2
    exact_mod_cast (by linarith : (t m μ : ℝ) ≤ A α m μ)
  have hchain : ∀ m μ, (A α (m + 1) μ : ℝ) ≤ A γ m μ := by
    intro m μ
    by_cases hμ : μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p
    · exact_mod_cast (hac m μ hμ).2
    · simp [hoff α (m + 1) μ hμ, hoff γ m μ hμ]
  have h_step_hyp_54462 : ∀ m μ, (A α (m + 1) μ : ℝ) - t (m + 1) μ ≤ A α m μ - t m μ := by
    intro m μ
    have h1 := val_iff_lem_104 m μ
    have h2 := h_step_hyp_25220 (m + 1) μ
    have h3 := hchain m μ
    have h4 := h_step_hyp_25220 m μ
    linarith
  have h_step_hyp_41744 : ∀ m μ, (A γ (m + 1) μ : ℝ) + t (m + 1) μ ≤ A γ m μ + t m μ := by
    intro m μ
    have h1 := val_iff_lem_104 (m + 1) μ
    have h2 := h_step_hyp_25220 (m + 1) μ
    have h3 := hchain m μ
    have h4 := h_step_hyp_25220 m μ
    linarith
  have mvpoly_poly_sum_ne_zero_lem_2 : ∀ m, n ≤ m → t m = 0 := by
    intro m hm
    funext μ
    simp [ht, Cone.IsCardLePred66, (hA α).2.2.2 m hm, (hA γ).2.2.2 m hm]
  have hsa : ConvexMeasureNs1910 n (A α - t) := by
    refine ⟨fun m => ((hA α).1 m).sub (hmeas m), ?_, ?_, ?_⟩
    · obtain ⟨B, hB⟩ := (hA α).2.1
      exact ⟨B, fun m μ => (tsub_le_self).trans (hB m μ)⟩
    · intro m μ
      have e1 : ((A α - t) (m + 1) μ : ℝ) = A α (m + 1) μ - t (m + 1) μ := by
        simp only [Pi.sub_apply]; exact NNReal.coe_sub (card_le_lem_1042 (m + 1) μ)
      have e2 : ((A α - t) m μ : ℝ) = A α m μ - t m μ := by
        simp only [Pi.sub_apply]; exact NNReal.coe_sub (card_le_lem_1042 m μ)
      have := h_step_hyp_54462 m μ
      exact_mod_cast (show ((A α - t) (m + 1) μ : ℝ) ≤ (A α - t) m μ by rw [e1, e2]; exact this)
    · intro m hm
      show A α m - t m = 0
      rw [mvpoly_poly_sum_ne_zero_lem_2 m hm, (hA α).2.2.2 m hm]
      simp
  have mvpoly_poly_supp_mem_lem_114 : ConvexMeasureNs1910 n (A γ + t) := by
    refine ⟨fun m => ((hA γ).1 m).add (hmeas m), ?_, ?_, ?_⟩
    · obtain ⟨B, hB⟩ := (hA α).2.1
      obtain ⟨B', hB'⟩ := (hA γ).2.1
      refine ⟨B' + B, fun m μ => add_le_add (hB' m μ) ((card_le_lem_1042 m μ).trans (hB m μ))⟩
    · intro m μ
      have := h_step_hyp_41744 m μ
      exact_mod_cast this
    · intro m hm
      show A γ m + t m = 0
      rw [mvpoly_poly_sum_ne_zero_lem_2 m hm, (hA γ).2.2.2 m hm]
      simp
  intro β
  by_cases h_ne_hyp_96 : β = γ
  · subst h_ne_hyp_96
    simpa [Function.update_apply] using mvpoly_poly_supp_mem_lem_114
  · by_cases hβα : β = α
    · subst hβα
      simpa [Function.update_apply, h_ne_hyp_96] using hsa
    · simpa [Function.update_apply, h_ne_hyp_96, hβα] using hA β

theorem convex_measure_prop_of_log_lem_12 (hW : IsConvexMeasureIffPred8) {n : ℕ} {T MatrixLinearNs540 lo hi : ℝ} (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ β, ConvexMeasureNs1910 n (A β)) {α γ : σ} (hαγ : α ≠ γ) {k : ℕ} (hk : 3 ≤ k) (hhi : hi ≤ MatrixLinearNs540)
    (hac : ∀ i, ∀ μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p, A γ i μ ≤ A α i μ ∧ A α (i + 1) μ ≤ A γ i μ)
    (val_fld_2332 : ∀ m μ, (A α m μ : ℝ) - A γ m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ (A α m μ : ℝ) - A γ m μ ∧
      (A α m μ : ℝ) - A γ m μ ≤ μ) (hlo : 0 < lo) (hlh : lo ≤ hi) :
    (k : ℝ) * √(∑ β, Cone.finrankSubmoduleLogDef p n ((Function.update (Function.update A α (A α - Cone.IsCardLePred66 k (A α) (A γ))) γ
        (A γ + Cone.IsCardLePred66 k (A α) (A γ))) β) (A β)) ≤ 2 * MatrixLinearNs540 * T := by
  exact convex_measure_prop_of_log_lem_84 hW hT hn hA hαγ hk hhi hac val_fld_2332 hlo hlh

end AnalyticZeroFree
