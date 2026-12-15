module

public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasure52
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureEqPart27

@[expose] public section

namespace AnalyticZeroFree

open Real MeasureTheory Filter Topology NumberField


theorem log_prime_prop_of_diff_on_diff_lem_2 {Γ : Type*} [Fintype Γ] [Nonempty Γ] {sh : Γ → ℕ → ℝ}
    (h_coeff_eq_hyp_48 : ConvexMeasureNs2038 sh) {𝒬 : Set ℕ} (val_fld_2712 : ConvexMeasureNs1848 𝒬) {δ : ℝ} (hδ : 0 < δ) (prop_fld_1140 : δ ≤ 1 / 2)
    (h : ConvexMeasureNs632 sh 𝒬 δ) (c : Γ) :
    ∃ u : ℂ → ℂ, DifferentiableOn ℂ u {w : ℂ | 1 - δ < w.re} ∧ ∀ w : ℂ, 1 < w.re →
      u w = ∑' p : Nat.Primes, (sh c p * Real.log p : ℂ) * (p : ℂ) ^ (-w) -
        1 / (Fintype.card Γ : ℂ) / (w - 1) := by
  obtain ⟨ℓ, hℓ⟩ := integrable_card_abs_lt_lem h_coeff_eq_hyp_48 val_fld_2712 hδ prop_fld_1140 h c
  have hn : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.2 Fintype.card_pos
  have hα : (0 : ℝ) ≤ 1 / Fintype.card Γ := by positivity
  have hα' : (1 : ℝ) / Fintype.card Γ ≤ 1 := by
    rw [div_le_one hn]
    exact_mod_cast Fintype.card_pos
  obtain ⟨u, hu, hu'⟩ := log_prime_prop_of_diff_on_diff_lem (h_coeff_eq_hyp_48.1 c) (h_coeff_eq_hyp_48.matrix_linear_le_lem_42 c) hα hα'
    hδ hℓ
  refine ⟨u, hu, fun w hw => ?_⟩
  rw [hu' w hw]
  push_cast
  rfl

end AnalyticZeroFree
