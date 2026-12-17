module

public import Proofs.Measure.MeasureIntegrablePrimeExists
public import Proofs.Measure.MeasurableMeasureIntegrableEq48

@[expose] public section

namespace aux_sym_9833

open Real MeasureTheory Filter Topology NumberField


theorem complex_deriv_lt_lem_8 {Γ : Type*} [Fintype Γ] [Nonempty Γ] {sh : Γ → ℕ → ℝ}
    (h_step_45126 : AuxNs6334 sh) {𝒬 : Set ℕ} (aux_sym_4563 : AuxNs5701 𝒬) {δ : ℝ} (hδ : 0 < δ) (aux_sym_5513 : δ ≤ 1 / 2)
    (h : AuxNs2067 sh 𝒬 δ) (c : Γ) :
    ∃ u : ℂ → ℂ, DifferentiableOn ℂ u {w : ℂ | 1 - δ < w.re} ∧ ∀ w : ℂ, 1 < w.re →
      u w = ∑' p : Nat.Primes, (sh c p * Real.log p : ℂ) * (p : ℂ) ^ (-w) -
        1 / (Fintype.card Γ : ℂ) / (w - 1) := by
  obtain ⟨ℓ, hℓ⟩ := integrable_card_lt_lem h_step_45126 aux_sym_4563 hδ aux_sym_5513 h c
  have hn : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.2 Fintype.card_pos
  have hα : (0 : ℝ) ≤ 1 / Fintype.card Γ := by positivity
  have hα' : (1 : ℝ) / Fintype.card Γ ≤ 1 := by
    rw [div_le_one hn]
    exact_mod_cast Fintype.card_pos
  obtain ⟨u, hu, hu'⟩ := complex_deriv_lt_of_integrable_lem (h_step_45126.1 c) (h_step_45126.aux_lem_507 c) hα hα'
    hδ hℓ
  refine ⟨u, hu, fun w hw => ?_⟩
  rw [hu' w hw]
  push_cast
  rfl

end aux_sym_9833
