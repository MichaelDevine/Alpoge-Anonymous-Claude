module
public import Proofs.Measure.MeasureZmodFilter23
public import Proofs.Measure.MeasurableMeasureZmod34
import Proofs.Measure.MeasurableMeasureMatrix14

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_142
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

theorem exp_log_ne_zero_lem_9 : ∃ c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g →
    (g.β * sc.T) ^ c ≤ sc.G → aux_sym_7357.auxDef_12108 sc → sc.G ^ c ≤ sc.ω.Λ →
    ∀ (Θ : ℝ) (r : ℕ), 1 ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.aux_sym_2084 i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∀ i₁ kl aux_sym_2565 : ℕ, sc.ω.AuxNs6603 (aux_sym_7357.aux_decl_302 sc 6) fun P =>
        distDef_23 (aux_sym_7357.aux_decl_302 sc 6) (aux_sym_10693 sc.n ϖ 0 r g f P) (zmodDef_80 (w := w) r 0 r sc.n g i₁ kl aux_sym_2565 P) := by
  exact AuxNs4769.exp_log_ne_zero_lem_9

end aux_sym_10207.aux_sym_142
