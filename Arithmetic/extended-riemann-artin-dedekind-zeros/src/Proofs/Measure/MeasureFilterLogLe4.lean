module

public import Proofs.Measure.MeasureZmodFilterDefs3
public import Proofs.Measure.MeasureZmodFilterBijective
public import Proofs.Measure.MeasureFilterLogLe14

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829

theorem log_finset_le_lem_21 : ∃ c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), aux_sym_6649 c sc g →
    ∀ {κ m N : ℕ} [NeZero N] (𝓔 : Finset (AuxStruct196 κ m → ℤ)) (aux_sym_2776 : ℝ),
      (∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ aux_sym_2776) →
      (κ : ℝ) * (m + 1) * (1 + Real.log aux_sym_2776) ≤ sc.T ^ (1 / 2000 : ℝ) →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], AuxNs3837 ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ b : ℤ, |(b : ℝ)| * aux_sym_2776 * (g.β * sc.T) ^ c ≤ Q (Fin.last m) →
    ∀ (n' : ℕ) (𝒥 : Set ℝ) (J : ∀ i, w.AuxNs3805 sc (Q i) (Cone.auxDef_5939 n' (𝒥.indicator 1))) (v : AuxNs269),
      v = some (-1) ∨ v = some (-2) ∨ v = none →
      Le (zmodFinsetDef_12 (𝓔 := 𝓔) (N := N) b) (nnrealDef_22 (κ := κ) J v) (auxDef_66 m v (finsetDef_400 𝓔 N)) (aux_sym_7357.aux_decl_302 sc 5) := by
  exact MeasureZmodNs47.log_finset_le_lem_32

theorem log_nnreal_le_lem_14 : ∃ C c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), aux_sym_6649 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl aux_sym_2565 : ℕ),
      AuxNs6858 C c sc g ε Θ r κ m N ϖ i₀ kl aux_sym_2565 →
    ∀ 𝓔 : Finset (AuxStruct196 κ m → ℤ), Function.Injective (finsetDef_400 𝓔 N) →
    ∀ aux_sym_2776 : ℝ, (∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ aux_sym_2776) → Real.log aux_sym_2776 ≤ Θ ^ 2 →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N →
      Le (zmodFinsetDef_5 (𝓔 := 𝓔) (N₁ := N₁)) (aux_sym_2578 (w := w) 𝓔 N ϖ R) (AuxStruct302.aux_sym_8746 (5 * m : ℝ≥0))
        (aux_sym_7357.aux_decl_302 sc 6) := by
  exact AuxNs969.log_nnreal_le_lem_25

end aux_sym_10207.Filter
