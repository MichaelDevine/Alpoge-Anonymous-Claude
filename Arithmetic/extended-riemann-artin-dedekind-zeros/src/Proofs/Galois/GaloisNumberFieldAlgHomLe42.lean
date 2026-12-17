module

public import Proofs.Measure.MeasureGaloisNumberField61
public import Proofs.Measure.MeasureGaloisNumberField244
public import Proofs.Galois.GaloisNumberFieldRingHomLe3

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs1279

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_decl_327 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_step_22687 : ℕ, c₀ ≤ h_step_22687 → ∀ (aux_sym_10075 aux_sym_1105 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (AuxStruct101 : aux_sym_2318 L β₀ A a c B) (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105), x₀ ≤ AuxStruct101.x →
      (∀ (p : R.supp) (b : Fin AuxStruct101.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ),
        ∑ i ∈ Finset.range ((R.L' p).aux_sym_7328 + 1), ∑ k ∈ Finset.univ.filter (fun k => R.auxDef_8728 k = b),
          R.S k ((R.L' p).aux_sym_2504 ^ i * τ) (u + i * Real.log (R.L' p).P) ≤ (AuxStruct101.aux_sym_3042 : ℝ) / 2) ∧
      (∀ (p : R.supp), (p.1.1.P : ℕ) = R.q₀ → ∀ (b : Fin AuxStruct101.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ),
        ∑ i ∈ Finset.range ((R.L' p).aux_sym_7328 + 1), ∑ k ∈ Finset.univ.filter (fun k => R.auxDef_8728 k = b),
          R.S k ((R.L' p).aux_sym_2504 ^ i * τ) (u + i * Real.log (R.L' p).P) ≤ AuxStruct101.sc.n) := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun h_step_22687 _ aux_sym_10075 aux_sym_1105 c B => ⟨Real.exp (12 + 4 * ((|a| + 12) * cH + 10 * (|a| + 8))), ?_⟩⟩
  intro AuxStruct101 R hx
  exact ⟨fun p b τ u => AuxNs863.log_finset_le_of_alg_hom_lem R hx p b τ u,
    fun p hp b τ u => AuxNs863.log_finset_le_of_alg_hom_lem_2 R hx p hp b τ u⟩

end aux_sym_10207.AuxNs1279
