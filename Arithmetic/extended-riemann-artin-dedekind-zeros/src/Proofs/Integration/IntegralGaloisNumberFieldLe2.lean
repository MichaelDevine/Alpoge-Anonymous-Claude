module

public import Proofs.Galois.GaloisNumberFieldNnrealLe
public import Proofs.Integration.IntegralGaloisNumberFieldLe6

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem AuxNs3715.aux_sym_6923 (hH : aux_sym_9833.Field.AuxNs305.expNnrealDef_4 L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_step_22687 : ℕ, c₀ ≤ h_step_22687 → ∀ (aux_sym_10075 aux_sym_1105 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (AuxStruct101 : aux_sym_2318 L β₀ A a c B) (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105), x₀ ≤ AuxStruct101.x →
    ∃ v : R.supp → Fin AuxStruct101.I → AuxNs3964.AuxNs4072 L, (∀ p b, (R.L' p).auxDef_13387 AuxStruct101.aux_sym_3042 (AuxStruct101.aux_sym_2818 p.1) (v p b)) ∧
    ∀ (X : R.AuxStruct203 → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q) (aux_sym_7894 : Fin AuxStruct101.I → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D R.q'), R.auxDef_12946 X aux_sym_7894 →
      (∀ p ∈ R.aux_sym_4293,
        ∑ b, (((R.L' p).A : ℝ) * sumDef_210 AuxStruct101.aux_sym_3042 ((R.L' p).aux_sym_8338 (v p b)) + (R.L' p).AuxStruct7 (R.finsetSumDef_23 p.1 p.2 b)) -
            (AuxStruct101.I + 1) * AuxStruct101.aux_sym_2818 p.1 * AuxStruct101.x ^ (-8 : ℝ) ≤
          (R.fld_382 p.1).b (R.auxDef_9476 X) ((R.fld_382 p.1).aux_sym_344 (R.auxDef_2135 p.1 p.2 (v p) X aux_sym_7894))) ∧
      ∀ p ∈ R.finsetDef_14,
        ∑ ν : Fin AuxStruct101.N, (R.r' * AuxStruct101.a₀ * integralSumDef_3 (Real.log AuxStruct101.x) (R.S (.inl ν)) -
            AuxStruct101.a₀ / 2 * ∑ τ, ∫ u in (0 : ℝ)..Real.log AuxStruct101.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u)) -
            AuxStruct101.I * AuxStruct101.a₀ * AuxStruct101.x ^ (-8 : ℝ) ≤
          (R.fld_382 p.1).b (R.auxDef_9476 X) ((R.fld_382 p.1).aux_sym_344 (R.aux_sym_4493 X aux_sym_7894)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, h₁⟩ := AuxNs3715.sum_le_lem_77 hH β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := AuxNs3715.integral_exp_le_lem_21 hH β₀ A a K₀ Q cH
  refine ⟨max c₁ c₂, fun h_step_22687 hc aux_sym_10075 aux_sym_1105 c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := h₁ h_step_22687 (le_of_max_le_left hc) aux_sym_10075 aux_sym_1105 c B
  obtain ⟨x₂, hx₂⟩ := h₂ h_step_22687 (le_of_max_le_right hc) aux_sym_10075 aux_sym_1105 c B
  refine ⟨max x₁ x₂, fun AuxStruct101 R hx => ?_⟩
  obtain ⟨v, aux_sym_6589, hg⟩ := hx₁ AuxStruct101 R (le_of_max_le_left hx)
  exact ⟨v, aux_sym_6589, fun X aux_sym_7894 h_step_4137 => ⟨hg X aux_sym_7894 h_step_4137, hx₂ AuxStruct101 R (le_of_max_le_right hx) X aux_sym_7894 h_step_4137⟩⟩

end aux_sym_10207
