module

public import Proofs.Measure.MeasureGaloisNumberField61
public import Proofs.Measure.MeasurableMeasureGalois2
public import Proofs.Galois.GaloisNumberFieldAlgHomLe43
public import Proofs.Galois.GaloisNumberFieldZmodLe

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem AuxNs3715.aux_lem_8406 (hH : aux_sym_9833.Field.AuxNs305.expNnrealDef_4 L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_step_22687 : ℕ, c₀ ≤ h_step_22687 → ∀ (aux_sym_10075 aux_sym_1105 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (AuxStruct101 : aux_sym_2318 L β₀ A a c B) (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105), x₀ ≤ AuxStruct101.x →
    ∀ v : R.supp → Fin AuxStruct101.I → AuxNs3964.AuxNs4072 L, (∀ p b, (R.L' p).auxDef_13387 AuxStruct101.aux_sym_3042 (AuxStruct101.aux_sym_2818 p.1) (v p b)) →
    ∀ (X : R.AuxStruct203 → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q) (aux_sym_7894 : Fin AuxStruct101.I → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D R.q'), R.auxDef_12946 X aux_sym_7894 →
      (∀ p ∈ R.aux_sym_4293,
        (R.fld_382 p.1).b (R.auxDef_9476 X ⊞₂ R.aux_sym_4146 X aux_sym_7894) ((R.fld_382 p.1).aux_sym_344 (R.auxDef_2135 p.1 p.2 (v p) X aux_sym_7894)) ≤
            ∑ b, ((R.L' p).A : ℝ) * sumDef_210 AuxStruct101.aux_sym_3042 ((R.L' p).aux_sym_8338 (v p b)) + AuxStruct101.aux_sym_2818 p.1 * R.logCardDef_2 +
              (AuxStruct101.I + 1) * AuxStruct101.aux_sym_2818 p.1 * AuxStruct101.x ^ (-8 : ℝ) ∧
          AuxStruct101.aux_sym_2818 p.1 * R.logCardDef_2 - (AuxStruct101.I + 1) * AuxStruct101.aux_sym_2818 p.1 * AuxStruct101.x ^ (-8 : ℝ) ≤
            (R.fld_382 p.1).b (R.aux_sym_4146 X aux_sym_7894) ((R.fld_382 p.1).aux_sym_344 (R.auxDef_2135 p.1 p.2 (v p) X aux_sym_7894))) ∧
      ∀ p ∈ R.finsetDef_14, AuxStruct101.aux_sym_2363 * R.logCardDef_2 - AuxStruct101.aux_sym_2363 * AuxStruct101.x ^ (-8 : ℝ) ≤
        (R.fld_382 p.1).b (R.aux_sym_4146 X aux_sym_7894) ((R.fld_382 p.1).aux_sym_344 (R.aux_sym_4493 X aux_sym_7894)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, h₁⟩ := AuxNs2216.sum_le_lem_87 hH β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := AuxNs2216.aux_le_lem_862 hH β₀ A a K₀ Q cH
  refine ⟨max c₁ c₂, fun h_step_22687 hc aux_sym_10075 aux_sym_1105 c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := h₁ h_step_22687 (le_trans (le_max_left _ _) hc) aux_sym_10075 aux_sym_1105 c B
  obtain ⟨x₂, hx₂⟩ := h₂ h_step_22687 (le_trans (le_max_right _ _) hc) aux_sym_10075 aux_sym_1105 c B
  refine ⟨max x₁ x₂, fun AuxStruct101 R hx v aux_sym_6589 X aux_sym_7894 hU => ⟨?_, ?_⟩⟩
  · exact hx₁ AuxStruct101 R (le_trans (le_max_left _ _) hx) v aux_sym_6589 X aux_sym_7894 hU
  · exact hx₂ AuxStruct101 R (le_trans (le_max_right _ _) hx) v aux_sym_6589 X aux_sym_7894 hU

end aux_sym_10207
