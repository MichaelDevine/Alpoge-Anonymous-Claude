module

public import Proofs.Measure.MeasureGaloisNumberField23
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero40

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs6460
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_sym_7026 (hH : AuxNs305.expNnrealDef_4 L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ F : E.AuxNs1635, E.AuxNs2658 F.m F.r (E.Z ^ k')⁻¹ (E.aux_sym_8338 F.v) →
      E.S.b F.B (E.S.aux_sym_344 (auxDef_2059 F)) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.aux_sym_344 F.auxDef_5833) := by
  intro k
  refine ⟨0, 0, fun E _ F _ => ?_⟩
  have aux_sym_5944 : 0 < E.Z := lt_of_lt_of_le (by norm_num) E.aux_sym_5516
  have hβ : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_nonneg E.g.fld_2271.le (inv_nonneg.2 (pow_pos aux_sym_5944 k).le)
  rw [aux_eq_lem_8900 E F]
  linarith

end aux_sym_10207.AuxNs3964.AuxNs6460

end
