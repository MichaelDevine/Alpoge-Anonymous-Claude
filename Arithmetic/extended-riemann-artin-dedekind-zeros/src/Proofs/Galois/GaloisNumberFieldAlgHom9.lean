module

public import Proofs.Measure.MeasureGaloisNumberField204

@[expose] public section

noncomputable section

open scoped BigOperators

namespace aux_sym_10207

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxNs3964

variable (E : AuxNs3964 L)

def AuxStruct7 (f : AuxNs2220 L) : ℝ :=
  ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.aux_sym_7328,
    ∑ k ∈ (Finset.Icc 1 E.aux_sym_7328).filter (fun k => j + k * E.m₁ < E.aux_sym_7328),
      E.auxDef_5233 * E.expDef_32 j * (f (E.aux_sym_2504 ^ k * τ) j : ℝ) * f τ (j + k * E.m₁)

end AuxNs3964

end aux_sym_10207
