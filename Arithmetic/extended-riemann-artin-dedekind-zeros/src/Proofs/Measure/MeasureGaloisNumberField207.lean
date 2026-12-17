module

public import Proofs.Measure.MeasureGaloisNumberField36

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace aux_sym_10207

open aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L)

def AuxNs1108 {σ : Type} [Fintype σ] [DecidableEq σ] {sc : AuxStruct286} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {a : σ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AuxNs3532 sc (q α) (a α)) (R D ε : ℝ) : Prop :=
  ∀ X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α), AuxNs2909 (fun o α => X α o) →
    w.aux_sym_49 (w.algHomNnrealFinsetDef J X) R D (ε * Real.sqrt (Fintype.card σ))

end aux_sym_10207
