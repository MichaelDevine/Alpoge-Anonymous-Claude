module
public import Proofs.Measure.MeasureGaloisNumberField309
public import Proofs.Measure.MeasureGaloisNumberField364
public import Proofs.General.Nnreal47

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

def logSqrtDef_12 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : AuxNs1686 L) (β : L ≃ₐ[ℚ] L) (ω : AuxNs26) (S G : ℝ), w.AuxNs6363 ω S G →
    ∀ (Y n N' : ℕ) [NeZero (Y * N')], w.AuxNs1736 ω Y (S ^ c)⁻¹ →
      (2 * (Y : ℝ)) ^ (n + 6) ≤ ((Y * N' : ℕ) : ℝ) →
      (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) ≤ S / 2 → S ^ c ≤ (Y : ℝ) →
      ∃ V : Fin 2 → aux_sym_1797 → 𝓞 L, w.zmodDef_130 ω S n V β (Y * N') ∧
        ∀ (t : ℝ) (k B i₀ : ℕ), S ^ c ≤ t → S ^ c ≤ (k : ℝ) → ((k : ℝ) * t) ^ c ≤ (Y : ℝ) → 2 ≤ B →
          (B : ℝ) ≤ S → i₀ + B + 3 ≤ n →
          w.finsetDef_399 ω S n V (auxDef_8876 t ((k : ℝ) * t)) (1 / (2 * (B : ℝ))) i₀ (S⁻¹ ^ 8) (Y ^ 2) t
            ((k : ℝ) * t)
            (Real.sqrt (2 * (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) + 2))

end aux_sym_9833.Field.AuxNs305
