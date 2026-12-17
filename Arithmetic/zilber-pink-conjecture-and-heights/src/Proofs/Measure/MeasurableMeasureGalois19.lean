module
public import Proofs.Measure.MeasureGaloisNumberField309
public import Proofs.Measure.MeasureGaloisNumberField375
public import Proofs.Measure.MeasurableMeasureZmod70

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

def logDef_142 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : AuxNs1686 L) (ω : AuxNs26) (β : L ≃ₐ[ℚ] L) (S G aux_sym_899 l : ℝ) (Y q : ℕ) [NeZero q],
    w.AuxNs6363 ω S G → w.aux_sym_9065 ≤ aux_sym_899 → 2 ≤ aux_sym_899 → Real.log S ≤ aux_sym_899 → Real.log G ≤ aux_sym_899 →
    ω.AuxNs381 (l ^ c) (Real.exp aux_sym_899) → w.AuxNs1736 ω Y (S ^ c)⁻¹ → 100 * aux_sym_899 ≤ Real.sqrt S → S ^ c ≤ l → l ^ 2 ≤ G →
    l ^ 3 ≤ G → l ^ 4 ≤ G → l ^ c ≤ Y → w.AuxNs2627 ω S 1 (fun _ : Unit => q) → Real.log q ≤ aux_sym_899 →
    ∃ U : ℝ → ℝ≥0, Measurable U ∧ (∀ μ, U μ ≤ 1) ∧ (∀ μ ∈ Set.Icc (l / 2) (2 * l), U μ = 1) ∧
      w.AuxNs346 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => aux_sym_8013 U) β (fun _ => q) (l * aux_sym_899 ^ c) (200 / S)

end aux_sym_9833.Field.AuxNs305
