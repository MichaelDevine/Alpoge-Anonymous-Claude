module
public import Proofs.General.Nnreal47
public import Proofs.Measure.MeasureMatrixDetDefs6

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

def logSqrtDef_12 : Prop :=
  ∃ c : ℕ, ∀ (w : AuxNs1686) (ω : AuxNs26) (S G : ℝ), AuxNs6363 ω S G →
    ∀ (t : ℝ) (k Y B i₀ n N' : ℕ) [NeZero (Y * N')],
      S ^ c ≤ t → S ^ c ≤ (k : ℝ) → ((k : ℝ) * t) ^ c ≤ (Y : ℝ) → ω.AuxNs397 Y (S ^ c)⁻¹ →
      2 ≤ B → (B : ℝ) ≤ S → i₀ + B + 3 ≤ n →
      (2 * (Y : ℝ)) ^ (n + 6) ≤ ((Y * N' : ℕ) : ℝ) → Real.log ((Y * N' : ℕ) : ℝ) ≤ S / 2 →
      finsetDef_399 w ω S n (auxDef_7976 Y N') (auxDef_8876 t ((k : ℝ) * t)) (1 / (2 * (B : ℝ))) i₀ (S⁻¹ ^ 8)
          (2 * Y) t ((k : ℝ) * t) (Real.sqrt (2 * Real.log ((Y * N' : ℕ) : ℝ) + 2)) ∧
        zmodDef_130 ω S n (auxDef_7976 Y N') (Y * N') Y

end aux_sym_9833
