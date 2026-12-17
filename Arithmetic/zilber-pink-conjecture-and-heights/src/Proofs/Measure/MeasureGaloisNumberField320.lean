module
public import Proofs.Measure.MeasureGaloisNumberField309
public import Proofs.Measure.MeasureGaloisNumberField375
public import Proofs.Measure.MeasureLogSqrt24

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

def logSqrtDef_2 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : AuxNs1686 L) (ω : AuxNs26) (β : L ≃ₐ[ℚ] L) (S G aux_sym_899 z lam : ℝ) (Y n B N k q : ℕ) [NeZero q],
    w.AuxNs6363 ω S G → w.aux_sym_9065 ≤ aux_sym_899 → w.AuxNs1736 ω Y (S ^ c)⁻¹ → 2 ≤ aux_sym_899 → Real.log S ≤ aux_sym_899 → Real.log G ≤ aux_sym_899 →
    Real.log Y ≤ aux_sym_899 → 2 ≤ B → 2 * B + 5 ≤ n → (n : ℝ) ≤ Real.sqrt S → (N : ℝ) ≤ Real.sqrt S → S ^ c ≤ k →
    ((k : ℝ) * S) ^ c ≤ lam / k → lam ^ c ≤ Y → lam ^ 3 ≤ G → w.AuxNs2627 ω S n (fun _ : Unit => q) → 1 ≤ z →
    Real.log q ≤ z → z ≤ Real.sqrt S →
    w.AuxNs346 ω S n (fun (_ : Nat.Primes) (_ : Unit) => aux_sym_9833.aux_sym_338 (aux_sym_9833.auxDef_1231 k lam) (1 / (2 * B)) N) β
      (fun _ => q) (N * lam * z * aux_sym_899 ^ c) (10 * N / S)

end aux_sym_9833.Field.AuxNs305
