module
public import Proofs.Measure.MeasureGaloisNumberField309
public import Proofs.Measure.MeasureGaloisNumberField375
public import Proofs.Measure.MeasureExpLog22

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

def expLogDef_3 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : AuxNs1686 L) (ω : AuxNs26) (β : L ≃ₐ[ℚ] L) (S G T lo hi : ℝ) (Y n j q : ℕ) [NeZero q],
    w.AuxNs6363 ω S G → w.aux_sym_9065 ≤ T → 100 ≤ T → T ^ c ≤ S → w.AuxNs1736 ω Y (S ^ c)⁻¹ → n * Real.log (2 * Y) ≤ T →
    1 ≤ j → j ≤ n → 1 ≤ lo → (S * hi / lo) ^ c ≤ lo → lo < hi → (hi * S) ^ c ≤ Y → (hi * S) ^ c ≤ ω.Λ →
    (Y : ℝ) ^ n * (hi * S) ^ c ≤ q → (q : ℝ) ≤ Real.exp T →
    w.AuxNs346 ω S n (fun (_ : Nat.Primes) (_ : Unit) => aux_sym_55 j (Set.Ioc lo hi)) β (fun _ => q) (hi * T ^ c) T⁻¹

end aux_sym_9833.Field.AuxNs305
