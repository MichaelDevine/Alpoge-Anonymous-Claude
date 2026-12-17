module
public import Proofs.Measure.MeasureZmodDist67

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

def expLogDef_3 : Prop :=
  ∃ c : ℕ, ∀ (w : AuxNs1686) (ω : AuxNs26) (S G T lo hi : ℝ) (Y n j q : ℕ) [NeZero q],
    AuxNs6363 ω S G → 100 ≤ T → T ^ c ≤ S → ω.AuxNs397 Y (S ^ c)⁻¹ → n * Real.log (2 * Y) ≤ T → 1 ≤ j → j ≤ n →
    1 ≤ lo → (S * hi / lo) ^ c ≤ lo → lo < hi → (hi * S) ^ c ≤ Y → (hi * S) ^ c ≤ ω.Λ →
    (Y : ℝ) ^ n * (hi * S) ^ c ≤ q → (q : ℝ) ≤ Real.exp T →
    w.AuxNs346 ω S n (fun (_ : Nat.Primes) (_ : Unit) => aux_sym_55 j (Set.Ioc lo hi)) (fun _ => q) (hi * T ^ c) T⁻¹

end aux_sym_9833
