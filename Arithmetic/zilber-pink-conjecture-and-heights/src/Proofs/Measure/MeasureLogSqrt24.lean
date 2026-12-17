module
public import Proofs.Measure.MeasureZmodDist67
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

def auxDef_1231 (k : ℕ) (lam : ℝ) (μ : ℝ) : ℝ := 2 * min 1 (μ * k / lam) - 1 - 2 * μ / lam

def logSqrtDef_2 : Prop :=
  ∃ c : ℕ, ∀ (w : AuxNs1686) (ω : AuxNs26) (S G L z lam : ℝ) (Y n B N k q : ℕ) [NeZero q],
    AuxNs6363 ω S G → ω.AuxNs397 Y (S ^ c)⁻¹ → 2 ≤ L → Real.log S ≤ L → Real.log G ≤ L → Real.log Y ≤ L →
    2 ≤ B → 2 * B + 5 ≤ n → (n : ℝ) ≤ Real.sqrt S → (N : ℝ) ≤ Real.sqrt S → S ^ c ≤ k → ((k : ℝ) * S) ^ c ≤ lam / k →
    lam ^ c ≤ Y → lam ^ 3 ≤ G → AuxNs2627 ω S n (fun _ : Unit => q) → 1 ≤ z → Real.log q ≤ z → z ≤ Real.sqrt S →
    w.AuxNs346 ω S n (fun (_ : Nat.Primes) (_ : Unit) => aux_sym_338 (auxDef_1231 k lam) (1 / (2 * B)) N) (fun _ => q)
      (N * lam * z * L ^ c) (10 * N / S)

end aux_sym_9833
