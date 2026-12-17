module
public import Proofs.Measure.MeasureIntegralZmodDefs

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

def _root_.aux_sym_9833.AuxNs1686.zmodFinsetDef_4 (w : AuxNs1686) {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} {q aux_sym_9563 : σ → ℕ} (t : ℝ)
    (Ω : σ → ℕ) (P : Nat.Primes) (A : Finset σ) (X₁ : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (q k.1))
    (E : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (aux_sym_9563 k.1)) : w.A.M.F :=
  aux_sym_4518 (Finset.univ.filter fun k : σ × Fin N => k.1 ∈ A) fun k =>
    t.toNNReal • aux_sym_9505 w.A.toAuxStruct53
      (fun ω => ((((X₁ k ω).val + (E k ω).val : ℕ) : ZMod (P : ℕ)), (X₁ k ω).val / Ω k.1))

end aux_sym_10207
