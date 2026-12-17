module

public import Proofs.Measure.MeasureZmodNnrealDefs

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable (w : aux_sym_9833.AuxNs1686)

structure ZmodDistLogStruct2 (sc : AuxStruct286) (q : ℕ) [NeZero q] (a : ℕ → ℝ → ℝ≥0) extends AuxStruct302 w (ZMod q) where
  cell : ∀ (Q : ℕ) [NeZero Q], (q : ℝ) * sc.T ^ 10 ≤ Q → Real.log Q ≤ sc.T / 2 → ∀ J : w.AuxNs3805 sc Q a,
    ∀ (B : aux_sym_1797 → ZMod Q) (X : aux_sym_1797 → ZMod q), AuxNs2909 (fun o => (B o, X o)) →
      dist (J.Y (aux_sym_76 B (aux_sym_1850 X)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B) (Y X ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B) ≤ 1 / sc.T

end aux_sym_10207
