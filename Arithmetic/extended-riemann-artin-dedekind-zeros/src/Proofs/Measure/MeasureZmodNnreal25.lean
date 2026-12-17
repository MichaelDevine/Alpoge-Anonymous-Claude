module
public import Proofs.Measure.MeasureZmodNnreal17
public import Proofs.Measure.MeasureZmodDistDefs3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.AuxNs5405.AuxNs2460

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124

variable {Pl h_step_43816 σ : Type} (e : aux_sym_6449 Pl h_step_43816 σ) {N Q : σ → ℕ}

def auxDef_12370 (u : ℤ) (z : Box N) (π : Pl) : Bool :=
  decide (((z (e.up π)).val : ℤ) + u * ((z (e.lo π)).val : ℤ) < 0 ∨
    (N (e.up π) : ℤ) ≤ ((z (e.up π)).val : ℤ) + u * ((z (e.lo π)).val : ℤ))

def auxDef_11651 (b : Box Q) (z : Box N) (π : Pl) : Bool :=
  decide (Q (e.lo π) ≤ (b (e.lo π)).val + (z (e.lo π)).val)

def zmodDef_64 (u : ℤ) (b : Box Q) (z : Box N) : Box Q :=
  fun α => e.aux_sym_4519 u (zmodDef_292 b z) α - (((e.aux_sym_4519 u z α).val : ℕ) : ZMod (Q α))

end aux_sym_10207.AuxNs124.AuxNs5405.AuxNs2460
