module

public import Proofs.Measure.MeasureZmodLog14

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {w : aux_sym_9833.AuxNs1686}

def AuxNs6750 (sc : AuxStruct286) {σ : Type} [Fintype σ] [DecidableEq σ] (p : σ → ℕ → ℝ → ℝ≥0) {q : σ → ℕ}
    [∀ α, NeZero (q α)] (y : AuxStruct302 w (∀ α, ZMod (q α))) (lo U δ : ℝ) : Prop :=
  ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
    (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U) →
    ∀ J : ∀ α, w.AuxNs3805 sc (Q α) (p α),
      Le zmodDef_292 (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302) y (δ * Real.sqrt (Fintype.card σ))

end aux_sym_10207.aux_sym_7357
