module

public import Proofs.Measure.MeasureZmodNnreal17

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.AuxNs1530

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124

variable {w : aux_sym_9833.AuxNs1686} {Pl h_step_43816 σ : Type} [Fintype σ] [DecidableEq σ] (e : aux_sym_6449 Pl h_step_43816 σ)

def zmodDef_263 {Q : σ → ℕ} [∀ α, NeZero (Q α)] (J : ∀ α, AuxStruct302 w (ZMod (Q α))) (u : ℤ) (N : σ → ℕ)
    [∀ α, NeZero (N α)] : AuxStruct302 w (Box Q × Box N) :=
  AuxNs207.nnreal_aux 1 Prod.fst (AuxNs207.aux_sym_254 (fun V : Box Q × Box N => zmodDef_292 V.1 V.2) aux_lem_29417 (zmodDef_145 e J u))

end aux_sym_10207.AuxNs124.AuxNs1530
