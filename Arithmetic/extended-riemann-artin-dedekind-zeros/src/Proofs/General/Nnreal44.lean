module

public import Proofs.Measure.MeasureMatrixZmod11

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs214.AuxNs543

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829

theorem aux_lem_23252 {𝔅 Γ : Type} [Fintype 𝔅] [DecidableEq 𝔅] [Fintype Γ] [Nonempty Γ] {Z : aux_sym_1797 → 𝔅 → Γ}
    (aux_sym_5944 : AuxNs2909 Z) (β : 𝔅) : AuxNs2909 fun ω => Z ω β :=
  ((aux_iff_lem_1763 (E := fun α ω => Z ω α)).1 aux_sym_5944).1 β

end aux_sym_10207.AuxNs214.AuxNs543

