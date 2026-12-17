module
public import Proofs.Polynomial.PolyPrimeEval
public import Proofs.NumberField.NumberFieldPolyPrime2
public import Proofs.General.AuxLemmas1164

@[expose] public section

namespace aux_sym_5167.AuxNs6011.AuxNs3439
open Polynomial

theorem aux_lem_30425 : polyPrimeEvalDef_4 := by
  intro f hsep k hk
  rw [aux_sym_5167.AuxNs6011.aux_lem_14861 aux_sym_5167.AuxNs6011.aux_lem_15682
    (aux_sym_5167.AuxNs6011.aux_lem_7090 aux_sym_5167.AuxNs6011.aux_lem_15682 aux_sym_5167.AuxNs6011.aux_lem_3430
      aux_sym_5167.AuxNs6011.aux_lem_31261 aux_sym_5167.AuxNs6011.aux_lem_30525) aux_sym_5167.AuxNs6011.aux_lem_28298 f hsep k hk]
  exact AuxNs3019.aux_lem_24672 f hsep k hk

end aux_sym_5167.AuxNs6011.AuxNs3439
