import Proofs.Computability.Computable145
import Proofs.Computability.Computable131

namespace aux_sym_5167.E.AuxNs377
open aux_sym_5167 aux_sym_5167.aux_sym_349

theorem aux_lem_13508 : computableDef_146 := Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem aux_lem_6421 : computableDef_125 := fun _ _ _ _ hf hg =>
  ⟨aux_sym_10502 hf hg, aux_sym_828 hf hg, aux_lem_67 hf hg, Primrec.nat_max.to_comp.comp hf hg,
      Primrec.nat_sub.to_comp.comp hf hg⟩

end aux_sym_5167.E.AuxNs377
