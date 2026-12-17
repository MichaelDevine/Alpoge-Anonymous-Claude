import Proofs.NumberField.NumberFieldMvpolyFinrank113
import Proofs.Computability.ComputableFinset5

namespace aux_sym_5167.AuxNs890

open AuxNs409.AuxNs5328

theorem computable_lem_38 : Computable auxDef_10445 :=
  (computable₂_ack.comp (Computable.const 12)
    (computable_lem_529 Computable.id (Computable.const 5))).of_eq fun _ => rfl

theorem computable_lem_843 : Computable₂ fun g d : ℕ => auxDef_10445 (g + d) :=
  (computable_lem_38.comp
    (Primrec.nat_add.to_comp : Computable₂ fun a b : ℕ => a + b)).of_eq fun _ => rfl

theorem computable_lem_374 : Computable auxDef_9473 :=
  (computable_lem_807 Computable.id (computable_lem_140 computable_lem_38)).of_eq fun _ => rfl

theorem computable_lem_439 : Computable₂ auxDef_12185 :=
  (computable_lem_807 Computable.fst
    ((computable_lem_622 computable_lem_38 computable_lem_843).comp
      Computable.fst Computable.snd)).of_eq fun _ => rfl

end aux_sym_5167.AuxNs890
