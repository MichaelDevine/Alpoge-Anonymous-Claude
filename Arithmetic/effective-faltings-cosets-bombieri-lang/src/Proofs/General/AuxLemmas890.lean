module
public import Proofs.NumberField.NumberFieldPlaceMvpolyLe44
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyLe12
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation36
public import Proofs.Computability.Computable52

@[expose] public section

namespace AuxNs3019.AuxNs4389

theorem aux_lem_15904 {G G' : ℕ → ℕ} (aux_sym_5952 : aux_sym_5167.V.aux_sym_7037.AuxNs156 4 G G')
    (hL : aux_sym_5167.V.aux_sym_7037.AuxNs5983 G aux_sym_5167.V.aux_sym_7037.AuxNs32.AuxNs263) (h_step_52494 : aux_sym_5167.V.aux_sym_7037.Field.AuxNs5184)
    (h_step_52749 : aux_sym_5167.V.aux_sym_7037.Field.AuxNs6622) (h_step_39657 : aux_sym_5167.V.aux_sym_7037.Field.auxDef_1953)
    (h_step_42658 : aux_sym_5167.V.aux_sym_7037.AuxNs5983 G aux_sym_5167.V.aux_sym_7037.Field.aevalDef_24)
    (h_step_30675 : aux_sym_5167.V.aux_sym_7037.AuxNs5983 G aux_sym_5167.V.aux_sym_7037.Field.finsetDef_420)
    (hF : aux_sym_5167.V.aux_sym_7037.numberFieldSumDef_15 G (aux_sym_5167.V.aux_sym_7037.auxDef_4561 G)) :
    numberFieldMvpolyFinrankDef_35 G' (aux_sym_5167.V.aux_sym_7037.auxDef_4561 G') :=
  aux_lem_28240 G G' aux_sym_5952 hL h_step_52494 h_step_52749 h_step_39657 h_step_42658 h_step_30675 hF

theorem aux_lem_4044 {G G' : ℕ → ℕ} (aux_sym_5952 : aux_sym_5167.V.aux_sym_7037.AuxNs156 4 G G')
    (hL : aux_sym_5167.V.aux_sym_7037.AuxNs5983 G aux_sym_5167.V.aux_sym_7037.AuxNs32.AuxNs263) (h_step_52749 : aux_sym_5167.V.aux_sym_7037.Field.AuxNs6622)
    (hF : aux_sym_5167.V.aux_sym_7037.numberFieldSumDef_15 G (aux_sym_5167.V.aux_sym_7037.auxDef_4561 G)) :
    numberFieldMvpolyFinrankDef_12 (aux_sym_5167.V.aux_sym_7037.auxDef_4561 G') :=
  aux_lem_10466 G G' aux_sym_5952 hL h_step_52749 hF

theorem aux_lem_30496 {G G' : ℕ → ℕ} (aux_sym_5952 : aux_sym_5167.V.aux_sym_7037.AuxNs156 4 G G')
    (hL : aux_sym_5167.V.aux_sym_7037.AuxNs5983 G aux_sym_5167.V.aux_sym_7037.AuxNs32.AuxNs263) (h_step_52494 : aux_sym_5167.V.aux_sym_7037.Field.AuxNs5184)
    (h_step_52749 : aux_sym_5167.V.aux_sym_7037.Field.AuxNs6622) (h_step_39657 : aux_sym_5167.V.aux_sym_7037.Field.auxDef_1953)
    (h_step_42658 : aux_sym_5167.V.aux_sym_7037.AuxNs5983 G aux_sym_5167.V.aux_sym_7037.Field.aevalDef_24)
    (h_step_30675 : aux_sym_5167.V.aux_sym_7037.AuxNs5983 G aux_sym_5167.V.aux_sym_7037.Field.finsetDef_420)
    (hF : aux_sym_5167.V.aux_sym_7037.numberFieldSumDef_15 G (aux_sym_5167.V.aux_sym_7037.auxDef_4561 G)) : numberFieldMvpolyFinrankDef_73 :=
  aux_lem_9573 _ _ (aux_lem_15904 aux_sym_5952 hL h_step_52494 h_step_52749 h_step_39657 h_step_42658 h_step_30675 hF)

theorem aux_lem_25109 {G G' : ℕ → ℕ} (aux_sym_5952 : aux_sym_5167.V.aux_sym_7037.AuxNs156 4 G G')
    (hL : aux_sym_5167.V.aux_sym_7037.AuxNs5983 G aux_sym_5167.V.aux_sym_7037.AuxNs32.AuxNs263) (h_step_52749 : aux_sym_5167.V.aux_sym_7037.Field.AuxNs6622)
    (hF : aux_sym_5167.V.aux_sym_7037.numberFieldSumDef_15 G (aux_sym_5167.V.aux_sym_7037.auxDef_4561 G)) : numberFieldMvpolyFinrankDef_85 :=
  aux_lem_7876 _ (aux_lem_4044 aux_sym_5952 hL h_step_52749 hF)

end AuxNs3019.AuxNs4389
