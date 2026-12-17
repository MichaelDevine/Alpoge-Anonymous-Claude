import Proofs.General.AuxLemmas854
import Proofs.Scheme.SchemeSheafNumberField14
import Proofs.Scheme.SchemeNumberFieldKaehlerEq3
import Proofs.Derivation.DerivationMvpolyIdealEqZero
import Proofs.Scheme.SchemeNumberFieldDerivationEq
import Proofs.Scheme.SchemeNumberFieldValuationNe
import Proofs.Derivation.DerivationMvpolySubmodule11
import Proofs.Scheme.SchemeIdealAlgHomEq
import Proofs.Scheme.SchemeNumberFieldKaehlerLe
import Proofs.Scheme.SchemeMvpolyPolyEq6
import Proofs.NumberField.NumberFieldFinrankLocalRing
import Proofs.General.AuxLemmas837
import Proofs.Scheme.SchemeNumberFieldKaehlerIff

namespace aux_sym_5167.AuxNs6225.aux_sym_956

theorem aux_lem_31757 (k : AuxStruct41) : schemeDef_101 := AuxNs6343 k AuxNs4431 AuxNs6251

theorem aux_sym_9672 (k : AuxStruct41) : auxDef_11711 :=
  AuxNs6581 k.aux_lem_276 (AuxNs1534 k) (AuxNs3286 k.aux_lem_276 (AuxNs1534 k)) AuxNs4431 (AuxNs5930 k) AuxNs6251


theorem aux_lem_20310 (k : AuxStruct41) : schemeNumberFieldCardDef :=
  AuxNs729 k (AuxNs1534 k) (AuxNs4878 k (AuxNs1534 k)) (aux_sym_9672 k) (aux_sym_1731 k.aux_lem_276 (AuxNs1534 k) (aux_sym_9672 k))

theorem aux_lem_29347 (k : AuxStruct41) : schemeNumberFieldSumDef := AuxNs3596 k (AuxNs1534 k) (AuxNs4878 k (AuxNs1534 k)) (aux_sym_9672 k)
  (aux_sym_1731 k.aux_lem_276 (AuxNs1534 k) (aux_sym_9672 k)) (AuxNs6748 k) (aux_lem_31757 k) (aux_lem_20310 k)

theorem aux_lem_18578 (k : AuxStruct41) : finrankDef_23 := aux_lem_27960 (aux_sym_9672 k) (aux_lem_29347 k)
  (AuxNs3211 k.aux_lem_276 (AuxNs1534 k) (AuxNs3286 k.aux_lem_276 (AuxNs1534 k)) (AuxNs6748 k))

theorem aux_lem_10649 (k : AuxStruct41) : auxDef_559 := aux_lem_9352 (aux_lem_23112 k) (aux_lem_23819 k) (aux_lem_29347 k) (aux_lem_18578 k)

theorem aux_lem_31621 (k : AuxStruct41) : auxDef_8854 := aux_lem_2047 (aux_lem_10649 k) (aux_lem_29347 k)

end aux_sym_5167.AuxNs6225.aux_sym_956
