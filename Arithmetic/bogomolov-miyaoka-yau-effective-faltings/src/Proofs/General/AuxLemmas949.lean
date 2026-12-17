import Proofs.General.AuxLemmas887
import Proofs.Derivation.DerivationLocalRingFinsuppEq
import Proofs.Derivation.DerivationEq3
import Proofs.LocalRing.LocalRingFinsetFinsupp
import Proofs.IntermediateField.IntermediateFieldDerivationRingHom4
import Proofs.Derivation.DerivationAlgHomExpIff
import Proofs.PowerSeries.PowerSeriesLaurentLocalRingEqZero
import Proofs.Polynomial.PolyLaurentAlgHom2
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrankEq4
import Proofs.LocalRing.LocalRingFinsetFinsuppLe
import Proofs.Derivation.DerivationFinsetSubset
import Proofs.NumberField.NumberFieldPlaceFinrankEq23
import Proofs.Polynomial.PolyRingHomAlgHomIff2
import Proofs.PowerSeries.PowerSeriesLaurentLocalRingLe
import Proofs.Valuation.ValuationSubmoduleLinIndepEq3
import Proofs.Derivation.DerivationLocalRingExpLe
import Proofs.Valuation.ValuationSubmoduleLocalRingLt
import Proofs.LaurentSeries.LaurentSubmoduleLocalRingEq
import Proofs.IntermediateField.IntermediateFieldAlgHomEventuallyIff
import Proofs.IntermediateField.IntermediateFieldDerivationKaehlerEq13
import Proofs.IntermediateField.IntermediateFieldFinrankSubmoduleEq3
import Proofs.IntermediateField.IntermediateFieldPolyLaurentEqZero2
import Proofs.NumberField.NumberFieldFinrankSubmoduleLe3
import Proofs.PowerSeries.PowerSeriesLaurentSubringEq
import Proofs.PowerSeries.PowerSeriesLaurentRingHomEq
import Proofs.LocalRing.LocalRingAlgHomSubringLe
import Proofs.Valuation.ValuationAlgHomEventually
import Proofs.Finset.RingHomAlgHomExpNe
import Proofs.Derivation.DerivationLaurentSubmoduleLe
import Proofs.LaurentSeries.LaurentFinrankLinearMap
import Proofs.IntermediateField.IntermediateFieldValuationDerivationEqZero6
import Proofs.IntermediateField.IntermediateFieldPolyLaurentIff3
import Proofs.LaurentSeries.LaurentSubmoduleAlgHom
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationLe2
import Proofs.NumberField.NumberFieldPlaceFinrankNeZero2
import Proofs.Submodule.SubmoduleSubringFinset
import Proofs.General.AuxLemmas845

namespace aux_sym_5167.AuxNs99

theorem aux_lem_1609 (h : AuxStruct278) : AuxNs2369.auxDef_5629 :=
  have c0 : aux_sym_5586.AuxStruct238 := ⟨h⟩
  have c1 : aux_sym_5586.AuxStruct168 := ⟨c0, aux_sym_5586.aux_lem_29576 c0⟩
  have c2 : aux_sym_5586.AuxStruct331 := ⟨c1, aux_sym_5586.aux_lem_32311 c1⟩
  have aux_sym_10146 : aux_sym_5586.AuxStruct319 := ⟨c2, aux_sym_5586.aux_lem_22777 c2⟩
  have aux_sym_10046 : aux_sym_5586.AuxStruct126 := ⟨aux_sym_10146, aux_sym_5586.aux_lem_26753 aux_sym_10146⟩
  have aux_sym_4544 : aux_sym_5586.AuxStruct40 := ⟨aux_sym_10046, aux_sym_5586.aux_lem_2207 aux_sym_10046⟩
  have aux_sym_6327 : aux_sym_5586.AuxStruct64 := ⟨aux_sym_4544, aux_sym_5586.aux_lem_28218 aux_sym_4544⟩
  have aux_sym_6317 : aux_sym_5586.AuxStruct36 := ⟨aux_sym_6327, aux_sym_5586.aux_lem_3236 aux_sym_6327⟩
  have aux_sym_4986 : aux_sym_5586.AuxStruct186 := ⟨aux_sym_6317, aux_sym_5586.aux_lem_13456 aux_sym_6317⟩
  have aux_sym_9575 : aux_sym_5586.AuxStruct84 := ⟨aux_sym_4986, aux_sym_5586.aux_lem_9477 aux_sym_4986⟩
  have aux_sym_6475 : aux_sym_5586.AuxStruct78 := ⟨aux_sym_9575, aux_sym_5586.aux_lem_9043 aux_sym_9575⟩
  have aux_sym_7589 : aux_sym_5586.AuxStruct117 := ⟨aux_sym_6475, aux_sym_5586.aux_lem_30723 aux_sym_6475⟩
  have h_step_50904 : aux_sym_5586.AuxStruct173 := ⟨aux_sym_7589, aux_sym_5586.aux_lem_18136 aux_sym_7589⟩
  have h_step_12742 : aux_sym_5586.AuxStruct102 := ⟨h_step_50904, aux_sym_5586.aux_lem_31178 h_step_50904⟩
  have h_step_53357 : aux_sym_5586.AuxStruct93 := ⟨h_step_12742, aux_sym_5586.aux_lem_31230 h_step_12742⟩
  have h_step_36117 : aux_sym_5586.AuxStruct99 := ⟨h_step_53357, aux_sym_5586.aux_lem_24501 h_step_53357⟩
  have h_step_19698 : aux_sym_5586.AuxStruct240 := ⟨h_step_36117, aux_sym_5586.aux_lem_17298 h_step_36117⟩
  have h_step_19068 : aux_sym_5586.AuxStruct95 := ⟨h_step_19698, aux_sym_5586.aux_lem_28221 h_step_19698⟩
  have h_step_1624 : aux_sym_5586.AuxStruct149 := ⟨h_step_19068, aux_sym_5586.aux_lem_12348 h_step_19068⟩
  have h_step_20451 : aux_sym_5586.AuxStruct219 := ⟨h_step_1624, aux_sym_5586.aux_lem_31103 h_step_1624⟩
  have h_step_47305 : aux_sym_5586.AuxStruct42 := ⟨h_step_20451, aux_sym_5586.aux_lem_21754 h_step_20451⟩
  have h_step_38433 : aux_sym_5586.AuxStruct165 := ⟨h_step_47305, aux_sym_5586.aux_lem_23958 h_step_47305⟩
  have h0 : AuxNs4949.AuxStruct162 := ⟨h_step_38433⟩
  have h1 : AuxNs4949.AuxStruct335 := ⟨h0, AuxNs4949.aux_lem_14672 h0⟩
  have h2 : AuxNs4949.AuxStruct236 := ⟨h1, AuxNs4949.aux_lem_16237 h1⟩
  have h3 : AuxNs4949.AuxStruct178 := ⟨h2, AuxNs4949.aux_lem_1033 h2⟩
  have h4 : AuxNs4949.AuxStruct80 := ⟨h3, AuxNs4949.aux_lem_8827 h3⟩
  have h5 : AuxNs4949.AuxStruct85 := ⟨h4, AuxNs4949.aux_lem_10953 h4⟩
  have aux_sym_10106 : AuxNs4949.AuxStruct201 := ⟨h5, AuxNs4949.aux_lem_18789 h5⟩
  have h7 : AuxNs4949.AuxStruct48 := ⟨aux_sym_10106, AuxNs4949.aux_lem_21794 aux_sym_10106⟩
  have h_step_21241 : AuxNs4949.AuxStruct34 := ⟨h7, AuxNs4949.aux_lem_21618 h7⟩
  have h_step_256 : AuxNs4949.AuxStruct303 := ⟨h_step_21241, AuxNs4949.aux_lem_24283 h_step_21241⟩
  have h_step_42554 : AuxNs4949.AuxStruct115 := ⟨h_step_256, AuxNs4949.aux_lem_21658 h_step_256⟩
  have h_step_11541 : AuxNs4949.AuxStruct69 := ⟨h_step_42554, AuxNs4949.aux_lem_24369 h_step_42554⟩
  have h12 : AuxNs4949.AuxStruct296 := ⟨h_step_11541, AuxNs4949.aux_lem_25713 h_step_11541⟩
  have h13 : AuxNs4949.AuxStruct199 := ⟨h12, AuxNs4949.aux_lem_22398 h12⟩
  have h_step_24143 : AuxNs4949.AuxStruct62 := ⟨h13, AuxNs4949.aux_lem_15569 h13⟩
  have h_step_8262 : AuxNs4949.AuxStruct188 := ⟨h_step_24143, AuxNs4949.aux_lem_11717 h_step_24143⟩
  have h_step_17156 : AuxNs4949.AuxStruct290 := ⟨h_step_8262, AuxNs4949.aux_lem_21174 h_step_8262⟩
  have h_step_16774 : AuxNs4949.AuxStruct84 := ⟨h_step_17156, AuxNs4949.aux_lem_16832 h_step_17156⟩
  have h_step_36220 : AuxNs4949.AuxStruct181 := ⟨h_step_16774, AuxNs4949.aux_lem_9043 h_step_16774⟩
  have h_step_9170 : AuxNs4949.AuxStruct257 := ⟨h_step_36220, AuxNs4949.aux_lem_31919 h_step_36220⟩
  have h_step_41701 : AuxNs4949.AuxStruct133 := ⟨h_step_9170, AuxNs4949.aux_lem_22871 h_step_9170⟩
  have h21 : AuxNs4949.AuxStruct124 := ⟨h_step_41701, AuxNs4949.aux_lem_20160 h_step_41701⟩
  have h_step_11716 : AuxNs4949.AuxStruct98 := ⟨h21, AuxNs4949.aux_lem_18121 h21⟩
  have h23 : AuxNs4949.AuxStruct166 := ⟨h_step_11716, AuxNs4949.aux_lem_13766 h_step_11716⟩
  have h_step_43846 : AuxNs4949.AuxStruct95 := ⟨h23, AuxNs4949.aux_lem_9433 h23⟩
  have h_step_24191 : AuxNs4949.AuxStruct321 := ⟨h_step_43846, AuxNs4949.aux_lem_12348 h_step_43846⟩
  have h_step_27729 : AuxNs4949.AuxStruct198 := ⟨h_step_24191, AuxNs4949.aux_lem_33217 h_step_24191⟩
  have h_step_19903 : AuxNs4949.AuxStruct237 := ⟨h_step_27729, AuxNs4949.aux_lem_13635 h_step_27729⟩
  have h_step_45654 : AuxNs4949.AuxStruct116 := ⟨h_step_19903, AuxNs4949.aux_lem_3808 h_step_19903⟩
  have h_step_47760 : AuxNs4949.AuxStruct200 := ⟨h_step_45654, AuxNs4949.aux_lem_2435 h_step_45654⟩
  have h_step_38790 : AuxNs4949.AuxStruct233 := ⟨h_step_47760, AuxNs4949.aux_lem_19190 h_step_47760⟩
  have h31 : AuxNs4949.AuxStruct267 := ⟨h_step_38790, AuxNs4949.aux_lem_5772 h_step_38790⟩
  have h32 : AuxNs4949.AuxStruct140 := ⟨h31, AuxNs4949.aux_lem_17010 h31⟩
  have h_step_32283 : AuxNs4949.AuxStruct88 := ⟨h32, AuxNs4949.aux_lem_5380 h32⟩
  have aux_sym_4030 : AuxNs4949.AuxStruct272 := ⟨h_step_32283, AuxNs4949.aux_lem_4911 h_step_32283⟩
  have h_step_18467 : AuxNs4949.AuxStruct165 := ⟨aux_sym_4030, AuxNs4949.aux_lem_9410 aux_sym_4030⟩
  AuxNs4949.aux_lem_5131 h_step_18467

end aux_sym_5167.AuxNs99
