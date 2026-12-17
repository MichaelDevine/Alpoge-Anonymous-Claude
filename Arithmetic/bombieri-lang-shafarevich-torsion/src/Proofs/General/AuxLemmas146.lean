import Proofs.General.AuxLemmas229
import Proofs.IntermediateField.IntermediateFieldMatrixLinearMapIff
import Proofs.IntermediateField.IntermediateFieldValuationMvpoly20
import Proofs.Valuation.ValuationAlgHomSubfield
import Proofs.Valuation.ValuationAlgHomEnnrealLe
import Proofs.Valuation.ValuationKaehlerMatrixEq
import Proofs.NumberField.NumberFieldFinrankSubmoduleLe
import Proofs.NumberField.NumberFieldSubmoduleRingHom2
import Proofs.IntermediateField.IntermediateFieldPolyLinIndep2
import Proofs.IntermediateField.IntermediateFieldValuationPolyLe2
import Proofs.Scheme.SchemeNumberFieldIdealEq
import Proofs.Valuation.ValuationFinrankLinIndep
import Proofs.IntermediateField.IntermediateFieldValuationMvpolyEq7
import Proofs.IntermediateField.IntermediateFieldValuationDerivation6
import Proofs.IntermediateField.IntermediateFieldValuationMvpoly16
import Proofs.IntermediateField.IntermediateFieldValuationMvpoly13
import Proofs.IntermediateField.IntermediateFieldValuationMvpolyLe
import Proofs.IntermediateField.IntermediateFieldValuationMvpoly4
import Proofs.Valuation.ValuationAlgHomSubringLt
import Proofs.NumberField.NumberFieldIdealAlgHom
import Proofs.NumberField.NumberFieldMatrixSubmoduleIff
import Proofs.IntermediateField.IntermediateFieldLinIndepLinearMapEq
import Proofs.Valuation.ValuationAlgHomSubring
import Proofs.IntermediateField.IntermediateFieldValuationMvpolyIff7
import Proofs.Valuation.ValuationAlgHomNorm
import Proofs.IntermediateField.IntermediateFieldValuationRingHomMem
import Proofs.NumberField.NumberFieldValuationLocalization
import Proofs.IntermediateField.IntermediateFieldValuationDerivationMem3
import Proofs.Valuation.ValuationEnnrealNnrealLe2
import Proofs.General.EnnrealNnreal
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuationEq2
import Proofs.Scheme.SchemeSheafNumberFieldEq
import Proofs.NumberField.NumberFieldValuationRingHom2
import Proofs.Scheme.SchemeRingHomAlgHom
import Proofs.LinearMap.LinearMapRingHomAlgHomEq
import Proofs.IntermediateField.IntermediateFieldMvpolyLocalizationIff
import Proofs.IntermediateField.IntermediateFieldValuationMvpolyEq10
import Proofs.Valuation.ValuationRingHomAlgHom3
import Proofs.IntermediateField.IntermediateFieldMatrixLinearMap
import Proofs.Matrix.MatrixComplexNnreal
import Proofs.IntermediateField.IntermediateFieldNumberFieldSubmodule
import Proofs.IntermediateField.IntermediateFieldLinIndepLinearMapIff
import Proofs.IntermediateField.IntermediateFieldMvpolyLinIndepIff
import Proofs.Valuation.ValuationMvpolyLocalRingEq2
import Proofs.IntermediateField.IntermediateFieldValuationPolyLe5

namespace aux_sym_5167.AuxNs2305.AuxNs1936
open aux_sym_5167.aux_sym_6953 aux_sym_5167.aux_sym_6953.AuxNs4104 aux_sym_5167.AuxNs2305.AuxNs3063

theorem aux_lem_53 : AuxStruct299 :=
  ⟨AuxNs3063.aux_sym_2426, AuxNs3063.aux_sym_7109, AuxNs3063.aux_sym_10189, AuxNs3063.aux_sym_7665,
    AuxNs3063.aux_sym_4247, AuxNs3063.aux_sym_7485, AuxNs3063.aux_sym_2341, AuxNs3063.aux_sym_589,
    AuxNs3063.aux_sym_933, AuxNs3063.aux_sym_5541, AuxNs3063.aux_sym_3934, AuxNs3063.aux_sym_7289,
    AuxNs3063.aux_sym_7867, AuxNs3063.aux_sym_2018, AuxNs3063.aux_sym_8205, AuxNs3063.aux_decl_193,
    AuxNs3063.aux_sym_8176, AuxNs3063.aux_sym_8199, AuxNs3063.lift, AuxNs3063.aux_sym_1146,
    AuxNs3063.aux_sym_10620, AuxNs3063.aux_sym_2226, AuxNs3063.aux_sym_6584, AuxNs3063.aux_sym_10102,
    AuxNs3063.aux_sym_3497, AuxNs3063.aux_sym_2592, AuxNs3063.aux_sym_5857, AuxNs3063.aux_sym_8861,
    AuxNs3063.aux_sym_9661, AuxNs3063.aux_sym_7828, AuxNs3063.aux_lem_513, AuxNs3063.aux_sym_982,
    AuxNs3063.aux_sym_6498, AuxNs3063.aux_sym_10495, AuxNs3063.aux_sym_1659, AuxNs3063.aux_sym_4515,
    AuxNs3063.aux_sym_512, AuxNs3063.aux_sym_3304, AuxNs3063.aux_sym_9273, AuxNs3063.aux_sym_6226,
    AuxNs3063.aux_sym_2438, AuxNs3063.aux_sym_9887, AuxNs3063.aux_sym_409, AuxNs3063.aux_sym_839,
    AuxNs3063.aux_sym_8939, AuxNs3063.aux_sym_2960, AuxNs3063.aux_sym_5797, AuxNs3063.aux_lem_461,
    AuxNs3063.aux_sym_2119, AuxNs3063.aux_sym_9954, AuxNs3063.aux_sym_3961, AuxNs3063.aux_sym_5072,
    AuxNs3063.aux_sym_7397, AuxNs3063.aux_sym_7162, AuxNs3063.aux_sym_2805, AuxNs3063.aux_sym_9177,
    AuxNs3063.aux_sym_7467, AuxNs3063.aux_sym_5472, AuxNs3063.aux_sym_7977, AuxNs3063.aux_sym_6993,
    AuxNs3063.aux_sym_3564, AuxNs3063.aux_sym_4608, AuxNs3063.aux_sym_3281, AuxNs3063.aux_sym_5570,
    AuxNs3063.aux_sym_6282, AuxNs3063.aux_sym_9097, AuxNs3063.aux_sym_10477, AuxNs3063.aux_sym_4133,
    AuxNs3063.aux_sym_3355, AuxNs3063.aux_sym_8637, AuxNs3063.aux_sym_3599, AuxNs3063.small⟩

theorem aux_sym_6231 : AuxNs4104.AuxNs4365 :=
  aux_lem_30229 aux_lem_53
theorem aux_sym_8998 : AuxNs4104.AuxNs4295 :=
  aux_lem_19119 aux_lem_53 aux_sym_6231
theorem aux_lem_27944 : AuxNs4104.AuxNs6152 :=
  aux_lem_33453 aux_lem_53 aux_sym_6231
theorem aux_lem_12196 : AuxNs4104.auxDef_4719 :=
  aux_lem_16214 aux_lem_53 aux_sym_6231
theorem aux_lem_19475 : AuxNs4104.AuxNs1545 :=
  aux_lem_15219 aux_lem_53
theorem aux_decl_948 : AuxNs4104.FreeRing :=
  aux_lem_8012 aux_lem_53 aux_lem_19475 aux_lem_12196
theorem aux_lem_5098 : AuxNs4104.auxDef_5916 :=
  aux_lem_4228 aux_lem_53 aux_decl_948
theorem aux_sym_9361 : AuxNs4104.auxDef_6737 :=
  aux_lem_1660 aux_lem_53 aux_lem_19475
theorem aux_sym_8918 : AuxNs4104.AuxNs792 :=
  aux_lem_11057 aux_lem_53 aux_lem_19475 aux_sym_9361
theorem aux_sym_3749 : AuxNs4104.AuxNs6310 :=
  aux_lem_8067 aux_lem_53 aux_sym_8998 aux_lem_27944 aux_lem_12196 aux_decl_948 aux_lem_5098 aux_sym_8918
theorem aux_decl_183 : AuxNs4104.auxDef_82 :=
  aux_lem_7554 aux_lem_53 aux_sym_6231 aux_sym_8998
theorem aux_decl_276 : AuxNs4104.AuxNs373 :=
  aux_lem_8831 aux_lem_53
theorem aux_sym_2534 : AuxNs4104.AuxNs324 :=
  aux_sym_3694 aux_lem_53 aux_sym_8998 aux_lem_12196 aux_lem_5098 aux_decl_183 aux_decl_276
theorem aux_sym_2087 : AuxNs4104.aux_decl_999 :=
  aux_lem_29012 aux_lem_53
theorem aux_lem_29444 : AuxNs4104.continuousDef_11 :=
  aux_lem_25336 aux_lem_53
theorem aux_lem_32675 : AuxNs4104.AuxNs1019 :=
  aux_lem_15539 aux_lem_53
theorem aux_lem_16546 : AuxNs4104.AuxNs5202 :=
  aux_lem_31042 aux_lem_53 aux_sym_2087 aux_lem_29444 aux_lem_32675
theorem aux_sym_7636 : AuxNs4104.algHomDef_23 :=
  aux_lem_5394 aux_lem_53 aux_lem_27944
theorem aux_lem_22269 : AuxNs4104.AuxNs4065 :=
  aux_lem_13058 aux_lem_53 aux_lem_27944 aux_lem_12196 aux_decl_948
theorem aux_sym_4519 : AuxNs4104.AuxNs972 :=
  aux_lem_21084 aux_lem_53 aux_sym_8998 aux_sym_9361 aux_lem_12196 aux_decl_948 aux_lem_5098 aux_sym_7636 aux_lem_22269 aux_decl_183
theorem aux_lem_27039 : AuxNs4104.AuxNs6364 :=
  aux_lem_9999 aux_lem_53
theorem aux_lem_3091 : AuxNs4104.algHomDef_68 :=
  aux_lem_25684 aux_lem_53 aux_lem_27039 aux_sym_8998
theorem aux_sym_6201 : AuxNs4104.numberFieldRingHomAlgHomDef_15 :=
  aux_lem_22361 aux_lem_53 aux_sym_8998 aux_sym_2087 aux_lem_3091
theorem aux_lem_2533 : AuxNs4104.AuxNs747 :=
  aux_lem_7172 aux_lem_53
theorem aux_lem_30671 : AuxNs4104.AuxNs1549 :=
  aux_lem_19966 aux_lem_53 aux_lem_19475 aux_lem_27944 aux_lem_12196 aux_decl_948
theorem aux_decl_317 : AuxNs4104.AuxNs132 :=
  aux_lem_14161 aux_lem_53 aux_lem_30671
theorem aux_lem_4756 : AuxNs4104.AuxNs4311 :=
  aux_lem_26446 aux_lem_53 aux_lem_2533
theorem aux_decl_492 : AuxNs4104.AuxNs6421 :=
  aux_lem_33445 aux_lem_53
theorem aux_lem_24639 : AuxNs4104.valuationAlgHomNnrealDef_23 :=
  aux_lem_26453 aux_lem_53
theorem aux_lem_21466 : AuxNs4104.valuationAlgHomSubalgebraDef :=
  aux_lem_27044 aux_lem_53 aux_decl_492 aux_lem_24639
theorem aux_lem_547 : AuxNs4104.AuxNs384 :=
  aux_lem_2454 aux_lem_53 aux_sym_2087
theorem aux_lem_4446 : AuxNs4104.ringHomDef_132 :=
  aux_lem_6621 aux_lem_53 aux_sym_8998 aux_sym_2087 aux_sym_6231
theorem aux_sym_1397 : AuxNs4104.AuxNs440 :=
  aux_lem_17882 aux_lem_53 aux_sym_8998 aux_decl_183
theorem aux_lem_11809 : AuxNs4104.aux_decl_398 :=
  aux_lem_20506 aux_lem_53 aux_lem_547 aux_sym_6201 aux_lem_4446 aux_sym_1397 ⟨_, _, aux_sym_11008⟩
theorem aux_lem_17728 : AuxNs4104.auxDef_11312 :=
  aux_lem_5431 aux_lem_53
theorem aux_sym_6812 : AuxNs4104.AuxNs354 :=
  aux_lem_24260 aux_lem_53
theorem aux_decl_718 : AuxNs4104.algHomSubfieldFinsetDef :=
  aux_lem_13303 aux_lem_53 aux_lem_2533 aux_sym_6812
theorem aux_lem_27539 : AuxNs4104.valuationNnrealDef_18 :=
  aux_lem_5174 aux_lem_53 aux_sym_8998 aux_decl_183 aux_decl_317 aux_lem_2533 aux_decl_718 aux_lem_4756
theorem aux_decl_283 : AuxNs4104.auxDef_50 :=
  aux_lem_9625 aux_lem_53 aux_sym_8998 aux_sym_9361 aux_lem_12196 aux_decl_948 aux_sym_7636 aux_decl_317 aux_decl_183 aux_lem_27539 aux_sym_3749 aux_sym_4519
    aux_sym_2534
theorem aux_lem_24508 : AuxNs4104.ringHomAlgHomCoeffDef_2 :=
  aux_lem_33450 aux_lem_53 aux_lem_16546 aux_lem_21466 aux_lem_11809 aux_lem_17728 aux_decl_283
theorem aux_sym_10266 : AuxNs4104.AuxNs4218 :=
  aux_lem_2251 aux_lem_53 aux_lem_17728
theorem aux_sym_4346 : AuxNs4104.AuxNs5103 :=
  aux_lem_3812 aux_lem_53
theorem aux_lem_32628 : AuxNs4104.numberFieldDef_193 :=
  aux_lem_4949 aux_lem_53

theorem aux_lem_6601 : intermediateFieldNumberFieldDef_5 := aux_sym_4161 aux_lem_53 aux_lem_24508 aux_sym_10266 aux_sym_4346 aux_lem_32628

theorem aux_decl_510 : auxDef_9096 fun g n d => ack 28 (g + n + d + 5) := fun n K _ A S hS m hm 𝒩 h =>
  (aux_lem_6601 K A m 𝒩 hm h _).2 (aux_lem_21726 n K A S hS m hm)

end aux_sym_5167.AuxNs2305.AuxNs1936
