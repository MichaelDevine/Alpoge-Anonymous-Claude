import Proofs.IntermediateField.IntermediateFieldDerivationMatrixEq11
import Proofs.IntermediateField.IntermediateFieldMatrixDet9
import Proofs.Valuation.ValuationSubmoduleLinearMap2
import Proofs.IntermediateField.IntermediateFieldValuationAlgHomLe
import Proofs.Valuation.ValuationSubmoduleAlgHomNeZero
import Proofs.IntermediateField.IntermediateFieldValuationMatrixLe
import Proofs.IntermediateField.IntermediateFieldValuationMatrix22
import Proofs.IntermediateField.IntermediateFieldValuationMatrixEq9
import Proofs.IntermediateField.IntermediateFieldValuationDerivationNe2
import Proofs.Measure.MeasureIntermediateFieldFinrankMem
import Proofs.IntermediateField.IntermediateFieldMatrixDetEqZero
import Proofs.IntermediateField.IntermediateFieldDerivationRingHomNe
import Proofs.IntermediateField.IntermediateFieldMatrixLinearMap3
import Proofs.Submodule.FinrankSubmoduleLinIndepLe2
import Proofs.Valuation.ValuationMatrixFinrankEq
import Proofs.IntermediateField.IntermediateFieldValuationMatrix15
import Proofs.Valuation.ValuationAlgHomNnrealLe
import Proofs.IntermediateField.IntermediateFieldMatrixNnreal4
import Proofs.IntermediateField.IntermediateFieldValuationMatrix5
import Proofs.IntermediateField.IntermediateFieldMatrixNnrealNeZero
import Proofs.Valuation.ValuationSubmoduleNnrealEq
import Proofs.Valuation.ValuationMatrixSubmodule
import Proofs.IntermediateField.IntermediateFieldValuationMatrixEqZero3
import Proofs.IntermediateField.IntermediateFieldValuationDerivationEq31
import Proofs.IntermediateField.IntermediateFieldValuationMatrix13
import Proofs.IntermediateField.IntermediateFieldValuationDerivationEq27
import Proofs.Valuation.ValuationMatrixDetEq12
import Proofs.IntermediateField.IntermediateFieldValuationDerivationNeZero5
import Proofs.Derivation.DerivationLinearMapRingHomEq2
import Proofs.IntermediateField.IntermediateFieldDerivationKaehler11
import Proofs.Valuation.ValuationSubmoduleLinearMapEqZero
import Proofs.IntermediateField.IntermediateFieldValuationMatrix12
import Proofs.IntermediateField.IntermediateFieldMatrixSubmodule6
import Proofs.IntermediateField.IntermediateFieldValuationMatrixIff3
import Proofs.IntermediateField.IntermediateFieldValuationMatrixEq10
import Proofs.IntermediateField.IntermediateFieldValuationMatrixEq4
import Proofs.Derivation.DerivationMatrixFinrank2
import Proofs.Derivation.DerivationMatrixDetEqZero3
import Proofs.IntermediateField.IntermediateFieldSubmoduleRingHom3
import Proofs.IntermediateField.IntermediateFieldValuationDerivationIff2
import Proofs.Submodule.SubmoduleLocalRingAlgHomEq2
import Proofs.IntermediateField.IntermediateFieldMatrixSubmoduleEqZero
import Proofs.Matrix.MatrixFinrankSubmodule13
import Proofs.Valuation.ValuationMatrixDet3
import Proofs.IntermediateField.IntermediateFieldMatrixNnrealLe
import Proofs.IntermediateField.IntermediateFieldDerivationKaehlerMem4
import Proofs.IntermediateField.IntermediateFieldMatrixFinrank4
import Proofs.IntermediateField.IntermediateFieldValuationMatrixEqZero2
import Proofs.IntermediateField.IntermediateFieldValuationDerivationDefs3

namespace aux_sym_5167.AuxNs6225.AuxNs18

theorem aux_sym_6542 (k : AuxStruct41) (aux_sym_3262 : AuxStruct222) (aux_sym_8367 : AuxNs3358.intermediateFieldLinIndepAlgHomDef) : aux_sym_4585.AuxStruct3 :=
  have aux_sym_9805 := aux_sym_4756 k
  have aux_sym_8248 := aux_sym_411 k aux_sym_3262
  have keep := aux_sym_6585 k aux_sym_3262
  have can := aux_sym_9524 k aux_sym_3262
  have aux_sym_6598 := aux_sym_4004 k
  have aux_sym_3640 := aux_sym_8379 k aux_sym_3262 aux_sym_6598
  have aux_sym_10069 := aux_sym_3733 k aux_sym_3262 can (aux_sym_2688 k aux_sym_3262) aux_sym_6598 aux_sym_3640
  { k := k, aux_sym_3262 := aux_sym_3262, gen := aux_sym_8789, fld_1508 := aux_sym_2088 k, fld_1622 := aux_sym_7510 k, aux_sym_7170 := aux_sym_633 k
    flags := aux_sym_2969 k (aux_sym_9651 k (aux_sym_633 k)) (aux_sym_4164 k) (aux_sym_7780 k aux_sym_3262 aux_sym_9805), aux_sym_9805 := aux_sym_9805
    aux_sym_2811 := aux_sym_5192 k aux_sym_3262, fld_899 := aux_sym_10881 k aux_sym_3262 aux_sym_8789
    thin := aux_sym_6911 k aux_sym_3262 aux_sym_8789 (aux_sym_2484 aux_sym_8367 aux_sym_4557 aux_sym_6044), flag := aux_sym_9168 k aux_sym_3262 aux_sym_8789
    fld_57 := aux_sym_9812 k aux_sym_3262 aux_sym_8789, twist := aux_sym_8248, fld_49 := can, mean := aux_sym_7199 k aux_sym_3262
    adapted := aux_sym_666 k aux_sym_3262 (aux_sym_7199 k aux_sym_3262), frames := aux_sym_5483 k aux_sym_3262 (aux_sym_7199 k aux_sym_3262) (aux_sym_1731 k aux_sym_3262)
    fld_65 := aux_sym_2981 k aux_sym_3262 (aux_sym_1566 k aux_sym_3262 aux_sym_8248) keep, span := aux_sym_7696 k aux_sym_3262 keep, ideal := aux_sym_5738 k aux_sym_3262
    aux_sym_8134 := aux_sym_4683 k aux_sym_3262 aux_sym_8248 (aux_sym_7696 k aux_sym_3262 keep) (aux_sym_5738 k aux_sym_3262) (aux_sym_6800 k aux_sym_3262), fld_2254 := aux_sym_5759 k aux_sym_3262 can
    zeros := aux_sym_4496 k aux_sym_3262, fld_1500 := aux_sym_10346 k, aux_sym_4392 := aux_sym_3245 k aux_sym_3262, closure := aux_sym_2170 k
    aux_sym_10310 := aux_sym_7204 k, fld_2749 := aux_sym_8640 k, bounded := aux_sym_8487 k aux_sym_3262 aux_sym_6598
    fld_815 := aux_sym_6706 k aux_sym_3262 aux_sym_6598, glue := aux_sym_895 k, aux_sym_3743 := aux_sym_2688 k aux_sym_3262, aux_sym_3110 := aux_sym_10630, aux_sym_6598 := aux_sym_6598
    fld_112 := aux_sym_3640, fld_886 := aux_sym_10069, vert := aux_sym_2236 k (aux_sym_2170 k) aux_sym_6598 (aux_sym_4069 k aux_sym_10630 aux_sym_6598 (aux_sym_5689 k aux_sym_3262 aux_sym_6598)) aux_sym_3640 aux_sym_10069 }

end aux_sym_5167.AuxNs6225.AuxNs18
