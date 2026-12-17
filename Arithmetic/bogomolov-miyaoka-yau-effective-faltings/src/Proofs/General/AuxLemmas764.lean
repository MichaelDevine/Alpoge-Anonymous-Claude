import Proofs.General.AuxLemmas703
import Proofs.General.AuxLemmas722
import Proofs.General.AuxLemmas808
import Proofs.General.AuxLemmas759
import Proofs.MvPolynomial.MvpolySubmoduleLinearMapLe4
import Proofs.IntermediateField.IntermediateFieldValuationMvpoly53
import Proofs.IntermediateField.IntermediateFieldValuationSubmodule4
import Proofs.IntermediateField.IntermediateFieldLocalizationSubalgebra
import Proofs.Valuation.ValuationMatrixFinset
import Proofs.Topology.ComplexFilterContinuous2
import Proofs.Measure.MeasureSubmoduleComplex3
import Proofs.Measure.MeasureIntegralMvpoly8
import Proofs.Norm.ComplexNormExpNeZero2
import Proofs.Measure.MeasureIntegralComplex13
import Proofs.Measure.MeasureIntegralNormEq
import Proofs.Derivation.DerivationAlgHomSubalgebraMem
import Proofs.Calculus.AlgHomSubalgebraComplexEq
import Proofs.Submodule.SubmoduleSubalgebraComplex
import Proofs.Valuation.ValuationMvpolyAlgHomEq5
import Proofs.IntermediateField.IntermediateFieldValuationFinrankNonempty
import Proofs.IntermediateField.IntermediateFieldValuationRingHomIff
import Proofs.IntermediateField.IntermediateFieldValuationPolyEq4
import Proofs.Valuation.ValuationMvpolyFinsetIff
import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq27
import Proofs.Polynomial.PolyIdealRingHomEq2
import Proofs.Valuation.ValuationMvpolyRingHomEq
import Proofs.Galois.GaloisValuationMvpoly

namespace aux_sym_5167.aux_sym_7962.Cone
open aux_sym_279

theorem aux_lem_293 : AuxStruct184 :=
  have h := aux_sym_4310
  have aux_sym_1508 := aux_lem_1674
  have common := aux_lem_12407 aux_sym_8186
  have aux_sym_10485 := aux_lem_31369 h.aux_sym_4316 aux_lem_1690
  have proj := aux_lem_29434 aux_sym_8186 common
  have levels := AuxNs896.aux_lem_220 aux_sym_8186
  ⟨aux_sym_8186, aux_sym_8431, h.aux_sym_5960, h.aux_sym_3263, aux_sym_1508, aux_lem_14925, AuxNs2499 aux_lem_14925, aux_lem_22780,
    aux_lem_1858, AuxNs3309 aux_sym_1508 aux_lem_14925 aux_lem_1858, AuxNs646,
    aux_lem_16223 aux_sym_8186 h.cover aux_lem_1690 aux_sym_10485 (aux_lem_25889 aux_lem_1690 aux_sym_10485)
      (aux_lem_21787 h.bounded aux_lem_1690) (aux_lem_1630 h.aux_sym_1741 h.aux_sym_7218 aux_lem_1690),
    proj, aux_lem_17163 aux_lem_12213 common aux_lem_1172
      (aux_lem_9207 (aux_lem_29119 aux_sym_1508) aux_lem_1172) aux_lem_1072 aux_lem_14516 proj,
    aux_lem_33109, common,
    aux_lem_15966 aux_sym_8186 (aux_lem_24427 aux_sym_8186.aux_sym_6007.aux_sym_4241 aux_sym_8186.aux_sym_4003 aux_lem_12213),
    aux_lem_27643 aux_sym_8186 common, aux_lem_32511, aux_lem_12810 aux_sym_8186, levels.level, levels.bound,
    levels.fld_2996, levels.aux_sym_9253, levels.aux_sym_889,
    Core.aux_sym_7389.top aux_sym_8186 aux_sym_9519 aux_sym_8431 Core.aux_sym_5141 levels.level levels.aux_sym_8474⟩

theorem aux_lem_6734 : intermediateFieldDerivationAlgHomDef_9 :=
  of_sum_lem_16 aux_lem_28794 aux_lem_20418 aux_lem_32362 aux_lem_27780 aux_lem_20522
    aux_lem_27701 aux_lem_12120 aux_lem_30950 aux_lem_4381 aux_lem_16894
    aux_lem_19867 aux_lem_23302 aux_lem_2691 aux_lem_13369 aux_lem_14653 aux_lem_293

theorem aux_lem_33339 : auxDef_11920 := aux_lem_15828 aux_lem_6734

theorem aux_lem_19535 : AuxNs3968.algHomSubalgebraDef_2 :=
  aux_lem_16869 aux_lem_27282 aux_lem_12622 (aux_lem_31334 AuxNs3968.AuxNs204.aux_lem_10391) aux_lem_3453
    aux_lem_627

end aux_sym_5167.aux_sym_7962.Cone
