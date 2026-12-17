import Proofs.General.AuxLemmas1263
import Proofs.Matrix.MatrixZmodComplex4
import Proofs.Matrix.MatrixSubringZmod
import Proofs.General.AuxLemmas1034
import Proofs.PowerSeries.PowerSeriesSubringZmod5
import Proofs.Polynomial.PolyPowerSeriesRingHomLe
import Proofs.General.AuxLemmas1044
import Proofs.General.AuxLemmas1026
import Proofs.Matrix.MatrixSubgroupComplex7
import Proofs.Weierstrass.WeierstrassMatrixSubmodule
import Proofs.Polynomial.PolyZmodPrimeNeZero
import Proofs.General.AuxLemmas1274
import Proofs.General.AuxLemmas1266
import Proofs.Weierstrass.WeierstrassNumberFieldMatrix26
import Proofs.Matrix.MatrixZmodPrimeEq24
import Proofs.Matrix.MatrixZmodPrimeEq22
import Proofs.General.AuxLemmas1258
import Proofs.Matrix.MatrixZmodComplex6
import Proofs.General.AuxLemmas1281
import Proofs.General.AuxLemmas1278
import Proofs.General.AuxLemmas1280
import Proofs.NumberField.NumberFieldFinrankLog40
import Proofs.Weierstrass.WeierstrassMatrixAlgHom

namespace aux_sym_5167.AuxNs105.aux_sym_66

open AuxNs3019

theorem aux_lem_15146 (h_step_32179 : weierstrassMultisetDef_2) (h_step_23787 : weierstrassNumberFieldPrimeDef_20) (h_step_6052 : weierstrassNumberFieldZmodDef)
    (h_step_26427 : weierstrassComplexDef_6) (h_step_12460 : weierstrassDef_73) :
    weierstrassNumberFieldFinrankDef_31 ∧ weierstrassNumberFieldFinrankDef_40 ∧ weierstrassNumberFieldFinrankDef_12 :=
  aux_lem_18159 aux_lem_23397 aux_lem_31480 aux_lem_9523 aux_lem_24281
    aux_lem_10360 aux_lem_11112 aux_lem_12098 aux_lem_18219 aux_lem_9710
    aux_lem_13718 aux_lem_10299 aux_lem_25786 aux_lem_11944 aux_lem_21386
    aux_lem_13613 aux_lem_30896 aux_lem_15016 aux_lem_6854
    aux_lem_8241 aux_lem_20326 aux_lem_2961 h_step_32179 h_step_23787 h_step_6052 h_step_26427 h_step_12460

theorem aux_lem_23095 (h_step_32179 : weierstrassMultisetDef_2) (h_step_23787 : weierstrassNumberFieldPrimeDef_20) (h_step_6052 : weierstrassNumberFieldZmodDef)
    (h_step_26427 : weierstrassComplexDef_6) (h_step_12460 : weierstrassDef_73) : weierstrassNumberFieldFinrankDef_31 :=
  (aux_lem_15146 h_step_32179 h_step_23787 h_step_6052 h_step_26427 h_step_12460).1

theorem aux_lem_4499 (h_step_32179 : weierstrassMultisetDef_2) (h_step_23787 : weierstrassNumberFieldPrimeDef_20) (h_step_6052 : weierstrassNumberFieldZmodDef)
    (h_step_26427 : weierstrassComplexDef_6) (h_step_12460 : weierstrassDef_73) : weierstrassNumberFieldFinrankDef_40 :=
  (aux_lem_15146 h_step_32179 h_step_23787 h_step_6052 h_step_26427 h_step_12460).2.1

theorem aux_lem_2045 (h_step_32179 : weierstrassMultisetDef_2) (h_step_23787 : weierstrassNumberFieldPrimeDef_20) (h_step_6052 : weierstrassNumberFieldZmodDef)
    (h_step_26427 : weierstrassComplexDef_6) (h_step_12460 : weierstrassDef_73) : weierstrassNumberFieldFinrankDef_12 :=
  (aux_lem_15146 h_step_32179 h_step_23787 h_step_6052 h_step_26427 h_step_12460).2.2

theorem aux_lem_4368 (h_step_6052 : weierstrassNumberFieldZmodDef) : primeDef_190 :=
  aux_lem_32815 h_step_6052

end aux_sym_5167.AuxNs105.aux_sym_66
