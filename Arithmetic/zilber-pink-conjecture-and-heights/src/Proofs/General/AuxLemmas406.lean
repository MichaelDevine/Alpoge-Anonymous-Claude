import Proofs.Topology.EventuallyFilterLog2
import Proofs.Topology.EventuallyLogNnreal
import Proofs.General.LogNnrealLe
import Proofs.Finset.FinsetMod7
import Proofs.Metric.PrimeDistNnrealLe
import Proofs.Metric.PrimeDistNnrealEq2
import Proofs.Metric.ZmodPrimeDist3
import Proofs.ZMod.ZmodPrimeLogLe
import Proofs.ZMod.ZmodPrimeNnreal6
import Proofs.Metric.ZmodPrimeDistEq5
import Proofs.Metric.ZmodDistNnrealLe
import Proofs.ZMod.ZmodPrimeNnreal12
import Proofs.ZMod.ZmodPrimeNnrealEq6
import Proofs.ZMod.ZmodPrimeNnreal16
import Proofs.ZMod.ZmodNnrealProd
import Proofs.ZMod.ZmodPrimeNnreal
import Proofs.Prime.PrimeNnrealSum
import Proofs.ZMod.ZmodPrimeNnrealEq3
import Proofs.Metric.ZmodPrimeDistLe5
import Proofs.ZMod.ZmodPrimeLogEq
import Proofs.Metric.ZmodPrimeDist11
import Proofs.Metric.ZmodPrimeDistLe2
import Proofs.Metric.ZmodPrimeDistLe4
import Proofs.ZMod.ZmodPrimeNnreal10
import Proofs.Finset.NnrealFinset
import Proofs.ZMod.AlgHomZmodNnreal
import Proofs.ZMod.ZmodExpNnreal
import Proofs.Metric.AlgHomZmodPrime
import Proofs.Metric.ZmodPrimeDistLe3
import Proofs.Metric.AlgHomZmodDistEq
import Proofs.Metric.ZmodPrimeDist
import Proofs.Matrix.MatrixDetDistLe
import Proofs.Matrix.MatrixDetZmodEq2
import Proofs.Metric.ZmodDistLogNe
import Proofs.Metric.ZmodPrimeDistLe
import Proofs.Topology.ZmodPrimeEventuallyLe
import Proofs.Metric.ZmodDistLogLe
import Proofs.Metric.ZmodPrimeDist10
import Proofs.Metric.PrimeDistNnrealEq

namespace aux_sym_5167.AuxNs105.aux_sym_57

open aux_sym_5167.E.AuxNs6906

theorem aux_lem_23984 : logDef_127 := by
  have h_step_40281 : primeFinsetDef_18 := aux_lem_30806
  have h_step_1208 : auxDef_7960 := aux_lem_7147
  have h_step_20964 : auxDef_11911 := aux_lem_6371
  have h_step_18817 : logDef_124 := aux_lem_10641
  have h_step_7580 : primeNnrealDef_6 := aux_lem_12777 aux_lem_8708
  have h_step_44879 : AuxNs4020 := aux_lem_5683 (aux_lem_2124 h_step_40281 aux_lem_28750 aux_lem_7234) aux_lem_12956
  have h_step_49494 : AuxNs2344 := aux_lem_9478 aux_lem_30387 h_step_20964 h_step_18817 h_step_44879
  have h_step_4496 : distFinsetDef_2 := aux_lem_16688 h_step_20964 h_step_18817 aux_lem_7343 h_step_49494
  have h_step_33721 : AuxNs6589 := aux_lem_22964 h_step_20964 h_step_18817 h_step_1208 (aux_lem_2871 h_step_1208)
  have h_step_49823 : auxDef_3008 := aux_lem_21534 h_step_20964 h_step_18817 h_step_4496 (aux_lem_15704 h_step_40281) aux_lem_9184 h_step_33721
    aux_lem_29093 aux_lem_17615 aux_lem_942
  have h_step_3432 : AuxNs4209 := aux_lem_15380 aux_lem_10543 h_step_7580 (aux_lem_22378 aux_lem_8708 h_step_7580) aux_lem_17963
  have h_step_25768 : auxDef_12816 := aux_lem_9615 h_step_20964 h_step_18817 (aux_lem_8936 h_step_20964 h_step_18817 h_step_1208 aux_lem_12726) h_step_33721
    aux_lem_9722 aux_lem_22963 aux_lem_27221 h_step_3432 aux_lem_22454 (aux_lem_21218 h_step_1208) aux_lem_9184 aux_lem_17615 aux_lem_11773
  have h_step_11312 : auxDef_9060 := aux_lem_13507 h_step_20964 h_step_18817 aux_lem_20450
  exact @aux_lem_19019 h_step_20964 h_step_49823 h_step_25768 h_step_11312

end aux_sym_5167.AuxNs105.aux_sym_57
