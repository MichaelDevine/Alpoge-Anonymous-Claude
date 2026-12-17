import Proofs.General.AuxLemmas857
import Proofs.Finset.SubgroupFinsetListEq4
import Proofs.General.AuxEqLemmas16
import Proofs.Finset.FinsetListOptionEq
import Proofs.Finset.SubgroupFinsetList2
import Proofs.General.List2
import Proofs.Topology.SubgroupEventuallyFilterEqZero
import Proofs.Topology.SubgroupFilterFinsetEqZero
import Proofs.Finset.SubgroupFinsetCardEq4
import Proofs.Finset.SubgroupFinsetCardEq5
import Proofs.Topology.SubgroupFilterList
import Proofs.Finset.SubgroupFinsetCardEq2
import Proofs.General.Subgroup2
import Proofs.Finset.FinsetCardSumLt
import Proofs.Finset.FinsetListOptionEq2
import Proofs.Finset.FinsetSumEq5
import Proofs.Finset.SubgroupFinsetListEq3
import Proofs.General.SubgroupList
import Proofs.ZMod.SubgroupZmodFinset
import Proofs.Finset.SubgroupFinsetCardEq
import Proofs.Finset.SubgroupFinsetListEq
import Proofs.Finset.SubgroupFinsetEq3
import Proofs.Topology.SubgroupEventuallyFilterEqZero2
import Proofs.Topology.SubgroupFilterCardEq2

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs3501
open AuxNs102

theorem aux_sym_7389 : AuxNs5867 where
  erase := aux_lem_17831
  aux_sym_7064 := aux_lem_28094
  aux_sym_8153 := aux_lem_3900
  aux_sym_9693 := aux_lem_6090
  aux_sym_7461 := aux_lem_27105
  aux_sym_10770 := aux_lem_4096
  aux_sym_6254 := aux_lem_27130
  aux_sym_5821 := aux_lem_12627
  aux_sym_2218 := aux_lem_20627
  aux_sym_10949 := aux_lem_33214

theorem aux_sym_4681 : aux_sym_8238 := by
  have o := Order.aux_sym_7389
  have normalForm := o.normalForm
  have branch := o.branch normalForm
  have aux_sym_10608 := o.aux_sym_10608 normalForm branch (o.aux_sym_9499 normalForm branch)
  have aux_sym_4112 := o.aux_sym_4112 normalForm branch
  have aux_sym_1356 := o.aux_sym_1356
  have aux_sym_7177 := AuxNs102.aux_lem_29081 normalForm
  have aux_sym_10428 := AuxNs102.aux_lem_21302 aux_sym_7177
  have aux_sym_5958 := AuxNs102.aux_lem_17528 normalForm branch aux_sym_4112 aux_sym_7177
  have aux_sym_9046 := AuxNs102.aux_lem_21863 normalForm branch aux_sym_1356 aux_sym_7177 aux_sym_5958
  have least := AuxNs102.aux_lem_2431 normalForm branch aux_sym_7177
  have chain := AuxNs102.AuxNs1343 normalForm branch aux_sym_10608 aux_sym_7177 least
  have aux_sym_5806 := AuxNs102.aux_lem_11637 aux_sym_10608 aux_sym_7177 chain
  have aux_sym_2182 := AuxNs102.aux_lem_24533 normalForm branch aux_sym_7177 least
  have aux_sym_2881 := AuxNs102.aux_lem_3688 normalForm branch aux_sym_10608 aux_sym_7177 chain
  have aux_sym_4481 := AuxNs102.aux_lem_15325 normalForm aux_sym_7177 aux_sym_10428
  exact ⟨normalForm, branch, aux_sym_10608, o.aux_sym_9706 o.aux_sym_10351, aux_sym_1356, o.aux_sym_4349, aux_sym_7177, aux_sym_10428,
    aux_sym_9046, chain, aux_sym_5806, aux_sym_2182, aux_sym_2881, aux_sym_4481⟩

theorem aux_sym_8724 : AuxStruct191 := aux_sym_7389.top aux_sym_4681

theorem aux_sym_3050 : AuxStruct327 where
  aux_sym_7360 := aux_sym_4681.aux_sym_7177
  carry := aux_sym_4681.aux_sym_10428
  lift d V _ _ ε π φ ε' h hd hf := aux_sym_8724.aux_sym_5821 d V ε π φ ε' h hf fun i hi => absurd hi (hd i)
  aux_sym_6439 := aux_lem_30739 aux_sym_4681.normalForm aux_sym_4681.branch aux_sym_4681.aux_sym_7177 aux_sym_4681.chain aux_sym_4681.aux_sym_2182
  flat := aux_lem_13363 aux_sym_4681.aux_sym_7177 aux_sym_4681.aux_sym_10428 aux_sym_4681.chain
  fix := aux_lem_16852 aux_sym_4681.normalForm aux_sym_4681.branch aux_sym_4681.aux_sym_7177 aux_sym_4681.chain aux_sym_4681.aux_sym_2182
  twist d V _ _ ε m col φ l _ := aux_sym_8724.aux_sym_6254 d V ε m col φ l
  group d V _ _ ε v h := aux_sym_8724.aux_sym_10949 d V ε v h.2

end aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs3501
