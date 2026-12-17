import Proofs.Matrix.MatrixSubmoduleLinearMapIff10
import Proofs.Matrix.MatrixSubmoduleLinearMapMem12
import Proofs.Matrix.MatrixSubmoduleSubgroupIff

set_option autoImplicit false
namespace AuxNs1671.C
open aux_sym_6671

theorem aux_lem_2334 (a : AuxStruct182) (x : AuxStruct44) (y : AuxStruct119) (aux_sym_8424 : auxDef_6380) (l1 : finrankDef_40) (aux_sym_6643 : iUnionDef_5) (emb : auxDef_6233) (dom : AuxNs3028) (aut : auxDef_11238) (aux_sym_4706 : auxDef_8653) (grp : auxDef_14198)
    (aux_sym_1796 : auxDef_8021) (aux_sym_1389 : auxDef_11117) (mod : auxDef_4306) (alg : auxDef_11638) (aux_sym_7125 : auxDef_404) (aux_sym_10650 : auxDef_6593) (S : aux_sym_10109) (aux_sym_6453 : auxDef_1637 S) (zp : auxDef_11364) :
    finrankSubgroupComplexDef_2 ∧ auxDef_5437 ∧ subgroupComplexDef_14 :=
  have t := AuxStruct23.aux_sym_3807 a x.lv y.pd aux_sym_8424 l1 aux_sym_6643 emb dom aut aux_sym_4706 grp aux_sym_1796 aux_sym_1389 (aux_sym_3156.aux_lem_28648 a x y aux_sym_8424) aux_sym_7125 aux_sym_10650 aux_sym_6164.aux_lem_16348 mod alg ⟨S, aux_sym_6453⟩
  ⟨t, aux_sym_6164.aux_sym_3150.1 zp, aux_sym_6164.aux_sym_3150.2 aux_sym_6164.aux_lem_16348 t⟩

end AuxNs1671.C
