import Proofs.General.AuxLemmas1537
import Proofs.Submodule.SubmoduleMod9
import Proofs.Matrix.MatrixSubmoduleLinearMapMem8
import Proofs.Scheme.SchemeMvpolyFinrank2
import Proofs.General.AuxLemmas1598

set_option autoImplicit false
namespace AuxNs1671.C
open aux_sym_6671

theorem aux_lem_20101 (a : AuxStruct182) (x : AuxStruct44) (y : AuxStruct119) (aux_sym_3798 : auxDef_4049) (aux_sym_8424 : auxDef_6380) (l1 : finrankDef_40) (aux_sym_1247 : convexMvpolyDetDef) (aux_sym_2187 : complexEventuallyNhdsDef_6) (aux_sym_5013 : compactDef_2) (aux_sym_8248 : aux_sym_7009) (aux_sym_2838 : complexDef_334)
    (aux_sym_10135 : finrankSubfieldComplexDef) (aux_sym_6643 : iUnionDef_5) (emb : auxDef_6233) (dom : AuxNs3028) (aut : auxDef_11238) (aux_sym_4706 : auxDef_8653) (grp : auxDef_14198) (aux_sym_1796 : auxDef_8021) (aux_sym_1389 : auxDef_11117) (mod : auxDef_4306) (alg : auxDef_11638)
    (S : aux_sym_10109) (sp : schemeDef_63 S) (aux_sym_6799 : auxDef_3173 S) (zp : auxDef_11364) : finrankSubgroupComplexDef_2 ∧ auxDef_5437 ∧ subgroupComplexDef_14 :=
  aux_lem_2334 a x y aux_sym_8424 l1 aux_sym_6643 emb dom aut aux_sym_4706 grp aux_sym_1796 aux_sym_1389 mod alg (aux_sym_2246.aux_lem_9015 a)
    (Sc.aux_lem_27234 a x (aux_sym_1764.aux_sym_10669 a) aux_sym_3798 aux_sym_8424 aux_sym_5013 aux_sym_10135 alg aut grp (AuxNs5249.den a x aut) (AuxNs5249.aux_lem_16291 a x aut) (AuxNs5249.aux_lem_32327 a aut) aux_sym_4706 emb) S
    (T.aux_lem_1515 a x y aux_sym_1247 aux_sym_8424 l1 aux_sym_2187 aux_sym_8248 aux_sym_2838 mod aux_sym_10135 alg aux_sym_6643 S sp aux_sym_6799) zp

end AuxNs1671.C
