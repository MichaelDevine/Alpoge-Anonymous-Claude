import Proofs.MvPolynomial.MvpolyMatrixComplex41
import Proofs.MvPolynomial.MvpolyPolyMatrix3
import Proofs.MvPolynomial.MvpolyMatrixTrace
import Proofs.MvPolynomial.MvpolyPolyMatrix76
set_option autoImplicit false
namespace aux_sym_9078.aux_sym_6091

theorem aux_lem_12782 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (aux_sym_2187 : aux_sym_6390) (aux_sym_3490 : aux_sym_1764) (aux_sym_10256 : aux_sym_3740) (aux_sym_5791 : aux_sym_10759) (aux_sym_5655 : AuxNs5713) (aux_sym_9088 : AuxNs5361) (aux_sym_6849 : aux_sym_11004)
    (aux_sym_407 : submoduleDef_53) (u1 : aux_sym_5475.aux_sym_4540) (aux_sym_7167 : aux_sym_5475.aux_sym_6704) (aux_sym_4350 : aux_sym_5475.aux_sym_2033) (aux_sym_725 : aux_sym_5475.aux_sym_8014) (aux_sym_5150 : aux_sym_5475.auxDef_7665) (aux_sym_7365 : aux_sym_5475.mvpolyComplexEvalDef_10) (aux_sym_3181 : aux_sym_5475.auxDef_1825)
    (aux_sym_10084 : aux_sym_5475.mvpolySubgroupComplexDef_12) (aux_sym_7749 : aux_sym_5475.mvpolySubgroupComplexDef_14) (aux_sym_9236 : aux_sym_5475.aux_sym_10644) (mon : aux_sym_5475.auxDef_11167) (aux_sym_4147 : aux_sym_5475.subgroupComplexDef_7) : auxDef_4500 :=
  have h2 := aux_sym_2090 aux_sym_7167 aux_sym_4350 aux_sym_725 aux_sym_4153
  have e1 := aux_sym_2347 l1 aux_sym_1247
  have en := aux_lem_29212 l1 aux_sym_1247
  have c := aux_sym_78 aux_sym_4350 aux_sym_725 aux_lem_28013 h2 e1
  have d2 := aux_sym_10572.aux_lem_25470 l1 aux_sym_4350 aux_sym_725 aux_sym_10572.aux_lem_4882
  have f := aux_sym_10572.aux_lem_11171 aux_sym_4350 aux_sym_10572.aux_lem_4882 d2 (aux_sym_10572.aux_lem_7704 aux_sym_5150 (aux_sym_10572.aux_lem_32783 u1 aux_sym_725) aux_sym_9236)
    (aux_sym_10572.aux_lem_30040 aux_sym_725 mon aux_sym_4147 aux_sym_10256)
  have aux_sym_1403 := aux_lem_19480 aux_lem_14467 aux_lem_7829
  have aux_sym_5862 := aux_lem_29939 aux_sym_4350 aux_sym_725 aux_sym_3181 aux_lem_28013
    (aux_lem_32550 aux_sym_725 aux_sym_10084 (aux_lem_7093 aux_sym_7365 aux_lem_13563 aux_lem_24002 aux_sym_1403) aux_lem_4029 (aux_lem_8184 aux_lem_14467 aux_lem_13563))
    (aux_lem_2836 aux_sym_4350 aux_sym_10084 aux_sym_1403 (aux_lem_33488 aux_lem_21951) (aux_lem_30337 aux_lem_28013) (aux_lem_19016 aux_sym_4350 aux_sym_725 aux_lem_16030 (aux_lem_2489 aux_sym_7749))) e1 c
    (aux_sym_10044 aux_sym_4350 aux_sym_725 e1 (aux_sym_8664 h2 e1) aux_sym_3790 (aux_sym_5201 h2 e1)) (aux_sym_1028 aux_sym_4350 aux_sym_725 aux_sym_7749 aux_lem_16030) (aux_sym_3679 aux_sym_4350 aux_sym_725 h2 e1) aux_lem_19504
    (aux_lem_13998 aux_lem_13563 aux_sym_6404.aux_decl_321 AuxNs2418.aux_lem_24621 aux_lem_25747) d2 f
  have s := aux_lem_8975 G.aux_sym_1003
  have t2 := G.aux_lem_17737 l1 G.aux_sym_1003
  have aux_sym_9222 := G.aux_sym_10263 l1 aux_sym_2187 aux_sym_3490 aux_sym_10256 G.aux_sym_1003 t2
  have cg := G.aux_lem_17404 aux_sym_6874 t2 aux_sym_9222
  have aux_sym_3081 := G.aux_sym_7454 l1 aux_sym_1247 G.aux_sym_1003
  have aux_sym_3426 := aux_lem_30177 (aux_sym_233 aux_sym_6435 aux_sym_4779) aux_lem_9848
  have e := G.aux_lem_3543 l1 aux_sym_1247 aux_sym_2187 aux_sym_3490 aux_sym_5791 aux_sym_5655 aux_sym_9088 aux_sym_6849 aux_sym_407
  have n := aux_sym_6404.aux_lem_17172 aux_sym_4350 aux_sym_3490 aux_sym_9088 en c aux_sym_9222 (aux_lem_538 h2 e1 c aux_sym_6077) (aux_sym_6404.aux_lem_9809 l1 en G.aux_sym_1003 aux_sym_6404.aux_lem_31329)
    (aux_lem_8747 aux_sym_10256 aux_sym_9088 h2 e1 (G.aux_lem_19852 l1 aux_sym_2187 aux_sym_3490 aux_sym_10256 G.aux_sym_1003 t2)) (aux_sym_6404.aux_lem_12317 l1 aux_sym_1247 aux_lem_9848 G.aux_sym_1003 s aux_sym_3081)
  have m := aux_sym_3577 aux_sym_4350 aux_sym_725 aux_sym_1247 aux_sym_6849 aux_lem_28013 e1 c G.aux_sym_1003
  aux_lem_32178 aux_sym_4350 d2 aux_sym_5862 (G.aux_lem_13424 aux_sym_1247 aux_sym_9088 en G.aux_sym_1003 s aux_sym_9222 aux_sym_3426 aux_sym_3081 (G.aux_lem_18134 l1 G.aux_sym_1003 s aux_sym_9222 cg aux_sym_3081) e n m)
    (G.aux_lem_820 aux_sym_1247 aux_sym_9088 en G.aux_sym_1003 s aux_sym_9222 aux_sym_3426 (G.aux_lem_21099 l1 G.aux_sym_1003 s aux_sym_9222 cg) e n m)
end aux_sym_9078.aux_sym_6091
