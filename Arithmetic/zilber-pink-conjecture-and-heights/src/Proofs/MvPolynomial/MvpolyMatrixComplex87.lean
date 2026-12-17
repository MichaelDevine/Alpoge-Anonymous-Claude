import Proofs.MvPolynomial.MvpolyMatrixComplex41
import Proofs.MvPolynomial.MvpolyMatrixTrace
import Proofs.General.AuxLemmas520
import Proofs.Matrix.MatrixDetTrace10
import Proofs.Matrix.MatrixFinrankSubmodule
import Proofs.Matrix.MatrixDetSubmodule54
import Proofs.Matrix.MatrixTraceSubmodule14
import Proofs.Matrix.MatrixFinrankSubmodule34
import Proofs.Matrix.MatrixDetSubmodule61
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEqZero6
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_6091
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14)
open MvPolynomial (eval)

theorem aux_lem_32203 : submonoidPrimeCardDef := aux_lem_33081 (aux_sym_233 aux_sym_6435 aux_sym_4779) aux_lem_9848

theorem aux_lem_12146 (F : G.aux_sym_2504) (aux_sym_2187 : aux_sym_6390) (aux_sym_3490 : aux_sym_1764) (aux_sym_10256 : aux_sym_3740) (aux_sym_9088 : AuxNs5361) (u1 : aux_sym_5475.aux_sym_4540) (aux_sym_7167 : aux_sym_5475.aux_sym_6704) (aux_sym_4350 : aux_sym_5475.aux_sym_2033)
    (h_step_14905 : aux_sym_5475.complexAnalyticDef_5) (aux_sym_725 : aux_sym_5475.aux_sym_8014) (aux_sym_5150 : aux_sym_5475.auxDef_7665) (aux_sym_7365 : aux_sym_5475.mvpolyComplexEvalDef_10) (aux_sym_3181 : aux_sym_5475.auxDef_1825) (aux_sym_10084 : aux_sym_5475.mvpolySubgroupComplexDef_12) (aux_sym_7749 : aux_sym_5475.mvpolySubgroupComplexDef_14) (aux_sym_9236 : aux_sym_5475.aux_sym_10644)
    (mon : aux_sym_5475.auxDef_11167) (aux_sym_4147 : aux_sym_5475.subgroupComplexDef_7) (aux_sym_1305 : aux_sym_2859.aux_sym_849) (aux_sym_6905 : finrankComplexDef_5) (h_step_48867 : mvpolySubgroupComplexDef_2) (red : auxDef_8290) (aux_sym_9096 : submoduleCardSumDef_3) (ms : auxDef_2604) : mvpolySubmonoidCardDef :=
  have l1 := F.l1
  have aux_sym_1247 := F.aux_sym_1247
  have h2 := aux_sym_2090 aux_sym_7167 aux_sym_4350 aux_sym_725 aux_sym_4153
  have e1 := aux_sym_2347 l1 aux_sym_1247
  have en := aux_lem_29212 l1 aux_sym_1247
  have c := aux_sym_78 aux_sym_4350 aux_sym_725 aux_lem_28013 h2 e1
  have aux_sym_1403 := aux_lem_19480 aux_lem_14467 aux_lem_7829
  have b := N.aux_lem_24584 l1 aux_sym_1247 aux_sym_4350 F.aux_sym_1112 F.aux_sym_9946
  have a := aux_sym_7279.aux_decl_282 aux_sym_1247 F.aux_sym_1112 F.aux_sym_9946 F.aux_sym_3185 F.aux_sym_4723 aux_sym_6905
  have aux_sym_4293 := AuxNs233.aux_lem_7968 aux_sym_9096
  have aux_sym_10014 := G.aux_sym_2479 F
  have t1 := aux_sym_9078.aux_sym_6091.G.aux_sym_1003
  aux_sym_2832.aux_sym_7288.aux_lem_29939 en l1 aux_sym_1247 aux_sym_10256 aux_sym_4350 aux_sym_725 h_step_14905 (aux_sym_9078.aux_sym_10572.aux_lem_25470 l1 aux_sym_4350 aux_sym_725 aux_sym_9078.aux_sym_10572.aux_lem_4882) aux_sym_5150 (aux_sym_9078.aux_sym_10572.aux_lem_32783 u1 aux_sym_725) aux_sym_9236 mon aux_sym_4147
    e1 c (aux_sym_10044 aux_sym_4350 aux_sym_725 e1 (aux_sym_8664 h2 e1) aux_sym_3790 (aux_sym_9078.aux_sym_6091.aux_sym_5201 h2 e1)) F.aux_sym_1112 F.aux_sym_9946 F.aux_sym_3185 F.aux_sym_629
    (aux_lem_18624 h_step_14905 aux_sym_3181 aux_sym_10084 aux_sym_7749 aux_lem_16030 (aux_lem_2489 aux_sym_7749) aux_sym_1403 (aux_lem_33488 aux_lem_21951) (aux_lem_30337 aux_lem_28013)
      (aux_lem_7093 aux_sym_7365 aux_lem_13563 aux_lem_24002 aux_sym_1403) aux_lem_4029 (aux_lem_8184 aux_lem_14467 aux_lem_13563) h2 e1 c aux_lem_19504
      (aux_lem_13998 aux_lem_13563 aux_sym_6404.aux_decl_321 AuxNs2418.aux_lem_24621 aux_lem_25747)) h_step_48867
    (aux_sym_7279.aux_lem_3386 en aux_sym_1247 aux_sym_4350 aux_sym_725 e1 c (aux_lem_538 h2 e1 c aux_sym_6077) F.aux_sym_1112 F.aux_sym_9946 F.aux_sym_3185 F.aux_sym_4723 aux_sym_10014 b (aux_lem_13354 l1 aux_sym_1247 aux_sym_1305) a
      (aux_sym_7279.aux_lem_32050 aux_sym_4350 aux_sym_3490 aux_sym_10256 aux_sym_9088 (aux_sym_7320.aux_lem_1362 aux_sym_10256 aux_lem_31111) (aux_sym_9078.aux_sym_6091.G.aux_lem_19852 l1 aux_sym_2187 aux_sym_3490 aux_sym_10256 t1 (aux_sym_9078.aux_sym_6091.G.aux_lem_17737 l1 t1))
        (aux_sym_6404.aux_lem_9809 l1 en t1 aux_sym_6404.aux_lem_31329) (aux_sym_6404.aux_lem_12317 l1 aux_sym_1247 aux_lem_9848 t1 (aux_lem_8975 t1) (aux_sym_9078.aux_sym_6091.G.aux_sym_7454 l1 aux_sym_1247 t1)))
      (aux_sym_7279.aux_lem_6221 l1 aux_sym_1247 F.aux_sym_1112 F.aux_sym_9946 a aux_sym_4293 (aux_lem_1648 l1 aux_sym_2859.aux_lem_20217))
      (aux_sym_7279.aux_lem_11817 red aux_sym_4350 aux_sym_725 h2 e1 F.aux_sym_1112 F.aux_sym_9946 F.aux_sym_8362 F.aux_sym_4723 aux_sym_6905 ms aux_sym_10014 b (N.aux_lem_12890 l1 aux_sym_1247 aux_lem_20946 F.aux_sym_1112 F.aux_sym_9946) (AuxNs233.aux_lem_12926 F.m1 F.aux_sym_1112) aux_sym_4293)
      (aux_sym_7279.aux_sym_2815 aux_sym_1247 F.aux_sym_1112 F.aux_sym_8362 F.aux_sym_4723 aux_sym_10014))

theorem aux_sym_612 (h : submoduleCardSumDef) : submoduleCardSumDef_3 := fun κ _ R a b => (h κ R a b).imp fun _ x => ⟨aux_sym_3620.up x.1, x.2⟩
theorem aux_lem_9570 (h : auxDef_723) : auxDef_2604 := fun g r c h0 R a b d e => (h g r c h0 R a b d e).imp fun _ x => ⟨aux_sym_3620.up x.1, x.2⟩

end aux_sym_2832.aux_sym_7288
