import Proofs.MvPolynomial.MvpolyPolyMatrixEqZero4
import Proofs.MvPolynomial.MvpolyMatrixFinrankNeZero
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleLe2
import Proofs.MvPolynomial.MvpolyMatrixComplexLe9
import Proofs.MvPolynomial.MvpolyMatrixComplex17
import Proofs.MvPolynomial.MvpolyMatrixComplexLe8
import Proofs.Matrix.MatrixDetSubmoduleEq8
import Proofs.Matrix.MatrixAlgHomFinsetEq
import Proofs.MvPolynomial.MvpolyPolyComplex3
import Proofs.Matrix.MatrixComplexDerivLt
import Proofs.MvPolynomial.MvpolyPolyMatrixNeZero9
import Proofs.IntermediateField.IntermediateFieldPolyFinrank5
import Proofs.Matrix.MatrixTraceSubmodule2
import Proofs.Matrix.MatrixSubmonoidPrimeEq
import Proofs.Matrix.MatrixSubmoduleLinearMapMem
import Proofs.Matrix.MatrixComplexFilterLe2
import Proofs.Polynomial.PolyMatrixSubmodule
import Proofs.Polynomial.PolyMatrixComplex
import Proofs.MvPolynomial.MvpolyRingHomComplex6
import Proofs.MvPolynomial.MvpolyAlgHomComplex3
import Proofs.MvPolynomial.MvpolyMatrixDetEqZero3
import Proofs.MvPolynomial.MvpolyMatrixPrimeEq
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq7
import Proofs.MvPolynomial.MvpolyMatrixComplexLe5
import Proofs.MvPolynomial.MvpolyMatrixFinrank4
import Proofs.MvPolynomial.MvpolyMatrixComplexLe2
import Proofs.MvPolynomial.MvpolyMatrixComplex7
import Proofs.MvPolynomial.MvpolyMatrixComplex44
import Proofs.MvPolynomial.MvpolyPolyPowerSeries2
import Proofs.MvPolynomial.MvpolyMatrixComplex2
import Proofs.MvPolynomial.MvpolyMatrixSubgroupMem
set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_6091
open Matrix Complex Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_10288 AuxNs285)
open MvPolynomial (eval)

theorem aux_lem_4502 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (aux_sym_2187 : aux_sym_6390) (aux_sym_3490 : aux_sym_1764) (aux_sym_10256 : aux_sym_3740) (aux_sym_5791 : aux_sym_10759) (aux_sym_5655 : AuxNs5713) (aux_sym_9088 : AuxNs5361) (aux_sym_6849 : aux_sym_11004)
    (aux_sym_407 : auxDef_9569) (u1 : aux_sym_5475.aux_sym_4540) (aux_sym_7167 : aux_sym_5475.aux_sym_6704) (aux_sym_4350 : aux_sym_5475.aux_sym_2033) (aux_sym_725 : aux_sym_5475.aux_sym_8014) (aux_sym_5150 : aux_sym_5475.auxDef_7665) (aux_sym_7365 : aux_sym_5475.mvpolyComplexEvalDef_10) (aux_sym_3181 : aux_sym_5475.auxDef_1825)
    (aux_sym_10084 : aux_sym_5475.mvpolySubgroupComplexDef_12) (aux_sym_7749 : aux_sym_5475.mvpolySubgroupComplexDef_14) (aux_sym_9236 : aux_sym_5475.aux_sym_10644) (mon : aux_sym_5475.auxDef_11167) (aux_sym_4147 : aux_sym_5475.subgroupComplexDef_7) : auxDef_11478 :=
  have h2 := aux_sym_2090 aux_sym_7167 aux_sym_4350 aux_sym_725 aux_sym_4153
  have e1 := aux_sym_2347 l1 aux_sym_1247
  have c := aux_sym_78 aux_sym_4350 aux_sym_725 aux_lem_28013 h2 e1
  have d2 := aux_sym_10572.aux_lem_25470 l1 aux_sym_4350 aux_sym_725 aux_sym_10572.aux_lem_4882
  have f := aux_sym_10572.aux_lem_11171 aux_sym_4350 aux_sym_10572.aux_lem_4882 d2 (aux_sym_10572.aux_lem_7704 aux_sym_5150 (aux_sym_10572.aux_lem_32783 u1 aux_sym_725) aux_sym_9236)
    (aux_sym_10572.aux_lem_30040 aux_sym_725 mon aux_sym_4147 aux_sym_10256)
  aux_lem_28472 l1 aux_sym_1247 aux_sym_2187 aux_sym_3490 aux_sym_10256 aux_sym_5791 aux_sym_5655 aux_sym_9088 aux_sym_6849 aux_sym_407 aux_sym_4350 aux_sym_725 d2
    (aux_lem_11385 aux_sym_7167 aux_sym_4350 aux_sym_725 aux_sym_7365 aux_sym_3181 aux_sym_10084 aux_sym_7749 d2 f aux_lem_28013 h2 e1 c aux_lem_16030 aux_lem_2489 aux_lem_14467 aux_lem_7829 aux_lem_19480
      aux_lem_13563 aux_lem_24002 aux_lem_7093 aux_lem_4029 aux_lem_8184 aux_lem_32550 aux_lem_21951 aux_lem_24511 aux_lem_30337 aux_lem_19016 aux_lem_7098
      aux_sym_8664 aux_sym_3790 aux_sym_5201 aux_sym_10044 aux_sym_1028 aux_sym_3679 aux_sym_6404.aux_decl_321 AuxNs2418.aux_lem_24621 aux_lem_25747 aux_lem_19504 aux_decl_29 aux_sym_6178)
    aux_lem_28013 h2 e1 c aux_sym_6435 aux_sym_4779 aux_sym_233 aux_decl_156 aux_decl_187 G.aux_sym_1003 aux_sym_4680 aux_sym_6874 G.aux_lem_17737 G.aux_sym_10263 G.aux_sym_7030 G.aux_sym_7454 G.aux_decl_167 G.aux_lem_50 G.aux_lem_5131 aux_sym_6077 aux_lem_538 aux_sym_6404.aux_decl_10
    aux_sym_6404.aux_lem_30421 aux_sym_863 aux_sym_6404.aux_lem_10499 aux_sym_6404.aux_lem_6711 aux_sym_3577 G.aux_sym_3211 G.aux_sym_7970 aux_sym_3431
end aux_sym_9078.aux_sym_6091
