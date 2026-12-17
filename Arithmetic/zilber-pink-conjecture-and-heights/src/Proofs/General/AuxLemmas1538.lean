import Proofs.MvPolynomial.MvpolyComplexAnalytic8
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleLe14
import Proofs.MvPolynomial.MvpolyMatrixLinearMap22
import Proofs.Polynomial.PolyMatrixSubmodule16
import Proofs.General.AuxLemmas1556
import Proofs.Convex.ConvexMatrixLinearMapEq4
import Proofs.Matrix.MatrixDetTraceNeZero12
import Proofs.Matrix.MatrixSubalgebraComplex4
import Proofs.Matrix.MatrixLinearMapSubalgebraEq
import Proofs.Matrix.MatrixDetComplex84
import Proofs.Matrix.MatrixComplexNormEq8
import Proofs.Matrix.MatrixComplexFilter8
import Proofs.General.AuxLemmas1583
import Proofs.General.AuxLemmas1547

set_option autoImplicit false
namespace AuxNs5875.C
open aux_sym_6671 AuxNs1671 aux_sym_4729 aux_sym_4729.AuxNs475
open AuxNs893.C aux_sym_3620.P in
theorem aux_sym_8130 : cardListDef_3 := AuxNs5875.AuxNs4969.aux_sym_8130 aux_sym_7527 (aux_sym_1193 aux_sym_7527) aux_sym_3890 aux_sym_3620.aux_sym_10360.aux_lem_6998 aux_sym_3620.aux_sym_10360.aux_lem_21743 aux_sym_1485 aux_sym_8136.aux_sym_78 AuxNs3713.aux_sym_7063 (aux_sym_1148.nz aux_sym_3620.E.aux_lem_2860) AuxNs2224.coe
  (AuxNs6113.aux_sym_1215 aux_sym_7527 (aux_sym_1193 aux_sym_7527) aux_sym_8610 aux_sym_3890 aux_sym_4851 AuxNs1463.aux_sym_5636) (AuxNs3054.aux_lem_25235 aux_sym_5635.aux_lem_420 AuxNs3713.aux_sym_7063 aux_sym_7527 aux_sym_3890) AuxNs5132.aux_decl_25
variable (a : AuxStruct182) (b : AuxStruct44) (aux_sym_1298 : K.ringHomComplexNormDef) (aux_sym_6713 : AuxNs475.auxDef_12761) (ac : AuxNs3530.auxDef_3169) (aux_sym_1573 : ∀ g M, AuxNs893.AuxNs34 5 g M → aux_sym_3620.aux_sym_8606 g M (aux_sym_3620.E 20 M))
  {F : ℕ → ℕ} {S : aux_sym_10109} (G : aux_decl_957 F) (ge : auxDef_4500 F) (aux_sym_9570 : AuxNs3530.auxDef_4023 F S)
include b aux_sym_6713 ac aux_sym_1573 G ge aux_sym_9570
theorem aux_decl_451 : auxDef_8680 (aux_sym_8270 F) S :=
  have k := AuxNs2754.aux_sym_5336 b.aux_sym_1032 b.h_step_19599
  have H : aux_sym_9386.aux_sym_10496 := ⟨b.ch, b.aut, aux_sym_6671.N.MatrixComplexNs6.aux_lem_21744, b.aux_sym_6753⟩
  aux_lem_11665 H b.aux_lem_9062 AuxNs366.aux_decl_164 AuxNs2454.aux_sym_6938 (AuxNs755.aux_lem_21589) (aux_sym_8252.aux_sym_4440 AuxNs2808.aux_sym_62 AuxNs2808.aux_sym_7138)
    (AuxNs2151.lift b.aux_sym_6753 b.c2 (aux_sym_2962.Ab.aux_sym_10829 b.aux_sym_6753 b.mod) fun D => ⟨(b.h_step_19599 D).2.2.1, (b.h_step_19599 D).1⟩) aux_sym_3254.aux_sym_3790 (aux_sym_9386.aux_lem_440 H)
    (AuxNs1197.aux_sym_1032 k AuxNs2754.aux_decl_399 (AuxNs2754.aux_decl_152 k aux_sym_6713) (AuxNs3513.aux_decl_94 aux_sym_6713 k AuxNs2754.aux_decl_399)) AuxNs3513.aux_sym_10830 ac aux_sym_3620.C.aux_lem_11067 AuxNs893.C.AuxNs2224.coe AuxNs893.C.AuxNs1463.aux_sym_5636
    (aux_sym_9078.aux_sym_5475.aux_lem_5226 aux_sym_9078.aux_sym_5475.aux_lem_19748 aux_sym_9078.aux_sym_5475.aux_lem_6848 aux_sym_9078.aux_sym_5475.aux_lem_4689) aux_sym_1573 F S aux_sym_8130 G ge aux_sym_9570
include a aux_sym_1298
theorem all (l1 : finrankDef_40) (aux_sym_1247 : convexMvpolyDetDef) (fx : auxDef_13348) (aux_sym_1009 : aux_sym_9078.N.aux_sym_7693) (ms : aux_sym_2832.traceSubmoduleComplexDef_2) (re : aux_sym_4729.auxDef_12687 F) :
    auxDef_13299 (aux_sym_8270 (aux_sym_8270 F)) S ∧ mvpolyComplexDistDef_9 (aux_sym_8270 (aux_sym_8270 F)) S ∧ auxDef_8218 (aux_sym_8270 (aux_sym_8270 F)) S :=
  have g := aux_lem_10807 G.toAuxStruct114
  have r := aux_decl_451 b aux_sym_6713 ac aux_sym_1573 G ge aux_sym_9570
  have d := aux_lem_20726 a ms b.aux_sym_10256 G.toAuxStruct114 re (aux_lem_27223 a aux_sym_1298 G.toAuxStruct114)
  have c := AuxNs5923.aux_lem_7228 a b l1 aux_sym_1009 aux_sym_1247 _ S AuxNs5833.rel g r (aux_lem_27223 a aux_sym_1298 g) d
  ⟨c.1, c.2, AuxNs5923.aux_sym_6931 a b l1 AuxNs5833.rel g aux_sym_1009 r d fx⟩
end AuxNs5875.C
