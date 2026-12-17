import Proofs.General.AuxLemmas1504
import Proofs.Matrix.MatrixComplexFilter2
import Proofs.Matrix.MatrixComplexNorm23
import Proofs.MvPolynomial.MvpolyPolyMatrixEq37
import Proofs.General.Det2
import Proofs.Calculus.ComplexDerivContinuousLe
import Proofs.Matrix.MatrixComplexNorm35
import Proofs.Matrix.MatrixLinearMapRingHom21
import Proofs.Matrix.MatrixComplexFinset16
import Proofs.Matrix.MatrixComplexList
import Proofs.Matrix.MatrixComplexFinset20
import Proofs.MvPolynomial.MvpolyMatrixDetEq70
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleLe13

set_option autoImplicit false
namespace AuxNs893.C
open aux_sym_3620.P

theorem aux_sym_3890 : auxDef_13114 := aux_lem_6127 aux_sym_7527 (aux_sym_3620.E.aux_lem_32443 aux_sym_7527) aux_sym_3620.E.aux_lem_2860
theorem aux_sym_7230 : aux_sym_8091 := aux_lem_32560 aux_sym_7527 (aux_sym_1193 aux_sym_7527) aux_sym_8610 aux_sym_3890
theorem aux_sym_4851 : AuxNs5340 := AuxNs5340.aux_sym_4851 aux_sym_7527 aux_sym_3890 aux_sym_7230
theorem aux_sym_1485 : derivCardListDef := aux_lem_11755 aux_sym_7527 aux_sym_3890 (aux_lem_13904 aux_sym_7527 (aux_sym_1193 aux_sym_7527) aux_sym_3890 aux_sym_7230) (aux_sym_3620.aux_sym_7717.aux_lem_31457 aux_sym_7527 (aux_sym_1193 aux_sym_7527) aux_sym_3890) aux_sym_4851
theorem aux_lem_10347 (aux_sym_7063 : AuxNs3713) (ch : aux_sym_8136) (aux_sym_1215 : AuxNs6113) (lim : AuxNs5132) (aux_sym_5612 : auxDef_1422)
    (h : ∀ g M, AuxNs34 5 g M → aux_sym_3620.aux_sym_8606 g M (aux_sym_3620.E 20 M)) : mvpolyComplexDistDef_10 :=
  AuxNs539.aux_lem_7228 aux_sym_3620.aux_sym_10360.aux_lem_21743 aux_sym_3620.C.aux_lem_11067 (aux_sym_9078.aux_sym_5475.aux_lem_5226 aux_sym_9078.aux_sym_5475.aux_lem_19748 aux_sym_9078.aux_sym_5475.aux_lem_6848 aux_sym_9078.aux_sym_5475.aux_lem_4689) h AuxNs2224.coe AuxNs1463.aux_sym_5636
    (aux_sym_5612 aux_sym_1485 ch aux_sym_7063 (aux_sym_1148.nz aux_sym_3620.E.aux_lem_2860) AuxNs2224.coe aux_sym_1215 (AuxNs3054.aux_lem_25235 aux_sym_5635.aux_lem_420 aux_sym_7063 aux_sym_7527 aux_sym_3890) lim)

end AuxNs893.C
