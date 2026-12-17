import Proofs.MvPolynomial.MvpolyPolyRingHom89
import Proofs.Galois.GaloisValuationPolyMem
import Proofs.Galois.GaloisDerivationMvpolyEq
import Proofs.Galois.GaloisIntermediateFieldDerivationEq4
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly133
import Proofs.Derivation.DerivationMvpolyPoly67
import Proofs.Derivation.DerivationMvpolyPoly72
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace108
import Proofs.MvPolynomial.MvpolySubmoduleLinearMapInjective2
import Proofs.Derivation.DerivationMvpolyPoly73
import Proofs.Derivation.DerivationMvpolyPolyMem4
import Proofs.MvPolynomial.MvpolyMatrixDet221
import Proofs.MvPolynomial.MvpolyPolySubmodule47
import Proofs.Matrix.MatrixDetFinrankEqZero4
import Proofs.Polynomial.PolyMatrixSubmoduleEq19
import Proofs.Polynomial.PolyMatrixFinrankLt
import Proofs.Measure.MeasurableMeasureNumberField5

set_option autoImplicit false
namespace aux_sym_6671.aux_sym_9728.AuxNs366
variable (aut : aux_sym_9078.F.auxDef_11238) (cn : aux_sym_10665.auxDef_10560) (aux_sym_1771 : aux_sym_298.auxDef_11976) (aux_sym_3955 : AuxStruct23.complexDerivDistDef_18) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5791 : F.aux_sym_10759) (aux_sym_5903 : E.auxDef_13782) (aux_sym_8905 : aux_sym_6966.complexDef_426) (S : aux_sym_10109)

theorem aux_sym_5480 : logCoeffDef_2 := A.aux_sym_5480 A.aux_sym_9991 A.fin aux_lem_1330 (A.aux_sym_10982 A.aux_sym_6199 A.fin (G.aux_sym_6563 H.aux_sym_4750))
include aut cn aux_sym_1771 aux_sym_3955 aux_sym_10256 aux_sym_5791 aux_sym_5903 aux_sym_8905
theorem aux_lem_72 : auxDef_1718 S :=
  have r := aux_lem_12336 aux_sym_10256
  have b : auxDef_4428 S := aux_lem_23248 S aux_sym_10256 aux_lem_25642
  have h_step_16220 := aux_lem_29239 S
  A.aux_lem_72 A.aux_sym_6199 A.aux_sym_9991 aux_sym_5480 (aux_lem_31235 aux_sym_5903 A.aux_sym_6199) aux_lem_25370 (aux_lem_32649 A.aux_sym_6199 aux_lem_4792) r b aux_lem_16644 h_step_16220 (A.aux_sym_9845 cn aux_sym_1771 r b)
    (A.aux_decl_369 aut cn aux_sym_1771 r b) (A.aux_lem_90 aux_lem_21882 r b aux_lem_16644 h_step_16220 (A.aux_decl_380 aux_sym_3955 aux_sym_1771 aux_sym_10256 aux_sym_5791 r)) aux_sym_8905
theorem aux_sym_2886 (h : auxDef_10420 S) (aux_sym_6602 : aux_sym_3252 S) (pl : aux_sym_6966.auxDef_1957) (lp : aux_sym_6966.finrankComplexDef_2 S) : aux_sym_2639.auxDef_6592 S ∧ aux_sym_2639.finrankCoprimeComplexDef S :=
  have a := aux_lem_72 aut cn aux_sym_1771 aux_sym_3955 aux_sym_10256 aux_sym_5791 aux_sym_5903 aux_sym_8905 S
  ⟨h aux_sym_6602 a X.aux_sym_10691 aux_lem_16644 pl lp aux_sym_6966.Q.aux_sym_205 W.MvpolyPolyNs67.aux_lem_9000,
    aux_sym_10280.aux_lem_756 cn aux_sym_1771 aux_sym_10256 S aux_sym_6602 a X.aux_sym_10691 aux_lem_16644 pl lp aux_sym_6966.Q.aux_sym_205 W.MvpolyPolyNs67.aux_lem_9000 (aux_sym_2639.aux_sym_8648.aux_lem_9302 cn aux_sym_1771)⟩

end aux_sym_6671.aux_sym_9728.AuxNs366
