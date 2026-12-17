import Proofs.General.AuxModule154
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.MvPolynomial.MvpolyIdealLocalRing11
import Proofs.MvPolynomial.MvpolyPolyMatrix239
import Proofs.Matrix.MatrixIdealRingHom19
import Proofs.MvPolynomial.MvpolyLaurentMatrix5
import Proofs.MvPolynomial.MvpolyPolyMatrix165
import Proofs.Matrix.MatrixLocalRingRingHom4
import Proofs.Matrix.MatrixRingHomPrime7
import Proofs.Matrix.MatrixIdealLocalRingLt2
import Proofs.MvPolynomial.MvpolyMatrixRingHom39
import Proofs.Matrix.MatrixIdealComplex
import Proofs.MvPolynomial.MvpolyMatrixIdeal28
import Proofs.Ideal.IdealMod4
import Proofs.Matrix.MatrixIdealRingHom28
import Proofs.Matrix.MatrixIdealLocalRing18
import Proofs.Matrix.MatrixIdealRingHom10
import Proofs.Matrix.MatrixIdealRingHom16
import Proofs.PowerSeries.PowerSeriesLaurentMatrix3
import Proofs.Matrix.MatrixIdealLocalization
import Proofs.Matrix.MatrixIdealRingHom8
import Proofs.Matrix.MatrixLocalRingPrime3
import Proofs.MvPolynomial.MvpolyMatrixIdeal36
import Proofs.MvPolynomial.MvpolyMatrixRingHom35
import Proofs.MvPolynomial.MvpolyMatrixIdeal40
import Proofs.Matrix.MatrixComplex26
import Proofs.MvPolynomial.MvpolyMatrixIdeal27
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
namespace aux_sym_6671.aux_sym_6390
open aux_sym_4504
theorem aux_lem_33458 (w : auxDef_6781) (ty : idealDef_53) (nat : idealRingHomDef_2) (aux_sym_7426 : idealDef_23) (fb : derivationIdealRingHomDef) (aux_sym_4233 : idealRingHomDef_8) (aux_sym_1652 : ringHomDef_161) (sr : powerSeriesIdealRingHomDef) (aux_sym_8905 : ringHomDef_143) (aux_sym_5923 : auxDef_7733) (aux_sym_1504 : idealDef_93)
    (aux_sym_3549 : ringHomDef_30) (gp : coprimeDef_27) (aux_sym_6886 : ringHomCoprimeDef_2) (aux_sym_5355 : auxDef_13442) (co : polyDetSubmonoidDef) (aux_sym_3546 : subringComplexDef_12) (aux_sym_9502 : AuxNs5964.matrixDetRingHomDef_12) (rel : aux_sym_5566.subringDef_24) (aut : aux_sym_5566.localRingSubringFinsetDef) (aux_sym_6360 : aux_sym_5566.localRingRingHomSubringDef)
    (lb : aux_sym_5566.subringDef_16) (re : aux_sym_5566.idealDef_77) (aux_sym_9735 : aux_sym_5566.auxDef_5027) (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (aux_sym_4369 : auxDef_11633) (aux_sym_2003 : subringComplexDef_13) : auxDef_12291 ∧ ringHomDef_166 :=
  have e2 := aux_sym_3890 aux_sym_241 aux_sym_8389
  have aux_sym_7858 := aux_sym_9568 aux_sym_241
  have o := aux_sym_5086 aux_sym_241 aux_sym_8389
  have un := aux_sym_1902.aux_sym_4978 aux_sym_241 ex
  have cl := aux_sym_5200.aux_sym_9845 aux_sym_241
  have cn := aux_sym_10278.aux_lem_8180 aux_sym_241 aux_sym_7858
  have nb := N.aux_lem_20890 w aux_sym_241 aux_sym_10091 aux_decl_401 aux_sym_8389 e2 aux_sym_7858 (AuxNs4163.aux_lem_32176 aut) cn (AuxNs4163.aux_lem_30679 aut aux_sym_6360 ex aux_sym_241 aux_sym_10091 cn aux_sym_8389 aux_sym_7858 fb)
  have sp := N.aux_lem_24738 w aux_sym_10091 aux_sym_8389 aux_sym_7858
  have aux_sym_7758 := N.aux_lem_24592 w aux_sym_10091 aux_sym_8389 e2 aux_sym_7858 aux_sym_5355
  have ta := AuxNs4163.aux_lem_8589 w aux_sym_8820.aux_lem_18882 (AuxNs4163.aux_sym_2804 w aux_sym_8820.aux_lem_18882 (AuxNs4163.aux_lem_6958 a2) (AuxNs4163.aux_sym_7138 a2 (AuxNs4163.aux_lem_27561 w)))
  have k := aux_sym_6671.aux_sym_4504.X.aux_lem_14530 ty nat aux_sym_7426 fb w
  have aux_sym_4919 := AuxNs3591.aux_lem_6204 k aut lb re aux_sym_9502
  have r := AuxNs3591.aux_lem_9741 k aut aux_sym_6360 aux_sym_4369 ta aux_sym_4919
  have c := AuxNs3383.aux_lem_5175 w aux_sym_8389 o aux_sym_241 aux_decl_401 aux_sym_3549 cn nb sp ta
  have aux_sym_6690 := AuxNs3383.aux_lem_6760 w aux_sym_8389 o aux_sym_241 aux_decl_401 aux_sym_3549 cn nb sp (AuxNs4163.aux_lem_32176 aut) (aux_sym_5566.aux_lem_31567 w) c (AuxNs3591.aux_lem_25514 k aut aux_sym_9735 co aux_sym_3546 aux_sym_241 aux_decl_401 aux_sym_8389 aux_sym_7858 cn nb aux_sym_2003 aux_sym_4919 c) aux_sym_9735 co aux_sym_3546
  have h := aux_lem_30100 ty aux_sym_3549
  have t := aux_lem_13010 nb sp
  have aux_sym_4243 := aux_lem_20894 w o aux_sym_7858 aux_sym_10091 aux_sym_3549 aux_sym_6886 (aux_lem_20599 w o h aux_sym_3549 fb cn aux_sym_10278.aux_lem_11012 r) r aux_sym_1455.aux_lem_19616 t aux_lem_30991
  have ge := aux_sym_6650.aux_lem_20801 w rel sr aux_sym_10091 aux_sym_8389 e2 aux_sym_7858 o (aux_sym_5200.aux_sym_5818 aux_sym_241 ex aux_sym_8389 e2) ty nat aux_sym_7426 fb aux_sym_4233 aux_sym_1652 aux_sym_3549 gp aux_sym_10278.aux_lem_11012 aux_sym_10278.aux_lem_1148 (aux_sym_1455.aux_lem_8807 w) r aux_sym_6690
  have on := aux_sym_7508.aux_lem_2551 w aux_sym_8389 aux_sym_3549 gp cn (aux_sym_5566.aux_lem_18563 w) (fun _ _ _ _ => ⟨1, one_pos, fun _ _ e _ _ => e.fld_1150.up⟩) nb r aux_sym_6690 aux_sym_4243 ge (aux_sym_7758 aux_sym_4243) (aux_sym_1455.aux_lem_4011 w ty nat aux_sym_7426 aux_sym_5355 r aux_sym_4243 (aux_sym_7758 aux_sym_4243))
  have ch := aux_lem_18269 w aux_sym_241 aux_sym_6886 aux_sym_1455.aux_lem_19616 aux_sym_4243 t
  have g := AuxNs6655.aux_lem_6496 w sr MvpolyMatrixNs36.aux_sym_9957 aux_sym_241 ex aux_sym_10091 aux_sym_8389 aux_sym_7858 o (aux_sym_5200.aux_sym_6495 aux_sym_10091 aux_sym_8389 e2 aux_sym_7858) aux_sym_5923 (aux_sym_1902.aux_lem_1308 aux_sym_241 sr w) aux_sym_3549 aux_sym_6886 h cn (aux_sym_10278.aux_lem_18686 w sr aux_sym_4233 aux_sym_1504) aux_sym_1455.aux_lem_19616 aux_sym_4243 ge
    (aux_lem_33097 w o aux_sym_4243 on) (aux_lem_27423 aux_decl_401) ch
  have st := aux_sym_6650.aux_lem_33022 w rel aux_decl_401 cl aux_sym_10091 aux_sym_8389 aux_sym_7858 un fb aux_sym_3549 aux_sym_6886 cn (aux_sym_5566.aux_lem_18563 w) (aux_lem_9440 w) nb r aux_sym_4243 on (aux_lem_27423 aux_decl_401) g
  have pr := aux_lem_1519 w aux_sym_241 aux_decl_401 cl aux_sym_10091 aux_sym_8389 r nb
  have aux_sym_2646 := aux_lem_5037 w aux_sym_8389 aux_sym_7858 un nb h
  have aux_sym_6996 := aux_lem_6274 w o aux_sym_7858 aux_sym_10091 (aux_lem_24852 rel) aux_sym_6886 pr aux_sym_2646 st (aux_lem_33097 w o aux_sym_4243 on)
  ⟨aux_lem_22660 w aux_sym_6886 aux_sym_1455.aux_lem_19616 (aux_lem_20081 w aux_sym_7858 un aux_sym_1902.aux_lem_9205 fb aux_sym_10278.aux_lem_11012 aux_sym_10278.aux_lem_1148 (aux_lem_9440 w) aux_sym_8905 aux_sym_3549 (aux_lem_24852 rel) aux_sym_6886 aux_sym_2646 g ch aux_sym_4243 aux_sym_6996 (aux_lem_27423 aux_decl_401)) aux_sym_6996
    (aux_lem_17235 w aux_sym_241 aux_sym_7858 sr aux_sym_1652 aux_sym_10278.aux_lem_11184 aux_sym_3549 (aux_lem_24852 rel) aux_sym_6886 pr aux_sym_2646 st aux_sym_4243), aux_lem_4877 w aux_sym_241 aux_decl_401 cl aux_sym_10091 r t aux_lem_30991⟩
end aux_sym_6671.aux_sym_6390
