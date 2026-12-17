import Proofs.PowerSeries.PowerSeriesLaurentMatrixEq
import Proofs.MvPolynomial.MvpolyRingHom2
import Proofs.MvPolynomial.MvpolyPolyIdeal48
import Proofs.Ideal.IdealRingHomPrime2
import Proofs.General.AuxLemmas1536
import Proofs.MvPolynomial.MvpolyIdealLocalRing10
import Proofs.MvPolynomial.MvpolyPolyIdeal45
import Proofs.LinearMap.LinearMapIdealLocalizationEqZero2
import Proofs.MvPolynomial.MvpolyPolyIdealEq22
import Proofs.Matrix.MatrixIdealLocalRing14
import Proofs.MvPolynomial.MvpolyMatrixIdeal38
import Proofs.Derivation.DerivationMvpolyMatrixEq55
import Proofs.Derivation.DerivationMatrixDet46
import Proofs.Matrix.MatrixDetIdealEqZero
import Proofs.Matrix.MatrixIdealRingHom24
import Proofs.Matrix.MatrixIdealLocalRing13
import Proofs.Ideal.IdealMod3
import Proofs.Matrix.MatrixIdealLocalRingMem3
import Proofs.MvPolynomial.MvpolyMatrixDetNeZero10
import Proofs.Derivation.DerivationMvpolyPolyEq48
import Proofs.Matrix.MatrixDetIdealDefs2
import Proofs.Matrix.MatrixLocalRingPrime
import Proofs.Matrix.MatrixIdealLocalRing16
import Proofs.Matrix.MatrixIdealLocalRing3
import Proofs.Matrix.MatrixIdealComplex2
import Proofs.MvPolynomial.MvpolyPolyMatrix250
import Proofs.MvPolynomial.MvpolyMatrixDetEq61
import Proofs.Matrix.MatrixIdealRingHom14
import Proofs.MvPolynomial.MvpolyMatrixIdealEq6
import Proofs.MvPolynomial.MvpolyPowerSeriesLaurentEq6
import Proofs.Matrix.MatrixIdealLocalizationIff
import Proofs.MvPolynomial.MvpolyMatrixIdeal42
import Proofs.Matrix.MatrixIdealLocalRing4
import Proofs.MvPolynomial.MvpolyMatrixRingHom46
import Proofs.MvPolynomial.MvpolyMatrixDetExists8
import Proofs.Matrix.MatrixSubmoduleIdealMem
import Proofs.Matrix.MatrixSubmoduleLinearMapEq65

set_option autoImplicit false
namespace aux_sym_6671.aux_sym_6390
open aux_sym_4504

theorem top (w : auxDef_6781) (ty : aux_sym_1345) (nat : auxDef_9725) (aux_sym_7426 : AuxNs2885) (fb : aux_sym_10213) (aux_sym_4233 : idealRingHomDef_10) (aux_sym_1652 : ringHomDef_120) (sr : powerSeriesIdealRingHomDef) (aux_sym_8905 : ringHomDef_157) (aux_sym_5923 : auxDef_721) (aux_sym_1504 : idealDef_74)
    (aux_sym_3549 : ringHomDef_31) (gp : auxDef_14198) (aux_sym_6886 : ringHomCoprimeDef_3) (aux_sym_5355 : auxDef_13442) (co : auxDef_10840) (aux_sym_3546 : aux_sym_10863) (aux_sym_9502 : AuxNs5964.matrixDetRingHomDef_18) (rel : aux_sym_5566.auxDef_3761) (aut : aux_sym_5566.auxDef_11238) (aux_sym_6360 : aux_sym_5566.auxDef_4223)
    (lb : aux_sym_5566.aux_sym_8344) (re : aux_sym_5566.auxDef_9754) (aux_sym_9735 : aux_sym_5566.auxDef_5027) (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (aux_sym_4369 : aux_sym_3121) (aux_sym_2003 : aux_sym_8900) : auxDef_8735 ∧ ringHomDef_171 :=
  have e2 := aux_sym_3890 aux_sym_241 aux_sym_8389
  have aux_sym_7858 := aux_sym_9568 aux_sym_241
  have o := aux_sym_5086 aux_sym_241 aux_sym_8389
  have un := aux_sym_1902.aux_sym_4978 aux_sym_241 ex
  have cl := aux_sym_5200.aux_sym_9845 aux_sym_241
  have cn := aux_sym_10278.aux_sym_5134 aux_sym_241 aux_sym_7858
  have nb := N.aux_sym_5 w aux_sym_241 aux_sym_10091 aux_decl_401 aux_sym_8389 e2 aux_sym_7858 (AuxNs4163.aux_decl_62 aut) cn (AuxNs4163.aux_sym_6274 aut aux_sym_6360 ex aux_sym_241 aux_sym_10091 cn aux_sym_8389 aux_sym_7858 fb)
  have sp := N.aux_decl_369 w aux_sym_10091 aux_sym_8389 aux_sym_7858
  have aux_sym_7758 := N.aux_sym_1110 w aux_sym_10091 aux_sym_8389 e2 aux_sym_7858 aux_sym_5355
  have ta := AuxNs4163.aux_lem_30626 w aux_sym_8820.aux_lem_18882 (AuxNs4163.aux_sym_2804 w aux_sym_8820.aux_lem_18882 (AuxNs4163.aux_lem_6958 a2) (AuxNs4163.aux_sym_7138 a2 (AuxNs4163.aux_lem_27561 w)))
  have k := aux_sym_6671.aux_sym_4504.X.aux_decl_203 ty nat aux_sym_7426 fb w
  have aux_sym_4919 := AuxNs3591.aux_sym_7435 k aut lb re aux_sym_9502
  have r := AuxNs3591.aux_sym_638 k aut aux_sym_6360 aux_sym_4369 ta aux_sym_4919
  have c := AuxNs3383.aux_sym_5213 w aux_sym_8389 o aux_sym_241 aux_decl_401 aux_sym_3549 cn nb sp ta
  have aux_sym_6690 := AuxNs3383.aux_lem_2815 w aux_sym_8389 o aux_sym_241 aux_decl_401 aux_sym_3549 cn nb sp (AuxNs4163.aux_decl_62 aut) (aux_sym_5566.aux_sym_2397 w) c (AuxNs3591.aux_sym_9470 k aut aux_sym_9735 co aux_sym_3546 aux_sym_241 aux_decl_401 aux_sym_8389 aux_sym_7858 cn nb aux_sym_2003 aux_sym_4919 c) aux_sym_9735 co aux_sym_3546
  have h := aux_sym_106 ty aux_sym_3549
  have t := aux_lem_23627 nb sp
  have aux_sym_4243 := aux_sym_2827 w o aux_sym_7858 aux_sym_10091 aux_sym_3549 aux_sym_6886 (aux_lem_12619 w o h aux_sym_3549 fb cn aux_sym_10278.aux_lem_22679 r) r aux_sym_1455.aux_sym_446 t aux_sym_9226
  have ge := aux_sym_6650.aux_lem_28218 w rel sr aux_sym_10091 aux_sym_8389 e2 aux_sym_7858 o (aux_sym_5200.aux_sym_5818 aux_sym_241 ex aux_sym_8389 e2) ty nat aux_sym_7426 fb aux_sym_4233 aux_sym_1652 aux_sym_3549 gp aux_sym_10278.aux_lem_22679 aux_sym_10278.aux_lem_20044 (aux_sym_1455.aux_sym_2358 w) r aux_sym_6690
  have on := aux_sym_7508.aux_sym_62 w aux_sym_8389 aux_sym_3549 gp cn (aux_sym_5566.aux_sym_3681 w) (aux_decl_580 fun _ _ _ _ e _ _ => e.fld_1150.up) nb r aux_sym_6690 aux_sym_4243 ge (aux_sym_7758 aux_sym_4243) (aux_sym_1455.aux_sym_5325 w ty nat aux_sym_7426 aux_sym_5355 r aux_sym_4243 (aux_sym_7758 aux_sym_4243))
  have ch := aux_sym_7737 w aux_sym_241 aux_sym_6886 aux_sym_1455.aux_sym_446 aux_sym_4243 t
  have g := AuxNs6655.aux_decl_305 w sr MvpolyMatrixNs36.aux_sym_9957 aux_sym_241 ex aux_sym_10091 aux_sym_8389 aux_sym_7858 o (aux_sym_5200.aux_sym_6495 aux_sym_10091 aux_sym_8389 e2 aux_sym_7858) aux_sym_5923 (aux_sym_1902.aux_lem_28740 aux_sym_241 sr w) aux_sym_3549 aux_sym_6886 h cn (aux_sym_10278.aux_sym_4477 w sr aux_sym_4233 aux_sym_1504) aux_sym_1455.aux_sym_446 aux_sym_4243 ge
    (aux_sym_8248 w o aux_sym_4243 on) (aux_decl_321 aux_decl_401) ch
  have st := aux_sym_6650.aux_lem_19452 w rel aux_decl_401 cl aux_sym_10091 aux_sym_8389 aux_sym_7858 un fb aux_sym_3549 aux_sym_6886 cn (aux_sym_5566.aux_sym_3681 w) (aux_sym_5846 w) nb r aux_sym_4243 on (aux_decl_321 aux_decl_401) g
  have pr := aux_lem_13352 w aux_sym_241 aux_decl_401 cl aux_sym_10091 aux_sym_8389 r nb
  have aux_sym_2646 := toj w aux_sym_8389 aux_sym_7858 un nb h
  have aux_sym_6996 := aux_sym_3790 w o aux_sym_7858 aux_sym_10091 (aux_sym_10534 rel) aux_sym_6886 pr aux_sym_2646 st (aux_sym_8248 w o aux_sym_4243 on)
  ⟨aux_sym_18 w aux_sym_6886 aux_sym_1455.aux_sym_446 (aux_sym_8502 w aux_sym_7858 un aux_sym_1902.aux_lem_9205 fb aux_sym_10278.aux_lem_22679 aux_sym_10278.aux_lem_20044 (aux_sym_5846 w) aux_sym_8905 aux_sym_3549 (aux_sym_10534 rel) aux_sym_6886 aux_sym_2646 g ch aux_sym_4243 aux_sym_6996 (aux_decl_321 aux_decl_401)) aux_sym_6996
    (aux_sym_4727 w aux_sym_241 aux_sym_7858 sr aux_sym_1652 aux_sym_10278.aux_sym_6944 aux_sym_3549 (aux_sym_10534 rel) aux_sym_6886 pr aux_sym_2646 st aux_sym_4243), aux_sym_3553 w aux_sym_241 aux_decl_401 cl aux_sym_10091 r t aux_sym_9226⟩

end aux_sym_6671.aux_sym_6390
