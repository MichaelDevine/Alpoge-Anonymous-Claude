import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly44
import Proofs.General.Subring
import Proofs.MvPolynomial.MvpolyFinsetCoeff
import Proofs.MvPolynomial.MvpolyLocalizationRingHom2
import Proofs.MvPolynomial.MvpolyFinsetFinsupp2
import Proofs.MvPolynomial.MvpolyIdealLocalRing3
import Proofs.General.AuxLemmas426
import Proofs.MvPolynomial.MvpolyMatrixDet130
import Proofs.General.AuxLemmas506
import Proofs.MvPolynomial.MvpolySubmoduleIdeal19
import Proofs.MvPolynomial.MvpolyIdealLocalRing
import Proofs.MvPolynomial.MvpolySubmoduleIdeal12
import Proofs.General.AuxLemmas532
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly15
import Proofs.IntermediateField.IntermediateFieldMvpolyAevalIff
import Proofs.MvPolynomial.MvpolyLt
import Proofs.IntermediateField.IntermediateFieldValuationMvpolyEq8
import Proofs.General.AuxLemmas408
import Proofs.General.AuxLemmas171
import Proofs.MvPolynomial.MvpolyMatrixAlgHom
import Proofs.MvPolynomial.MvpolyRingHomAlgHom15
import Proofs.MvPolynomial.MvpolyAlgHomFinsetLt
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly56
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace16
import Proofs.IntermediateField.IntermediateFieldMvpolyFinset2
import Proofs.MvPolynomial.MvpolyPolyEval
import Proofs.MvPolynomial.Mvpoly27
import Proofs.Computability.Computable35
import Proofs.LocalRing.LocalRingMod
import Proofs.MvPolynomial.MvpolyMatrixIdeal2
import Proofs.MvPolynomial.MvpolyIdealLocalRing5
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyNeZero4
import Proofs.General.AuxLemmas271
import Proofs.MvPolynomial.MvpolyMatrixLocalRing2
import Proofs.General.AuxLemmas390
import Proofs.MvPolynomial.MvpolyAlgHom2
import Proofs.General.AuxLemmas599
import Proofs.General.AuxLemmas281

open aux_sym_5167

namespace aux_sym_7646.D

theorem aux_lem_27085 : AuxStruct312 where
  fld_85 := aux_lem_17555
  fld_1809 := aux_lem_4823
  fld_1406 := aux_lem_30793
  fld_2370 := aux_lem_27906
  summand := aux_lem_9842
  content := aux_lem_14777
  proper := aux_lem_27111
  fld_1837 := aux_lem_30356
  fld_2577 := aux_lem_19560
  fld_2167 := aux_lem_29007
  fld_1236 := aux_lem_21814
  fld_2510 := aux_lem_16774
  aux_sym_5466 := aux_lem_9007
  fld_1413 := aux_lem_12484
  fld_1897 := aux_lt_lem_209
  fld_2968 := aux_lt_lem_1151
  fld_284 := aux_lem_32416
  fld_584 := aux_lem_28982
  fld_1255 := aux_lem_7853
  fld_624 := aux_lem_30331
  fld_252 := aux_lem_18623
  linear := aux_lem_7119

theorem aux_lem_1727 : AuxStruct216 :=
  have o := aux_sym_6542
  have e := E.aux_lem_26699.fld_1204
  ⟨o, aux_lem_23893 o, aux_sym_4033.aux_lem_10233, W.AuxNs780 o e, W.aux_lem_6488 o e (W.AuxNs780 o e)
    (W.aux_lem_3109 o e) (W.aux_lem_14553 o e) (W.aux_lem_10494 o e (E.aux_lem_14743.fld_1722 o E.aux_lem_26699))
    (W.aux_lem_20800 o e)⟩

theorem aux_sym_6052 : numberFieldFinrankSubalgebraDef := aux_lem_17982 AuxNs5216.aux_lem_33372

theorem aux_sym_4789 : intermediateFieldNumberFieldFinrankDef := aux_lem_27687 aux_sym_6542 AuxNs5216.aux_lem_27356 AuxNs5216.aux_lem_6548

theorem aux_decl_186 : ∀ a b, 0 < a → mvpolyAlgHomCoeffDef a b → AuxNs6701.AuxNs403 a b := aux_lem_29332 aux_lem_1727 aux_lem_27085 aux_sym_6052 aux_sym_4789

end aux_sym_7646.D

namespace aux_sym_7646.AuxNs6701

theorem aux_decl_185 : AuxNs219 := fun a ha =>
  have z := aux_sym_4033.aux_lem_25859
  D.aux_decl_186 a 0 ha (D.aux_lem_27085.fld_1897 D.aux_lem_1727 aux_lem_11968 (aux_lem_31884 aux_sym_4033.aux_lem_20444 (aux_lem_4964.fld_2668 z.aux_sym_10591
    (AuxNs5459.aux_sym_7389.aux_sym_4562 z.aux_sym_1723 z.aux_sym_4316)) aux_lem_6384 aux_lem_20444)
    (aux_lem_17677 aux_sym_4033.aux_lem_20444 aux_sym_7646.aux_lem_26824.1 (aux_sym_4033.aux_sym_8701.aux_lem_24328 aux_sym_4033.aux_sym_8701.aux_lem_28469) aux_sym_7646.aux_lem_26824.2 aux_lem_6384 aux_lem_20444)
    (D.aux_lem_17595 aux_sym_6542 AuxNs5216.aux_lem_29639 B.aux_lem_33457
      (D.aux_lem_22796 aux_sym_6542 z.compactness AuxNs5216.aux_lem_418 (AuxNs2167 aux_sym_6542))) a ha)

end aux_sym_7646.AuxNs6701
