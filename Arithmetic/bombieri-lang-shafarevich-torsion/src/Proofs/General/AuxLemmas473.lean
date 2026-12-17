import Proofs.General.AuxLemmas470
import Proofs.General.AuxLemmas436
import Proofs.MvPolynomial.MvpolySubmoduleIdeal9
import Proofs.IntermediateField.IntermediateFieldMvpolyRingHomEq7
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix16
import Proofs.IntermediateField.IntermediateFieldMvpolyIdeal5
import Proofs.MvPolynomial.MvpolyIdealLocalRing2
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix10
import Proofs.Derivation.DerivationAlgHom
import Proofs.General.AuxLemmas361
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixExists
import Proofs.IntermediateField.IntermediateFieldMvpolyIdealEq3
import Proofs.MvPolynomial.Mvpoly2
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq8
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyNeZero6
import Proofs.IntermediateField.IntermediateFieldValuationMvpoly
import Proofs.General.AuxLemmas437
import Proofs.General.AuxLemmas207
import Proofs.Matrix.MatrixAlgHom
import Proofs.IntermediateField.IntermediateFieldValuationMvpoly28
import Proofs.MvPolynomial.MvpolyIdealFinset3
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyLe9
import Proofs.General.AuxLemmas418
import Proofs.IntermediateField.IntermediateFieldValuationMvpoly27
import Proofs.General.AuxLemmas85

open aux_sym_5167

namespace aux_sym_7646.K

theorem aux_lem_8894 : D.AuxStruct313 where
  fld_1791 := D.aux_lem_6674
  aux_sym_2198 := D.aux_lem_8033
  fld_2729 := D.aux_lem_8984
  fld_546 := D.aux_lem_8511
  fld_2454 := D.aux_lem_29424
  components := D.aux_lem_16251
  fld_2312 := D.aux_lem_20921
  fld_2556 := D.aux_lem_10899
  fld_1071 := D.aux_lem_14066
  fld_1479 := D.aux_lem_8534
  fld_535 := D.aux_lem_13863
  aux_sym_2811 := D.aux_lem_1059

theorem aux_lem_24719 : G.AuxStruct82 where
  fld_142 := G.aux_lem_7613
  chartAt := G.aux_lem_1592
  fld_1859 := G.aux_lem_31041
  fld_1036 := G.aux_lem_11300
  aux_sym_2661 := G.aux_lem_15559
  fld_1239 := G.aux_lem_19643
  fld_2327 := G.aux_lem_9199
  fld_1140 := G.aux_lem_14227
  pick := G.aux_lem_16154
  inst := G.aux_lem_19662

theorem aux_lem_21572 : G.AuxStruct148 :=
  ⟨aux_lem_15955, aux_lem_1165.aux_sym_2457 aux_sym_6542, aux_lem_1165.fld_2162 aux_sym_6542 aux_lem_5789 (aux_lem_1165.aux_sym_2457 aux_sym_6542) B.aux_lem_5864.fld_2260⟩

theorem aux_lem_32666 : B.numberFieldMvpolyFinrankDef_20 := aux_lem_17976 aux_lem_344 aux_sym_7646.aux_lem_26824.1.fld_156

theorem aux_lem_17885 : D.auxDef_7014 := aux_lem_2380 aux_lem_344 (D.aux_lem_17595 aux_sym_6542 AuxNs5216.aux_lem_29639 B.aux_lem_33457
  (D.aux_lem_22796 aux_sym_6542 aux_sym_4033.aux_lem_25859.compactness AuxNs5216.aux_lem_418 (AuxNs2167 aux_sym_6542)))

end aux_sym_7646.K

namespace aux_sym_7646.AuxNs4344

theorem aux_sym_7363 : auxDef_10070 := aux_lem_25138 aux_sym_6542 aux_lem_1165 aux_lem_26214 aux_decl_455.1 (K.aux_lem_30073 K.aux_lem_32666)

theorem aux_lem_135 : BirationalCaseInternal.auxDef_4835 ∧ BirationalCaseInternal.AuxNs360 ∧ BirationalCaseInternal.AuxNs3857 :=
  B.aux_lem_28438 B.aux_lem_5864 B.aux_lem_20444 B.aux_sym_668 K.aux_lem_32666

theorem aux_lem_32496 : AuxNs6701.auxDef_10070 := fun a b ha hb =>
  D.aux_decl_186 a b ha (D.aux_lem_27085.fld_2968 D.aux_lem_1727 aux_decl_455.1 K.aux_lem_17885 a b ha hb)

theorem aux_lem_1531 : AuxNs6701.AuxNs1889 :=
  D.aux_lem_10032 D.aux_lem_1727 K.aux_lem_15955 D.aux_lem_27085 K.aux_lem_8894 D.aux_sym_6052 D.aux_sym_4789 B.aux_sym_668 K.aux_lem_17885

theorem aux_lem_1421 : GeneralTypeCaseInternal.AuxNs5196 := (G.aux_lem_28438 K.aux_lem_21572 K.aux_lem_24719).2 aux_lem_1531

theorem aux_lem_10220 : GeneralTypeCaseInternal.mvpolyIdealDef :=
  K.aux_lem_24719.inst K.aux_lem_21572 (K.aux_lem_24719.fld_142 K.aux_lem_21572) (K.aux_lem_24719.chartAt K.aux_lem_21572 (K.aux_lem_24719.fld_142 K.aux_lem_21572))

end aux_sym_7646.AuxNs4344
