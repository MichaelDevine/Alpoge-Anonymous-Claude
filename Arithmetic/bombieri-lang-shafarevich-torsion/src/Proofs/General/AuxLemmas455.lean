import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix19
import Proofs.MvPolynomial.MvpolyAlgHomAeval
import Proofs.MvPolynomial.MvpolyIdealAlgHom5
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix12
import Proofs.MvPolynomial.MvpolyIdealRingHomIff3
import Proofs.MvPolynomial.MvpolyComplexEval4
import Proofs.Complex.ComplexOptionSum3
import Proofs.General.Option
import Proofs.MvPolynomial.MvpolyComplex4
import Proofs.IntermediateField.IntermediateFieldAlgHomEventually
import Proofs.General.RingHomSumIff
import Proofs.Computability.ComputableFinsetSumLe
import Proofs.MvPolynomial.MvpolyIdealRingHom24
import Proofs.NumberField.NumberFieldMvpolyAlgHom4
import Proofs.NumberField.NumberFieldMvpolyMatrixEq17
import Proofs.MvPolynomial.MvpolyRingHomAlgHom20
import Proofs.NumberField.NumberFieldMvpolyIdealExists
import Proofs.NumberField.NumberFieldValuationMvpoly8
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly27
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyNeZero6
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyIff
import Proofs.Computability.Computable40
import Proofs.General.AlgHom11
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyNonempty
import Proofs.MvPolynomial.Mvpoly16
import Proofs.General.AuxLemmas473
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly34
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly40
import Proofs.General.AuxLemmas345
import Proofs.General.AuxLemmas22
import Proofs.General.AuxLemmas225
import Proofs.IntermediateField.IntermediateFieldMvpolyFinset

open aux_sym_4033.aux_sym_7037

namespace aux_sym_7646.K

theorem aux_lem_8168 : C.AuxStruct295 where
  gauge := C.aux_lem_20416
  fld_1156 := C.aux_lem_27413
  aux_sym_7512 := C.aux_lem_6644
  fld_8 := C.aux_lem_16056
  fld_2531 := C.aux_lem_32369
  fld_1542 := C.aux_lem_13008
  fld_743 := C.aux_lem_8638
  fld_513 := C.aux_lem_32833
  fld_1565 := C.aux_lem_1629
  fld_138 := C.aux_lem_25375
  fld_2567 := C.aux_lem_3526
  fld_953 := C.aux_lem_27095
  fld_2893 := C.aux_lem_33035
  fld_1766 := C.aux_lem_5975
  fld_846 := C.aux_lem_22227
  fld_1212 := C.aux_lem_3322
  fld_2009 := C.aux_lem_1080
  fld_2740 := C.aux_lem_8290
  fld_669 := C.aux_lem_8490
  fld_1034 := C.aux_lem_14613
  fld_184 := C.aux_lem_8319
  fld_1951 := C.aux_lem_27755
  fld_1535 := C.aux_lem_16260
  effective := C.aux_lem_4485
  inst := C.aux_lem_19662

theorem aux_lem_27415 : C.AuxStruct259 :=
  have o := aux_sym_6542
  have e := E.aux_lem_26699
  have l := E.aux_lem_14743
  have b := B.aux_lem_20444
  have aux_sym_6407 := B.aux_lem_5864
  have aux_sym_1545 := l.fld_1722 o e
  have aux_sym_8265 := b.fld_2073 aux_sym_6407
  have ib := b.fld_2723 aux_sym_6407
  have ge := AuxNs2186.Top.aux_lem_8670 (AuxNs2186.aux_sym_1643 aux_sym_4033.aux_lem_25859.aux_sym_5960)
  ⟨aux_sym_6407, e, aux_sym_1545, l.conductor o e aux_sym_1545 (l.fld_825 o e), l.aux_sym_710 o e, l.fld_2000 o e, l.fld_2266 o e aux_sym_1545,
    l.fld_871 o e (l.fld_465 o e), l.fld_465 o e, l.fld_1437 o e, l.fld_206 o e, ib, aux_sym_8265, b.fld_577 aux_sym_6407, b.aux_sym_3110 aux_sym_6407,
    b.fld_275 aux_sym_6407 aux_sym_8265 (b.fld_577 aux_sym_6407) (b.aux_sym_7485 aux_sym_6407) (b.fld_731 aux_sym_6407 (b.fld_2552 aux_sym_6407 ib)) (b.fld_1861 aux_sym_6407),
    aux_lem_1165.aux_sym_5970 o aux_lem_5789 aux_sym_6407.fld_2260, aux_lem_1165.fld_2162 o aux_lem_5789 (aux_lem_1165.aux_sym_2457 o) aux_sym_6407.fld_2260,
    aux_sym_4033.aux_lem_20444.traceDual o.aux_sym_10284, aux_sym_4033.aux_lem_7649.hull aux_sym_4033.aux_lem_7649.fld_277, ge.1, ge.2.2⟩

theorem aux_lem_8590 : C.AuxStruct91 :=
  have f := E.aux_lem_5914
  have l := E.aux_lem_14743
  ⟨f, l.fld_889 f, l.fld_251 f, l.fld_716 f (l.fld_889 f) (l.fld_251 f)⟩

theorem aux_lem_11141 : intermediateFieldEventuallyFilterDef :=
  aux_lem_18302 E.aux_lem_26699.sized E.aux_lem_26699.fld_1767 (aux_lem_18093 aux_sym_5167.AuxNs5216.aux_lem_418 aux_sym_4033.aux_lem_25859.compactness)

theorem aux_lem_3182 : numberFieldFinrankLogDef_19 := aux_lem_32339 aux_lem_28129 aux_lem_5751 (aux_lem_21811 aux_lem_5751) (aux_lem_8506 E.aux_lem_26699.fld_1723) aux_sym_5167.AuxNs395.aux_lem_10243

end aux_sym_7646.K

namespace aux_sym_7646.AuxNs4344

theorem aux_decl_186 : AuxNs403 :=
  have z := aux_sym_4033.aux_lem_25859
  K.aux_sym_9993.aux_lem_29332 aux_sym_6542 E.aux_lem_26699 E.aux_lem_5914 E.aux_lem_14743 (aux_lem_2229 aux_sym_6542) (aux_lem_26214.aux_sym_8328 aux_sym_6542.aux_sym_6299)
    (aux_lem_26214.fld_1399 aux_sym_6542.toAuxStruct206 aux_sym_6542.fld_2015) ⟨aux_lem_11968, aux_lem_31884 aux_sym_4033.aux_lem_20444 (aux_lem_4964.fld_2668 z.aux_sym_10591
      (aux_sym_5167.AuxNs5459.aux_sym_7389.aux_sym_4562 z.aux_sym_1723 z.aux_sym_4316)) aux_lem_6384 aux_lem_20444,
      aux_lem_17677 aux_sym_4033.aux_lem_20444 aux_sym_7646.aux_lem_26824.1 (aux_sym_4033.aux_sym_8701.aux_lem_24328 aux_sym_4033.aux_sym_8701.aux_lem_28469) aux_sym_7646.aux_lem_26824.2 aux_lem_6384 aux_lem_20444, K.aux_lem_11141⟩
    aux_decl_455.1 K.aux_lem_344 K.aux_lem_3182 B.aux_lem_5864.fld_2042 B.aux_lem_5864.aux_sym_8186 F.aux_lem_336

theorem aux_sym_2811 : FieldCaseInternal.AuxNs1889 := (F.aux_lem_28438 B.aux_lem_5864.aux_sym_8186 F.aux_lem_336).2.2
  (K.AuxStruct27.aux_lem_19710 K.aux_lem_27415 K.aux_lem_8590 K.aux_lem_8168 (E.aux_lem_14743.search E.aux_lem_5914) B.aux_sym_668 K.aux_lem_344 K.aux_lem_11141 K.aux_lem_3182)

theorem aux_decl_297 : GeneralTypeCaseInternal.AuxNs20 := (G.aux_lem_28438 K.aux_lem_21572 K.aux_lem_24719).1 aux_sym_2811

end aux_sym_7646.AuxNs4344
