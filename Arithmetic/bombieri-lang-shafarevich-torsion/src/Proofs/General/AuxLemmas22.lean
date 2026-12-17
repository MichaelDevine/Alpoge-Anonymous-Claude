import Proofs.General.AuxLemmas274
import Proofs.NumberField.NumberFieldMvpolyFinrank45
import Proofs.MvPolynomial.MvpolyIdealRingHomEq7
import Proofs.General.AuxLemmas76
import Proofs.MvPolynomial.MvpolyMatrixDet50
import Proofs.MvPolynomial.Mvpoly5
import Proofs.General.AuxLemmas239
import Proofs.Computability.Computable16
import Proofs.MvPolynomial.MvpolyFilterFinset
import Proofs.Polynomial.PolyFilterCoeff
import Proofs.MvPolynomial.MvpolyRingHomOptionEq
import Proofs.General.AuxLemmas195
import Proofs.MvPolynomial.MvpolyIdealAlgHomEq
import Proofs.IntermediateField.IntermediateFieldAlgHomFilter
import Proofs.MvPolynomial.MvpolySum
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixEq11
import Proofs.MvPolynomial.MvpolyPolyAlgHom21
import Proofs.General.ExpLogLe4
import Proofs.General.AuxLemmas421
import Proofs.MvPolynomial.MvpolyComputableFinset2
import Proofs.MvPolynomial.MvpolyIdealLocalRingEq2
import Proofs.MvPolynomial.MvpolyPolyComplex
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyLe4
import Proofs.NumberField.NumberFieldMvpolyFinrankLe11
import Proofs.MvPolynomial.MvpolyMatrixComplexLe7
import Proofs.Finrank.FinrankInnerProdNormLe
import Proofs.Galois.GaloisNumberFieldMatrixLe
import Proofs.NumberField.NumberFieldFinrankComputable2
import Proofs.NumberField.NumberFieldMvpolyMatrixLe21
import Proofs.NumberField.NumberFieldMvpolyFinrank19
import Proofs.NumberField.NumberFieldValuationMvpoly10
import Proofs.NumberField.NumberFieldValuationMvpolyLe3
import Proofs.General.Exp
import Proofs.NumberField.NumberFieldMvpolyFinrankLe20
import Proofs.Matrix.MatrixDetComplex3
import Proofs.General.AuxLemmas68
import Proofs.General.AuxLemmas379
import Proofs.Complex.ComplexSum2
import Proofs.Complex.ComplexOption
import Proofs.General.AuxLemmas245
import Proofs.General.AuxLemmas43
import Proofs.Complex.ComplexComputable4
import Proofs.NumberField.NumberFieldPlaceFinrank12
import Proofs.NumberField.NumberFieldMvpolyMatrix66
import Proofs.MvPolynomial.MvpolyMatrixLocalRingEq
import Proofs.NumberField.NumberFieldMvpolyFinrank41
import Proofs.NumberField.NumberFieldMvpolyFinrank51
import Proofs.IntermediateField.IntermediateFieldDerivationMatrixEq

namespace aux_sym_4033.aux_sym_7037

theorem aux_lem_14743 : AuxStruct97 where
  C0 := aux_lem_28129
  C1 := aux_lem_5751
  aux_sym_2246 := aux_lem_26087
  aux_sym_6164 := aux_lem_24800
  aux_sym_8862 := aux_lem_13862
  aux_sym_11020 := aux_lem_21295
  aux_sym_10324 := aux_lem_18302
  aux_sym_6541 := aux_lem_21831
  aux_sym_2359 := aux_lem_24362
  AuxNs4347 := aux_lem_21811
  aux_sym_1531 := aux_lem_15690
  D1 := aux_lem_21345
  D2 := aux_lem_4763
  aux_sym_753 := aux_lem_10744
  aux_sym_4567 := aux_lem_5518
  aux_sym_8961 := aux_lem_20827
  aux_sym_8256 := aux_lem_31559
  aux_sym_542 := aux_lem_23038
  aux_sym_4637 := aux_lem_19586
  AuxNs4242 := aux_lem_17027
  fld_712 := aux_lem_11392
  AuxNs3280 := aux_lem_14384
  aux_sym_10177 := aux_lem_19686
  aux_sym_7522 := aux_lem_1915
  aux_sym_7054 := aux_lem_7500
  aux_sym_3454 := aux_lem_25751
  AuxNs1373 := aux_lem_1967

theorem aux_lem_1165 : AuxStruct251 where
  aux_sym_9284 := aux_lem_28782
  aux_sym_4884 := aux_lem_10309
  aux_sym_6486 := aux_lem_21264
  aux_sym_10036 := aux_lem_1491
  aux_sym_3210 := aux_lem_20080
  aux_sym_9690 := aux_lem_2569
  aux_sym_787 := aux_lem_12018
  AuxNs3231 := aux_lem_16685

theorem aux_lem_26824 : aux_decl_673 :=
  have a := aux_lem_25859
  have x := aux_lem_4964
  have l := aux_lem_20444
  ⟨x.fld_2861 a.compactness, x.fld_997 a.aux_sym_8805,
    x.fld_156 a.aux_sym_8020 (x.reg a.evaluation l.aux_sym_7306) x.fld_1447, x.aux_sym_8051 a.aux_sym_5960 l.aux_sym_7306,
    x.fld_877 a.aux_sym_5028 a.aux_sym_1015
      (x.aux_sym_1781 a.aux_sym_4316 a.aux_sym_1723 a.aux_sym_10591 a.aux_sym_8161 l.aux_sym_7306) (x.fld_2664 a.aux_sym_5244)
      (x.below a.aux_sym_8483 a.aux_sym_8731 (x.aux_sym_1762 a.aux_sym_6648)) x.aux_sym_7596⟩

theorem aux_sym_1114 : numberFieldMvpolyFinrankDef_57 ∧ AuxNs3606 ∧ auxDef_4835 ∧ AuxNs20 :=
  have l := aux_lem_20444
  aux_lem_28438 aux_lem_15626 aux_lem_30759 aux_lem_16918 aux_lem_1165 aux_lem_14743 (aux_lem_18093 aux_sym_5167.AuxNs5216.aux_lem_418 aux_lem_25859.compactness)
    (aux_lem_32339 aux_lem_28129 aux_lem_5751 (aux_lem_21811 aux_lem_5751) (aux_lem_8506 (aux_lem_13862 aux_lem_5751)) aux_sym_5167.AuxNs395.aux_lem_10243) (aux_lem_17677 aux_sym_41 l aux_lem_26824)
    l.fld_439 (l.fld_1029 l.fld_439) l.fld_1699 l.aux_sym_10284 l.fld_2969 (l.fld_2135 l.fld_439)
    (l.traceDual l.aux_sym_10284) l.fld_2197

theorem aux_sym_1571 : numberFieldMvpolyFinrankDef_57 := aux_sym_1114.1
theorem aux_sym_10885 : AuxNs3606 := aux_sym_1114.2.1
theorem aux_sym_4823 : auxDef_4835 := aux_sym_1114.2.2.1
theorem aux_decl_297 : AuxNs20 := aux_sym_1114.2.2.2
theorem aux_sym_5348 : auxDef_10500 :=
  aux_lem_15997 aux_lem_28129 aux_lem_20444.fld_439 (aux_lem_7690 aux_lem_20444.fld_439) (aux_lem_25751 aux_lem_20444.fld_2969) aux_sym_1571
theorem aux_lem_293 : AuxStruct184 :=
  have l := aux_lem_20444
  have aux_sym_6682 := l.fld_439
  have ge := l.aux_sym_3431 (l.fld_338 l.fld_1699 aux_sym_6682 (l.fld_1029 aux_sym_6682) (aux_lem_17677 aux_sym_41 l aux_lem_26824) aux_lem_26824.fld_156 l.fld_2969
    (l.aux_sym_9076 aux_sym_6682 l.aux_sym_10485 l.fld_2969 l.aux_sym_7981))
  aux_lem_6686 aux_sym_6682 l.aux_sym_10284 (l.fld_2135 aux_sym_6682) l.aux_sym_2240 (l.aux_sym_8214 aux_sym_6682 l.aux_sym_10284 l.fld_2969 (l.aux_sym_792 l.fld_1699 aux_sym_6682 l.aux_sym_10284)
    (l.fld_2135 aux_sym_6682) (l.fld_1759 aux_sym_6682) (l.aux_sym_7831 l.aux_sym_10284 (l.dualBasis l.reduced) (l.traceDual l.aux_sym_10284) l.fld_2197)
    l.fld_2955 ge)

end aux_sym_4033.aux_sym_7037

namespace aux_sym_4033.AuxNs954

theorem aux_sym_1571 : numberFieldMvpolyFinrankDef_57 := aux_sym_7037.aux_sym_1571
theorem aux_sym_10885 : AuxNs3606 := aux_sym_7037.aux_sym_10885
theorem aux_sym_4823 : auxDef_4835 := aux_sym_7037.aux_sym_4823
theorem aux_decl_297 : AuxNs20 := aux_sym_7037.aux_decl_297
theorem aux_sym_5348 : auxDef_10500 := aux_sym_7037.aux_sym_5348
theorem aux_lem_293 : AuxStruct184 := aux_sym_7037.aux_lem_293

end aux_sym_4033.AuxNs954
