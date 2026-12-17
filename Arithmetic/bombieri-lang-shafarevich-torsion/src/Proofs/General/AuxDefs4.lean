import Proofs.General.AuxDefs6
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs6
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation18

namespace aux_sym_7646

structure AuxStruct3 : Prop extends AuxStruct206 where
  cramer : AuxNs1834
  aux_sym_5969 : AuxNs1114
  aux_sym_9916 : AuxNs48
  fld_2043 : ringHomEvalDef_4
  solutions : sumDef_155
  reg : aux_sym_8954
  fld_1699 : auxDef_9113
  fld_2015 : auxDef_2363
  fld_2931 : auxDef_4491
  fld_1633 : algHomDef_56
  fld_484 : ringHomDef_35
  tangent : AuxNs332
  aux_sym_854 : auxDef_13762
  base : Base
  aux_sym_4809 : derivationAlgHomCoeffDef
  fld_2858 : derivationAlgHomComplexDef_5
  aux_sym_6014 : auxDef_14060
  aux_sym_3636 : complexDef_9
  aux_sym_9076 : AuxNs3918
  aux_sym_2625 : intermediateFieldNumberFieldMvpolyDef_5
  fld_1941 : matrixDetLinIndepDef_11
  fld_2114 : idealLocalRingDef_3
  fld_357 : localRingDef_9
  derive : auxDef_10453
  ratio : auxDef_5211
  fld_229 : idealRingHomEvalDef
  closure : AuxNs101
  fld_135 : algHomComapDef
  fld_1115 : auxDef_3903
  fld_2401 : auxDef_10600
  aux_sym_7134 : idealCardDef_3
  fld_20 : numberFieldDetFinrankDef
  aux_sym_939 : AuxNs5212
  aux_sym_10516 : aux_decl_493
  global : auxDef_12271
  fld_877 : derivationAlgHomSubalgebraDef_2
  aux_sym_7306 : aux_sym_4033.intermediateFieldDerivationAlgHomDef_6
  aux_sym_940 : aux_sym_4033.AuxNs99
  flow : aux_sym_4033.aux_decl_37
  fld_1370 : aux_sym_4033.matrixDetLinIndepDef_8
  fld_2861 : aux_sym_4033.finsetDef_181
  fld_997 : aux_sym_4033.derivationAlgHomSumDef
  aux_sym_8051 : aux_sym_4033.intermediateFieldDerivationMatrixDef_4
  aux_sym_10485 : aux_sym_4033.AuxNs96
  aux_sym_10284 : aux_sym_4033.numberFieldIdealFinsetDef_2
  fld_2969 : aux_sym_4033.numberFieldFinrankAlgHomDef_4
  aux_sym_7981 : aux_sym_4033.numberFieldMvpolyPolyDef_7
  dualBasis : aux_sym_4033.auxDef_13547
  aux_sym_7831 : aux_sym_4033.AuxNs279
  fld_2955 : aux_sym_4033.galoisNumberFieldFinrankDef_15

structure AuxStruct32 : Prop where
  aux_sym_7649 : aux_sym_9017.auxDef_12162
  aux_sym_9242 : aux_sym_9017.auxDef_14280
  aux_sym_1466 : aux_sym_9017.ringHomAlgHomProdDef
  aux_sym_9394 : aux_sym_9017.cardDef_144
  rel : aux_sym_9017.auxDef_3761
  aux_sym_7269 : aux_sym_9017.auxDef_10264
  aux_sym_4751 : aux_sym_9017.auxDef_5391
  pow : aux_sym_9017.auxDef_12860
  aux_sym_8626 : aux_sym_9017.auxDef_10968
  aux_sym_2442 : aux_sym_9017.auxDef_3520
  aux_sym_1028 : aux_sym_9017.aux_sym_5368

structure AuxStruct251 : Prop where
  rings : AuxStruct3 → AuxNs934
  fld_2570 : AuxStruct3 → auxDef_8173
  aux_sym_871 : AuxStruct3 → auxDef_8291
  aux_sym_2012 : AuxStruct3 → auxDef_7615
  fld_2549 : AuxStruct3 → auxDef_4847
  aux_sym_597 : AuxStruct3 → AuxNs5088
  aux_sym_2457 : AuxStruct3 → derivationMatrixDetDef_2
  fld_2260 : AuxStruct3 → localRingRingHomEvalDef
  patches : AuxStruct3 → auxDef_8173 → auxDef_4847 → derivationMatrixDetDef_2 → localRingRingHomEvalDef → intermediateFieldDef_32 → auxDef_9781
  fld_2916 : AuxStruct3 → AuxNs5088 → auxDef_12062
  fld_829 : AuxStruct3 → AuxNs5088 → auxDef_9342
  fld_372 : AuxStruct3 → AuxNs5088 → auxDef_6296
  aux_sym_7738 : AuxStruct3 → AuxNs2209
  aux_sym_8827 : AuxStruct3 → AuxNs2278
  null : AuxStruct3 → AuxNs3220
  fld_870 : AuxStruct3 → AuxNs2209 → derivationMvpolyMatrixDef
  fld_191 : AuxStruct3 → AuxNs2278 → AuxNs3220 → derivationMvpolyMatrixDef → AuxNs6670
  fld_861 : AuxStruct3 → AuxNs5088 → AuxNs6670 → auxDef_12282
  irred : AuxStruct3 → AuxStruct32 → auxDef_7465
  aux_sym_5970 : AuxStruct3 → AuxStruct32 → localRingRingHomEvalDef → auxDef_298
  fld_880 : AuxStruct3 → AuxStruct32 → auxDef_2640
  fld_2162 : AuxStruct3 → AuxStruct32 → derivationMatrixDetDef_2 → localRingRingHomEvalDef → aevalDef_27
  fld_1748 : AuxStruct3 → AuxStruct32 → auxDef_13400
  fld_2946 : AuxStruct3 → AuxStruct32 → auxDef_13400 → derivationDef_26
  aux_sym_5811 : AuxStruct3 → AuxStruct32 → auxDef_8291 → auxDef_13400 → derivationDef_26 → aux_sym_8435
  integral : AuxStruct3 → AuxStruct32 → derivationMatrixDetDef_2 → localRingRingHomEvalDef → aux_sym_8435 → Integral
  fld_2989 : AuxStruct3 → AuxStruct32 → auxDef_8173 → auxDef_7615 → Integral → aevalDef_33
  aux_sym_2534 : AuxStruct3 → AuxStruct32 → derivationMatrixDetDef_2 → aevalDef_27 → aevalDef_33 → AuxNs324
  aux_sym_3749 : AuxStruct3 → AuxStruct32 → AuxNs6310
  fld_1989 : AuxStruct3 → AuxStruct32 → ringHomDef_36
  aux_sym_3972 : AuxStruct3 → AuxStruct32 → AuxNs324 → AuxNs6310 → ringHomDef_36 → auxDef_1943
  aux_sym_4895 : AuxStruct3 → AuxStruct32 → intermediateFieldMvpolyAevalDef_8
  product : AuxStruct3 → AuxStruct32 → intermediateFieldMvpolyAevalDef_8 → AuxNs468
  root : AuxStruct3 → AuxStruct32 → AuxNs153
  aux_sym_5421 : AuxStruct3 → AuxStruct32 → auxDef_7465 → auxDef_298 → auxDef_2640 → aevalDef_27 → Integral → auxDef_1943 → AuxNs468 → AuxNs153 → AuxNs6593
  fld_2842 : AuxStruct3 → auxDef_8798
  aux_sym_4492 : AuxStruct3 → algHomComplexFrequentlyDef → mvpolyComplexDerivDef_4
  fld_1663 : AuxStruct3 → algHomComplexFrequentlyDef
  aux_sym_811 : AuxStruct3 → auxDef_10510
  fld_976 : AuxStruct3 → auxDef_8798 → mvpolyComplexDerivDef_4 → auxDef_10510 → algHomComplexNormDef_2
  fld_1985 : AuxStruct3 → auxDef_10510 → derivationMatrixRingHomDef_2
  connected : AuxStruct3 → auxDef_107
  bounded : AuxStruct3 → auxDef_8798 → mvpolyComplexDerivDef_4 → auxDef_10510 → auxDef_107 → integralMvpolyComplexDef_2 → aux_sym_388
  aux_sym_2343 : AuxStruct3 → auxDef_8798 → algHomComplexFrequentlyDef → algHomComplexAnalyticDef → algHomComplexEventuallyDef
  line : AuxStruct3 → auxDef_8798 → mvpolyComplexDerivDef_4 → algHomComplexFrequentlyDef → auxDef_10510 → algHomComplexAnalyticDef → AuxNs36
  fld_2442 : AuxStruct3 → auxDef_10510 → derivationComplexNormDef_2
  fld_2479 : AuxStruct3 → auxDef_8798 → mvpolyComplexDerivDef_4 → auxDef_10510 → sum_aux_2
  aux_sym_7280 : AuxStruct3 → algHomComplexNormDef_2 → sumDef_187
  fld_318 : AuxStruct3 → derivationMatrixRingHomDef
  fld_1882 : AuxStruct3 → aux_sym_10866 → AuxNs6593 → AuxNs934 → auxDef_9781 → auxDef_12062 → auxDef_9342 → auxDef_6296 → auxDef_12282 → mvpolyComplexDerivDef_4 → algHomComplexNormDef_2 → aux_sym_388 → derivationRingHomAlgHomDef_12
  fld_1059 : AuxStruct3 → AuxNs934 → auxDef_10510 → algHomComplexEventuallyDef → AuxNs36 → derivationComplexNormDef_2 → derivationMatrixRingHomDef → complexDef_22
  aux_sym_4501 : AuxStruct3 → ringHomAlgHomComplexDef_12
  fld_1463 : AuxStruct3 → ringHomAlgHomComplexDef_12 → derivationMatrixRingHomDef → complexDef_22 → auxDef_8913
  aux_sym_2882 : AuxStruct3 → AuxNs2660 → derivationRingHomAlgHomDef_12 → derivationMatrixRingHomDef_2 → sum_aux_2 → sumDef_187 → auxDef_8913 → matrixCoeffDef_4
  fld_162 : AuxStruct3 → matrixCoeffDef_4 → derivationMatrixCoeffDef_2
  fld_2023 : AuxStruct3 → algHomComapDef_7
  fld_1746 : AuxStruct3 → derivationMatrixCoeffDef_2 → algHomComapDef_7 → intermediateFieldAlgHomCoeffDef
  aux_sym_10329 : AuxStruct3 → intermediateFieldAlgHomCoeffDef → intermediateFieldMvpolyIdealDef_10
  aux_sym_9500 : AuxStruct3 → AuxNs2209 → auxDef_6399
  present : AuxStruct3 → AuxNs4714
  fld_1510 : AuxStruct3 → intermediateFieldAlgHomCoeffDef → numberFieldMvpolyFinrankDef_9 → numberFieldFinrankCoeffDef_3
  fld_310 : AuxStruct3 → auxDef_9437
  aux_sym_1822 : AuxStruct3 → idealDef_57
  fld_1999 : AuxStruct3 → numberFieldFinrankCoeffDef_2
  aux_sym_3781 : AuxStruct3 → auxDef_9437 → idealDef_57 → numberFieldFinrankCoeffDef_2 → auxDef_3405
  fld_2994 : AuxStruct3 → numberFieldFinrankIdealDef_6
  fld_852 : AuxStruct3 → numberFieldFinrankIdealDef_6 → numberFieldFinrankDef_105
  fld_1444 : AuxStruct3 → numberFieldCoeffDef
  reduce : AuxStruct3 → auxDef_3405 → numberFieldFinrankDef_105 → numberFieldCoeffDef → AuxNs428
  aux_sym_10878 : AuxStruct3 → numberFieldFinrankCoeffDef_3 → AuxNs428 → ∀ a b, 0 < a → 0 < b → AuxNs2143 a b

theorem aux_lem_19968 (f : aux_sym_4033.AuxStruct243) (x : aux_sym_4033.aux_decl_673) (aux_sym_9766 : aux_sym_4033.aux_sym_8701.complexContinuousDistDef) (aux_sym_2220 : derivationAlgHomSubalgebraDef_2) (l : AuxStruct147) (m : AuxStruct243)
    (t : AuxStruct213) : AuxStruct3 :=
  have k := aux_lem_18642 f l m
  have aux_sym_5702 := k.toAuxStruct246
  have gg := m.fld_1633 k
  have aux_sym_8265 := m.fld_484 k (m.fld_2931 k) gg
  have aux_sym_3644 := m.fld_2187 k.aux_sym_6299 f.lift
  have sl := m.aux_sym_854 k.aux_sym_6299
  have mm := t.fld_2114 aux_sym_5702
  have cl := t.closure k.field
  have fl := t.fld_135 k mm cl
  have aux_sym_5026 := t.ratio aux_sym_5702 t.fld_1941 (t.constant aux_sym_5702)
  have sf := t.fld_1115 k (t.sep aux_sym_5702 t.fld_1941 mm aux_sym_5026
    (t.fld_2190 aux_sym_5702 t.fld_1941 t.derive (t.aux_sym_4199 aux_sym_5702) (t.fld_229 t.fld_1941))) cl fl
  have st := t.aux_sym_472 k fl sf (t.aux_sym_1799 k.aux_sym_6299) (t.aux_sym_2624 k.aux_sym_6299) (t.aux_sym_8328 k.aux_sym_6299)
  have ta := t.aux_sym_939 k f.aux_sym_10284 gg (t.fld_357 aux_sym_5702) m.aux_sym_2625
  have sz := t.aux_sym_10516 k.aux_sym_6299 f.aux_sym_10284
  ⟨k, l.cramer, l.aux_sym_5969, l.aux_sym_9916 k.sat k.gen k.field l.cramer l.aux_sym_5969, l.fld_2043 k.gen l.cramer, l.solutions k.gen,
    l.reg k.gen (l.free k.gen) (l.aux_sym_8922 k.gen) l.fld_868, m.fld_1699 k, m.fld_2015 k, m.fld_2931 k, gg, aux_sym_8265,
    m.tangent k (m.fld_2015 k), sl, m.base k f.aux_sym_7306 aux_sym_3644 sl, m.aux_sym_4809 k (m.fld_1699 k) (m.fld_2931 k) aux_sym_3644 sl x.fld_2861,
    m.fld_2858 f.flow, m.aux_sym_6014 k, m.aux_sym_3636 aux_sym_9766, m.aux_sym_9076 k.aux_sym_6299 f.aux_sym_10485 f.fld_2969 f.aux_sym_7981, m.aux_sym_2625, t.fld_1941,
    mm, t.fld_357 aux_sym_5702, t.derive, aux_sym_5026, t.fld_229 t.fld_1941, cl, fl, sf, t.fld_2401 k st (t.fld_1399 k (m.fld_2015 k)),
    t.aux_sym_7134 k st, t.fld_20 k.aux_sym_6299 f.aux_sym_7306 f.aux_sym_7981 m.aux_sym_2625, ta, sz,
    t.global k f.aux_sym_10284 f.fld_2969 f.glue aux_sym_8265 fl sf ta sz, aux_sym_2220, f.aux_sym_7306, f.aux_sym_940, f.flow, f.fld_1370, x.fld_2861,
    x.fld_997, x.aux_sym_8051, f.aux_sym_10485, f.aux_sym_10284, f.fld_2969, f.aux_sym_7981, f.dualBasis f.reduced,
    f.aux_sym_7831 f.aux_sym_10284 (f.dualBasis f.reduced) (f.traceDual f.aux_sym_10284) f.fld_2197, f.fld_2955⟩

theorem aux_lem_30206 (o : AuxStruct3) (u : AuxStruct32) (q : AuxStruct251) (aux_sym_8532 : aux_sym_10866) (h_step_54238 : intermediateFieldDef_32) (h_step_43122 : integralMvpolyComplexDef_2)
    (h_step_16637 : algHomComplexAnalyticDef) (h_step_33201 : AuxNs2660) : intermediateFieldAlgHomCoeffDef ∧ intermediateFieldMvpolyIdealDef_10 :=
  have h_step_42898 := q.rings o
  have h_step_22267 := q.fld_2570 o
  have h_step_5241 := q.aux_sym_871 o
  have h_step_33424 := q.aux_sym_2012 o
  have h_step_10673 := q.fld_2549 o
  have h_step_8058 := q.aux_sym_597 o
  have h_step_6892 := q.aux_sym_2457 o
  have h_step_47495 := q.fld_2260 o
  have h_step_46813 := q.patches o h_step_22267 h_step_10673 h_step_6892 h_step_47495 h_step_54238
  have h_step_35158 := q.fld_2916 o h_step_8058
  have h_step_55819 := q.fld_829 o h_step_8058
  have h_step_6132 := q.fld_372 o h_step_8058
  have h_step_347 := q.aux_sym_7738 o
  have h_step_28906 := q.aux_sym_8827 o
  have h_step_1423 := q.null o
  have h_step_10373 := q.fld_870 o h_step_347
  have h_step_7737 := q.fld_191 o h_step_28906 h_step_1423 h_step_10373
  have h_step_28301 := q.fld_861 o h_step_8058 h_step_7737
  have h_step_50397 := q.irred o u
  have h_step_35277 := q.aux_sym_5970 o u h_step_47495
  have h_step_41726 := q.fld_880 o u
  have h_step_55033 := q.fld_2162 o u h_step_6892 h_step_47495
  have h_step_10243 := q.fld_1748 o u
  have h_step_11891 := q.fld_2946 o u h_step_10243
  have h_step_50921 := q.aux_sym_5811 o u h_step_5241 h_step_10243 h_step_11891
  have h_step_54009 := q.integral o u h_step_6892 h_step_47495 h_step_50921
  have h_step_26626 := q.fld_2989 o u h_step_22267 h_step_33424 h_step_54009
  have h_step_32199 := q.aux_sym_2534 o u h_step_6892 h_step_55033 h_step_26626
  have h_step_1942 := q.aux_sym_3749 o u
  have h_step_11237 := q.fld_1989 o u
  have h_step_13272 := q.aux_sym_3972 o u h_step_32199 h_step_1942 h_step_11237
  have h_step_7042 := q.aux_sym_4895 o u
  have h_step_45056 := q.product o u h_step_7042
  have hRoot := q.root o u
  have h_step_53597 := q.aux_sym_5421 o u h_step_50397 h_step_35277 h_step_41726 h_step_55033 h_step_54009 h_step_13272 h_step_45056 hRoot
  have h_step_19566 := q.fld_2842 o
  have h_step_1657 := q.aux_sym_4492 o (q.fld_1663 o)
  have h_step_5926 := q.fld_1663 o
  have h_step_2541 := q.aux_sym_811 o
  have h_step_10097 := q.fld_976 o h_step_19566 h_step_1657 h_step_2541
  have h_step_37612 := q.fld_1985 o h_step_2541
  have h_step_16628 := q.connected o
  have h_step_35048 := q.bounded o h_step_19566 h_step_1657 h_step_2541 h_step_16628 h_step_43122
  have h_step_41511 := q.aux_sym_2343 o h_step_19566 h_step_5926 h_step_16637
  have h_step_49374 := q.line o h_step_19566 h_step_1657 h_step_5926 h_step_2541 h_step_16637
  have h_step_10346 := q.fld_2442 o h_step_2541
  have h_step_25175 := q.fld_2479 o h_step_19566 h_step_1657 h_step_2541
  have h_step_30041 := q.aux_sym_7280 o h_step_10097
  have h_step_55801 := q.fld_318 o
  have h_step_42223 := q.fld_1882 o aux_sym_8532 h_step_53597 h_step_42898 h_step_46813 h_step_35158 h_step_55819 h_step_6132 h_step_28301 h_step_1657 h_step_10097 h_step_35048
  have h_step_19394 := q.fld_1059 o h_step_42898 h_step_2541 h_step_41511 h_step_49374 h_step_10346 h_step_55801
  have h_step_24006 := q.aux_sym_4501 o
  have h_step_43113 := q.fld_1463 o h_step_24006 h_step_55801 h_step_19394
  have h_step_48883 := q.aux_sym_2882 o h_step_33201 h_step_42223 h_step_37612 h_step_25175 h_step_30041 h_step_43113
  have h_step_47636 := q.fld_162 o h_step_48883
  have h_step_8401 := q.fld_2023 o
  have h_step_34768 := q.fld_1746 o h_step_47636 h_step_8401
  have h_step_9450 := q.aux_sym_10329 o h_step_34768
  ⟨h_step_34768, h_step_9450⟩

theorem aux_lem_25138 (o : AuxStruct3) (q : AuxStruct251) (t : AuxStruct213) (h_step_34768 : intermediateFieldAlgHomCoeffDef) (h_step_6466 : numberFieldMvpolyFinrankDef_9) : auxDef_10070 :=
  have h_step_8446 := q.fld_1510 o h_step_34768 h_step_6466
  have h_step_48210 := q.fld_310 o
  have h_step_55633 := q.aux_sym_1822 o
  have h_step_38875 := q.fld_1999 o
  have h_step_17932 := q.aux_sym_3781 o h_step_48210 h_step_55633 h_step_38875
  have h_step_5436 := q.fld_2994 o
  have h_step_20559 := q.fld_852 o h_step_5436
  have h_step_37516 := q.fld_1444 o
  have h_step_7846 := q.reduce o h_step_17932 h_step_20559 h_step_37516
  have h_step_53437 := q.aux_sym_10878 o h_step_8446 h_step_7846
  fun a b ha hb =>
    have h := t.aux_sym_4823 o.toAuxStruct206 o.fld_2969 o.fld_484 o.aux_sym_7134 o.global a b ha (h_step_53437 a b ha hb)
    ⟨t.aux_sym_5641 a b h, h⟩

end aux_sym_7646
