import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation7
import Proofs.General.AuxDefs14

namespace aux_sym_7646

structure AuxStruct147 : Prop where
  fld_1568 : idealRingHomEvalDef_2
  fld_154 : mvpolyRingHomEvalDef_6
  fld_1374 : linearMapIdealAlgHomDef
  fld_2864 : aux_sym_4033.derivationMvpolyMatrixDef_4 → matrixIdealRingHomDef_3
  fld_939 : aux_sym_4033.derivationMvpolyMatrixDef_4 → idealRingHomEvalDef_2 → matrixIdealRingHomDef_3 → matrixIdealRingHomDef_2
  fld_35 : aux_sym_4033.derivationMvpolyMatrixDef_4 → mvpolyRingHomEvalDef_6 → matrixIdealRingHomDef_3 → auxDef_14201
  cramer : AuxNs1834
  aux_sym_5969 : AuxNs1114
  fld_1914 : AuxNs1114 → idealEvalDef
  radical : idealRingHomEvalDef_2 → mvpolyRingHomEvalDef_6 → linearMapIdealAlgHomDef → idealEvalDef → AuxNs320
  aux_sym_9916 : idealRingHomEvalDef_2 → mvpolyRingHomEvalDef_6 → linearMapIdealAlgHomDef → AuxNs1834 → AuxNs1114 → AuxNs48
  fld_2043 : mvpolyRingHomEvalDef_6 → AuxNs1834 → ringHomEvalDef_4
  aux_sym_8135 : idealRingHomEvalDef_2 → mvpolyRingHomEvalDef_6 → auxDef_4815
  solutions : mvpolyRingHomEvalDef_6 → sumDef_155
  free : mvpolyRingHomEvalDef_6 → aux_sym_311
  aux_sym_8922 : mvpolyRingHomEvalDef_6 → AuxNs1717
  fld_868 : idealDef_5
  reg : mvpolyRingHomEvalDef_6 → aux_sym_311 → AuxNs1717 → idealDef_5 → aux_sym_8954
  fld_571 : mvpolyRingHomEvalDef_6 → AuxNs320 → AuxNs48 → auxDef_4815 → sumDef_155 → aux_sym_8954 → auxDef_5801
  fld_2736 : idealRingHomEvalDef_2 → mvpolyRingHomEvalDef_6 → AuxNs1834 → AuxNs320 → ringHomEvalDef_4 → auxDef_4815 → sumDef_155 → aux_sym_8954 → auxDef_5801 → algHomDef_259
  fld_925 : idealRingHomEvalDef_2 → mvpolyRingHomEvalDef_6 → linearMapIdealAlgHomDef → AuxNs320 → sumDef_155 → aux_sym_8954 → algHomDef_259 → algHomDef_161
  fld_947 : aux_sym_4033.derivationMvpolyMatrixDef_4 → idealRingHomEvalDef_2 → mvpolyRingHomEvalDef_6 → linearMapIdealAlgHomDef → matrixIdealRingHomDef_3 → matrixIdealRingHomDef_2 → auxDef_14201 → submoduleRingHomDef
  fld_2355 : idealRingHomEvalDef_2 → mvpolyRingHomEvalDef_6 → AuxNs1834 → ringHomEvalDef_4 → ringHomDef_46
  fld_2374 : mvpolyRingHomEvalDef_6 → ringHomDef_21
  aux_sym_9210 : idealRingHomEvalDef_2 → mvpolyRingHomEvalDef_6 → sumDef_155 → aux_sym_8954 → AuxNs4601
  fld_4 : idealRingHomEvalDef_2 → mvpolyRingHomEvalDef_6 → AuxNs48 → submoduleIdealDef_2
  aux_sym_7565 : AuxStruct121
  divides : AuxNs1114 → AuxStruct121 → auxDef_3593
  fld_2235 : mvpolyRingHomEvalDef_6 → idealEvalDef → auxDef_3593 → idealComplexNormDef → complexNormEvalDef
  fld_1703 : mvpolyRingHomEvalDef_6 → AuxNs320 → complexNormEvalDef → mvpolyComplexEvalDef_35

structure AuxStruct246 : Prop where
  subst : aux_sym_4033.derivationMvpolyMatrixDef_4
  sat : idealRingHomEvalDef_2
  gen : mvpolyRingHomEvalDef_6
  field : linearMapIdealAlgHomDef
  move : matrixIdealRingHomDef_3
  fld_939 : matrixIdealRingHomDef_2
  smooth : auxDef_14201
  fld_1914 : idealEvalDef
  radical : AuxNs320
  aux_sym_8135 : auxDef_4815
  fld_925 : algHomDef_161
  nice : submoduleRingHomDef
  fld_2355 : ringHomDef_46
  fld_2374 : ringHomDef_21
  aux_sym_9210 : AuxNs4601
  fld_4 : submoduleIdealDef_2

structure AuxStruct206 : Prop extends AuxStruct246 where
  aux_sym_6299 : derivationMvpolyMatrixDef_5
  aux_sym_6351 : submoduleCoeffDef_2
  aux_sym_3187 : derivationMatrixDetDef_13

structure AuxStruct243 : Prop where
  fld_2590 : derivationMvpolyMatrixDef_5
  fld_975 : submoduleCoeffDef_2
  fld_639 : derivationMatrixDetDef_13
  fld_1699 : AuxStruct206 → auxDef_9113
  fld_2015 : AuxStruct206 → auxDef_2363
  fld_2931 : AuxStruct206 → auxDef_4491
  fld_1633 : AuxStruct206 → algHomDef_56
  fld_484 : AuxStruct206 → auxDef_4491 → algHomDef_56 → ringHomDef_35
  tangent : AuxStruct206 → auxDef_2363 → AuxNs332
  fld_2187 : derivationMvpolyMatrixDef_5 → aux_sym_4033.Lift → auxDef_3702
  aux_sym_854 : derivationMvpolyMatrixDef_5 → auxDef_13762
  base : AuxStruct206 → aux_sym_4033.intermediateFieldDerivationAlgHomDef_6 → auxDef_3702 → auxDef_13762 → Base
  aux_sym_4809 : AuxStruct206 → auxDef_9113 → auxDef_4491 → auxDef_3702 → auxDef_13762 → aux_sym_4033.finsetDef_181 → derivationAlgHomCoeffDef
  fld_2858 : aux_sym_4033.aux_decl_37 → derivationAlgHomComplexDef_5
  aux_sym_6014 : AuxStruct206 → auxDef_14060
  aux_sym_3636 : aux_sym_4033.aux_sym_8701.complexContinuousDistDef → complexDef_9
  positive : aux_sym_4033.matrixDetLinIndepDef_8 → auxDef_14060 → aux_sym_368
  fld_1529 : AuxStruct206 → derivationAlgHomComplexDef_5 → auxDef_14060 → derivationComplexDef_3
  fld_2051 : AuxStruct206 → aux_sym_4033.matrixDetLinIndepDef_8 → derivationAlgHomComplexDef_5 → auxDef_14060 → matrixDetComplexDef_66
  aux_sym_1909 : aux_sym_4033.aux_decl_37 → auxDef_14060 → complexDef_9 → auxDef_5298
  aux_sym_4046 : AuxStruct206 → aux_sym_4033.matrixDetLinIndepDef_8 → auxDef_5298 → AuxNs1271
  core : AuxStruct206 → auxDef_9113 → aux_sym_4033.intermediateFieldDerivationAlgHomDef_6 → aux_sym_4033.AuxNs99 → aux_sym_368 → derivationComplexDef_3 → matrixDetComplexDef_66 → AuxNs1271 → aux_sym_4033.intermediateFieldDerivationMatrixDef_4 →
    derivationAlgHomSubalgebraDef_2 → Core
  fld_1297 : AuxStruct206 → auxDef_9113 → aux_sym_4033.intermediateFieldDerivationAlgHomDef_6 → Core → derivationMatrixDetDef_9
  aux_sym_668 : AuxStruct206 → aux_sym_4033.intermediateFieldDerivationAlgHomDef_6 → auxDef_13762 → Base → aux_sym_4033.algHomComapDef_2 → aux_sym_4033.derivationAlgHomSumDef → derivationMatrixDetDef_9 → derivationAlgHomCoeffDef → AuxNs1184
  aux_sym_9076 : derivationMvpolyMatrixDef_5 → aux_sym_4033.AuxNs96 → aux_sym_4033.numberFieldFinrankAlgHomDef_4 → aux_sym_4033.numberFieldMvpolyPolyDef_7 → AuxNs3918
  aux_sym_2625 : intermediateFieldNumberFieldMvpolyDef_5
  aux_sym_3431 : AuxStruct206 → auxDef_9113 → AuxNs1184 → aux_sym_4033.intermediateFieldNumberFieldFinrankDef_38 → aux_sym_4033.numberFieldFinrankAlgHomDef_4 → AuxNs3918 → intermediateFieldNumberFieldMvpolyDef_5 → AuxStruct92
  aux_sym_4193 : AuxStruct206 → ringHomDef_35 → algHomDef_56 → AuxNs332 → derivationAlgHomComplexDef_5 → auxDef_14060 → mvpolyComplexEvalDef_35 → auxDef_10248

structure AuxStruct213 : Prop where
  fld_1941 : matrixDetLinIndepDef_11
  fld_2114 : AuxStruct246 → idealLocalRingDef_3
  fld_357 : AuxStruct246 → localRingDef_9
  derive : auxDef_10453
  aux_sym_4199 : AuxStruct246 → auxDef_248
  constant : AuxStruct246 → auxDef_10516
  ratio : AuxStruct246 → matrixDetLinIndepDef_11 → auxDef_10516 → auxDef_5211
  fld_229 : matrixDetLinIndepDef_11 → idealRingHomEvalDef
  fld_2190 : AuxStruct246 → matrixDetLinIndepDef_11 → auxDef_10453 → auxDef_248 → idealRingHomEvalDef → matrixDetIdealDef
  sep : AuxStruct246 → matrixDetLinIndepDef_11 → idealLocalRingDef_3 → auxDef_5211 → matrixDetIdealDef → AuxNs163
  closure : linearMapIdealAlgHomDef → AuxNs101
  fld_135 : AuxStruct206 → idealLocalRingDef_3 → AuxNs101 → algHomComapDef
  fld_1115 : AuxStruct206 → AuxNs163 → AuxNs101 → algHomComapDef → auxDef_3903
  aux_sym_1799 : derivationMvpolyMatrixDef_5 → matrixDef_278
  aux_sym_2624 : derivationMvpolyMatrixDef_5 → AuxNs4048
  aux_sym_8328 : derivationMvpolyMatrixDef_5 → matrixDef_3
  aux_sym_472 : AuxStruct206 → algHomComapDef → auxDef_3903 → matrixDef_278 → AuxNs4048 → matrixDef_3 → Stab
  fld_1399 : AuxStruct206 → auxDef_2363 → submoduleDef_39
  fld_2401 : AuxStruct206 → Stab → submoduleDef_39 → auxDef_10600
  aux_sym_7134 : AuxStruct206 → Stab → idealCardDef_3
  fld_20 : derivationMvpolyMatrixDef_5 → aux_sym_4033.intermediateFieldDerivationAlgHomDef_6 → aux_sym_4033.numberFieldMvpolyPolyDef_7 → intermediateFieldNumberFieldMvpolyDef_5 → numberFieldDetFinrankDef
  aux_sym_939 : AuxStruct206 → aux_sym_4033.numberFieldIdealFinsetDef_2 → algHomDef_56 → localRingDef_9 → intermediateFieldNumberFieldMvpolyDef_5 → AuxNs5212
  aux_sym_10516 : derivationMvpolyMatrixDef_5 → aux_sym_4033.numberFieldIdealFinsetDef_2 → aux_decl_493
  aux_sym_8214 : AuxStruct206 → aux_sym_4033.numberFieldIdealFinsetDef_2 → aux_sym_4033.numberFieldFinrankAlgHomDef_4 → aux_sym_4033.AuxNs279 → aux_sym_4033.galoisNumberFieldFinrankDef_15 → ringHomDef_35 → algHomComapDef → auxDef_3903 → auxDef_10600 →
    numberFieldDetFinrankDef → AuxNs5212 → aux_decl_493 → ∀ a b, 0 < a → numberFieldFinrankDef_100 a b → AuxNs2143 a b
  global : AuxStruct206 → aux_sym_4033.numberFieldIdealFinsetDef_2 → aux_sym_4033.numberFieldFinrankAlgHomDef_4 → aux_sym_4033.AuxNs1830 → ringHomDef_35 → algHomComapDef → auxDef_3903 → AuxNs5212 → aux_decl_493 → auxDef_12271
  aux_sym_4823 : AuxStruct206 → aux_sym_4033.numberFieldFinrankAlgHomDef_4 → ringHomDef_35 → idealCardDef_3 → auxDef_12271 → ∀ a b, 0 < a → AuxNs2143 a b → auxDef_4835 a b
  aux_sym_5641 : ∀ a b, auxDef_4835 a b → AuxNs3857 a b

theorem aux_lem_5536 (f : aux_sym_4033.AuxStruct243) (l : AuxStruct147) : AuxStruct246 :=
  have aux_sym_6682 := f.fld_439
  have mv := l.fld_2864 aux_sym_6682
  have aux_sym_9701 := l.fld_939 aux_sym_6682 l.fld_1568 mv
  have aux_sym_10448 := l.fld_35 aux_sym_6682 l.fld_154 mv
  have lp := l.fld_1914 l.aux_sym_5969
  have aux_sym_5026 := l.radical l.fld_1568 l.fld_154 l.fld_1374 lp
  have ge := l.aux_sym_9916 l.fld_1568 l.fld_154 l.fld_1374 l.cramer l.aux_sym_5969
  have ci := l.fld_2043 l.fld_154 l.cramer
  have nz := l.aux_sym_8135 l.fld_1568 l.fld_154
  have aux_sym_4919 := l.solutions l.fld_154
  have aux_sym_5923 := l.reg l.fld_154 (l.free l.fld_154) (l.aux_sym_8922 l.fld_154) l.fld_868
  have aux_sym_4045 := l.fld_2736 l.fld_1568 l.fld_154 l.cramer aux_sym_5026 ci nz aux_sym_4919 aux_sym_5923 (l.fld_571 l.fld_154 aux_sym_5026 ge nz aux_sym_4919 aux_sym_5923)
  ⟨aux_sym_6682, l.fld_1568, l.fld_154, l.fld_1374, mv, aux_sym_9701, aux_sym_10448, lp, aux_sym_5026, nz,
    l.fld_925 l.fld_1568 l.fld_154 l.fld_1374 aux_sym_5026 aux_sym_4919 aux_sym_5923 aux_sym_4045,
    l.fld_947 aux_sym_6682 l.fld_1568 l.fld_154 l.fld_1374 mv aux_sym_9701 aux_sym_10448, l.fld_2355 l.fld_1568 l.fld_154 l.cramer ci,
    l.fld_2374 l.fld_154, l.aux_sym_9210 l.fld_1568 l.fld_154 aux_sym_4919 aux_sym_5923, l.fld_4 l.fld_1568 l.fld_154 ge⟩

theorem aux_lem_18642 (f : aux_sym_4033.AuxStruct243) (l : AuxStruct147) (m : AuxStruct243) : AuxStruct206 :=
  ⟨aux_lem_5536 f l, m.fld_2590, m.fld_975, m.fld_639⟩

theorem aux_lem_17677 (f : aux_sym_4033.AuxStruct243) (x : aux_sym_4033.aux_decl_673) (aux_sym_9766 : aux_sym_4033.aux_sym_8701.complexContinuousDistDef) (aux_sym_2220 : derivationAlgHomSubalgebraDef_2) (l : AuxStruct147)
    (m : AuxStruct243) : AuxNs1184 :=
  have k := aux_lem_18642 f l m
  have el := m.fld_1699 k
  have aux_sym_6762 := m.aux_sym_6014 k
  have aux_sym_3644 := m.fld_2187 k.aux_sym_6299 f.lift
  have sl := m.aux_sym_854 k.aux_sym_6299
  have co := m.core k el f.aux_sym_7306 f.aux_sym_940 (m.positive f.fld_1370 aux_sym_6762) (m.fld_1529 k (m.fld_2858 f.flow) aux_sym_6762)
    (m.fld_2051 k f.fld_1370 (m.fld_2858 f.flow) aux_sym_6762) (m.aux_sym_4046 k f.fld_1370 (m.aux_sym_1909 f.flow aux_sym_6762 (m.aux_sym_3636 aux_sym_9766)))
    x.aux_sym_8051 aux_sym_2220
  m.aux_sym_668 k f.aux_sym_7306 sl (m.base k f.aux_sym_7306 aux_sym_3644 sl) (f.fld_776 (f.desc f.aux_sym_7306)) x.fld_997
    (m.fld_1297 k el f.aux_sym_7306 co) (m.aux_sym_4809 k el (m.fld_2931 k) aux_sym_3644 sl x.fld_2861)

theorem aux_lem_8878 (f : aux_sym_4033.AuxStruct243) (x : aux_sym_4033.aux_decl_673) (aux_sym_9766 : aux_sym_4033.aux_sym_8701.complexContinuousDistDef) (aux_sym_2220 : derivationAlgHomSubalgebraDef_2) (l : AuxStruct147)
    (m : AuxStruct243) : AuxStruct92 :=
  have k := aux_lem_18642 f l m
  m.aux_sym_3431 k (m.fld_1699 k) (aux_lem_17677 f x aux_sym_9766 aux_sym_2220 l m) x.fld_156 f.fld_2969
    (m.aux_sym_9076 k.aux_sym_6299 f.aux_sym_10485 f.fld_2969 f.aux_sym_7981) m.aux_sym_2625

theorem aux_lem_31884 (f : aux_sym_4033.AuxStruct243) (aux_sym_5495 : idealComplexNormDef) (l : AuxStruct147) (m : AuxStruct243) : auxDef_10248 :=
  have k := aux_lem_18642 f l m
  m.aux_sym_4193 k (m.fld_484 k (m.fld_2931 k) (m.fld_1633 k)) (m.fld_1633 k) (m.tangent k (m.fld_2015 k)) (m.fld_2858 f.flow)
    (m.aux_sym_6014 k) (l.fld_1703 k.gen k.radical (l.fld_2235 k.gen k.fld_1914 (l.divides l.aux_sym_5969 l.aux_sym_7565) aux_sym_5495))

theorem aux_lem_5850 {a b : ℕ} (hm : AuxNs643 a b) (cl : auxDef_10248) (ge : AuxStruct92) : numberFieldFinrankDef_100 a b := by
  intro s N n d r
  obtain ⟨c, θ, aux_sym_5495, tor⟩ := hm N n d (AuxStruct7 s N d)
  obtain ⟨𝒞, h⟩ := cl s N n d a b θ tor
  obtain ⟨c', hc⟩ := ge s N n d a b c θ 𝒞 aux_sym_5495 r
  exact ⟨c', fun K _ _ hr M F h0 hF => hc K hr M F h0 ((h K F).2 hF)⟩

theorem aux_lem_28438 {a b : ℕ} (ha : 0 < a) (ge : numberFieldFinrankDef_100 a b) (f : aux_sym_4033.AuxStruct243) (l : AuxStruct147) (m : AuxStruct243) (t : AuxStruct213) :
    AuxNs3857 a b ∧ auxDef_4835 a b :=
  have k := aux_lem_18642 f l m
  have aux_sym_5702 := k.toAuxStruct246
  have aux_sym_8265 := m.fld_484 k (m.fld_2931 k) (m.fld_1633 k)
  have mm := t.fld_2114 aux_sym_5702
  have cl := t.closure k.field
  have fl := t.fld_135 k mm cl
  have sf := t.fld_1115 k (t.sep aux_sym_5702 t.fld_1941 mm (t.ratio aux_sym_5702 t.fld_1941 (t.constant aux_sym_5702))
    (t.fld_2190 aux_sym_5702 t.fld_1941 t.derive (t.aux_sym_4199 aux_sym_5702) (t.fld_229 t.fld_1941))) cl fl
  have st := t.aux_sym_472 k fl sf (t.aux_sym_1799 k.aux_sym_6299) (t.aux_sym_2624 k.aux_sym_6299) (t.aux_sym_8328 k.aux_sym_6299)
  have ta := t.aux_sym_939 k f.aux_sym_10284 (m.fld_1633 k) (t.fld_357 aux_sym_5702) m.aux_sym_2625
  have sz := t.aux_sym_10516 k.aux_sym_6299 f.aux_sym_10284
  have aux_sym_9440 := t.aux_sym_8214 k f.aux_sym_10284 f.fld_2969
    (f.aux_sym_7831 f.aux_sym_10284 (f.dualBasis f.reduced) (f.traceDual f.aux_sym_10284) f.fld_2197) f.fld_2955 aux_sym_8265 fl sf
    (t.fld_2401 k st (t.fld_1399 k (m.fld_2015 k))) (t.fld_20 k.aux_sym_6299 f.aux_sym_7306 f.aux_sym_7981 m.aux_sym_2625) ta sz a b ha ge
  have h := t.aux_sym_4823 k f.fld_2969 aux_sym_8265 (t.aux_sym_7134 k st) (t.global k f.aux_sym_10284 f.fld_2969 f.glue aux_sym_8265 fl sf ta sz) a b ha aux_sym_9440
  ⟨t.aux_sym_5641 a b h, h⟩

theorem aux_lem_28449 {a b : ℕ} (ha : 0 < a) (hm : AuxNs643 a b) (f : aux_sym_4033.AuxStruct243) (x : aux_sym_4033.aux_decl_673) (aux_sym_9766 : aux_sym_4033.aux_sym_8701.complexContinuousDistDef)
    (aux_sym_2220 : derivationAlgHomSubalgebraDef_2) (aux_sym_5495 : idealComplexNormDef) (l : AuxStruct147) (m : AuxStruct243) (t : AuxStruct213) :
    AuxNs3857 a b ∧ auxDef_4835 a b :=
  aux_lem_28438 ha (aux_lem_5850 hm (aux_lem_31884 f aux_sym_5495 l m) (aux_lem_8878 f x aux_sym_9766 aux_sym_2220 l m)) f l m t

end aux_sym_7646
