import Proofs.NumberField.NumberFieldPlaceMvpoly93

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204

structure AuxNs347 : Prop where
  aux_sym_2214 : laurentCoeffDef_3
  aux_sym_7914 : auxDef_12298
  root : AuxNs153
  aux_sym_9134 : AuxNs4260
  move : AuxNs4456
  aux_sym_9094 : AuxNs5107
  relation : AuxNs185
  pair : Pair
  generate : auxDef_5462
  aux_sym_759 : auxDef_4224

structure AuxNs66 : Prop where
  aux_sym_10313 : AuxNs347
  aux_sym_7146 : ringHomDef_129
  aux_sym_8695 : mvpolyRingHomFinsetDef
  aux_sym_962 : sumDef_3
  aux_sym_2534 : AuxNs324
  normalForm : AuxNs40
  aux_sym_8896 : laurentAlgHomDef_4
  aux_sym_8473 : AuxNs351
  aux_sym_9819 : algHomSubalgebraFinsetDef
  extensions : ringHomDef_2
  model : AuxNs400
  aux_sym_1192 : AuxNs4074
  aux_sym_9131 : auxDef_10927
  aux_sym_7213 : ringHomDef_49
  aux_sym_10260 : AuxNs1551
  aux_sym_3412 : AuxNs433
  aux_sym_10793 : auxDef_12485
  aux_sym_5947 : numberFieldPlaceLaurentDef_13
  aux_sym_915 : laurentAlgHomSubalgebraDef_4

def auxDef_4209 : Prop := laurentCoeffDef_3 → auxDef_12298

def auxDef_10650 : Prop := laurentCoeffDef_3 → auxDef_12298 → AuxNs153

def auxDef_1971 : Prop := auxDef_12298 → AuxNs4260

def auxDef_3031 : Prop := auxDef_12298 → AuxNs4260 → AuxNs4456

def auxDef_2974 : Prop := AuxNs4260 → AuxNs5107

def auxDef_11641 : Prop := AuxNs4260 → AuxNs5107 → AuxNs185

def auxDef_9202 : Prop := AuxNs4260 → AuxNs185 → Pair → auxDef_5462

def auxDef_4696 : Prop := AuxNs4260 → AuxNs185 → mvpolyLaurentCoprimeDef_2 → auxDef_4224

def auxDef_3412 : Prop := AuxNs347 → ringHomDef_129

def auxDef_10645 : Prop := AuxNs347 → ringHomDef_129 → mvpolyRingHomFinsetDef

def auxDef_8763 : Prop := AuxNs347 → sumDef_3

def auxDef_403 : Prop := AuxNs347 → ringHomDef_129 → sumDef_3 → AuxNs324

def auxDef_13876 : Prop := AuxNs347 → ringHomDef_129 → AuxNs40

def auxDef_5560 : Prop := AuxNs347 → AuxNs40 → laurentAlgHomDef_4

def auxDef_7020 : Prop := AuxNs347 → ringHomDef_129 → mvpolyRingHomFinsetDef → sumDef_3 → AuxNs40 → AuxNs351

def auxDef_3768 : Prop := AuxNs347 → ringHomDef_129 → mvpolyRingHomFinsetDef → AuxNs324 → AuxNs3282 → algHomSubalgebraFinsetDef

def auxDef_5646 : Prop := AuxNs347 → AuxNs400

def auxDef_3006 : Prop := AuxNs347 → ringHomDef_129 → laurentAlgHomDef_4 → AuxNs351 → ringHomDef_2 → AuxNs400 → AuxNs4074

def auxDef_6990 : Prop := AuxNs347 → AuxNs3719

def auxDef_754 : Prop := AuxNs347 → ringHomDef_129 → laurentAlgHomDef_4 → ringHomDef_2 → AuxNs400 → AuxNs4074 → AuxNs3719 → auxDef_10927

def auxDef_5275 : Prop := AuxNs347 → ringHomDef_49

def auxDef_2754 : Prop := AuxNs347 → AuxNs1551

def auxDef_9538 : Prop := AuxNs347 → AuxNs433

def auxDef_8243 : Prop := AuxNs347 → AuxNs1551 → AuxNs433 → auxDef_12485

def auxDef_8795 : Prop := AuxNs347 → AuxNs40 → laurentAlgHomDef_4 → AuxNs400 → AuxNs433 → numberFieldPlaceLaurentDef_13

def auxDef_3930 : Prop := AuxNs347 → laurentAlgHomSubalgebraDef_4

structure AuxNs5867 : Prop where
  aux_sym_2214 : laurentCoeffDef_3
  aux_sym_7914 : auxDef_4209
  root : auxDef_10650
  aux_sym_9134 : auxDef_1971
  move : auxDef_3031
  aux_sym_9094 : auxDef_2974
  relation : auxDef_11641
  pair : Pair
  aux_sym_8702 : mvpolyLaurentCoprimeDef_2
  generate : auxDef_9202
  aux_sym_759 : auxDef_4696
  aux_sym_7146 : auxDef_3412
  aux_sym_8695 : auxDef_10645
  aux_sym_962 : auxDef_8763
  aux_sym_2534 : auxDef_403
  normalForm : auxDef_13876
  aux_sym_8896 : auxDef_5560
  aux_sym_8473 : auxDef_7020
  aux_sym_426 : AuxNs3282
  aux_sym_9819 : auxDef_3768
  extensions : ringHomDef_2
  model : auxDef_5646
  aux_sym_1192 : auxDef_3006
  aux_sym_554 : auxDef_6990
  aux_sym_9131 : auxDef_754
  aux_sym_7213 : auxDef_5275
  aux_sym_10260 : auxDef_2754
  aux_sym_3412 : auxDef_9538
  aux_sym_10793 : auxDef_8243
  aux_sym_5947 : auxDef_8795
  aux_sym_915 : auxDef_3930

theorem AuxNs5867.top (s : AuxNs5867) : AuxNs66 := by
  have aux_sym_2214 : laurentCoeffDef_3 := s.aux_sym_2214
  have aux_sym_7914 : auxDef_12298 := s.aux_sym_7914 aux_sym_2214
  have root : AuxNs153 := s.root aux_sym_2214 aux_sym_7914
  have aux_sym_9134 : AuxNs4260 := s.aux_sym_9134 aux_sym_7914
  have move : AuxNs4456 := s.move aux_sym_7914 aux_sym_9134
  have aux_sym_9094 : AuxNs5107 := s.aux_sym_9094 aux_sym_9134
  have relation : AuxNs185 := s.relation aux_sym_9134 aux_sym_9094
  have pair : Pair := s.pair
  have aux_sym_8702 : mvpolyLaurentCoprimeDef_2 := s.aux_sym_8702
  have generate : auxDef_5462 := s.generate aux_sym_9134 relation pair
  have aux_sym_759 : auxDef_4224 := s.aux_sym_759 aux_sym_9134 relation aux_sym_8702
  have aux_sym_10313 : AuxNs347 :=
    ⟨aux_sym_2214, aux_sym_7914, root, aux_sym_9134, move, aux_sym_9094, relation, pair, generate, aux_sym_759⟩
  have aux_sym_7146 : ringHomDef_129 := s.aux_sym_7146 aux_sym_10313
  have aux_sym_8695 : mvpolyRingHomFinsetDef := s.aux_sym_8695 aux_sym_10313 aux_sym_7146
  have aux_sym_962 : sumDef_3 := s.aux_sym_962 aux_sym_10313
  have aux_sym_2534 : AuxNs324 := s.aux_sym_2534 aux_sym_10313 aux_sym_7146 aux_sym_962
  have normalForm : AuxNs40 := s.normalForm aux_sym_10313 aux_sym_7146
  have aux_sym_8896 : laurentAlgHomDef_4 := s.aux_sym_8896 aux_sym_10313 normalForm
  have aux_sym_8473 : AuxNs351 := s.aux_sym_8473
    aux_sym_10313 aux_sym_7146 aux_sym_8695 aux_sym_962 normalForm
  have aux_sym_426 : AuxNs3282 := s.aux_sym_426
  have aux_sym_9819 : algHomSubalgebraFinsetDef := s.aux_sym_9819
    aux_sym_10313 aux_sym_7146 aux_sym_8695 aux_sym_2534 aux_sym_426
  have extensions : ringHomDef_2 := s.extensions
  have model : AuxNs400 := s.model aux_sym_10313
  have aux_sym_1192 : AuxNs4074 := s.aux_sym_1192
    aux_sym_10313 aux_sym_7146 aux_sym_8896 aux_sym_8473 extensions model
  have aux_sym_554 : AuxNs3719 := s.aux_sym_554 aux_sym_10313
  have aux_sym_9131 : auxDef_10927 := s.aux_sym_9131
    aux_sym_10313 aux_sym_7146 aux_sym_8896 extensions model aux_sym_1192 aux_sym_554
  have aux_sym_7213 : ringHomDef_49 := s.aux_sym_7213 aux_sym_10313
  have aux_sym_10260 : AuxNs1551 := s.aux_sym_10260 aux_sym_10313
  have aux_sym_3412 : AuxNs433 := s.aux_sym_3412 aux_sym_10313
  have aux_sym_10793 : auxDef_12485 := s.aux_sym_10793 aux_sym_10313 aux_sym_10260 aux_sym_3412
  have aux_sym_5947 : numberFieldPlaceLaurentDef_13 := s.aux_sym_5947
    aux_sym_10313 normalForm aux_sym_8896 model aux_sym_3412
  have aux_sym_915 : laurentAlgHomSubalgebraDef_4 := s.aux_sym_915 aux_sym_10313
  have cells : AuxNs66 :=
    ⟨aux_sym_10313, aux_sym_7146, aux_sym_8695, aux_sym_962, aux_sym_2534, normalForm, aux_sym_8896, aux_sym_8473, aux_sym_9819, extensions,
      model, aux_sym_1192, aux_sym_9131, aux_sym_7213, aux_sym_10260, aux_sym_3412, aux_sym_10793, aux_sym_5947, aux_sym_915⟩
  exact cells

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204
