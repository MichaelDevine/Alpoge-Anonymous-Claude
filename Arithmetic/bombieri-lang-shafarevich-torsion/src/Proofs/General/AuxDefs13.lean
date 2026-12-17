import Proofs.NumberField.NumberFieldPlaceMvpoly17

namespace aux_sym_5167.aux_sym_10058

structure AuxStruct141 : Prop where
  code : numberFieldPlaceFinrankDef_44
  aux_sym_6956 : numberFieldFinrankExpDef_6
  denominator : auxDef_6669
  finite : numberFieldExpDef_9
  infinite : numberFieldFinrankExpDef_5
  kernel : matrixSumDef_5
  aux_sym_2690 : auxDef_9039
  aux_sym_3599 : numberFieldExpAevalDef
  extend : numberFieldExpDef_2
  value : numberFieldFinrankExpDef_3
  generators : auxDef_8070
  aux_sym_654 : auxDef_3285
  conductor : numberFieldMvpolyDef_9
  maximal : mvpolyIdealPrimeDef_3
  fld_88 : auxDef_1237
  power : auxDef_9205
  symbol : auxDef_12745
  fld_492 : auxDef_11925
  aux_sym_3864 : auxDef_3606
  aux_sym_3251 : numberFieldMvpolyDef_7
  normal : numberFieldMvpolyExpDef_5
  inverse : mvpolyDef_266
  parameter : numberFieldMvpolyIdealDef_2
  small : auxDef_13252
  monomial : mvpolyCoeffAevalDef
  shift : auxDef_11201
  order : sumDef_146
  flag : auxDef_2039
  aux_sym_8128 : auxDef_10151
  presentation : auxDef_4191
  data : auxDef_7347

theorem aux_lem_25999 (h : AuxStruct141) : numberFieldDef_203 :=
  have aux_sym_654 := h.aux_sym_654 h.aux_sym_3599 h.value
  h.data (h.presentation (h.aux_sym_2690 h.code h.aux_sym_6956 h.denominator h.finite h.infinite h.kernel) h.code h.extend) h.value
    aux_sym_654 h.aux_sym_3251
    (h.flag h.conductor
      (h.aux_sym_3864 h.aux_sym_3599 (h.symbol h.aux_sym_3599 h.value (h.generators h.aux_sym_3599 h.value) aux_sym_654
        (h.power (h.fld_88 h.maximal))) (h.fld_492 h.aux_sym_3599))
      h.normal h.inverse (h.shift (h.small h.parameter) h.monomial) h.order)
    h.aux_sym_8128

end aux_sym_5167.aux_sym_10058
