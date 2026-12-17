import Proofs.Valuation.ValuationMatrixDet

namespace aux_sym_5167.AuxNs6291

structure AuxNs338 : Prop where
  aux_sym_5632 : AuxNs2638
  fld_761 : AuxNs2638 → ValuationNormNnrealStruct
  fld_447 : AuxNs2638 → ValuationNormNnrealStruct → valuationDerivationSubmoduleDef
  loc : aux_decl_563 → AuxNs3464
  aux_sym_4531 : aux_decl_563 → AuxNs3464 → aux_decl_748 ∧ (auxDef_4424 → submoduleLinIndepDef_2)
  fld_408 : aux_decl_563 → AuxNs3464 → aux_decl_748 → AuxNs5595 ∧ auxDef_8276 ∧ (auxDef_107 → auxDef_4424 → auxDef_483)
  nodal : aux_decl_563 → AuxNs3464 → aux_decl_748 → AuxNs5595 → auxDef_107 ∧ auxDef_4424
  trace : AuxNs2638 → ValuationNormNnrealStruct → AuxNs5595 → AuxNs5246 → finrankSumDef_3 → submoduleLinIndepDef_2 → auxDef_4424 → auxDef_483 →
    auxDef_126 ∧ AuxNs6662 ∧ auxDef_10442 ∧ auxDef_13941
  height : AuxNs2638 → ValuationNormNnrealStruct → AuxNs5595 → AuxNs5246 → submoduleLinIndepDef_2 → auxDef_483 → auxDef_13941 → AuxNs80
  aux_sym_3533 : AuxNs2638 → ValuationNormNnrealStruct → AuxNs5595 → auxDef_8276 → AuxNs5246 → submoduleLinIndepDef_2 → auxDef_126 → auxDef_13941 → AuxNs80 → AuxNs215
  age : AuxNs2638 → ValuationNormNnrealStruct → AuxNs5595 → auxDef_107 → auxDef_483 → AuxNs5246 → submoduleLinIndepDef_2 → auxDef_126 → auxDef_10442 →
    AuxNs6662 → auxDef_13941 → AuxNs80 → AuxNs215 → AuxNs20
  pair : AuxNs2638 → ValuationNormNnrealStruct → submoduleLinIndepDef_2 → auxDef_126 → AuxNs80 → AuxNs20 → Core
  field : AuxNs2638 → auxDef_126 → (Core → AuxNs203) ∧ complexDef_70 ∧ complexDef_291

structure aux_decl_618 : Prop where
  bound : AuxNs203
  fld_1031 : complexDef_70
  fld_1055 : complexDef_291
  aux_sym_940 : auxDef_483
  connected : auxDef_107
  aux_sym_6983 : submoduleLinIndepDef_2
  pairing : auxDef_126
  fld_1364 : auxDef_13941
  positivity : AuxNs80
  slope : AuxNs215
  aux_sym_4531 : AuxNs5246
  fld_842 : finrankSumDef_3
  model : AuxNs5595
  nodal : auxDef_4424

theorem AuxNs338.aux_lem_220 (h : AuxNs338) : aux_decl_618 :=
  have c := h.aux_sym_5632
  have a := h.fld_761 c
  have G : aux_decl_563 := ⟨c, a, h.fld_447 c a⟩
  have K := h.loc G
  have W := (h.aux_sym_4531 G K).1
  have S := h.fld_408 G K W
  have n := h.nodal G K W S.1
  have b := (h.aux_sym_4531 G K).2 n.2
  have s := S.2.2 n.1 n.2
  have t := h.trace c a S.1 W.aux_sym_4531 W.fld_842 b n.2 s
  have p := h.height c a S.1 W.aux_sym_4531 b s t.2.2.2
  have l := h.aux_sym_3533 c a S.1 S.2.1 W.aux_sym_4531 b t.1 t.2.2.2 p
  have f := h.field c t.1
  ⟨f.1 (h.pair c a b t.1 p (h.age c a S.1 n.1 s W.aux_sym_4531 b t.1 t.2.2.1 t.2.1 t.2.2.2 p l)), f.2.1, f.2.2, s, n.1, b,
    t.1, t.2.2.2, p, l, W.aux_sym_4531, W.fld_842, S.1, n.2⟩

end aux_sym_5167.AuxNs6291
