import Proofs.NumberField.NumberFieldPlaceMvpolyMem5
import Proofs.NumberField.NumberFieldPlaceMvpoly72
import Proofs.NumberField.NumberFieldMvpolyFinrank77

namespace aux_sym_5167.Flat
open aux_sym_5167.aux_sym_10058

structure AuxStruct58 : Prop where
  ring : auxDef_5163
  aux_sym_1057 : numberFieldKaehlerDef
  conductor : numberFieldMvpolyDef_9
  aux_sym_654 : auxDef_9772
  element : auxDef_2018
  arch : AuxNs571
  place : AuxNs1980
  aux_sym_6956 : auxDef_6701
  fld_951 : auxDef_1530
  values : AuxNs5823
  identity : AuxNs5262
  aux_sym_2528 : AuxNs1159
  formula : AuxNs5151

theorem aux_lem_15985 (h : AuxStruct58) (hc : numberFieldPlaceProdDef_2) (hb : numberFieldPlaceProdDef_3) (hr : numberFieldPlaceDef_8) :
    auxDef_239 :=
  h.formula (h.fld_951 (h.element (h.aux_sym_654 h.aux_sym_1057 h.conductor) hb) (h.arch hc) (h.place hb hr))
    (h.values h.ring (h.aux_sym_6956 hc)) h.identity h.aux_sym_2528

namespace AuxNs21
structure AuxNs5867 : Prop where
  two : AuxNs4999
  loc : auxDef_1632
  second : AuxNs4823
  aux_sym_8482 : AuxNs5332
  aux_sym_2098 : AuxNs2236
  mono : AuxNs3547
  step : AuxNs808
  aux_sym_4531 : AuxNs4990
  base : auxDef_11073
  choice : AuxNs6374
  aux_sym_4647 : auxDef_2882
  finite : AuxNs6836
  infinite : auxDef_9954
  aux_sym_10018 : AuxNs788
  cover : AuxNs2294
  slope : AuxNs1009

theorem aux_lem_30548 (h : AuxStruct58) (s : AuxNs5867) (hc : numberFieldPlaceProdDef_2) (hb : numberFieldPlaceProdDef_3) (hr : numberFieldPlaceDef_8)
    {E : ℕ} {B : ℕ → ℕ → ℕ} (hE : 2 ≤ E) (hB : ∀ a, 2 ≤ a → numberFieldFinrankLogDef_99 E 2 a (B a)) :
    SlopeTwoWithInternal (auxDef_2952 fun a => auxDef_13794 (B (5 * a ^ 2))) E :=
  have loc := s.loc h.aux_sym_1057
  s.slope h.aux_sym_2528 (s.base hb)
    (s.cover s.two loc s.choice (s.finite h.ring s.two loc (s.aux_sym_4647 hc)) (s.infinite h.ring s.two loc hb) s.aux_sym_10018
      s.aux_sym_4531 (s.step s.second) s.mono)
    (s.aux_sym_2098 s.second (s.aux_sym_8482 s.second)) E _ hE fun a ha =>
      aux_lem_15985 h hc hb hr E 2 a _ two_pos ha (hB _ (by nlinarith))
end AuxNs21

end aux_sym_5167.Flat
