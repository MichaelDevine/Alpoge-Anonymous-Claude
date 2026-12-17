import Proofs.NumberField.NumberFieldPlaceMvpoly67
import Proofs.General.AuxDefs41

namespace aux_sym_5167.Flat.One
open aux_sym_5167.aux_sym_10058 aux_sym_5167.AuxNs477 aux_sym_5167.AuxNs477.AuxNs306

structure AuxNs5867 : Prop where
  line : AuxNs1050
  extend : AuxNs6042
  first : auxDef_3376
  second : AuxNs5137
  values : AuxNs6216
  formula : AuxNs3911
  aux_sym_6556 : AuxNs1535
  base : auxDef_11073
  finite : AuxNs6836
  infinite : auxDef_9954
  aux_sym_10018 : AuxNs788
  cover : AuxNs2294
  slope : AuxNs3610

theorem aux_lem_29346 (h : AuxStruct58) (s : AuxNs5867) (aux_sym_4647 : AuxNs21.auxDef_2882) (hc : numberFieldPlaceProdDef_2)
    (hb : numberFieldPlaceProdDef_3) (hr : numberFieldPlaceDef_8) (cert : auxDef_4770 3 (auxDef_10092 3) (auxDef_9730 3) (auxDef_9187 3))
    {E : ℕ → ℕ} {B : ℕ → ℕ → ℕ → ℕ} (hE : ∀ n, 0 < n → 2 ≤ E n)
    (hB : ∀ n a, 0 < n → n ≤ a → numberFieldFinrankLogDef_99 (E n) n a (B n a)) :
    SlopeOneWithInternal auxDef_1331 (fun t => auxDef_13794 (B (order (t + 1)) (7 * aux_decl_297 (t + 1))) (aux_sym_327 (t + 1)) + auxDef_1331 t)
      fun t => E (order (t + 1)) :=
  have element := h.element (h.aux_sym_654 h.aux_sym_1057 h.conductor) hb
  have form := s.formula (h.fld_951 element (h.arch hc) (h.place hb hr)) h.aux_sym_2528
    (s.values h.ring (h.values h.ring (h.aux_sym_6956 hc)) (h.aux_sym_6956 hc) (s.line hb hr)) (s.first s.extend)
    s.second
  s.slope (s.cover element (s.base hb) (s.finite (aux_sym_4647 hc)) (s.infinite hb) s.aux_sym_10018 s.aux_sym_6556 cert) _
    (fun t => auxDef_13794 (B (order (t + 1)) (7 * aux_decl_297 (t + 1)))) (fun _ => hE _ (Nat.succ_pos _)) fun t =>
      have three : 3 ≤ aux_decl_297 (t + 1) := le_max_of_le_left (by
        have : 0 < aux_sym_5647 (t + 1) ^ 2 := pow_pos (Nat.mul_pos (by norm_num) (Nat.succ_pos _)) 2
        omega)
      form _ _ _ _ (two_pos.trans_le (hE _ (Nat.succ_pos _))) (Nat.succ_pos _) three (hB _ _ (Nat.succ_pos _)
        ((le_max_right _ _).trans (Nat.le_mul_of_pos_left _ (by norm_num))))

end aux_sym_5167.Flat.One
