import Proofs.Galois.GaloisNumberFieldPlace2
import Proofs.General.AuxDefs28

namespace aux_sym_5167.aux_sym_7962.Cone
open aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 AuxNs2938

def auxDef_2891 : Prop := AuxNs4714 → AuxNs5957.intermediateFieldDerivationDef_9 → AuxNs5957.intermediateFieldDerivationDef_13 → AuxNs416.AuxNs4368.auxDef_9426 →
  ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → auxDef_3752 G → AuxNs228.auxDef_4300 G → AuxNs2660.subalgebraCardDef G → auxDef_8803 G'
def auxDef_1017 : Prop := AuxNs4714 → AuxNs1230 → ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → AuxNs1781 G →
  AuxNs416.AuxNs4368.numberFieldNormDef_5 G → aux_sym_6159.numberFieldNormLogDef_7 G → numberFieldNormLogDef_5 G'
def auxDef_2785 : Prop := ∀ G, AuxNs416.auxDef_11593 G → numberFieldFinrankLogDef_78 G

structure AuxNs5867 : Prop where
  present : AuxNs4714
  maps : auxDef_4109
  divisors : auxDef_9875
  power : auxDef_12795
  aux_sym_5639 : auxDef_3370
  clear : AuxNs2592
  subfield : auxDef_13775
  space : auxDef_11401
  fld_2851 : auxDef_4666
  round : auxDef_4165
  fld_1004 : auxDef_4374
  step : AuxNs808
  steps : auxDef_13172
  small : auxDef_13573
  aux_sym_7026 : auxDef_5082
  aux_sym_3533 : AuxNs4333
  aux_sym_5772 : AuxNs6724
  frames : auxDef_2623
  aux_sym_6064 : auxDef_9602
  aux_sym_9074 : algHomDef_145
  laurent : aux_decl_304
  scale : auxDef_1866
  cone : auxDef_2484
  slice : auxDef_5725
  restrict : AuxNs206
  aux_sym_10260 : auxDef_1481
  aux_sym_3816 : auxDef_11536
  values : auxDef_9320
  aux_sym_889 : auxDef_8537
  aux_sym_7278 : auxDef_4403
  integral : auxDef_11453
  fld_719 : auxDef_2211
  fld_1464 : auxDef_3801
  score : auxDef_7707
  aux_sym_4057 : auxDef_14144
  fld_2423 : auxDef_2552
  fld_1554 : auxDef_4649
  aux_sym_8076 : aux_decl_879
  free : auxDef_1409
  field : auxDef_12081
  solutions : auxDef_4312
  aux_sym_4531 : auxDef_7206
  model : AuxNs691
  root : auxDef_11440
  fld_1487 : auxDef_3601
  choice : auxDef_3396
  fld_1407 : auxDef_7390
  height : auxDef_10010
  aux_sym_7556 : auxDef_2891
  fld_126 : auxDef_1017
  aux_sym_5267 : auxDef_2785

structure AuxStruct79 (G : ℕ → ℕ) : Prop where
  aux_sym_7738 : AuxNs1230
  aux_sym_10018 : aux_sym_279.numberFieldPlaceAlgHomDef_4
  aux_sym_654 : aux_sym_279.galoisNumberFieldPlaceDef_4
  fld_346 : AuxNs6255.numberFieldPlaceFinrankDef_71
  pair : AuxNs5983 G^[99 ^ 0] AuxNs416.AuxNs4368.numberFieldNormDef_5
  regular : AuxNs5983 G^[99 ^ 0] aux_sym_6159.numberFieldNormLogDef_7
  aux_sym_5267 : AuxNs5983 G^[99 ^ 0] AuxNs416.auxDef_11593

variable {G : ℕ → ℕ}

theorem aux_lem_1679 (t : AuxNs210 G) (e : AuxNs2938.AuxNs5867) (p : AuxNs5867) :
    AuxNs5983 (aux_sym_1727 (aux_sym_1727 (aux_sym_1727 (aux_sym_1727 G))))^[99 ^ 1] auxDef_1919 := by
  have h₀ := t.good
  have h₁ := h₀.aux_sym_1727
  have h₂ := h₁.aux_sym_1727
  have h₃ := h₂.aux_sym_1727
  have h₄ := h₃.aux_sym_1727
  have aux_sym_9440 := p.maps t.dual t.ext
  have aux_sym_9439 := p.divisors p.present (e.fld_1548 t.fld_847 t.fld_657 t.fld_2448)
    (e.fld_1853 t.fld_657 t.dual t.ext)
  have ul := h₀.aux_lem_28837 0 fun _ h => e.fld_675 t.conductor _ _ h (t.aux_sym_8186.at h₀ 0) (t.generator.at h₀ 0)
  have aux_sym_6886 := h₀.aux_lem_28837 0 fun _ h => e.aux_sym_1962 t.pole _ _ h (t.aux_sym_8186.at h₀ 0) (t.generator.at h₀ 0)
  have aux_sym_1945 := h₀.aux_lem_28837 0 fun _ h => e.cut _ _ h (t.aux_sym_8186.at h₀ 0)
  have cl := h₀.aux_lem_28837 0 fun _ h => p.clear _ _ h
  have aux_sym_5987 := h₀.aux_lem_28837 1 fun _ h => p.aux_sym_5639 p.present _ _ h (ul.at h₀ 1) (aux_sym_6886.at h₀ 1)
    (e.fld_714 t.pole _ (t.aux_sym_5419.at h₀ 1)) (aux_sym_1945.at h₀ 1)
  have sp := h₀.aux_lem_28837 2 fun _ h => p.space t.pole aux_sym_9440 aux_sym_9439 _ _ h (t.aux_sym_8186.at h₀ 2) (aux_sym_5987.at h₀ 2) (cl.at h₀ 2)
  have aux_sym_8154 := h₀.aux_lem_28837 0 fun _ h => p.round t.fld_2448 (e.fld_1763 t.fld_1733) _ _ h (t.aux_sym_8186.at h₀ 0)
    (t.aux_sym_4025.at h₀ 0) (t.aux_sym_940.at h₀ 0)
  have l₁ := t.aux_sym_8186.next h₀
  have fr := h₁.aux_lem_28837 0 fun _ h => p.aux_sym_7556 p.present t.dual t.ext t.aux_sym_10751 _ _ h (l₁.at h₁ 0)
    ((t.aux_sym_9085.next h₀).at h₁ 0) (t.aux_sym_4310.at h₁ 0) (t.model.at h₁ 0)
  have aux_sym_2767 := h₁.aux_lem_28837 1 fun _ h => p.fld_2851 _ _ h (l₁.at h₁ 1) ((t.aux_sym_9085.next h₀).at h₁ 1)
    ((aux_sym_5987.next h₀).at h₁ 1) (fr.at h₁ 1)
  have aux_sym_4713 := h₁.aux_lem_2203 fun _ h => p.fld_1004 _ _ h ((aux_sym_8154.next h₀).at h₁ 0)
  have l₂ := l₁.next h₁
  have st := h₂.aux_lem_28837 0 fun _ h => p.step aux_sym_9440 _ _ h (l₂.at h₂ 0) (((aux_sym_5987.next h₀).next h₁).at h₂ 0)
    ((aux_sym_2767.next h₁).at h₂ 0) (aux_sym_4713.at h₂ 0)
  have al := h₃.aux_lem_2203 fun _ h => p.steps _ _ h ((st.next h₂).at h₃ 0)
  exact h₄.aux_lem_28837 0 fun _ h => p.small aux_sym_9440 (p.power aux_sym_9439) _ _ h (((l₂.next h₂).next h₃).at h₄ 0)
    (((((cl.next h₀).next h₁).next h₂).next h₃).at h₄ 0) (((((sp.next h₀).next h₁).next h₂).next h₃).at h₄ 0)
    (al.at h₄ 0)

theorem aux_lem_849 (t : AuxNs210 G) (p : AuxNs5867) {H : ℕ → ℕ} (h₀ : aux_sym_8606 H) (le : ∀ b, G b ≤ H b)
    (q : AuxStruct79 H) (small : AuxNs5983 H^[99 ^ 1] auxDef_1919) : AuxNs5983 (aux_sym_1727 (aux_sym_1727 H)) auxDef_14184 := by
  have up : ∀ {P}, AuxNs5983 G^[99 ^ 0] P → AuxNs5983 H^[99 ^ 0] P := fun f _ h => f _ fun b => (le b).trans (h b)
  have la := up t.aux_sym_8186
  have ce := up t.aux_sym_9085
  have ge := up t.generator
  have aux_sym_9440 := p.maps t.dual t.ext
  have sr := p.aux_sym_10260 p.restrict
  have sl := p.slice aux_sym_9440 (p.aux_sym_7026 t.dual t.ext) p.aux_sym_3533 (p.aux_sym_6064 aux_sym_9440 (p.frames t.fld_657 t.dual p.aux_sym_5772))
    p.aux_sym_9074 p.laurent p.scale (p.cone t.dual t.ext p.scale)
  have va := h₀.aux_lem_28837 0 fun _ h => p.values _ _ h (la.at h₀ 0)
  have cl := h₀.aux_lem_28837 0 fun _ h => p.clear _ _ h
  have aux_sym_6786 := h₀.aux_lem_28837 0 fun _ h => p.subfield aux_sym_9440 _ _ h (la.at h₀ 0) (ge.at h₀ 0)
  have aux_sym_4919 := h₀.aux_lem_28837 0 fun _ h => p.solutions _ _ h (la.at h₀ 0)
  have aux_sym_8154 := h₀.aux_lem_28837 0 fun _ h => p.root _ _ h (la.at h₀ 0)
  have aux_sym_6979 := h₀.aux_lem_28837 1 fun _ h => p.aux_sym_889 q.aux_sym_7738 _ _ h (cl.at h₀ 1) (va.at h₀ 1)
  have im := h₀.aux_lem_28837 1 fun _ h => p.aux_sym_7278 t.fld_2448 _ _ h (la.at h₀ 1) (va.at h₀ 1)
  have aux_sym_5436 := h₀.aux_lem_28837 1 fun _ h => p.integral sr _ _ h (la.at h₀ 1) (ge.at h₀ 1) (va.at h₀ 1)
  have fa := h₀.aux_lem_28837 1 fun _ h => p.fld_126 p.present q.aux_sym_7738 _ _ h (la.at h₀ 1) (va.at h₀ 1) (q.pair.at h₀ 1)
    (q.regular.at h₀ 1)
  have aux_sym_4494 := h₀.aux_lem_28837 1 fun _ h => p.field t.dual t.ext p.aux_sym_8076 _ _ h (la.at h₀ 1) (ce.at h₀ 1) (va.at h₀ 1)
  have aux_sym_6762 := h₀.aux_lem_28837 1 fun _ h => p.aux_sym_4531 _ _ h (la.at h₀ 1) (ce.at h₀ 1) (va.at h₀ 1) (aux_sym_4919.at h₀ 1)
  have aux_sym_3644 := h₀.aux_lem_28837 1 fun _ h => p.fld_1487 aux_sym_9440 p.scale sl _ _ h (la.at h₀ 1) (aux_sym_6786.at h₀ 1) (aux_sym_8154.at h₀ 1)
    (small.at h₀ 1)
  have ch := h₀.aux_lem_28837 1 fun _ h => p.choice aux_sym_9440 _ _ h (la.at h₀ 1) (va.at h₀ 1) (aux_sym_8154.at h₀ 1)
  have aux_sym_1403 := h₀.aux_lem_28837 2 fun _ h => p.model p.scale _ _ h (la.at h₀ 2) (va.at h₀ 2) (aux_sym_4494.at h₀ 2) (aux_sym_6762.at h₀ 2)
  have sf := h₀.aux_lem_28837 2 fun _ h => p.fld_719 aux_sym_9440 p.restrict _ _ h (la.at h₀ 2) (va.at h₀ 2) (fa.at h₀ 2)
  have sc := h₀.aux_lem_28837 2 fun _ h => p.score q.aux_sym_7738 p.present _ _ h (va.at h₀ 2) (aux_sym_6979.at h₀ 2)
    (p.aux_sym_5267 _ (q.aux_sym_5267.at h₀ 2))
  have gp := h₀.aux_lem_28837 3 fun _ h => p.fld_1464 q.aux_sym_7738 _ _ h (la.at h₀ 3) (va.at h₀ 3) (im.at h₀ 3) (aux_sym_5436.at h₀ 3)
    (sf.at h₀ 3)
  have aux_sym_2231 := h₀.aux_lem_28837 4 fun _ h => p.aux_sym_4057 q.aux_sym_7738 aux_sym_9440 (p.aux_sym_3816 q.aux_sym_10018 q.aux_sym_654 q.fld_346 p.restrict) _ _ h
    (aux_sym_6979.at h₀ 4) (fa.at h₀ 4) (gp.at h₀ 4) (sc.at h₀ 4)
  have aux_sym_442 := h₀.aux_lem_28837 5 fun _ h => p.fld_1407 q.aux_sym_7738 q.aux_sym_10018 _ _ h (la.at h₀ 5) (ce.at h₀ 5) (va.at h₀ 5)
    (aux_sym_3644.at h₀ 5) (ch.at h₀ 5) (aux_sym_2231.at h₀ 5)
  intro G' h
  refine p.height q.aux_sym_10018 (p.fld_2423 q.aux_sym_10018 p.scale p.restrict sr) (p.fld_1554 q.aux_sym_7738 q.aux_sym_10018 p.scale p.restrict)
    _ _ h₀.aux_sym_1727 (fun g N F _ _ y hN => ?_) (aux_sym_1403 _ (h₀.aux_sym_1554 (by norm_num))) (aux_sym_442 _ (h₀.aux_sym_1554 (by norm_num)))
  obtain ⟨s, n, T, a, b, c, d⟩ := p.free _ h₀.aux_sym_1727 g N F y hN
  exact ⟨s, n, T, a, b, c.trans (h g), d⟩

end aux_sym_5167.aux_sym_7962.Cone
