module
public import Proofs.NumberField.NumberFieldPlaceMvpoly87
public import Proofs.General.ComapDefs

@[expose] public section

namespace aux_sym_5167.aux_sym_6159
open aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs416

structure AuxStruct184 : Prop where
  aux_sym_4310 : AuxNs289.intermediateFieldFinsetDef
  closure : AuxNs289.derivationAlgHomDef_37
  dual : auxDef_12438
  monic : Field.AuxNs847
  count : AuxNs6103.numberFieldFinrankAevalDef_3
  trdeg : numberFieldDef_217
  basis : derivationDef_58
  evaluation : numberFieldDerivationMatrixDef_2

structure AuxNs5867 : Prop where
  sizes : AuxNs6858
  fld_1733 : AuxNs5175
  fraction : AuxNs298
  aux_sym_3699 : AuxNs6470
  descend : AuxNs2800
  fld_847 : AuxNs5920
  fld_657 : AuxNs3861
  conductor : AuxNs88
  aux_sym_6812 : AuxNs6271
  fld_1658 : AuxNs3497
  fld_2448 : AuxNs5256
  aux_sym_4025 : AuxNs2262
  generator : AuxNs1966
  fld_2775 : aux_sym_4880
  aux_sym_940 : AuxNs6145
  fld_7 : AuxNs4963
  shadow : AuxNs3362
  round : AuxNs6029
  aux_sym_5742 : aux_sym_9399
  fld_2348 : auxDef_2109
  fld_2790 : AuxNs1332
  aux_sym_7162 : auxDef_2680
  fld_1707 : AuxNs2674
  fld_923 : AuxNs4844
  aux_sym_4057 : aux_sym_7242
  lang : AuxNs4406
  aux_sym_6875 : AuxNs4570

theorem aux_lem_29305 (k : AuxNs416.AuxStruct341) (s : AuxNs1675) (a : AuxStruct184) (p : AuxNs5867) {G : ℕ → ℕ} (h₀ : aux_sym_8606 G)
    (aux_sym_4070 : AuxNs5983 G AuxStruct250) : AuxNs5983 (aux_sym_1727 (aux_sym_1727 G))^[99 ^ 0] fun H => auxDef_1158 H fun _ => True := by
  replace aux_sym_4070 : AuxNs5983 G^[99 ^ 0] AuxStruct250 := aux_sym_4070
  have aux_sym_8186 : ∀ i, AuxNs32.AuxNs263 G^[99 ^ i] := fun i => (aux_sym_4070.at h₀ i (Nat.zero_le i)).aux_sym_5867.1
  have un := p.aux_sym_6812 p.sizes p.fraction p.aux_sym_3699 (p.fld_657 a.aux_sym_4310 a.closure) p.conductor
  have ce := h₀.aux_lem_28837 0 fun _ h => k.aux_sym_9085 _ _ h
  have aux_sym_3879 := h₀.aux_lem_28837 0 fun _ h => k.transfer _ _ h (aux_sym_8186 0) (aux_sym_4070.at h₀ 0).aux_sym_5867.2.2.2.2.2.2.1
  have aux_sym_1403 := h₀.aux_lem_28837 0 fun _ h => a.monic _ _ h (aux_sym_8186 0)
  have re := h₀.aux_lem_28837 0 fun _ h => p.aux_sym_4025 p.sizes _ _ h (aux_sym_8186 0)
  have pt := h₀.aux_lem_28837 1 fun _ h => s.fld_1909 s.aux_sym_7738 _ _ h (aux_sym_8186 1) (aux_sym_3879.at h₀ 1)
  have ge := h₀.aux_lem_28837 1 fun _ h => p.generator p.sizes a.dual _ _ h (aux_sym_8186 1) (aux_sym_1403.at h₀ 1)
  have sh := h₀.aux_lem_28837 2 fun _ h => p.shadow _ _ h (aux_sym_8186 2) (ce.at h₀ 2) (pt.at h₀ 2)
  have aux_sym_6198 := h₀.aux_lem_28837 2 fun _ h => p.fld_2775 p.sizes p.fld_1733 p.fraction p.aux_sym_3699 p.descend
    p.fld_847 un p.fld_1658 _ _ h (aux_sym_8186 2) (ge.at h₀ 2)
  have st := h₀.aux_lem_28837 3 fun _ h => p.aux_sym_940 p.fld_1733 p.fld_2448 _ _ h (aux_sym_8186 3) (re.at h₀ 3) (aux_sym_6198.at h₀ 3)
  have aux_sym_783 := h₀.aux_lem_28837 4 fun _ h => p.fld_7 p.fld_2448 _ _ h (aux_sym_8186 4) (re.at h₀ 4) (st.at h₀ 4)
  have aux_sym_8154 := h₀.aux_lem_28837 (P := fun H => auxDef_1158 H (· = 1)) 5 fun _ h =>
    p.round _ _ h (aux_sym_8186 5) (sh.at h₀ 5) (aux_sym_783.at h₀ 5)
  exact h₀.aux_sym_1727.aux_lem_2203 fun _ h => p.aux_sym_5742 s.aux_sym_7738 _ _ h ((aux_sym_8154.next h₀).at h₀.aux_sym_1727 0)

theorem aux_lem_1849 (k : AuxNs416.AuxStruct341) (s : AuxNs1675) (q : AuxNs4368.ComapStruct2) (a : AuxStruct184) (p : AuxNs5867) {H : ℕ → ℕ} (h₁ : aux_sym_8606 H)
    (aux_sym_4070 : AuxNs5983 H^[99 ^ 0] AuxStruct250) (fr : AuxNs5983 H^[99 ^ 1] AuxNs4368.auxDef_2274)
    (aux_sym_8154 : AuxNs5983 H^[99 ^ 0] fun H => auxDef_1158 H fun _ => True) :
    (auxDef_5776 (aux_sym_1727 H) ∧ auxDef_13057 (aux_sym_1727 H) ∧ aux_sym_956.auxDef_7548 (aux_sym_1727 H)) ∧
      (AuxNs5983 H^[99 ^ 0] aux_sym_340.numberFieldFinrankLogDef_39 → aux_sym_6159.auxDef_9033 (aux_sym_1727 H) ∧ auxDef_9059 (aux_sym_1727 H)) := by
  have aux_sym_8186 : ∀ i, AuxNs32.AuxNs263 H^[99 ^ i] := fun i => (aux_sym_4070.at h₁ i (Nat.zero_le i)).aux_sym_5867.1
  have ce := h₁.aux_lem_28837 0 fun _ h => k.aux_sym_9085 _ _ h
  have aux_sym_3879 := h₁.aux_lem_28837 0 fun _ h => k.transfer _ _ h (aux_sym_8186 0) (aux_sym_4070.at h₁ 0).aux_sym_5867.2.2.2.2.2.2.1
  have hs := h₁.aux_lem_28837 0 fun _ h =>
    k.sections _ _ h (aux_sym_8186 0) (aux_sym_4070.at h₁ 0).aux_sym_5867.2.2.2.2.2.2.2.1 (aux_sym_4070.at h₁ 0).aux_sym_7000
  have aux_sym_6886 := h₁.aux_lem_28837 0 fun _ h => p.fld_1707 s.aux_sym_7738 _ _ h (aux_sym_8186 0) (aux_sym_4070.at h₁ 0).aux_sym_5867.2.2.1
  have pt := h₁.aux_lem_28837 1 fun _ h => s.fld_1909 s.aux_sym_7738 _ _ h (aux_sym_8186 1) (aux_sym_3879.at h₁ 1)
  have gp := h₁.aux_lem_28837 1 fun _ h => p.aux_sym_7162 _ _ h (aux_sym_8186 1) (ce.at h₁ 1) (aux_sym_4070.at h₁ 1).aux_sym_5867.2.2.2.2.2.2.2.1
  have aux_sym_7538 := h₁.aux_lem_28837 1 fun _ h => (s.aux_sym_5267 s.aux_sym_7738 _ _ h (aux_sym_8186 1) (ce.at h₁ 1)).2 (aux_sym_4070.at h₁ 1).aux_sym_8142
  have pa := h₁.aux_lem_28837 2 fun _ h => q.fld_828 s.aux_sym_7738 _ _ h (aux_sym_8186 2) (ce.at h₁ 2) (pt.at h₁ 2) (fr.at h₁ 2)
  have aux_sym_5026 := h₁.aux_lem_28837 3 fun _ h => p.fld_2348 s.aux_sym_7738 _ _ h (aux_sym_8186 3) (pa.at h₁ 3) (aux_sym_8154.at h₁ 3)
  have fa := h₁.aux_lem_28837 4 fun _ h => p.fld_2790 s.aux_sym_7738 _ _ h (aux_sym_8186 4) (aux_sym_6886.at h₁ 4) (pa.at h₁ 4) (aux_sym_5026.at h₁ 4)
  have hg := h₁.aux_lem_28837 5 fun _ h => p.fld_923 s.aux_sym_7738 a.count _ _ h (aux_sym_8186 5) (aux_sym_6886.at h₁ 5) (fa.at h₁ 5)
  have aux_sym_4233 := h₁.aux_lem_28837 6 fun _ h => (p.aux_sym_4057 _ _ h (aux_sym_8186 6) (aux_sym_6886.at h₁ 6) (gp.at h₁ 6) (hg.at h₁ 6)).1 (aux_sym_7538.at h₁ 6)
  have lv := h₁.aux_lem_28837 7 fun _ h => (p.lang _ _ h (hs.at h₁ 7)).1 (aux_sym_4233.at h₁ 7)
  have aux_sym_3452 := h₁.aux_lem_28837 8 fun _ h => p.aux_sym_6875 a.trdeg a.basis a.evaluation q.base _ _ h (aux_sym_8186 8) (lv.at h₁ 8)
  have top : ∀ {i P}, i ≤ 99 → AuxNs5983 H^[99 ^ i] P → P (aux_sym_1727 H) := fun hi h => h _ (h₁.aux_sym_1554 hi)
  refine ⟨⟨top (by norm_num) aux_sym_4233, top (by norm_num) lv, top (by norm_num) aux_sym_3452⟩, fun aux_sym_8652 => ?_⟩
  have fs := h₁.aux_lem_28837 1 fun _ h => (s.aux_sym_5267 s.aux_sym_7738 _ _ h (aux_sym_8186 1) (ce.at h₁ 1)).1 (aux_sym_8652.at h₁ 1)
  have aux_sym_3879 := h₁.aux_lem_28837 6 fun _ h => (p.aux_sym_4057 _ _ h (aux_sym_8186 6) (aux_sym_6886.at h₁ 6) (gp.at h₁ 6) (hg.at h₁ 6)).2 (fs.at h₁ 6)
  have lt := h₁.aux_lem_28837 7 fun _ h => (p.lang _ _ h (hs.at h₁ 7)).2 (aux_sym_3879.at h₁ 7)
  exact ⟨top (by norm_num) aux_sym_3879, top (by norm_num) lt⟩

theorem aux_lem_1697 (k : AuxNs416.AuxStruct341) (k' : AuxNs2660.AuxStruct341) (l : AuxNs2660.AuxNs5867) (s : AuxNs1675) (q : AuxNs4368.ComapStruct2)
    (a : AuxStruct184) (p : AuxNs5867) (w : computableDef_40) (e : computableDef_67) : AuxNs3439 := by
  have three : ∀ (f : (ℕ → ℕ) → ℕ → ℕ) G, f^[3] G = f (f (f G)) := fun _ _ => rfl
  have up : ∀ {G P}, aux_sym_8606 G → AuxNs5983 G P → AuxNs5983 (aux_sym_1727 (aux_sym_1727 G))^[99 ^ 0] P := fun h₀ h _ h' =>
    h _ fun b => ((h₀.aux_sym_5424 b).trans (h₀.aux_sym_1727.aux_sym_5424 b)).trans (h' b)
  have weak := aux_lem_1849 k s q a p w.1.aux_sym_1727.aux_sym_1727 (up w.1 w.2.2)
    (AuxNs4368.aux_lem_32036 k' l q w.1 fun _ h => (w.2.2 _ h).aux_sym_5867.1) (aux_lem_29305 k s a p w.1 w.2.2)
  have aux_sym_8652 := aux_lem_1849 k s q a p e.1.aux_sym_1727.aux_sym_1727 (up e.1 fun _ h => (e.2.2 _ h).weak)
    (AuxNs4368.aux_lem_32036 k' l q e.1 fun _ h => (e.2.2 _ h).weak.aux_sym_5867.1)
    (aux_lem_29305 k s a p e.1 fun _ h => (e.2.2 _ h).weak)
  unfold AuxNs3439 aux_sym_6159.auxDef_10187 aux_sym_6159.auxDef_13708
  rw [three, three]
  exact ⟨⟨k.aux_sym_7016 _ (k.aux_sym_7016 _ (k.aux_sym_7016 _ w.2.1)), weak.1⟩,
    k.aux_sym_7016 _ (k.aux_sym_7016 _ (k.aux_sym_7016 _ e.2.1)), aux_sym_8652.2 (up e.1 fun _ h => (e.2.2 _ h).aux_sym_8142)⟩

end aux_sym_5167.aux_sym_6159
