module
public import Proofs.Sheaf.SheafIntermediateFieldNumberField3
public import Proofs.General.AuxDefs30

@[expose] public section

namespace aux_sym_5167.AuxNs416.AuxNs4368
open aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.aux_sym_956

structure ComapStruct2 : Prop where
  fld_2990 : AuxNs5790
  comap : AuxNs2567
  base : AuxNs1115
  aux_sym_10751 : AuxNs4542
  fld_173 : AuxNs2309
  generators : AuxNs3527
  aux_sym_1692 : AuxNs2018
  aux_sym_7556 : AuxNs5093
  fld_828 : AuxNs5510
  aux_sym_4679 : AuxNs5360
  fld_453 : AuxNs3943
  aux_sym_1882 : AuxNs6039

theorem aux_lem_32036 (k : AuxNs2660.AuxStruct341) (l : AuxNs2660.AuxNs5867) (p : ComapStruct2) {G : ℕ → ℕ} (h₀ : aux_sym_8606 G)
    (aux_sym_8186 : AuxNs5983 G AuxNs32.AuxNs263) : AuxNs5983 (aux_sym_1727 (aux_sym_1727 G))^[99 ^ 1] auxDef_2274 := by
  replace aux_sym_8186 : AuxNs5983 G^[99 ^ 0] AuxNs32.AuxNs263 := aux_sym_8186
  have h₁ := h₀.aux_sym_1727
  have h₂ := h₁.aux_sym_1727
  have aux_sym_10535 := l.pole (l.finite k.pole l.place)
  have ce := h₀.aux_lem_28837 0 fun _ h => k.aux_sym_9085 _ _ h
  have aux_sym_8154 := h₀.aux_lem_28837 0 fun _ h => k.root _ _ h (aux_sym_8186.at h₀ 0)
  have aux_sym_3 := h₀.aux_lem_28837 0 fun _ h => k.minpoly _ _ h (aux_sym_8186.at h₀ 0)
  have fa := h₀.aux_lem_28837 1 fun _ h => k.factor _ _ h (aux_sym_8186.at h₀ 1) (aux_sym_8154.at h₀ 1)
  have al := h₀.aux_lem_28837 1 fun _ h => l.aux_sym_4310 aux_sym_10535 _ _ h (aux_sym_8186.at h₀ 1) (ce.at h₀ 1) (aux_sym_3.at h₀ 1)
  have aux_sym_2891 := h₀.aux_lem_28837 2 fun _ h => l.simple _ _ h (aux_sym_8186.at h₀ 2) (ce.at h₀ 2) (fa.at h₀ 2)
  have aux_sym_1403 := h₁.aux_lem_2203 fun _ h => l.model _ _ h ((aux_sym_8186.next h₀).at h₁ 0) ((al.next h₀).at h₁ 0) ((aux_sym_2891.next h₀).at h₁ 0)
  have aux_sym_1303 := h₁.aux_lem_2203 fun _ h => k.aux_sym_4310 _ _ h ((aux_sym_8186.next h₀).at h₁ 0) ((aux_sym_8154.next h₀).at h₁ 0)
    ((aux_sym_3.next h₀).at h₁ 0)
  exact h₂.aux_lem_28837 0 fun _ h => p.aux_sym_7556 k.dual k.ext (p.aux_sym_10751 k.pole l.place p.comap) _ _ h
    (((aux_sym_8186.next h₀).next h₁).at h₂ 0) (((ce.next h₀).next h₁).at h₂ 0) (aux_sym_1303.at h₂ 0) (aux_sym_1403.at h₂ 0)

theorem aux_lem_1849 (k : AuxStruct341) (s : AuxNs1675) (p : ComapStruct2) {H : ℕ → ℕ} (h₁ : aux_sym_8606 H) (aux_sym_4070 : AuxNs5983 H^[99 ^ 0] AuxStruct250)
    (fr : AuxNs5983 H^[99 ^ 1] auxDef_2274) :
    auxDef_11018 (aux_sym_1727 H) ∧ (AuxNs5983 H^[99 ^ 0] aux_sym_340.numberFieldFinrankLogDef_39 → auxDef_7810 (aux_sym_1727 H)) := by
  have aux_sym_8186 : ∀ i, AuxNs32.AuxNs263 H^[99 ^ i] := fun i => (aux_sym_4070.at h₁ i (Nat.zero_le i)).aux_sym_5867.1
  have ce := h₁.aux_lem_28837 0 fun _ h => k.aux_sym_9085 _ _ h
  have aux_sym_3879 := h₁.aux_lem_28837 0 fun _ h => k.transfer _ _ h (aux_sym_8186 0) (aux_sym_4070.at h₁ 0).aux_sym_5867.2.2.2.2.2.2.1
  have hs := h₁.aux_lem_28837 0 fun _ h =>
    k.sections _ _ h (aux_sym_8186 0) (aux_sym_4070.at h₁ 0).aux_sym_5867.2.2.2.2.2.2.2.1 (aux_sym_4070.at h₁ 0).aux_sym_7000
  have gp := h₁.aux_lem_28837 0 fun _ h => s.genericPoint _ _ h (aux_sym_8186 0)
  have pt := h₁.aux_lem_28837 1 fun _ h => s.fld_1909 s.aux_sym_7738 _ _ h (aux_sym_8186 1) (aux_sym_3879.at h₁ 1)
  have aux_sym_7538 := h₁.aux_lem_28837 1 fun _ h => (s.aux_sym_5267 s.aux_sym_7738 _ _ h (aux_sym_8186 1) (ce.at h₁ 1)).2 (aux_sym_4070.at h₁ 1).aux_sym_8142
  have pa := h₁.aux_lem_28837 2 fun _ h => p.fld_828 s.aux_sym_7738 _ _ h (aux_sym_8186 2) (ce.at h₁ 2) (pt.at h₁ 2) (fr.at h₁ 2)
  have aux_sym_692 := h₁.aux_lem_28837 2 fun _ h => s.fld_425 s.aux_sym_7738 _ _ h (aux_sym_8186 2) (pt.at h₁ 2)
  have hb := h₁.aux_lem_28837 2 fun _ h => s.fld_711 s.aux_sym_7738 _ _ h (aux_sym_8186 2) (pt.at h₁ 2) (hs.at h₁ 2)
  have aux_sym_10091 := h₁.aux_lem_28837 2 fun _ h => s.fld_2318 s.aux_sym_7738 s.centre _ _ h (aux_sym_8186 2) (pt.at h₁ 2) (gp.at h₁ 2)
  have top := p.aux_sym_4679 s.aux_sym_7738 (s.dualBasis s.rank k.basis k.dual) s.rank k.evaluation
    (s.fld_1033 s.fld_2315 (s.fld_770 s.aux_sym_8086) k.wedge)
    (p.fld_173 p.fld_2990 s.rank k.evaluation p.base) _ _ (h₁.aux_sym_1034 3 (h₁.aux_sym_1554 (by norm_num)))
    (aux_sym_8186 3) (gp.at h₁ 3) (aux_sym_10091.at h₁ 3) (pa.at h₁ 3) (aux_sym_692.at h₁ 3) (hb.at h₁ 3)
  refine ⟨top.2 (aux_sym_7538.at h₁ 3), fun aux_sym_8652 => top.1 ?_⟩
  exact (h₁.aux_lem_28837 1 fun _ h => (s.aux_sym_5267 s.aux_sym_7738 _ _ h (aux_sym_8186 1) (ce.at h₁ 1)).1 (aux_sym_8652.at h₁ 1)).at h₁ 3

theorem aux_lem_1697 (k : AuxStruct341) (k' : AuxNs2660.AuxStruct341) (l : AuxNs2660.AuxNs5867) (s : AuxNs1675) (p : ComapStruct2) (w : computableDef_40)
    (e : computableDef_67) : AuxNs3439 := by
  have three : ∀ (f : (ℕ → ℕ) → ℕ → ℕ) G, f^[3] G = f (f (f G)) := fun _ _ => rfl
  have up : ∀ {G P}, aux_sym_8606 G → AuxNs5983 G P → AuxNs5983 (aux_sym_1727 (aux_sym_1727 G))^[99 ^ 0] P := fun h₀ h _ h' =>
    h _ fun b => ((h₀.aux_sym_5424 b).trans (h₀.aux_sym_1727.aux_sym_5424 b)).trans (h' b)
  have a := aux_lem_1849 k s p w.1.aux_sym_1727.aux_sym_1727 (up w.1 w.2.2) (aux_lem_32036 k' l p w.1 fun _ h => (w.2.2 _ h).aux_sym_5867.1)
  have b := aux_lem_1849 k s p e.1.aux_sym_1727.aux_sym_1727 (up e.1 fun _ h => (e.2.2 _ h).weak)
    (aux_lem_32036 k' l p e.1 fun _ h => (e.2.2 _ h).weak.aux_sym_5867.1)
  unfold AuxNs3439 auxDef_10187 auxDef_13708
  rw [three, three]
  exact ⟨⟨k.aux_sym_7016 _ (k.aux_sym_7016 _ (k.aux_sym_7016 _ e.2.1)), b.2 (up e.1 fun _ h => (e.2.2 _ h).aux_sym_8142)⟩,
    k.aux_sym_7016 _ (k.aux_sym_7016 _ (k.aux_sym_7016 _ w.2.1)), a.1⟩

theorem aux_lem_1071 (k : AuxStruct341) (s : AuxNs1675) (p : ComapStruct2) (h₀ : AuxNs416.AuxNs3439) (h : AuxNs3439) :
    sheafNumberFieldFinrankDef_6 ∧ sheafNumberFieldFinrankDef_7 ∧ sheafNumberFieldFinrankDef_4 := by
  have atlas := s.atlas k.aux_sym_2013 s.aux_sym_9165 s.aux_sym_8086 (s.fld_770 s.aux_sym_8086)
  have dual := s.dualBasis s.rank k.basis k.dual
  have poly := s.aux_sym_4466 s.aux_sym_7738
  have of := p.fld_453 s.aux_sym_7738 atlas
    (s.fld_1193 (s.fld_2603 s.fld_2786 s.fld_2310) atlas dual s.centre) dual s.rank k.evaluation poly
    (s.aux_sym_1692 s.aux_sym_7738 poly s.fld_992) s.fld_1008 p.generators
    (p.aux_sym_1692 s.aux_sym_7738 poly s.fld_992) _ h₀.2.2.2
  exact ⟨(of _).1 h.1.2, (of _).2 h.2.2, p.aux_sym_1882 s.aux_sym_7738 s.aux_sym_9165 ((of _).1 h.1.2)⟩

end aux_sym_5167.AuxNs416.AuxNs4368
