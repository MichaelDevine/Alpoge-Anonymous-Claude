module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly41
public import Proofs.Calculus.TracePrimeDeriv

@[expose] public section

namespace aux_sym_5167.AuxNs416
open aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.aux_sym_956

structure AuxStruct341 : Prop where
  wedge : kaehlerAlgHomSumDef
  evaluation : numberFieldDerivationLinearMapDef
  basis : numberFieldDerivationDef
  aux_sym_2013 : intermediateFieldNumberFieldDef_3
  dual : AuxNs5957.intermediateFieldDerivationDef_9
  aux_sym_9085 : AuxNs228.auxDef_8525
  transfer : AuxNs228.auxDef_1547
  sections : AuxNs5666.AuxNs1176
  aux_sym_7016 : computableDef_3

structure AuxNs1675 : Prop where
  fld_363 : AuxNs1916
  fld_2285 : AuxNs3576
  fld_1592 : AuxNs4615
  fld_1743 : AuxNs4547
  fld_313 : AuxNs4109
  localFrame : AuxNs1464
  centre : AuxNs3617
  aux_sym_8086 : AuxNs1423
  aux_sym_9165 : AuxNs4914
  fld_2315 : AuxNs4088
  fld_770 : AuxNs1188
  parameters : AuxNs5960
  rank : AuxNs6223
  fld_2410 : AuxNs2973
  fld_1033 : AuxNs2374
  aux_sym_7738 : AuxNs1230
  fld_1909 : AuxNs1730
  aux_sym_5267 : AuxNs2419
  fld_2131 : AuxNs745
  fld_425 : AuxNs6351
  fld_711 : AuxNs3594
  genericPoint : AuxNs5528
  fld_1240 : AuxNs6660
  dualBasis : AuxNs2554
  fld_2318 : AuxNs2958
  aux_sym_4679 : AuxNs5360
  fld_2786 : AuxNs681
  fld_2310 : AuxNs4859
  fld_2603 : AuxNs1167
  atlas : AuxNs1179
  fld_1193 : AuxNs2915
  aux_sym_4466 : AuxNs3939
  fld_992 : AuxNs6009
  aux_sym_1692 : AuxNs2018
  fld_689 : AuxNs1281
  fld_1008 : AuxNs965
  placesOver : AuxNs5575
  fld_398 : AuxNs973
  aux_sym_5415 : AuxNs3769

theorem aux_lem_1849 (k : AuxStruct341) (s : AuxNs1675) {G : ℕ → ℕ} (h₀ : aux_sym_8606 G) (aux_sym_6476 : AuxNs5983 G AuxStruct250) :
    numberFieldNormDef (aux_sym_1727 (aux_sym_1727 G)) ∧ auxDef_13427 (aux_sym_1727 (aux_sym_1727 G)) ∧
      (AuxNs5983 G aux_sym_340.numberFieldFinrankLogDef_39 → auxDef_6118 (aux_sym_1727 (aux_sym_1727 G))) := by
  have basis := s.fld_770 s.aux_sym_8086
  have frame := s.fld_2410 (s.localFrame s.fld_363 s.fld_2285 s.fld_1592
    s.fld_1743 s.fld_313) s.fld_2315 basis s.parameters s.rank k.wedge
  have cr : AuxNs5983 (aux_sym_1727 G)^[99 ^ 0] numberFieldDerivationDef_5 := h₀.aux_lem_2203 fun _ h =>
    s.fld_1240 frame s.rank k.evaluation _ _ h (aux_sym_6476 _ fun _ => le_rfl).aux_sym_5867.1
  have up : ∀ {P}, AuxNs5983 G P → AuxNs5983 (aux_sym_1727 G)^[99 ^ 0] P := fun h _ h' => h _ fun b => (h₀.aux_sym_5424 b).trans (h' b)
  have aux_sym_4070 := up aux_sym_6476
  have h₁ := h₀.aux_sym_1727
  generalize aux_sym_1727 G = H at cr up aux_sym_4070 h₁
  have aux_sym_8186 : ∀ i, AuxNs32.AuxNs263 H^[99 ^ i] := fun i => (aux_sym_4070.at h₁ i (Nat.zero_le i)).aux_sym_5867.1
  have ce := h₁.aux_lem_28837 0 fun _ h => k.aux_sym_9085 _ _ h
  have aux_sym_3879 := h₁.aux_lem_28837 0 fun _ h => k.transfer _ _ h (aux_sym_8186 0) (aux_sym_4070.at h₁ 0).aux_sym_5867.2.2.2.2.2.2.1
  have hs := h₁.aux_lem_28837 0 fun _ h =>
    k.sections _ _ h (aux_sym_8186 0) (aux_sym_4070.at h₁ 0).aux_sym_5867.2.2.2.2.2.2.2.1 (aux_sym_4070.at h₁ 0).aux_sym_7000
  have gp := h₁.aux_lem_28837 0 fun _ h => s.genericPoint _ _ h (aux_sym_8186 0)
  have pt := h₁.aux_lem_28837 1 fun _ h => s.fld_1909 s.aux_sym_7738 _ _ h (aux_sym_8186 1) (aux_sym_3879.at h₁ 1)
  have aux_sym_7538 := h₁.aux_lem_28837 1 fun _ h => (s.aux_sym_5267 s.aux_sym_7738 _ _ h (aux_sym_8186 1) (ce.at h₁ 1)).2 (aux_sym_4070.at h₁ 1).aux_sym_8142
  have fa := h₁.aux_lem_28837 2 fun _ h => s.fld_2131 s.aux_sym_7738 _ _ h (aux_sym_8186 2) (ce.at h₁ 2) (pt.at h₁ 2)
  have aux_sym_692 := h₁.aux_lem_28837 2 fun _ h => s.fld_425 s.aux_sym_7738 _ _ h (aux_sym_8186 2) (pt.at h₁ 2)
  have hb := h₁.aux_lem_28837 2 fun _ h => s.fld_711 s.aux_sym_7738 _ _ h (aux_sym_8186 2) (pt.at h₁ 2) (hs.at h₁ 2)
  have aux_sym_10091 := h₁.aux_lem_28837 2 fun _ h => s.fld_2318 s.aux_sym_7738 s.centre _ _ h (aux_sym_8186 2) (pt.at h₁ 2) (gp.at h₁ 2)
  have top := s.aux_sym_4679 s.aux_sym_7738 (s.dualBasis s.rank k.basis k.dual) s.rank k.evaluation
    (s.fld_1033 s.fld_2315 basis k.wedge) _ _ (h₁.aux_sym_1034 3 (h₁.aux_sym_1554 (by norm_num))) (aux_sym_8186 3)
    (gp.at h₁ 3) (aux_sym_10091.at h₁ 3) (cr.at h₁ 3) (fa.at h₁ 3) (aux_sym_692.at h₁ 3) (hb.at h₁ 3)
  refine ⟨aux_sym_10091 _ (h₁.aux_sym_1554 (by norm_num)), top.2 (aux_sym_7538.at h₁ 3), fun aux_sym_8652 => top.1 ?_⟩
  exact (h₁.aux_lem_28837 1 fun _ h => (s.aux_sym_5267 s.aux_sym_7738 _ _ h (aux_sym_8186 1) (ce.at h₁ 1)).1 ((up aux_sym_8652).at h₁ 1)).at h₁ 3

theorem aux_lem_1697 (k : AuxStruct341) (s : AuxNs1675) (w : computableDef_40) (e : computableDef_67) : AuxNs3439 := by
  have two : ∀ (f : (ℕ → ℕ) → ℕ → ℕ) G, f^[2] G = f (f G) := fun _ _ => rfl
  have a := aux_lem_1849 k s w.1 w.2.2
  have b := aux_lem_1849 k s e.1 fun _ h => (e.2.2 _ h).weak
  unfold AuxNs3439 auxDef_10187 auxDef_13708
  rw [two, two]
  exact ⟨⟨k.aux_sym_7016 _ (k.aux_sym_7016 _ e.2.1), b.2.2 fun _ h => (e.2.2 _ h).aux_sym_8142⟩,
    k.aux_sym_7016 _ (k.aux_sym_7016 _ w.2.1), a.2.1, a.1⟩

theorem aux_lem_8423 (k : AuxStruct341) (s : AuxNs1675) (h : AuxNs3439) :
    numberFieldFinrankFinsetDef_19 ∧ numberFieldFinrankLogDef_119 ∧ numberFieldFinrankFinsetDef_30 ∧ numberFieldFinrankFinsetDef_11 ∧ numberFieldFinrankFinsetDef_27 := by
  have atlas := s.atlas k.aux_sym_2013 s.aux_sym_9165 s.aux_sym_8086 (s.fld_770 s.aux_sym_8086)
  have dual := s.dualBasis s.rank k.basis k.dual
  have poly := s.aux_sym_4466 s.aux_sym_7738
  have of := s.fld_398 s.aux_sym_7738 atlas
    (s.fld_1193 (s.fld_2603 s.fld_2786 s.fld_2310) atlas dual s.centre) dual s.rank k.evaluation poly
    (s.aux_sym_1692 s.aux_sym_7738 poly s.fld_992) s.fld_1008 _ h.2.2.2
  have pr := s.aux_sym_5415 s.aux_sym_7738 (s.fld_689 s.aux_sym_7738) s.fld_1008 (s.placesOver s.aux_sym_7738)
  have aux_sym_8652 := (of _).1 h.1.2
  have weak := (of _).2 h.2.2.1
  exact ⟨aux_sym_8652, weak, (pr.1 aux_sym_8652).1, (pr.1 aux_sym_8652).2, pr.2 weak⟩

end aux_sym_5167.AuxNs416
