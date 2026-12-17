import Proofs.NumberField.NumberFieldMvpolySubfield

namespace aux_sym_5167.AuxNs5494
open aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_956 aux_sym_5167.V.AuxNs1303 aux_sym_5167.AuxNs416

structure AuxStruct184 : Prop where
  sizes : aux_sym_6159.AuxNs6858
  fld_1733 : aux_sym_6159.AuxNs5175
  fraction : aux_sym_6159.AuxNs298
  aux_sym_3699 : aux_sym_6159.AuxNs6470
  descend : aux_sym_6159.AuxNs2800
  fld_847 : aux_sym_6159.AuxNs5920
  aux_sym_6812 : aux_sym_6159.AuxNs354
  fld_1658 : aux_sym_6159.AuxNs3497
  fld_2448 : aux_sym_6159.AuxNs5256
  fld_2383 : AuxNs2660.derivationSubalgebraDef_6 fun _ _ _ _ => True
  aux_sym_10751 : AuxNs4368.auxDef_9426
  base : AuxNs4368.AuxNs1115
  closure : AuxNs289.derivationAlgHomDef_37
  aux_sym_7738 : AuxNs1230
  count : AuxNs6103.numberFieldFinrankAevalDef_3
  trdeg : numberFieldDef_217
  basis : derivationDef_58
  evaluation : numberFieldDerivationMatrixDef_2
  basic : AuxNs32.AuxNs2829
  monic : AuxNs32.mvpolyPolyAevalDef_19
  charpoly : AuxNs32.mvpolyMatrixCardDef_7
  fld_2666 : AuxNs32.AuxNs3550
  fld_866 : AuxNs32.AuxNs3825
  aux_sym_6031 : AuxNs391.auxDef_8382
  root : AuxNs5666.AuxNs1919 (AuxNs391.aux_sym_6031 0)^[9]
  height : numberFieldSumDef_3 (AuxNs391.aux_sym_6031 0)^[9]
  sized : cardAevalDef
  reg : derivationMvpolyLogDef
  regular : intermediateFieldDef_73
  transfer : AuxNs1303.auxDef_11788

structure AuxNs5867 : Prop where
  aux_sym_9085 : AuxNs5494.auxDef_3752
  fld_1441 : AuxNs5494.AuxNs5232
  aux_sym_10121 : AuxNs5494.AuxNs2262
  aux_sym_4843 : AuxNs5494.AuxNs1966
  fld_2808 : AuxNs5494.aux_sym_4880
  aux_sym_4161 : AuxNs5494.AuxNs6145
  fld_613 : AuxNs5494.AuxNs4963
  aux_sym_8775 : AuxNs5494.AuxNs6810
  aux_sym_5001 : AuxNs5494.auxDef_4330
  fld_553 : AuxNs5494.AuxNs5369
  fld_518 : AuxNs5494.AuxNs3417
  fld_1365 : AuxNs5494.aux_sym_9399
  fld_1005 : AuxNs5494.AuxNs2156
  fld_322 : AuxNs5494.auxDef_2109
  fld_2422 : AuxNs5494.AuxNs1332
  fld_469 : AuxNs5494.AuxNs2674
  fld_2611 : AuxNs5494.AuxNs3343
  aux_sym_3709 : AuxNs5494.AuxNs4973
  aux_sym_3606 : AuxNs5494.aux_sym_7242
  aux_sym_9745 : AuxNs5494.AuxNs4406
  fld_2852 : AuxNs5494.AuxNs3537
  fld_959 : AuxNs5494.auxDef_5645
  fld_2874 : AuxNs5494.AuxNs1829
  fld_2207 : AuxNs5494.auxDef_9493
  fld_99 : AuxNs5494.AuxNs2200
  aux_sym_4853 : AuxNs5494.AuxNs1088
  fld_1277 : AuxNs5494.AuxNs903
  fld_1736 : AuxNs5494.AuxNs2222
  aux_sym_7352 : AuxNs5494.AuxNs690
  aux_sym_7024 : AuxNs5494.AuxNs4687

theorem aux_lem_22057 {a : ℕ} {G : ℕ → ℕ} (h : ∀ i, 0 < i → AuxNs5212 a G^[i]) {i j : ℕ} (hi : 0 < i) (hij : 99 * i ≤ j) :
    AuxNs57 a G^[i] G^[j] := by
  refine ⟨h i hi, fun b => ?_⟩
  have h₁ := h 1 one_pos
  have le : id ≤ G := fun x => by
    have := (Nat.le_self_pow (n := 4) (by norm_num) (a + x + 2)).trans (h₁.aux_sym_6938 x)
    simp only [Function.iterate_one] at this
    change x ≤ G x
    omega
  rw [← Function.iterate_mul]
  exact Function.monotone_iterate_of_id_le le (by omega) b

theorem aux_lem_25860 (k : AuxStruct184) (p : AuxNs5867) : auxDef_7839 :=
  p.fld_2207 k.aux_sym_6031 (p.fld_959 k.basic k.monic k.charpoly k.fld_2666 k.fld_866) (p.fld_2874 k.sized) k.root
    k.height

theorem aux_lem_20736 (k : AuxStruct184) (p : AuxNs5867) (a : ℕ) : auxDef_4140 a (aux_sym_1741 a)^[99 ^ 2 * (2 * a + 1)] := by
  have aux_sym_939 := aux_lem_25860 k p a
  obtain ⟨c, hc⟩ : ∃ c, c = 2 * a + 1 := ⟨_, rfl⟩
  rw [← hc]
  have st : ∀ i j, 0 < i → 99 * i ≤ j → AuxNs57 a (aux_sym_1741 a)^[i] (aux_sym_1741 a)^[j] := fun _ _ => aux_lem_22057 aux_sym_939
  have tm := p.fld_553 _ _ (aux_sym_1741 a)^[99 * c] (aux_sym_939 99 (by norm_num))
    (fun b => by rw [← Function.iterate_mul, hc]) (p.aux_sym_8775 k.fld_2383 p.aux_sym_9085 _ _ _ (st 1 99 one_pos le_rfl))
    (p.aux_sym_5001 p.aux_sym_9085 _ _ _ (st 1 99 one_pos le_rfl))
  exact p.fld_518 k.closure k.fld_2448 k.aux_sym_10751 p.fld_1441 _ _ _
    (st (99 * c) (99 ^ 2 * c) (by omega) (by omega)) tm

theorem aux_lem_22871 (k : AuxStruct184) (p : AuxNs5867) (g : ℕ) : Core g (size (depth g)) := by
  have aux_sym_939 := aux_lem_25860 k p (g + 1)
  have bound := p.fld_99 g
  have aux_sym_4565 := aux_lem_20736 k p (g + 1)
  obtain ⟨c, hc⟩ : ∃ c, c = 2 * (g + 1) + 1 := ⟨_, rfl⟩
  rw [← hc] at bound aux_sym_4565
  have st : ∀ i j, 0 < i → 99 * i ≤ j → AuxNs57 (g + 1) (aux_sym_1741 (g + 1))^[i] (aux_sym_1741 (g + 1))^[j] :=
    fun _ _ => aux_lem_22057 aux_sym_939
  have re := fun j hj => p.aux_sym_10121 _ _ _ (st 1 j one_pos hj)
  have ge := p.aux_sym_4843 _ _ _ (st 1 99 one_pos le_rfl)
  have aux_sym_6198 := p.fld_2808 k.fld_1733 k.fraction k.aux_sym_3699 k.descend k.fld_847 k.aux_sym_6812
    k.fld_1658 _ _ _ (st 99 (99 ^ 2) (by norm_num) (by norm_num)) ge
  have aux_sym_6682 := p.aux_sym_4161 k.fld_1733 k.fld_2448 _ _ _ (st (99 ^ 2) (99 ^ 3) (by norm_num) (by norm_num))
    (re _ (by norm_num)) aux_sym_6198
  have aux_sym_783 := p.fld_613 k.fld_2448 _ _ _ (st (99 ^ 3) (99 ^ 4) (by norm_num) (by norm_num)) (re _ (by norm_num)) aux_sym_6682
  have la := fun j hj => p.fld_1005 k.aux_sym_7738 _ _ _ (st (99 ^ 2 * c) j (by omega) hj) aux_sym_4565
  have aux_sym_6886 := fun j hj => p.fld_469 k.aux_sym_7738 _ _ _ (st 1 j one_pos hj)
  have aux_sym_8154 := p.fld_1365 _ _ _ (st (99 ^ 4) (99 ^ 6 * c) (by norm_num) (by omega)) aux_sym_783
  have aux_sym_5026 := p.fld_322 k.aux_sym_7738 _ _ _ (st (99 ^ 6 * c) (99 ^ 7 * c) (by omega) (by omega)) (la _ (by omega)) aux_sym_8154
  have fa := p.fld_2422 k.aux_sym_7738 _ _ _ (st (99 ^ 7 * c) (99 ^ 8 * c) (by omega) (by omega)) (aux_sym_6886 _ (by omega))
    (la _ (by omega)) aux_sym_5026
  have hg := p.fld_2611 k.aux_sym_7738 k.count _ _ _ (st (99 ^ 8 * c) (99 ^ 9 * c) (by omega) (by omega))
    (aux_sym_6886 _ (by omega)) fa
  exact ⟨_, aux_sym_939 _ (by omega), aux_sym_6886 _ (by omega), hg, p.aux_sym_3709 _ _ _ (st 1 _ one_pos (by omega)), bound⟩

theorem aux_lem_13400 (k : AuxStruct184) (p : AuxNs5867)
    (h : numberFieldFinrankLogDef_77 (fun n β d => auxDef_2572 (n + d) β) fun n β d L => L + auxDef_2572 (n + d) β) :
    auxDef_10963 ∧ auxDef_8436 ∧ auxDef_1390 := by
  have good := p.fld_1736 k.reg k.regular k.transfer p.aux_sym_9085 p.fld_1277 _ _ h
  beta_reduce at good
  obtain ⟨h₁, h₂, h₃⟩ := p.aux_sym_7024 (p.aux_sym_4853 k.aux_sym_6031)
  have lang := h₂ (p.aux_sym_9745 k.sizes _ _ _ _ (aux_lem_22871 k p) (fun _ _ _ hL => add_nonneg hL (Nat.cast_nonneg _)) good)
  refine ⟨h₁ (p.aux_sym_3606 k.sizes _ _ _ _ (aux_lem_22871 k p) (fun _ _ _ hL => add_nonneg hL (Nat.cast_nonneg _)) good), lang, ?_⟩
  unfold auxDef_8436 aux_sym_6159.auxDef_9059 at lang
  have aux_sym_2811 := p.fld_2852 k.trdeg k.basis k.evaluation k.base _ _ _ lang
  beta_reduce at aux_sym_2811
  exact h₃ aux_sym_2811

theorem of_log_lem_37 (k : AuxStruct184) (p : AuxNs5867) (E : ℕ → ℕ → ℕ) (hE : ∀ g, E (g + 1) (aux_sym_6365 g) = aux_sym_6064 g)
    (h : numberFieldFinrankLogDef_77 (fun n β _ => E n β) fun n β d L => E n β * (d * (1 + Real.log d) ^ E n β + L) + d) :
    auxDef_14136 ∧ auxDef_11827 ∧ auxDef_8248 := by
  have good := p.fld_1736 k.reg k.regular k.transfer p.aux_sym_9085 p.fld_1277 _ _ h
  simp only [hE] at good
  have nonneg : ∀ (g d : ℕ) (L : ℝ), 0 ≤ L → 0 ≤ aux_sym_6064 g * (d * (1 + Real.log d) ^ aux_sym_6064 g + L) + d :=
    fun g d L hL => by
      have := Real.log_natCast_nonneg d
      positivity
  obtain ⟨h₁, h₂, h₃⟩ := p.aux_sym_7352 (p.aux_sym_4853 k.aux_sym_6031)
  have lang := h₂ (p.aux_sym_9745 k.sizes _ _ _ _ (aux_lem_22871 k p) nonneg good)
  refine ⟨h₁ (p.aux_sym_3606 k.sizes _ _ _ _ (aux_lem_22871 k p) nonneg good), lang, ?_⟩
  unfold auxDef_11827 at lang
  have aux_sym_2811 := p.fld_2852 k.trdeg k.basis k.evaluation k.base _ _ _ lang
  beta_reduce at aux_sym_2811
  exact h₃ aux_sym_2811

end aux_sym_5167.AuxNs5494
