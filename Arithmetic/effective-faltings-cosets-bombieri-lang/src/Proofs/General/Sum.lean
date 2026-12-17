module
public import Proofs.Calculus.TracePrimeDeriv
public import Proofs.NumberField.NumberFieldPlaceDerivation

@[expose] public section

namespace aux_sym_5167.V.AuxNs1934
open aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.Field aux_sym_5167.V.aux_sym_7037.aux_sym_8946 AuxNs47 AuxNs228 aux_sym_66 AuxNs5464 aux_sym_340
variable {G : ℕ → ℕ}

def AuxStruct276 (G : ℕ → ℕ) : Prop := AuxNs32.AuxNs263 G ∧ AuxNs32.AuxNs1834 G ∧ numberFieldSumDef_3 G ∧ mvpolyCardDef_13 G ∧ numberFieldFinrankFinsetDef_12 G ∧
  intermediateFieldDerivationRingHomDef_4 G ∧ finsetDef_420 G ∧ aevalDef_24 G ∧ numberFieldFinsetSumDef_3 G ∧ AuxNs4517 G

def auxDef_8026 : Prop := ∀ G G', AuxNs156 4 G G' → cardDef_54 G → AuxStruct276 G'

def aux_sym_141 (G : ℕ → ℕ) : Prop := AuxStruct276 G ∧ AuxNs1781 G ∧ cardDef_148 G ∧ cardSumDef_16 G ∧ derivationDef_119 G ∧
  derivationSubmoduleLogDef G ∧ derivationMatrixDetDef_17 G ∧ derivationFinsetDef_9 G ∧ derivationFinsetDef_10 G ∧ AuxNs6074 G ∧
  auxDef_3850 G ∧ AuxNs3730 G ∧ AuxNs5811 G ∧ AuxNs1808 G ∧ numberFieldAlgHomFinsetDef_3 G ∧ AuxNs3050 G

def auxDef_3679 (G : ℕ → ℕ) : Prop := numberFieldPlaceMvpolyDef_14 G G ∧ numberFieldPlaceFinrankDef_95 G G ∧ auxDef_9033 G G

structure AuxStruct341 : Prop where
  dual : auxDef_12438
  aux_sym_6266 : AuxNs5957.intermediateFieldDerivationDef_9
  ext : AuxNs5957.intermediateFieldDerivationDef_13
  expansion : aux_sym_6479.AuxNs370.intermediateFieldDerivationSumDef_2
  aux_sym_2581 : aux_sym_6479.AuxNs370.intermediateFieldDerivationRingHomDef_3
  aux_sym_5528 : aux_sym_6479.AuxNs370.placeIdealDef_3
  aux_sym_7738 : aux_sym_6479.aux_sym_66.AuxNs1230
  bracket : aux_sym_6479.derivationDef_72
  aux_sym_2690 : aux_sym_6479.derivationMatrixDetDef_6
  short : aux_sym_6479.matrixDetCardDef_4
  wronskian : aux_sym_6479.AuxNs5464.AuxNs192
  simple : AuxNs289.AuxNs1551
  aux_sym_6434 : AuxNs289.coeffMultisetProdDef
  aux_sym_3679 : AuxNs289.multisetEvalProdDef
  closure : AuxNs289.derivationAlgHomDef_37
  above : aux_sym_6479.aux_sym_340.AuxNs5228
  rankOne : aux_sym_6479.aux_sym_340.AuxNs4491
  compare : AuxNs296.numberFieldFinrankSumDef_6
  le : AuxNs296.numberFieldSumDef_6
  sum : AuxNs6103.AuxNs5265
  count : AuxNs6103.numberFieldFinrankAevalDef_3
  etale : AuxNs6622
  tangent : auxDef_1953

structure SumStruct2 : Prop where
  mono : auxDef_9063
  values : auxDef_9320
  lift : intermediateFieldMvpolyAlgHomDef
  cut : AuxNs5252
  aux_sym_7565 : auxDef_3680
  next : auxDef_6953
  kernel : AuxNs653
  relative : AuxNs1589
  push : AuxNs1821
  aux_sym_9085 : auxDef_8525
  root : AuxNs1070
  minpoly : auxDef_3722
  aux_sym_4310 : auxDef_5590
  factor : auxDef_5708
  simple : auxDef_12914
  extend : auxDef_4354
  transfer : auxDef_1547
  aux_sym_9131 : auxDef_9248
  aux_sym_2013 : auxDef_13082
  expansion : auxDef_10249
  pivot : auxDef_7874
  aux_sym_5639 : auxDef_5528
  aux_sym_8360 : auxDef_13678
  aux_sym_1170 : auxDef_8078
  aux_sym_4871 : auxDef_6389
  aux_sym_5624 : auxDef_14076
  aux_sym_2690 : auxDef_7295
  aux_sym_5421 : AuxNs6041
  level : finsetDef_199
  dichotomy : AuxNs6576
  commuting : auxDef_2877
  wronskian : auxDef_9740
  aux_sym_4681 : auxDef_8086
  fld_2513 : auxDef_12782
  degree : auxDef_1772
  aux_sym_5808 : auxDef_4901
  fld_1116 : auxDef_7994
  aux_sym_889 : auxDef_12645
  leading : derivationSumProdDef
  order : auxDef_5304
  aux_sym_10276 : auxDef_10507
  aux_sym_6266 : auxDef_3350
  split : auxDef_3218
  gate : auxDef_8182
  quotient : auxDef_13023
  space : AuxNs3379
  aux_sym_8097 : AuxNs1273
  aux_sym_2661 : AuxNs3406
  sum : auxDef_9692

structure AuxStruct89 : Prop where
  level : auxDef_870
  adjoin : auxDef_2532
  aux_sym_8957 : AuxNs1494
  height : auxDef_8293
  mono : auxDef_7139
  step : auxDef_12328
  aux_sym_5624 : auxDef_13053
  free : auxDef_2652
  aux_sym_9406 : AuxNs4116
  pole : auxDef_9373
  aux_sym_8097 : AuxNs1088
  base : AuxNs1299
  minpoly : numberFieldFinrankCoeffDef
  fld_2939 : auxDef_3327
  frames : auxDef_9418
  quot : auxDef_5562
  aux_sym_10853 : auxDef_7146
  field : auxDef_11106
  aux_sym_1833 : auxDef_2536
  aux_sym_4057 : auxDef_11652

theorem aux_lem_29972 (k : AuxStruct341) (s : SumStruct2) (h₀ : aux_sym_8606 G) (aux_sym_4897 : AuxNs5983 G^[99 ^ 0] AuxStruct276) :
    AuxNs5983 (aux_sym_1727^[4] G) aux_sym_141 := by
  have h₁ := h₀.aux_sym_1727
  have h₂ := h₁.aux_sym_1727
  have h₃ := h₂.aux_sym_1727
  have aux_sym_6786 := s.aux_sym_8360 k.aux_sym_7738
  have wr := s.wronskian k.wronskian
  have va := h₀.aux_lem_28837 0 fun _ h => s.values _ _ h (aux_sym_4897.at h₀ 0).1 (aux_sym_4897.at h₀ 0).2.2.1
  have ch := h₀.aux_lem_28837 0 fun _ h => s.aux_sym_7565 k.dual s.lift k.etale _ _ h (aux_sym_4897.at h₀ 0).1
  have aux_sym_8270 := h₀.aux_lem_28837 0 fun _ h => s.next s.cut _ _ h (aux_sym_4897.at h₀ 0).2.2.1
  have ke := h₀.aux_lem_28837 0 fun _ h => s.kernel _ _ h (aux_sym_4897.at h₀ 0).2.2.1
  have aux_sym_5656 := h₀.aux_lem_28837 1 fun _ h => s.relative _ _ h (ke.at h₀ 1)
  have pu := h₀.aux_lem_28837 2 fun _ h => s.push k.aux_sym_6266 k.expansion _ _ h (aux_sym_4897.at h₀ 2).1 (va.at h₀ 2) (aux_sym_5656.at h₀ 2)
  have ce := h₀.aux_lem_28837 0 fun _ h => s.aux_sym_9085 _ _ h
  have aux_sym_8154 := h₀.aux_lem_28837 0 fun _ h => s.root _ _ h (aux_sym_4897.at h₀ 0).1
  have mp := h₀.aux_lem_28837 0 fun _ h => s.minpoly _ _ h (aux_sym_4897.at h₀ 0).1
  have fa := h₀.aux_lem_28837 1 fun _ h => s.factor _ _ h (aux_sym_4897.at h₀ 1).1 (aux_sym_8154.at h₀ 1)
  have aux_sym_3644 := h₀.aux_lem_28837 2 fun _ h => s.simple k.aux_sym_6266 _ _ h (aux_sym_4897.at h₀ 2).1 (ce.at h₀ 2) (aux_sym_8154.at h₀ 2) (fa.at h₀ 2)
  have aux_sym_3879 := h₀.aux_lem_28837 0 fun _ h => s.transfer _ _ h (aux_sym_4897.at h₀ 0).1 (aux_sym_4897.at h₀ 0).2.2.2.2.2.2.1
  have aux_sym_2167 := h₀.aux_lem_28837 0 fun _ h => s.pivot _ _ h
  have aux_sym_5987 := h₀.aux_lem_28837 1 fun _ h => s.aux_sym_5639 _ _ h (aux_sym_2167.at h₀ 1)
  have de := h₀.aux_lem_28837 0 fun _ h => s.aux_sym_1170 k.expansion _ _ h (aux_sym_4897.at h₀ 0).1 (aux_sym_4897.at h₀ 0).2.1
  have aux_sym_2231 := h₀.aux_lem_28837 1 fun _ h => s.aux_sym_4871 k.aux_sym_7738 k.expansion _ _ h (aux_sym_4897.at h₀ 1).1 (va.at h₀ 1) (de.at h₀ 1)
  have aux_sym_9551 := h₀.aux_lem_28837 2 fun _ h =>
    s.aux_sym_5624 k.expansion k.ext aux_sym_6786 _ _ h (aux_sym_4897.at h₀ 2).1 (de.at h₀ 2) (aux_sym_2231.at h₀ 2) (aux_sym_5987.at h₀ 2).2.2
  have cs := h₀.aux_lem_28837 1 fun _ h => s.aux_sym_2690 k.expansion k.bracket k.aux_sym_2690 _ _ h (aux_sym_4897.at h₀ 1).1 (de.at h₀ 1)
  have cg := h₀.aux_lem_28837 2 fun _ h => s.aux_sym_5421 k.aux_sym_7738 aux_sym_6786 k.bracket _ _ h (aux_sym_4897.at h₀ 2).1 (va.at h₀ 2) (de.at h₀ 2)
    (aux_sym_2231.at h₀ 2) (aux_sym_5987.at h₀ 2).1 (aux_sym_5987.at h₀ 2).2.1
  have aux_sym_9439 := h₀.aux_lem_28837 2 fun _ h => s.dichotomy k.aux_sym_7738 k.short _ _ h (aux_sym_4897.at h₀ 2).1 (de.at h₀ 2) (aux_sym_2231.at h₀ 2)
  have aux_sym_3044 := h₀.aux_lem_28837 1 fun _ h => s.commuting k.expansion _ _ h (aux_sym_4897.at h₀ 1).1 (va.at h₀ 1) (de.at h₀ 1)
  have dg := h₀.aux_lem_28837 1 fun _ h => s.degree _ _ h (aux_sym_4897.at h₀ 1).1 (de.at h₀ 1)
  have aux_sym_9323 := h₀.aux_lem_28837 2 fun _ h => s.aux_sym_5808 _ _ h (va.at h₀ 2) (de.at h₀ 2) (dg.at h₀ 2)
  have aux_sym_2124 := h₀.aux_lem_28837 2 fun _ h => s.fld_1116 k.aux_sym_7738 aux_sym_6786 _ _ h (aux_sym_2231.at h₀ 2)
  have fd := h₀.aux_lem_28837 0 fun _ h => s.aux_sym_6266 k.aux_sym_6266 k.expansion _ _ h (aux_sym_4897.at h₀ 0).1
  have sd := h₀.aux_lem_28837 0 fun _ h => s.split k.expansion _ _ h (aux_sym_4897.at h₀ 0).1
  have sg := h₀.aux_lem_28837 3 fun _ h => s.gate s.mono k.dual k.aux_sym_2581 k.aux_sym_5528 _ _ h (aux_sym_4897.at h₀ 3).1 (va.at h₀ 3)
    (ce.at h₀ 3) (pu.at h₀ 3) (aux_sym_4897.at h₀ 3).2.2.2.2.1
  have aux_sym_7413 := h₀.aux_lem_28837 1 fun _ h => s.aux_sym_8097 k.dual k.ext s.lift _ _ h (aux_sym_4897.at h₀ 1).1 (aux_sym_8154.at h₀ 1)
  have cf := h₀.aux_lem_28837 0 fun _ h =>
    s.aux_sym_2661 k.dual k.ext k.compare _ _ h (aux_sym_4897.at h₀ 0).1 (aux_sym_4897.at h₀ 0).2.2.1 (aux_sym_4897.at h₀ 0).2.2.2.2.2.1
  have aux_sym_6682 := h₀.aux_lem_28837 0 fun _ h => s.sum k.above k.rankOne _ _ h
  have aux_sym_1303 := h₁.aux_lem_2203 fun _ h => s.aux_sym_4310 k.simple k.aux_sym_6434 k.aux_sym_3679 _ _ h ((aux_sym_4897.next h₀).at h₁ 0).1
    ((aux_sym_8154.next h₀).at h₁ 0) ((mp.next h₀).at h₁ 0)
  have wo := h₀.aux_lem_2203 fun _ h => s.aux_sym_4681 _ _ h (aux_sym_4897.at h₀ 0).1
  have i₁ := aux_sym_4897.next h₀
  have io := h₁.aux_lem_28837 0 fun _ h => s.fld_2513 k.expansion wr _ _ h (i₁.at h₁ 0).1 (wo.at h₁ 0)
  have aux_sym_6909 := h₁.aux_lem_28837 0 fun _ h => s.aux_sym_889 k.aux_sym_7738 s.level _ _ h (i₁.at h₁ 0).1 ((va.next h₀).at h₁ 0)
    ((de.next h₀).at h₁ 0) ((aux_sym_2231.next h₀).at h₁ 0) (wo.at h₁ 0)
  have aux_sym_9350 := h₁.aux_lem_28837 1 fun _ h => s.order k.aux_sym_7738 s.leading _ _ h (i₁.at h₁ 1).1 ((va.next h₀).at h₁ 1)
    ((de.next h₀).at h₁ 1) ((aux_sym_2231.next h₀).at h₁ 1) (wo.at h₁ 1) (aux_sym_6909.at h₁ 1)
  have two : ∀ {P i}, AuxNs5983 G^[99 ^ i] P → i ≤ 99 → AuxNs5983 (aux_sym_1727 (aux_sym_1727 G))^[99 ^ 0] P := fun h hi => (h.next h₀ hi).next h₁
  have three : ∀ {P i}, AuxNs5983 G^[99 ^ i] P → i ≤ 99 → AuxNs5983 (aux_sym_1727 (aux_sym_1727 (aux_sym_1727 G)))^[99 ^ 0] P :=
    fun h hi => (two h hi).next h₂
  have i₂ := i₁.next h₁
  have i₃ := i₂.next h₂
  have al := h₂.aux_lem_2203 fun _ h => s.aux_sym_10276 wr _ _ h (i₂.at h₂ 0).1 ((two va (by norm_num)).at h₂ 0)
    ((two aux_sym_2231 (by norm_num)).at h₂ 0) ((wo.next h₁).at h₂ 0) ((two aux_sym_3044 (by norm_num)).at h₂ 0) ((io.next h₁).at h₂ 0)
    ((two aux_sym_9323 (by norm_num)).at h₂ 0) ((two aux_sym_2124 (by norm_num)).at h₂ 0) ((aux_sym_9350.next h₁).at h₂ 0)
  have ex := h₂.aux_lem_2203 fun _ h => s.extend _ _ h (aux_sym_1303.at h₂ 0) ((two aux_sym_3644 (by norm_num)).at h₂ 0)
  have le := h₂.aux_lem_28837 0 fun _ h => s.expansion k.ext k.closure s.aux_sym_9131 _ _ h (i₂.at h₂ 0).1
    ((two ce (by norm_num)).at h₂ 0) (aux_sym_1303.at h₂ 0) ((two aux_sym_3879 (by norm_num)).at h₂ 0)
  have lp := h₃.aux_lem_28837 0 fun _ h => s.aux_sym_2013 k.aux_sym_6266 k.ext k.closure s.aux_sym_9131 _ _ h (i₃.at h₃ 0).1
    ((three ce (by norm_num)).at h₃ 0) (ex.at h₃ 0) ((three aux_sym_3879 (by norm_num)).at h₃ 0)
  have lq := h₃.aux_lem_28837 1 fun _ h => s.quotient _ _ h (i₃.at h₃ 1).1 ((three va (by norm_num)).at h₃ 1)
    ((three de (by norm_num)).at h₃ 1) ((three aux_sym_2231 (by norm_num)).at h₃ 1) ((three fd (by norm_num)).at h₃ 1)
    ((three sd (by norm_num)).at h₃ 1) (lp.at h₃ 1)
  have aux_sym_2767 := h₃.aux_lem_28837 2 fun _ h => s.space s.mono k.aux_sym_7738 _ _ h ((three va (by norm_num)).at h₃ 2)
    ((three aux_sym_2231 (by norm_num)).at h₃ 2) ((three fd (by norm_num)).at h₃ 2) ((three sg (by norm_num)).at h₃ 2)
    (lq.at h₃ 2)
  intro G' hG
  have four : ∀ {P i}, AuxNs5983 G^[99 ^ i] P → i ≤ 99 → P G' := fun h hi => ((three h hi).next h₃) _ hG
  exact ⟨four aux_sym_4897 (by norm_num), four va (by norm_num), four ch (by norm_num), four aux_sym_8270 (by norm_num),
    four de (by norm_num), four aux_sym_2231 (by norm_num), four cs (by norm_num), four aux_sym_9551 (by norm_num), four cg (by norm_num),
    four aux_sym_9439 (by norm_num), (al.next h₃) _ hG, (aux_sym_2767.next h₃) _ hG, four aux_sym_7413 (by norm_num), four cf (by norm_num),
    ((le.next h₂).next h₃) _ hG, four aux_sym_6682 (by norm_num)⟩

theorem aux_lem_7759 (t : AuxStruct89) (h : aux_sym_8606 G) (loc : AuxNs5983 G aux_sym_141) : auxDef_78 (aux_sym_1727 G) (aux_sym_1727^[3] G)^[99 ^ 0] :=
  have l := loc _ h.aux_sym_5424
  t.adjoin _ (aux_sym_1727^[2] G) _ ⟨h.aux_sym_9103 2, fun _ => le_rfl⟩ (t.level _ _ ⟨h.aux_sym_1727, fun _ => le_rfl⟩ l.2.2.1 l.2.2.2.1)

theorem aux_decl_543 (h : aux_sym_8606 G) (i : ℕ) {G' : ℕ → ℕ} (hG : ∀ b, (aux_sym_1727^[3] G)^[99 ^ (i + 1)] b ≤ G' b) :
    aux_decl_571 G (aux_sym_1727 G) (aux_sym_1727^[3] G)^[99 ^ i] G' :=
  ⟨AuxNs156.lift (i := 0) ⟨h, fun _ => le_rfl⟩,
    fun b => (h.aux_sym_4452 1 2 b).trans ((h.aux_sym_9103 3).aux_sym_10940 (Nat.zero_le i) b), (h.aux_sym_9103 3).aux_sym_1034 i hG⟩

theorem aux_lem_10813 (k : AuxStruct341) (s : SumStruct2) (t : AuxStruct89) (h : aux_sym_8606 G) (loc : AuxNs5983 G aux_sym_141) :
    AuxNs5983 (aux_sym_9406 G) fun G' => finsetDef_74 G' fun _ => True := by
  have step : ∀ {G}, aux_sym_8606 G → AuxNs5983 G aux_sym_141 → derivationFinsetDef_4 G (aux_sym_1727^[3] G)^[99 ^ 1] := fun h loc =>
    have ⟨⟨la, _, he, _⟩, va, _, _, de, aux_sym_2231, cs, aux_sym_9551, cg, _⟩ := loc _ fun _ => le_rfl
    t.step s.mono (t.aux_sym_8957 k.expansion k.ext) (t.height k.aux_sym_7738) s.level _ _ _ _ (aux_decl_543 h 0 fun _ => le_rfl)
      la he va de aux_sym_2231 cs aux_sym_9551 cg (aux_lem_7759 t h loc)
  have top : ∀ n b, (aux_sym_1727^[3] (aux_sym_1727^[4 * n] G))^[99 ^ (1 + 1)] b ≤ aux_sym_1727^[4 * n + 4] G b := fun n b => by
    rw [Nat.add_comm (4 * n), Function.iterate_add_apply]
    exact ((h.aux_sym_9103 _).aux_sym_9103 3).aux_sym_1554 (by norm_num) b
  have up : ∀ n, AuxNs5983 (aux_sym_1727^[4 * n] G) aux_sym_141 := fun n _ hG => loc _ fun b => by
    have := h.aux_sym_4452 0 (4 * n) b
    rw [Nat.zero_add] at this
    exact this.trans (hG b)
  have below : ∀ n, derivationFinsetDef_8 (aux_sym_1727^[4 * n] G) n := fun n => by
    induction n with
    | zero => exact fun _ _ _ _ _ _ _ hr => absurd hr (Nat.not_lt_zero _)
    | succ n ih =>
      obtain ⟨-, va, -, -, -, -, -, aux_sym_9551, -, aux_sym_9439, al, aux_sym_2767, -⟩ := up n _ fun _ => le_rfl
      exact t.aux_sym_5624 s.mono n _ _ _ _ (aux_decl_543 (h.aux_sym_9103 _) 1 (top n)) va aux_sym_9439 (t.mono _ aux_sym_9551) al aux_sym_2767
        (step (h.aux_sym_9103 _) (up n)) ih
  refine (t.aux_sym_9406 s.mono G h).2.2 fun n => ?_
  obtain ⟨-, va, -, -, -, -, -, -, -, aux_sym_9439, -⟩ := up n _ fun _ => le_rfl
  exact t.free s.mono k.expansion n _ _ _ _ (aux_decl_543 (h.aux_sym_9103 _) 1 (top n)) va aux_sym_9439 (step (h.aux_sym_9103 _) (up n)) (below n)

theorem aux_lem_2562 {P : (ℕ → ℕ) → Prop} (h : AuxNs5983 G P) : AuxNs5983 G^[99 ^ 0] P := h

theorem aux_lem_19701 {P : (ℕ → ℕ) → Prop} (hG : aux_sym_8606 G) (h : AuxNs5983 G P) (n : ℕ) : AuxNs5983 (aux_sym_1727^[n] G) P :=
  fun _ h' => h _ fun b => (Nat.zero_add n ▸ hG.aux_sym_4452 0 n b :).trans (h' b)

theorem aux_lem_17463 (k : AuxStruct341) (s : SumStruct2) (t : AuxStruct89) (h : aux_sym_8606 G) (loc : AuxNs5983 G aux_sym_141)
    (free : finsetDef_74 G fun _ => True) : AuxNs6786 (aux_sym_1727^[3 + 1] G) := by
  have h₃ := h.aux_sym_9103 3
  have pole : AuxNs5821 (aux_sym_1727^[3] G)^[99 ^ (0 + 1)] :=
    t.pole s.mono k.ext k.aux_sym_7738 s.level _ _ _ _ (aux_decl_543 h 0 fun _ => le_rfl) (loc _ fun _ => le_rfl).1.1
      (loc _ fun _ => le_rfl).2.1 free (aux_lem_7759 t h loc)
  obtain ⟨⟨la, -⟩, va, -, -, -, -, -, -, -, -, -, -, -, cf, le, aux_sym_6682⟩ := (aux_lem_2562 (aux_lem_19701 h loc 3)).at h₃ (0 + 1)
  rw [Function.iterate_succ_apply']
  exact t.aux_sym_8097 s.mono _ _ (h₃.aux_sym_1034 (0 + 1) (h₃.aux_sym_1554 (by norm_num))) la va cf le pole aux_sym_6682

theorem aux_lem_27863 (k : AuxStruct341) (s : SumStruct2) (t : AuxStruct89) (h : aux_sym_8606 G) (loc : AuxNs5983 G aux_sym_141)
    (aux_sym_8097 : AuxNs6786 G) : AuxNs6852 (aux_sym_1727^[3 + 1] G) := by
  obtain ⟨⟨la, -, -, ta, -⟩, -, -, -, -, -, -, -, -, -, -, -, aux_sym_7413, -⟩ := loc _ fun _ => le_rfl
  rw [Function.iterate_succ_apply']
  exact t.fld_2939 s.mono t.base t.minpoly k.tangent _ _ _ _ (aux_decl_543 h 0 ((h.aux_sym_9103 3).aux_sym_1554 (by norm_num)))
    la ta aux_sym_7413 aux_sym_8097 (aux_lem_7759 t h loc)

theorem aux_lem_28438 (k : AuxStruct341) (t : AuxStruct89) (h : aux_sym_8606 G) (loc : AuxNs5983 G aux_sym_141) (aux_sym_8261 : AuxNs6852 G) :
    auxDef_3679 (aux_sym_1727 G) := by
  have aux_sym_4897 : AuxNs5983 G^[99 ^ 0] AuxStruct276 := fun _ h' => (loc _ h').1
  have fr := h.aux_lem_28837 0 fun _ h' => t.frames k.le _ _ h' (aux_sym_4897.at h 0).2.2.1 (aux_sym_4897.at h 0).2.2.2.1 aux_sym_8261
  have aux_sym_9137 := h.aux_lem_28837 1 fun _ h' => t.quot _ _ h' (aux_sym_4897.at h 1).2.2.1 (fr.at h 1)
  have tm := h.aux_lem_28837 2 fun _ h' => t.aux_sym_10853 _ _ h' (aux_sym_9137.at h 2)
  have aux_sym_5926 := h.aux_lem_28837 1 fun _ h' => t.field _ _ h' (aux_sym_4897.at h 1).1 (aux_sym_4897.at h 1).2.2.2.2.2.2.2.2.1 (fr.at h 1)
  have aux_sym_10892 := h.aux_lem_28837 2 fun _ h' => t.aux_sym_1833 k.sum k.count _ _ h' (aux_sym_4897.at h 2).1 (aux_sym_4897.at h 2).2.2.2.2.2.2.2.1
    (aux_sym_4897.at h 2).2.2.2.2.2.2.2.2.2 (aux_sym_5926.at h 2)
  exact ⟨fr _ (h.aux_sym_1554 (by norm_num)), tm _ (h.aux_sym_1554 (by norm_num)),
    t.aux_sym_4057 k.dual k.ext _ (aux_sym_10892 _ (h.aux_sym_1554 (by norm_num)))⟩

theorem aux_lem_14345 (k : AuxStruct341) (s : SumStruct2) (t : AuxStruct89) (base : AuxNs4113) (aux_sym_5867 : auxDef_8026)
    {B aux_sym_10515 : ℕ → ℕ} (aux_sym_2185 : cardDef_25 B) (pass : cardDef_132 aux_sym_10515) : auxDef_3679 (auxDef_3693 B aux_sym_10515) := by
  obtain ⟨h₀, hc⟩ := base B aux_sym_10515 aux_sym_2185 pass
  have aux_sym_2761 : ∀ {α : Type} (f : α → α) x, f^[8] x = f^[4] (f^[4] x) := fun _ _ => rfl
  have nine : ∀ {α : Type} (f : α → α) x, f^[9] x = f (f^[3 + 1] (f^[3 + 1] x)) := fun _ _ => rfl
  rw [auxDef_3693, aux_sym_2761, nine]
  generalize finsetSumDef_54 B aux_sym_10515 = G at h₀ hc
  have aux_sym_4897 : AuxNs5983 (aux_sym_1727^[4] G) AuxStruct276 := fun _ h => aux_sym_5867 _ _ ⟨h₀, h⟩ hc
  have loc := aux_lem_29972 k s (h₀.aux_sym_9103 4) (aux_lem_2562 aux_sym_4897)
  have h₈ := (h₀.aux_sym_9103 4).aux_sym_9103 4
  obtain ⟨hC, hle, -⟩ := t.aux_sym_9406 s.mono _ h₈
  have free := aux_lem_10813 k s t h₈ loc _ fun _ => le_rfl
  replace loc : AuxNs5983 (aux_sym_9406 (aux_sym_1727^[4] (aux_sym_1727^[4] G))) aux_sym_141 := fun _ h => loc _ fun b => (hle b).trans (h b)
  exact aux_lem_28438 k t ((hC.aux_sym_9103 _).aux_sym_9103 _) (aux_lem_19701 (hC.aux_sym_9103 _) (aux_lem_19701 hC loc _) _)
    (aux_lem_27863 k s t (hC.aux_sym_9103 _) (aux_lem_19701 hC loc _) (aux_lem_17463 k s t hC loc free))

end aux_sym_5167.V.AuxNs1934
