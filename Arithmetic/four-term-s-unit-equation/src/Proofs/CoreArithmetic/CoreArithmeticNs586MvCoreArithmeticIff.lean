module

public import Proofs.CombinatoricsGraph.PlaquetteModelsArtinGaloisExists

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs586
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.witt_subspace_exists_lem_2

section IsAbsExistsPred156
variable {I G N A B T V : Type} {ac : I → Prop}

lemma core_arithmetic_iff_lem_996 (σ : I → I) (p : I → G) (k : I → N) {fa : G → N → Prop} {convexMeasureDef_652 : G → N → F} {tg : G → N → T}
    {polynomial_rings_eq_lem_1228 : G → N → V} (ha : ∀ g n, fa g n ↔ ∃ i, ac i ∧ p i = g ∧ k i = n)
    (hσ : ∀ i, ac i → ac (σ i) ∧ p (σ i) = p i ∧ convexMeasureDef_652 (p i) (k i) ≠ convexMeasureDef_652 (p i) (k (σ i)))
    (ht : ∀ i j, ac i → ac j → p i = p j → (tg (p i) (k i) = tg (p i) (k j) ↔ j = i ∨ j = σ i)) :
    (∀ g, IsCombinatoricsGraphExistsPred22 (fa g) (convexMeasureDef_652 g) (tg g) (polynomial_rings_eq_lem_1228 g)) ↔ ∀ i, ac i → polynomial_rings_eq_lem_1228 (p i) (k i) = polynomial_rings_eq_lem_1228 (p i) (k (σ i)) := by
  constructor
  · intro H i hi
    obtain ⟨n, hn, e, r, v, -⟩ := H (p i) (k i) ((ha _ _).2 ⟨i, hi, rfl, rfl⟩)
    obtain ⟨j, hj, pj, rfl⟩ := (ha _ _).1 hn
    rcases (ht i j hi hj pj.symm).1 e with rfl | rfl
    exacts [absurd rfl r, v]
  · intro H g n hn
    obtain ⟨i, hi, rfl, rfl⟩ := (ha _ _).1 hn
    obtain ⟨s1, s2, witt_subspace_eq_lem_2272⟩ := hσ i hi
    refine ⟨k (σ i), (ha _ _).2 ⟨_, s1, s2, rfl⟩, (ht i _ hi s1 s2.symm).2 (.inr rfl), witt_subspace_eq_lem_2272, H i hi, fun n hn e => ?_⟩
    obtain ⟨j, hj, pj, rfl⟩ := (ha _ _).1 hn
    exact ((ht i j hi hj pj.symm).1 e).imp (congrArg k) (congrArg k)

lemma core_arithmetic_eq_lem_25244 (p : I → G) (matrixLinearDef_800 : I → A) (coreArithmeticDef_352 : I → B) {fa : G → A → F} {fb : G → B → F} {ta : G → A → T}
    {tb : G → B → T} {va : G → A → V} {vb : G → B → V}
    (ha : ∀ g n, fa g n = 1 ↔ ∃ i, ac i ∧ p i = g ∧ matrixLinearDef_800 i = n)
    (hb : ∀ g n, fb g n = 1 ↔ ∃ i, ac i ∧ p i = g ∧ coreArithmeticDef_352 i = n)
    (ht : ∀ i, ac i → tb (p i) (coreArithmeticDef_352 i) = ta (p i) (matrixLinearDef_800 i))
    (hi : ∀ i j, ac i → ac j → p i = p j → ta (p i) (matrixLinearDef_800 i) = ta (p j) (matrixLinearDef_800 j) → i = j) :
    (∀ g, IsCombinatoricsGraphExistsPred22 (fun n => Sum.elim (fa g) (fb g) n = 1) (Sum.elim (fun _ => 0) fun _ => 1) (Sum.elim (ta g) (tb g))
      (Sum.elim (va g) (vb g))) ↔ ∀ i, ac i → va (p i) (matrixLinearDef_800 i) = vb (p i) (coreArithmeticDef_352 i) := by
  have tag : ∀ i j, ac i → ac j → p i = p j → (ta (p i) (matrixLinearDef_800 i) = ta (p j) (matrixLinearDef_800 j) ↔ j = i) :=
    fun i j a b e => ⟨fun t => (hi i j a b e t).symm, by rintro rfl; rfl⟩
  refine (core_arithmetic_iff_lem_996 (ac := Sum.elim ac ac) Sum.swap (Sum.elim p p) (Sum.map matrixLinearDef_800 coreArithmeticDef_352) ?_ ?_ ?_).trans ?_
  · rintro g (n | n)
    · simpa using ha g n
    · simpa using hb g n
  · rintro (i | i) a <;> simpa using a
  · rintro (i | i) (j | j) a b e <;> simp only [Sum.elim_inl, Sum.elim_inr] at a b e <;>
      have t := tag i j a b e <;> have convexMeasureDef_126 := ht i a <;> have norm_abs_exists_lem_4 := ht j b <;>
      simp only [← e] at t norm_abs_exists_lem_4 <;> simp [t, convexMeasureDef_126, norm_abs_exists_lem_4]
  · simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Sum.swap_inl, Sum.swap_inr, Sum.map_inl, Sum.map_inr]
    exact ⟨fun h => h.1, fun h => ⟨h, fun i a => (h i a).symm⟩⟩
end IsAbsExistsPred156

section mv
variable {I S V : Type} [Zero V] {ac : I → Prop} {ν : I → S} {v : I → V}

def matrix_linear_eq_lem_120 (ac : I → Prop) (ν : I → S) (v : I → V) (s : S) : V := if h : ∃ i, ac i ∧ ν i = s then v h.choose else 0

lemma core_arithmetic_exists_lem_282 (hν : ∀ i j, ac i → ac j → ν i = ν j → i = j) {i : I} (h : ac i) : matrix_linear_eq_lem_120 ac ν v (ν i) = v i := by
  have e : ∃ j, ac j ∧ ν j = ν i := ⟨i, h, rfl⟩
  rw [matrix_linear_eq_lem_120, dite_eq_left e, hν _ _ e.choose_spec.1 h e.choose_spec.2]
lemma core_arithmetic_iff_lem_718 {s : S} (h : ¬ ∃ i, ac i ∧ ν i = s) : matrix_linear_eq_lem_120 ac ν v s = 0 := dite_eq_right h
lemma core_arithmetic_iff_lem_804 (hν : ∀ i j, ac i → ac j → ν i = ν j → i = j) {u : S → V} : u = matrix_linear_eq_lem_120 ac ν v ↔
    (∀ i, ac i → u (ν i) = v i) ∧ ∀ s, (¬ ∃ i, ac i ∧ ν i = s) → u s = 0 := by
  refine ⟨?_, fun h => funext fun s => ?_⟩
  · rintro rfl
    exact ⟨fun i => core_arithmetic_exists_lem_282 hν, fun s => core_arithmetic_iff_lem_718⟩
  · by_cases e : ∃ i, ac i ∧ ν i = s
    · obtain ⟨i, a, rfl⟩ := e
      rw [core_arithmetic_exists_lem_282 hν a, h.1 i a]
    · rw [core_arithmetic_iff_lem_718 e, h.2 s e]
lemma core_arithmetic_iff_lem_66 {R : Type} {v : I → R → F} {r : R} (core_arithmetic_eq_lem_15176 : ∀ i, v i r = 1) (s : S) :
    matrix_linear_eq_lem_120 ac ν v s r = 1 ↔ ∃ i, ac i ∧ ν i = s := by
  unfold matrix_linear_eq_lem_120
  split_ifs with h <;> simp [h, core_arithmetic_eq_lem_15176]
end mv

section coreArithmeticDef_2282
variable {J WittSubspaceNs754 Kv L : Type} {c : J → Bool ⊕ WittSubspaceNs754 → F} {i j : J}

abbrev ConvexMeasureNs1594 (c : J → Bool ⊕ WittSubspaceNs754 → F) (i : J) : Prop := c i (.inl true) = 1
abbrev coreArithmeticDef_256 (c : J → Bool ⊕ WittSubspaceNs754 → F) (i : J) : F := c i (.inl false)
def submoduleDef_14 (c : J → Bool ⊕ WittSubspaceNs754 → F) : J → J := (core_arithmetic_eq_lem_90 c).choose
def IsSumLtPred (c : J → Bool ⊕ WittSubspaceNs754 → F) (i : J) : J := if coreArithmeticDef_256 c i = 0 then i else submoduleDef_14 c i
def lead [Zero L] (c : J → Bool ⊕ WittSubspaceNs754 → F) (convexMeasureDef_462 : J → L) (i : J) : L := if ConvexMeasureNs1594 c i then convexMeasureDef_462 (IsSumLtPred c i) else 0

lemma core_arithmetic_eq_lem_12386 (h : convexMeasureDef_100 c) : MatrixLinearNs92 c (submoduleDef_14 c) := (core_arithmetic_eq_lem_90 c).choose_spec h
lemma core_arithmetic_iff_lem_778 (h : convexMeasureDef_100 c) (i : J) : submoduleDef_14 c (submoduleDef_14 c i) = i := (core_arithmetic_eq_lem_12386 h i).1
lemma core_arithmetic_iff_lem_868 (h : convexMeasureDef_100 c) (a : ConvexMeasureNs1594 c i) : IsCoreArithmeticEqPred4 c i j ↔ j = i ∨ j = submoduleDef_14 c i := (((core_arithmetic_eq_lem_12386 h) i).2.2 a).2 j
lemma core_arithmetic_eq_lem_17578 (h : convexMeasureDef_100 c) (a : ConvexMeasureNs1594 c i) : IsCoreArithmeticEqPred4 c i (submoduleDef_14 c i) := (core_arithmetic_iff_lem_868 h a).2 (.inr rfl)
lemma core_arithmetic_ne_lem_54 (h : convexMeasureDef_100 c) (a : ConvexMeasureNs1594 c i) : ConvexMeasureNs1594 c (submoduleDef_14 c i) := (core_arithmetic_eq_lem_17578 h a).2.1
lemma core_arithmetic_ne_lem_86 (h : convexMeasureDef_100 c) (a : ConvexMeasureNs1594 c i) : coreArithmeticDef_256 c i ≠ coreArithmeticDef_256 c (submoduleDef_14 c i) := (((core_arithmetic_eq_lem_12386 h) i).2.2 a).1
lemma core_arithmetic_lt_lem_102 (i : J) : IsSumLtPred c i = i ∨ IsSumLtPred c i = submoduleDef_14 c i := by
  unfold IsSumLtPred
  split_ifs <;> simp
lemma core_arithmetic_eq_lem_9804 (h : convexMeasureDef_100 c) (a : ConvexMeasureNs1594 c i) : ConvexMeasureNs1594 c (IsSumLtPred c i) := by
  rcases core_arithmetic_lt_lem_102 (c := c) i with e | e <;> rw [e]
  exacts [a, core_arithmetic_ne_lem_54 h a]
lemma core_arithmetic_eq_zero_lem_522 (h : convexMeasureDef_100 c) (a : ConvexMeasureNs1594 c i) : coreArithmeticDef_256 c (IsSumLtPred c i) = 0 := by
  have := core_arithmetic_ne_lem_86 h a
  unfold IsSumLtPred
  split_ifs with r
  · exact r
  · exact (by decide : ∀ x y : F, ¬ x = 0 → x ≠ y → y = 0) _ _ r this
lemma core_arithmetic_eq_lem_8830 (h : convexMeasureDef_100 c) (a : ConvexMeasureNs1594 c i) : IsSumLtPred c (submoduleDef_14 c i) = IsSumLtPred c i := by
  have := core_arithmetic_ne_lem_86 h a
  unfold IsSumLtPred
  rw [core_arithmetic_iff_lem_778 h]
  by_cases r : coreArithmeticDef_256 c i = 0
  · rw [ite_eq_left r, ite_eq_right fun e => this (r.trans e.symm)]
  · rw [ite_eq_right r, ite_eq_left ((by decide : ∀ x y : F, ¬ x = 0 → x ≠ y → y = 0) _ _ r this)]
lemma sum_mem_lem_712 (h : convexMeasureDef_100 c) (e : IsSumLtPred c i = IsSumLtPred c j) : j = i ∨ j = submoduleDef_14 c i := by
  rcases core_arithmetic_lt_lem_102 (c := c) i with a | a <;> rcases core_arithmetic_lt_lem_102 (c := c) j with b | b <;> rw [a, b] at e
  · exact .inl e.symm
  · exact .inr (by rw [e, core_arithmetic_iff_lem_778 h])
  · exact .inr e.symm
  · exact .inl (by rw [← core_arithmetic_iff_lem_778 h j, ← e, core_arithmetic_iff_lem_778 h])

lemma core_arithmetic_iff_lem_496 {V : Type} (w : J → V) : IsCombinatoricsGraphExistsPred22 (ConvexMeasureNs1594 c) (coreArithmeticDef_256 c) (fun j k => c j (.inr k)) w ↔
    convexMeasureDef_100 c ∧ ∀ i, ConvexMeasureNs1594 c i → w i = w (submoduleDef_14 c i) := by
  by_cases h : convexMeasureDef_100 c
  · simp only [h, true_and]
    refine combinatorics_graph_iff_lem_410 (submoduleDef_14 c) fun i a => ⟨core_arithmetic_ne_lem_54 h a, core_arithmetic_ne_lem_86 h a, fun k b => ?_⟩
    rw [← core_arithmetic_iff_lem_868 h a, funext_iff]
    exact ⟨fun e => ⟨a, b, e⟩, fun m => m.2.2⟩
  · refine iff_of_false (fun H => h fun i a => ?_) fun H => h H.1
    obtain ⟨j, b, e, r, -, u⟩ := H i a
    exact ⟨j, ⟨a, b, congrFun e⟩, r, fun k m => u k m.2.1 (funext m.2.2)⟩
lemma core_arithmetic_eq_lem_22294 (x : J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kv) → F) : CoreArithmeticInjNs2 x = propIndicator (convexMeasureDef_100 (fun j k => x (j, .inl k)) ∧
    ∀ i, ConvexMeasureNs1594 (fun j k => x (j, .inl k)) i →
      (fun k => x (i, .inr k)) = fun k => x (submoduleDef_14 (fun j k => x (j, .inl k)) i, .inr k)) :=
  (supp_sum_mem_lem x).trans (core_arithmetic_eq_lem_7614 (core_arithmetic_iff_lem_496 (c := fun j k => x (j, .inl k)) fun j k => x (j, .inr k)))

lemma core_arithmetic_prop_lem_3090 {G X MatrixLinearNs1586 V : Type} [Zero L] (h : convexMeasureDef_100 c) (p : J → G) (k : J → MatrixLinearNs1586) (convexMeasureDef_462 : J → L) {fb : G → F × MatrixLinearNs1586 → F}
    {ta : G → X → L} {tb : G → F × MatrixLinearNs1586 → L} {va : G → X → V} {vb : G → F × MatrixLinearNs1586 → V}
    (hb : ∀ g n, fb g n = 1 ↔ ∃ i, ConvexMeasureNs1594 c i ∧ p i = g ∧ (coreArithmeticDef_256 c i, k i) = n)
    (hp : ∀ i, ConvexMeasureNs1594 c i → p (submoduleDef_14 c i) = p i) (ht : ∀ i, ConvexMeasureNs1594 c i → tb (p i) (coreArithmeticDef_256 c i, k i) = lead c convexMeasureDef_462 i)
    (hi : ∀ i j, ConvexMeasureNs1594 c i → ConvexMeasureNs1594 c j → p i = p j → coreArithmeticDef_256 c i = coreArithmeticDef_256 c j → convexMeasureDef_462 i = convexMeasureDef_462 j → i = j) :
    (∀ g, IsCombinatoricsGraphExistsPred22 (fun n => Sum.elim (fun _ => 0) (fb g) n = 1) (Sum.elim (fun _ => 0) Prod.fst) (Sum.elim (ta g) (tb g))
      (Sum.elim (va g) (vb g))) ↔
    ∀ i, ConvexMeasureNs1594 c i → vb (p i) (coreArithmeticDef_256 c i, k i) = vb (p (submoduleDef_14 c i)) (coreArithmeticDef_256 c (submoduleDef_14 c i), k (submoduleDef_14 c i)) := by
  have pl : ∀ i, ConvexMeasureNs1594 c i → p (IsSumLtPred c i) = p i := fun i a => by
    rcases core_arithmetic_lt_lem_102 (c := c) i with e | e <;> rw [e]
    exact hp i a
  refine (core_arithmetic_iff_lem_996 (submoduleDef_14 c) p (fun i => .inr (coreArithmeticDef_256 c i, k i)) ?_ (fun i a => ⟨core_arithmetic_ne_lem_54 h a, hp i a, core_arithmetic_ne_lem_86 h a⟩) ?_).trans
    (forall₂_congr fun i a => by rw [hp i a]; rfl)
  · rintro g (n | n)
    · simp
    · simpa only [Sum.elim_inr, Sum.inr.injEq] using hb g n
  · intro i j a b e
    have norm_abs_exists_lem_4 := ht j b
    rw [← e] at norm_abs_exists_lem_4
    simp only [Sum.elim_inr, ht i a, norm_abs_exists_lem_4, lead, ite_eq_left a, ite_eq_left b]
    refine ⟨fun t => sum_mem_lem_712 h (hi _ _ (core_arithmetic_eq_lem_9804 h a) (core_arithmetic_eq_lem_9804 h b) ?_ ?_ t), ?_⟩
    · rw [pl i a, pl j b, e]
    · rw [core_arithmetic_eq_zero_lem_522 h a, core_arithmetic_eq_zero_lem_522 h b]
    · rintro (rfl | rfl)
      exacts [rfl, by rw [core_arithmetic_eq_lem_8830 h a]]
end coreArithmeticDef_2282

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs586
