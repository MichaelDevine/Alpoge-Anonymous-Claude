module
public import Proofs.CombinatoricsGraph.PlaquetteModelsArtinGaloisExistsPart2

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
    obtain ⟨n, fn, mkPlacedTensor, combinatoricsGraphDef_88, normDef_18, -⟩ := H (p i) (k i) ((ha _ _).2 ⟨i, hi, rfl, rfl⟩)
    obtain ⟨j, hj, pj, rfl⟩ := (ha _ _).1 fn
    rcases (ht i j hi hj pj.symm).1 mkPlacedTensor with rfl | rfl
    · exact absurd rfl combinatoricsGraphDef_88
    · exact normDef_18
  · intro H g n fn
    obtain ⟨i, hi, rfl, rfl⟩ := (ha g n).1 fn
    obtain ⟨hs, mvpolyPolyIdealDef_138, matrixLinearDef_666⟩ := hσ i hi
    refine ⟨k (σ i), (ha _ _).2 ⟨σ i, hs, mvpolyPolyIdealDef_138, rfl⟩, (ht i (σ i) hi hs mvpolyPolyIdealDef_138.symm).2 (Or.inr rfl), matrixLinearDef_666, H i hi,
      ?_⟩
    intro m polynomial_rings_iff_lem_218 e
    obtain ⟨j, hj, pj, rfl⟩ := (ha _ _).1 polynomial_rings_iff_lem_218
    rcases (ht i j hi hj pj.symm).1 e with rfl | rfl <;> simp

lemma core_arithmetic_eq_lem_25244 (p : I → G) (matrixLinearDef_800 : I → A) (coreArithmeticDef_352 : I → B) {fa : G → A → F} {fb : G → B → F} {ta : G → A → T}
    {tb : G → B → T} {va : G → A → V} {vb : G → B → V}
    (ha : ∀ g n, fa g n = 1 ↔ ∃ i, ac i ∧ p i = g ∧ matrixLinearDef_800 i = n)
    (hb : ∀ g n, fb g n = 1 ↔ ∃ i, ac i ∧ p i = g ∧ coreArithmeticDef_352 i = n)
    (ht : ∀ i, ac i → tb (p i) (coreArithmeticDef_352 i) = ta (p i) (matrixLinearDef_800 i))
    (hi : ∀ i j, ac i → ac j → p i = p j → ta (p i) (matrixLinearDef_800 i) = ta (p j) (matrixLinearDef_800 j) → i = j) :
    (∀ g, IsCombinatoricsGraphExistsPred22 (fun n => Sum.elim (fa g) (fb g) n = 1) (Sum.elim (fun _ => 0) fun _ => 1) (Sum.elim (ta g) (tb g))
      (Sum.elim (va g) (vb g))) ↔ ∀ i, ac i → va (p i) (matrixLinearDef_800 i) = vb (p i) (coreArithmeticDef_352 i) := by
  have key : ∀ i j, ac i → ac j → p i = p j → (ta (p i) (matrixLinearDef_800 i) = ta (p i) (matrixLinearDef_800 j) ↔ j = i) :=
    fun i j hi' hj h_step_hyp_53166 => ⟨fun e => (hi i j hi' hj h_step_hyp_53166 (by rw [← h_step_hyp_53166]; exact e)).symm, by rintro rfl; rfl⟩
  have h_step_hyp_9756 : ∀ i j, ac j → p i = p j → tb (p i) (coreArithmeticDef_352 j) = ta (p i) (matrixLinearDef_800 j) := fun i j hj h_step_hyp_53166 => by
    rw [h_step_hyp_53166]; exact ht j hj
  refine (core_arithmetic_iff_lem_996 (ac := Sum.elim ac ac) Sum.swap (Sum.elim p p) (Sum.map matrixLinearDef_800 coreArithmeticDef_352)
    (fa := fun g n => Sum.elim (fa g) (fb g) n = 1) (convexMeasureDef_652 := fun _ => Sum.elim (fun _ => 0) fun _ => 1)
    (tg := fun g => Sum.elim (ta g) (tb g)) (polynomial_rings_eq_lem_1228 := fun g => Sum.elim (va g) (vb g)) ?_ ?_ ?_).trans ?_
  · rintro g (n | n) <;> simp [ha, hb]
  · rintro (i | i) hi' <;> simp_all
  · rintro (i | i) (j | j) hi' hj h_step_hyp_53166 <;> simp only [Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr,
      Sum.swap_inl, Sum.swap_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, or_false, false_or] at hi' hj h_step_hyp_53166 ⊢
    · exact key i j hi' hj h_step_hyp_53166
    · rw [h_step_hyp_9756 i j hj h_step_hyp_53166]; exact key i j hi' hj h_step_hyp_53166
    · rw [h_step_hyp_9756 i i hi' rfl]; exact key i j hi' hj h_step_hyp_53166
    · rw [h_step_hyp_9756 i i hi' rfl, h_step_hyp_9756 i j hj h_step_hyp_53166]; exact key i j hi' hj h_step_hyp_53166
  · simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr, Sum.swap_inl, Sum.swap_inr]
    exact ⟨fun H => H.1, fun H => ⟨H, fun i hi' => (H i hi').symm⟩⟩
end IsAbsExistsPred156

section mv
variable {I S V : Type} [Zero V] {ac : I → Prop} {ν : I → S} {v : I → V}

def matrix_linear_eq_lem_120 (ac : I → Prop) (ν : I → S) (v : I → V) (s : S) : V := if h : ∃ i, ac i ∧ ν i = s then v h.choose else 0

lemma core_arithmetic_exists_lem_282 (hν : ∀ i j, ac i → ac j → ν i = ν j → i = j) {i : I} (h : ac i) : matrix_linear_eq_lem_120 ac ν v (ν i) = v i := by
  unfold matrix_linear_eq_lem_120
  split_ifs with e
  · exact congrArg v (hν _ _ e.choose_spec.1 h e.choose_spec.2)
  · exact absurd ⟨i, h, rfl⟩ e
lemma core_arithmetic_iff_lem_718 {s : S} (h : ¬ ∃ i, ac i ∧ ν i = s) : matrix_linear_eq_lem_120 ac ν v s = 0 := by
  simp [matrix_linear_eq_lem_120, h]
lemma core_arithmetic_iff_lem_804 (hν : ∀ i j, ac i → ac j → ν i = ν j → i = j) {u : S → V} : u = matrix_linear_eq_lem_120 ac ν v ↔
    (∀ i, ac i → u (ν i) = v i) ∧ ∀ s, (¬ ∃ i, ac i ∧ ν i = s) → u s = 0 := by
  constructor
  · rintro rfl; exact ⟨fun i hi => core_arithmetic_exists_lem_282 hν hi, fun s hs => core_arithmetic_iff_lem_718 hs⟩
  · rintro ⟨h1, h2⟩
    funext s
    by_cases hs : ∃ i, ac i ∧ ν i = s
    · obtain ⟨i, hi, rfl⟩ := hs
      rw [h1 i hi, core_arithmetic_exists_lem_282 hν hi]
    · rw [h2 s hs, core_arithmetic_iff_lem_718 hs]
lemma core_arithmetic_iff_lem_66 {R : Type} {v : I → R → F} {r : R} (core_arithmetic_eq_lem_15176 : ∀ i, v i r = 1) (s : S) :
    matrix_linear_eq_lem_120 ac ν v s r = 1 ↔ ∃ i, ac i ∧ ν i = s := by
  unfold matrix_linear_eq_lem_120; split_ifs with hs <;> simp [core_arithmetic_eq_lem_15176, hs]
end mv

section coreArithmeticDef_2282
variable {J WittSubspaceNs754 Kv L : Type} {c : J → Bool ⊕ WittSubspaceNs754 → F} {i j : J}

abbrev ConvexMeasureNs1594 (c : J → Bool ⊕ WittSubspaceNs754 → F) (i : J) : Prop := c i (.inl true) = 1
abbrev coreArithmeticDef_256 (c : J → Bool ⊕ WittSubspaceNs754 → F) (i : J) : F := c i (.inl false)
def submoduleDef_14 (c : J → Bool ⊕ WittSubspaceNs754 → F) : J → J := (core_arithmetic_eq_lem_90 c).choose
def IsSumLtPred (c : J → Bool ⊕ WittSubspaceNs754 → F) (i : J) : J := if coreArithmeticDef_256 c i = 0 then i else submoduleDef_14 c i
def lead [Zero L] (c : J → Bool ⊕ WittSubspaceNs754 → F) (convexMeasureDef_462 : J → L) (i : J) : L := if ConvexMeasureNs1594 c i then convexMeasureDef_462 (IsSumLtPred c i) else 0

private lemma core_arithmetic_eq_zero_lem_604 {x y : F} (hx : ¬ x = 0) (h : x ≠ y) : y = 0 := by
  revert x y; decide

lemma core_arithmetic_eq_lem_12386 (h : convexMeasureDef_100 c) : MatrixLinearNs92 c (submoduleDef_14 c) := (core_arithmetic_eq_lem_90 c).choose_spec h
lemma core_arithmetic_iff_lem_778 (h : convexMeasureDef_100 c) (i : J) : submoduleDef_14 c (submoduleDef_14 c i) = i := ((core_arithmetic_eq_lem_12386 h) i).1
lemma core_arithmetic_iff_lem_868 (h : convexMeasureDef_100 c) (a : ConvexMeasureNs1594 c i) : IsCoreArithmeticEqPred4 c i j ↔ j = i ∨ j = submoduleDef_14 c i := (((core_arithmetic_eq_lem_12386 h) i).2.2 a).2 j
lemma core_arithmetic_eq_lem_17578 (h : convexMeasureDef_100 c) (a : ConvexMeasureNs1594 c i) : IsCoreArithmeticEqPred4 c i (submoduleDef_14 c i) := (core_arithmetic_iff_lem_868 h a).2 (Or.inr rfl)
lemma core_arithmetic_ne_lem_54 (h : convexMeasureDef_100 c) (a : ConvexMeasureNs1594 c i) : ConvexMeasureNs1594 c (submoduleDef_14 c i) := (core_arithmetic_eq_lem_17578 h a).2.1
lemma core_arithmetic_ne_lem_86 (h : convexMeasureDef_100 c) (a : ConvexMeasureNs1594 c i) : coreArithmeticDef_256 c i ≠ coreArithmeticDef_256 c (submoduleDef_14 c i) := (((core_arithmetic_eq_lem_12386 h) i).2.2 a).1
lemma core_arithmetic_lt_lem_102 (i : J) : IsSumLtPred c i = i ∨ IsSumLtPred c i = submoduleDef_14 c i := by
  unfold IsSumLtPred; split_ifs <;> simp
lemma core_arithmetic_eq_lem_9804 (h : convexMeasureDef_100 c) (a : ConvexMeasureNs1594 c i) : ConvexMeasureNs1594 c (IsSumLtPred c i) := by
  rcases core_arithmetic_lt_lem_102 (c := c) i with e | e <;> rw [e]; exacts [a, core_arithmetic_ne_lem_54 h a]
lemma core_arithmetic_eq_zero_lem_522 (h : convexMeasureDef_100 c) (a : ConvexMeasureNs1594 c i) : coreArithmeticDef_256 c (IsSumLtPred c i) = 0 := by
  unfold IsSumLtPred; split_ifs with h0; exacts [h0, core_arithmetic_eq_zero_lem_604 h0 (core_arithmetic_ne_lem_86 h a)]
lemma core_arithmetic_eq_lem_8830 (h : convexMeasureDef_100 c) (a : ConvexMeasureNs1594 c i) : IsSumLtPred c (submoduleDef_14 c i) = IsSumLtPred c i := by
  have r := core_arithmetic_ne_lem_86 h a
  unfold IsSumLtPred
  split_ifs with h1 h2 h2
  · exact absurd (h2.trans h1.symm) r
  · rfl
  · exact core_arithmetic_iff_lem_778 h i
  · exact absurd (core_arithmetic_eq_zero_lem_604 h2 r) h1
lemma sum_mem_lem_712 (h : convexMeasureDef_100 c) (e : IsSumLtPred c i = IsSumLtPred c j) : j = i ∨ j = submoduleDef_14 c i := by
  rcases core_arithmetic_lt_lem_102 (c := c) i with matrixLinearDef_166 | matrixLinearDef_166 <;> rcases core_arithmetic_lt_lem_102 (c := c) j with coreArithmeticDef_1900 | coreArithmeticDef_1900 <;>
    rw [matrixLinearDef_166, coreArithmeticDef_1900] at e
  · exact Or.inl e.symm
  · exact Or.inr (by rw [e, core_arithmetic_iff_lem_778 h])
  · exact Or.inr e.symm
  · exact Or.inl (by rw [← core_arithmetic_iff_lem_778 h i, e, core_arithmetic_iff_lem_778 h])

lemma core_arithmetic_iff_lem_496 {V : Type} (w : J → V) : IsCombinatoricsGraphExistsPred22 (ConvexMeasureNs1594 c) (coreArithmeticDef_256 c) (fun j k => c j (.inr k)) w ↔
    convexMeasureDef_100 c ∧ ∀ i, ConvexMeasureNs1594 c i → w i = w (submoduleDef_14 c i) := by
  by_cases h : convexMeasureDef_100 c
  · rw [combinatorics_graph_iff_lem_410 (convexMeasureDef_652 := coreArithmeticDef_256 c) (tg := fun j k => c j (.inr k)) (submoduleDef_14 c)
      fun i a => ⟨core_arithmetic_ne_lem_54 h a, core_arithmetic_ne_lem_86 h a, fun k abelian_heights_le_lem_112 => ?_⟩]
    · simp [h]
    · rw [← core_arithmetic_iff_lem_868 h a, IsCoreArithmeticEqPred4, funext_iff]
      exact ⟨fun e => ⟨a, abelian_heights_le_lem_112, e⟩, fun m => m.2.2⟩
  · refine iff_of_false (fun H => h fun i a => ?_) fun H => h H.1
    obtain ⟨j, derivMvpolyPolyDef_2, norm_abs_exists_lem_4, rj, -, u⟩ := H i a
    exact ⟨j, ⟨a, derivMvpolyPolyDef_2, congrFun norm_abs_exists_lem_4⟩, rj, fun k m => u k m.2.1 (funext m.2.2)⟩
lemma core_arithmetic_eq_lem_22294 (x : J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kv) → F) : CoreArithmeticInjNs2 x = propIndicator (convexMeasureDef_100 (fun j k => x (j, .inl k)) ∧
    ∀ i, ConvexMeasureNs1594 (fun j k => x (j, .inl k)) i →
      (fun k => x (i, .inr k)) = fun k => x (submoduleDef_14 (fun j k => x (j, .inl k)) i, .inr k)) := by
  rw [supp_sum_mem_lem]
  exact core_arithmetic_eq_lem_7614 (core_arithmetic_iff_lem_496 (c := fun j k => x (j, .inl k)) _)

lemma core_arithmetic_prop_lem_3090 {G X MatrixLinearNs1586 V : Type} [Zero L] (h : convexMeasureDef_100 c) (p : J → G) (k : J → MatrixLinearNs1586) (convexMeasureDef_462 : J → L) {fb : G → F × MatrixLinearNs1586 → F}
    {ta : G → X → L} {tb : G → F × MatrixLinearNs1586 → L} {va : G → X → V} {vb : G → F × MatrixLinearNs1586 → V}
    (hb : ∀ g n, fb g n = 1 ↔ ∃ i, ConvexMeasureNs1594 c i ∧ p i = g ∧ (coreArithmeticDef_256 c i, k i) = n)
    (hp : ∀ i, ConvexMeasureNs1594 c i → p (submoduleDef_14 c i) = p i) (ht : ∀ i, ConvexMeasureNs1594 c i → tb (p i) (coreArithmeticDef_256 c i, k i) = lead c convexMeasureDef_462 i)
    (hi : ∀ i j, ConvexMeasureNs1594 c i → ConvexMeasureNs1594 c j → p i = p j → coreArithmeticDef_256 c i = coreArithmeticDef_256 c j → convexMeasureDef_462 i = convexMeasureDef_462 j → i = j) :
    (∀ g, IsCombinatoricsGraphExistsPred22 (fun n => Sum.elim (fun _ => 0) (fb g) n = 1) (Sum.elim (fun _ => 0) Prod.fst) (Sum.elim (ta g) (tb g))
      (Sum.elim (va g) (vb g))) ↔
    ∀ i, ConvexMeasureNs1594 c i → vb (p i) (coreArithmeticDef_256 c i, k i) = vb (p (submoduleDef_14 c i)) (coreArithmeticDef_256 c (submoduleDef_14 c i), k (submoduleDef_14 c i)) := by
  have h_step_hyp_13696 : ∀ i, ConvexMeasureNs1594 c i → p (IsSumLtPred c i) = p i := fun i a => by
    rcases core_arithmetic_lt_lem_102 (c := c) i with e | e <;> rw [e]
    exact hp i a
  have h_step_hyp_9756 : ∀ i j, ConvexMeasureNs1594 c j → p i = p j → tb (p i) (coreArithmeticDef_256 c j, k j) = convexMeasureDef_462 (IsSumLtPred c j) := fun i j derivMvpolyPolyDef_2 h_step_hyp_53166 => by
    rw [h_step_hyp_53166, ht j derivMvpolyPolyDef_2]
    simp [lead, derivMvpolyPolyDef_2]
  refine (core_arithmetic_iff_lem_996 (ac := ConvexMeasureNs1594 c) (submoduleDef_14 c) p (fun i => Sum.inr (coreArithmeticDef_256 c i, k i))
    (fa := fun g n => Sum.elim (fun _ => 0) (fb g) n = 1) (convexMeasureDef_652 := fun _ => Sum.elim (fun _ => 0) Prod.fst)
    (tg := fun g => Sum.elim (ta g) (tb g)) (polynomial_rings_eq_lem_1228 := fun g => Sum.elim (va g) (vb g)) ?_
    (fun i a => ⟨core_arithmetic_ne_lem_54 h a, hp i a, by simpa using core_arithmetic_ne_lem_86 h a⟩) ?_).trans ?_
  · rintro g (n | n) <;> simp [hb]
  · intro i j a derivMvpolyPolyDef_2 h_step_hyp_53166
    simp only [Sum.elim_inr]
    rw [h_step_hyp_9756 i i a rfl, h_step_hyp_9756 i j derivMvpolyPolyDef_2 h_step_hyp_53166]
    constructor
    · intro e
      refine sum_mem_lem_712 h (hi _ _ (core_arithmetic_eq_lem_9804 h a) (core_arithmetic_eq_lem_9804 h derivMvpolyPolyDef_2) ?_ ((core_arithmetic_eq_zero_lem_522 h a).trans (core_arithmetic_eq_zero_lem_522 h derivMvpolyPolyDef_2).symm) e)
      rw [h_step_hyp_13696 i a, h_step_hyp_13696 j derivMvpolyPolyDef_2, h_step_hyp_53166]
    · rintro (rfl | rfl); exacts [rfl, congrArg convexMeasureDef_462 (core_arithmetic_eq_lem_8830 h a).symm]
  · simp only [Sum.elim_inr]
    exact forall₂_congr fun i a => by rw [hp i a]
end coreArithmeticDef_2282

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs586
