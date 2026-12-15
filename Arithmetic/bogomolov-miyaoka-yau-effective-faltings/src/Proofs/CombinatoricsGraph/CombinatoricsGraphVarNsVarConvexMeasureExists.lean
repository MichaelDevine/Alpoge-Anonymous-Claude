module

public import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsConeAbsMem326
public import Proofs.MatrixLinear.MatrixLinearNs370DigitsZmodZmod
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs250

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphVarNs
open CoreArithmeticNs3666 CoreArithmeticNs176

section Var
variable {Γ Δ Γ' Δ' : Type}
theorem convex_measure_exists_lem_434 (f : Γ → Δ) (Z : towerBound → Γ) : IsConvexMeasureEqPred184 (f ∘ Z) Z := fun _ _ e => congrArg f e
theorem convex_measure_eq_lem_7102 (Z : towerBound → Γ) (Z' : towerBound → Δ) : IsConvexMeasureEqPred184 Z (mvpoly_poly_eq_lem_28 Z Z') := fun _ _ e => congrArg Prod.fst e
theorem inj_eq_lem_156 (Z : towerBound → Γ) (Z' : towerBound → Δ) : IsConvexMeasureEqPred184 Z' (mvpoly_poly_eq_lem_28 Z Z') := fun _ _ e => congrArg Prod.snd e
variable [Fintype Γ] [Fintype Δ] [Fintype Γ'] [Fintype Δ']
theorem convex_measure_prop_of_bij_lem_18 {E : towerBound → Γ} (h : MatrixLinearNs1134 E) {f : Γ → Δ} (hf : Function.Bijective f) : MatrixLinearNs1134 (f ∘ E) :=
  h.comp (convex_measure_eq_lem_4216 (Equiv.ofBijective f hf))
theorem combinatorics_graph_prop_lem_866 {E : towerBound → Γ} {E' : towerBound → Δ} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) {f : Γ → Γ'} {f' : Δ → Δ'}
    (hf : CoreArithmeticNs118 f) (hf' : CoreArithmeticNs118 f') : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (f ∘ E) (f' ∘ E')) :=
  let ⟨u, u', ind⟩ := convex_measure_iff_lem_102.1 h
  convex_measure_iff_lem_102.2 ⟨u.comp hf, u'.comp hf', ind.mono (convex_measure_exists_lem_434 f E) (convex_measure_exists_lem_434 f' E')⟩
theorem convex_measure_eq_lem_792 [AddCommGroup Γ] {E E' : towerBound → Γ} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => E ω + E' ω) E') :=
  let ⟨u, u', ind⟩ := convex_measure_iff_lem_102.1 h
  let ⟨v, matrix_linear_ne_zero_lem_490⟩ := ind.wittSubspaceDef_454 u fun c => Equiv.addRight c
  convex_measure_iff_lem_102.2 ⟨v, u', matrix_linear_ne_zero_lem_490⟩
theorem matrix_linear_eq_lem_10900 {E : towerBound → Γ} (h : MatrixLinearNs1134 E) : ∃ B : WittSubspaceNs122, B.Is E :=
  let ⟨_, _, ind⟩ := sum_eq_zero_of_submodule_card_lem Unit h.1
  (h.core_arithmetic_ne_zero_lem_424 ind.symm).imp fun _ hB => hB.1
end Var

variable {p : ℕ} [Fact p.Prime] {j : ℕ}
variable (p) in
def IsZmodZmodLtPred10 (s : Finset ℕ) {q : ℕ} (E : towerBound → ZMod q) : towerBound → s → ZMod p := fun ω i => zmodZmodDef_58 p i (E ω)

theorem zmod_iff_lem_80 {x y : ZMod (p ^ j)} (h : ∀ i < j, zmodZmodDef_58 p i x = zmodZmodDef_58 p i y) : x = y :=
  (bij_zmod_eq_lem_2 j).1 (funext fun i => h i i.2)
theorem combinatorics_graph_iff_of_zmod_lem_6 {i : ℕ} (hi : i ≤ j) {x y : ZMod (p ^ j)} :
    zmodZmodDef p i x = zmodZmodDef p i y ↔ ∀ l < i, zmodZmodDef_58 p l x = zmodZmodDef_58 p l y :=
  ⟨fun e l hl => by rw [← zmod_eq_lem_558 hl hi, e, zmod_eq_lem_558 hl hi],
    fun e => zmod_iff_lem_80 fun l hl => by rw [zmod_eq_lem_558 hl hi, zmod_eq_lem_558 hl hi, e l hl]⟩
theorem combinatorics_graph_iff_of_zmod_lem_4 {i : ℕ} (hi : i ≤ j) {x y : ZMod (p ^ j)} :
    x.val / p ^ i = y.val / p ^ i ↔ ∀ l, i ≤ l → l < j → zmodZmodDef_58 p l x = zmodZmodDef_58 p l y := by
  have pos : ∀ n, 0 < p ^ n := fun n => pow_pos (Fact.out : p.Prime).pos n
  have high : ∀ (l : ℕ) (z : ZMod (p ^ j)), zmodZmodDef_58 p (i + l) z = ((z.val / p ^ i / p ^ l : ℕ) : ZMod p) := fun l z => by
    rw [zmodZmodDef_58, Nat.div_div_eq_div_mul, pow_add]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  have val : ∀ z : ZMod (p ^ (i + k)), ((z.val / p ^ i : ℕ) : ZMod (p ^ k)).val = z.val / p ^ i := fun z =>
    ZMod.val_cast_of_lt (Nat.div_lt_of_lt_mul (pow_add p i k ▸ z.val_lt))
  refine ⟨fun e l hl _ => ?_, fun e => ?_⟩
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hl
    rw [high, high, e]
  · rw [← val x, ← val y]
    refine congrArg ZMod.val (zmod_iff_lem_80 fun l hl => ?_)
    rw [zmodZmodDef_58, zmodZmodDef_58, val, val, ← high, ← high, e _ (Nat.le_add_right i l) (by omega)]
theorem combinatorics_graph_eq_of_zmod_lem_108 {n : ℕ} (h : j ≤ n) (x : ZMod (p ^ (n + 1))) :
    zmodZmodDef p j (zmodZmodDef_138 p n x) = zmodZmodDef_138 p j (zmodZmodDef p (j + 1) x) := zmod_iff_lem_80 fun i hi => by
  rw [zmod_eq_lem_558 hi h, zmod_eq_lem_1126, zmod_eq_lem_1126, zmod_eq_lem_558 (by omega) (by omega)]

variable {E : towerBound → ZMod (p ^ j)} {s t : Finset ℕ}
omit [Fact p.Prime] in
theorem combinatorics_graph_iff_lem_84 {Γ : Type} {Z : towerBound → Γ} : IsConvexMeasureEqPred184 (IsZmodZmodLtPred10 p s E) Z ↔
    ∀ ω ω', Z ω = Z ω' → ∀ i ∈ s, zmodZmodDef_58 p i (E ω) = zmodZmodDef_58 p i (E ω') :=
  forall₃_congr fun _ _ _ => funext_iff.trans Subtype.forall
omit [Fact p.Prime] in
theorem combinatorics_graph_prop_lem_1318 {Γ : Type} {Z : towerBound → Γ}
    (h : ∀ ω ω', (∀ i ∈ s, zmodZmodDef_58 p i (E ω) = zmodZmodDef_58 p i (E ω')) → Z ω = Z ω') : IsConvexMeasureEqPred184 Z (IsZmodZmodLtPred10 p s E) :=
  fun ω ω' e => h ω ω' fun i hi => congrFun e ⟨i, hi⟩
omit [Fact p.Prime] in
theorem prime_mem_lem_46 (h : s ⊆ t) : IsConvexMeasureEqPred184 (IsZmodZmodLtPred10 p s E) (IsZmodZmodLtPred10 p t E) :=
  combinatorics_graph_prop_lem_1318 fun _ _ e => funext fun i => e i (h i.2)
omit [Fact p.Prime] in
theorem combinatorics_graph_eq_lem_4898 {i : ℕ} (h : i ∈ s) : IsConvexMeasureEqPred184 (zmodZmodDef_58 p i ∘ E) (IsZmodZmodLtPred10 p s E) := combinatorics_graph_prop_lem_1318 fun _ _ e => e i h

theorem combinatorics_graph_lt_lem_636 (hE : MatrixLinearNs1134 E) : MatrixLinearNs1134 fun ω (i : Fin j) => (zmodZmodDef_58 p i ∘ E) ω := convex_measure_prop_of_bij_lem_18 hE (bij_zmod_eq_lem_2 j)
theorem combinatorics_graph_subset_lem_4 (hE : MatrixLinearNs1134 E) {i : ℕ} (hi : i < j) : MatrixLinearNs1134 (zmodZmodDef_58 p i ∘ E) := hE.comp (zmod_eq_lem_1084 hi)
theorem combinatorics_graph_prop_lem_412 (hE : MatrixLinearNs1134 E) (hs : s ⊆ Finset.range j) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (IsZmodZmodLtPred10 p s E) (IsZmodZmodLtPred10 p (Finset.range j \ s) E)) := by
  refine convex_measure_prop_of_bij_lem_18 hE (f := fun x => (fun i : s => zmodZmodDef_58 p i x, fun i : ↥(Finset.range j \ s) => zmodZmodDef_58 p i x)) ?_
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y e => zmod_iff_lem_80 fun i hi => ?_, ?_⟩
  · by_cases h : i ∈ s
    exacts [congrFun (congrArg Prod.fst e) ⟨i, h⟩, congrFun (congrArg Prod.snd e) ⟨i, by simp [h, hi]⟩]
  · simp only [ZMod.card, Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    rw [← pow_add, add_comm, Finset.card_sdiff_add_card_eq_card hs, Finset.card_range]
theorem combinatorics_graph_prop_of_disjoint_lem_6 (hE : MatrixLinearNs1134 E) (hs : s ⊆ Finset.range j) (ht : t ⊆ Finset.range j) (hd : Disjoint s t) :
    Indep (IsZmodZmodLtPred10 p s E) (IsZmodZmodLtPred10 p t E) :=
  (convex_measure_iff_lem_102.1 (combinatorics_graph_prop_lem_412 hE hs)).2.2.mono (fun _ _ e => e) (prime_mem_lem_46 (Finset.subset_sdiff.2 ⟨ht, hd.symm⟩))
theorem combinatorics_graph_eq_lem_2614 (hE : MatrixLinearNs1134 E) {i l : ℕ} (hi : i < j) (hl : l < j) (h : i ≠ l) : Indep (zmodZmodDef_58 p i ∘ E) (zmodZmodDef_58 p l ∘ E) :=
  (combinatorics_graph_prop_of_disjoint_lem_6 hE (s := {i}) (t := {l}) (by simpa) (by simpa) (by simpa)).mono (combinatorics_graph_eq_lem_4898 (by simp))
    (combinatorics_graph_eq_lem_4898 (by simp))

variable {K : Type} [Field K] {W : ConvexMeasureNs210 K}
theorem combinatorics_graph_le_lem_2476 {i : ℕ} (hi : i ≤ j) : IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef p i ∘ E) = IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLtPred10 p (Finset.range i) E) :=
  convex_measure_eq_lem_5488 (combinatorics_graph_prop_lem_1318 fun _ _ e => (combinatorics_graph_iff_of_zmod_lem_6 hi).2 (by simpa using e))
    (combinatorics_graph_iff_lem_84.2 fun _ _ e => by simpa using (combinatorics_graph_iff_of_zmod_lem_6 hi).1 e)
theorem combinatorics_graph_eq_lem_5148 {i : ℕ} (hi : i ≤ j) :
    IsMvpolyPolyIdealEqZeroPred12 W (fun ω => (E ω).val / p ^ i) = IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLtPred10 p (Finset.range j \ Finset.range i) E) :=
  convex_measure_eq_lem_5488 (combinatorics_graph_prop_lem_1318 fun _ _ e => (combinatorics_graph_iff_of_zmod_lem_4 hi).2 fun l h h' => e l (by simp [h, h']))
    (combinatorics_graph_iff_lem_84.2 fun _ _ e l hl => (combinatorics_graph_iff_of_zmod_lem_4 hi).1 e l (by simpa using (Finset.mem_sdiff.1 hl).2)
      (by simpa using (Finset.mem_sdiff.1 hl).1))
theorem combinatorics_graph_eq_lem_3016 (hE : MatrixLinearNs1134 E) {a : ℕ} (ha : a ∉ s) (hs : insert a s ⊆ Finset.range j) :
    IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLtPred10 p (insert a s) E) = IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef_58 p a ∘ E) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLtPred10 p s E) := by
  obtain ⟨ha', hs'⟩ := Finset.insert_subset_iff.1 hs
  have ind := (combinatorics_graph_prop_of_disjoint_lem_6 hE (s := {a}) (by simpa using ha') hs' (by simpa)).mono (combinatorics_graph_eq_lem_4898 (i := a) (by simp))
    fun _ _ e => e
  rw [← (convex_measure_eq_zero_lem_1022 ind).1]
  refine convex_measure_eq_lem_5488 (combinatorics_graph_iff_lem_84.2 fun _ _ e i hi => ?_) (combinatorics_graph_prop_lem_1318 fun _ _ e =>
    Prod.ext (e a (by simp)) (funext fun i => e i (by simp)))
  rcases Finset.mem_insert.1 hi with rfl | hi
  exacts [congrArg Prod.fst e, congrFun (congrArg Prod.snd e) ⟨i, hi⟩]
omit [Fact p.Prime] in
theorem combinatorics_graph_eq_zero_lem_444 : IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLtPred10 p ∅ E) = 0 := by
  rw [← convex_measure_eq_zero_lem_312 (W := W) ()]
  exact convex_measure_eq_lem_5488 (combinatorics_graph_iff_lem_84.2 (by simp)) fun _ _ _ => rfl
theorem combinatorics_graph_mem_lem_396 (hE : MatrixLinearNs1134 E) {𝒦 : Set W.M.F} (h : ConvexMeasureConeNs22 𝒦) (hd : ∀ i < j, IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef_58 p i ∘ E) ∈ 𝒦)
    (hs : s ⊆ Finset.range j) : IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLtPred10 p s E) ∈ 𝒦 := by
  induction s using Finset.induction_on with
  | empty => exact combinatorics_graph_eq_zero_lem_444 (W := W) (E := E) ▸ h.zero
  | insert a s ha ih =>
    obtain ⟨ha', hs'⟩ := Finset.insert_subset_iff.1 hs
    rw [combinatorics_graph_eq_lem_3016 hE ha hs]
    exact h.box _ (hd a (by simpa using ha')) _ (ih hs')
theorem combinatorics_graph_eq_lem_446 (hE : MatrixLinearNs1134 E) {𝒦 : Set W.M.F} (h : CoreArithmeticNs488 𝒦) (hd : ∀ i < j, IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef_58 p i ∘ E) ∈ 𝒦)
    (hs : s ⊆ Finset.range j) : IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLtPred10 p s E) = core_arithmetic_prop_lem_1546 s fun i => IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef_58 p i ∘ E) := by
  induction s using Finset.induction_on with
  | empty => exact combinatorics_graph_eq_zero_lem_444.trans (convex_measure_eq_zero_lem_830 _).symm
  | insert a s ha ih =>
    rw [combinatorics_graph_eq_lem_3016 hE ha hs, ih (Finset.insert_subset_iff.1 hs).2,
      convex_measure_eq_lem_5106 h ha fun i hi => hd i (by simpa using hs hi)]
theorem combinatorics_graph_exists_lem_500 : IsMvpolyPolyIdealEqZeroPred12 W E = IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLtPred10 p (Finset.range j) E) := by
  rw [← combinatorics_graph_le_lem_2476 le_rfl]
  exact congrArg _ (funext fun ω => (zmod_le_lem_66 _).symm)
theorem combinatorics_graph_exists_lem_42 (hE : MatrixLinearNs1134 E) {B : WittSubspaceNs122} (hB : B.Is E) (hs : s ⊆ Finset.range j) :
    ∃ B₁ B₂, B.MatrixLinearNs30 B₁ B₂ ∧ B₁.Is (IsZmodZmodLtPred10 p s E) ∧ B₂.Is (IsZmodZmodLtPred10 p (Finset.range j \ s) E) := by
  refine WittSubspaceNs122.supp_abs_exists_lem ?_ (combinatorics_graph_prop_lem_412 hE hs)
  rw [WittSubspaceNs122.Is, ← hB]
  refine le_antisymm (convex_measure_le_lem_230 fun _ _ e => zmod_iff_lem_80 fun i hi => ?_) (convex_measure_le_lem_230 fun _ _ e =>
    Prod.ext (funext fun i => congrArg (zmodZmodDef_58 p i) e) (funext fun i => congrArg (zmodZmodDef_58 p i) e))
  by_cases h : i ∈ s
  exacts [congrFun (congrArg Prod.fst e) ⟨i, h⟩, congrFun (congrArg Prod.snd e) ⟨i, by simp [h, hi]⟩]

variable [W.IsDense]
theorem combinatorics_graph_lt_lem_542 (hE : MatrixLinearNs1134 E) : ∃ 𝒦 : Set W.M.F, CoreArithmeticNs488 𝒦 ∧ ∀ i < j, IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef_58 p i ∘ E) ∈ 𝒦 :=
  let ⟨𝒦, flat, mem, _⟩ := convex_measure_mem_lem_294 (convex_measure_iff_lem_316.1 (combinatorics_graph_lt_lem_636 hE)).2 (x := fun i : Fin j => IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef_58 p i ∘ E))
    fun i => ⟨convex_measure_eq_lem_3042 (combinatorics_graph_subset_lem_4 hE i.2).1, convex_measure_eq_lem_6708 (combinatorics_graph_subset_lem_4 hE i.2).1⟩
  ⟨𝒦, flat, fun i hi => mem ⟨i, hi⟩⟩
theorem combinatorics_graph_eq_zero_lem_406 (hE : MatrixLinearNs1134 E) {B : WittSubspaceNs122} (hB : B.Is E) (hs : s ⊆ Finset.range j) {n n' : W.M.F}
    (hn : n = IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLtPred10 p s E)) (hn' : n' = IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLtPred10 p (Finset.range j \ s) E) ⊞₂ B.mvpoly_poly_eq_lem_14 W) :
    n ⊞₂ n' = 0 ∧ (ConvexMeasureConeNs14 n ∧ IsConvexMeasureExistsPred128 n) ∧ (ConvexMeasureConeNs14 n' ∧ IsConvexMeasureExistsPred128 n') ∧ (∀ i < j, ∀ y, ConvexMeasureConeNs2 (zmodZmodDef_58 p i ∘ E) y → ConvexMeasureNs1122 n n' y) ∧
      ConvexMeasureNs1122 n n' (B.mvpoly_poly_eq_lem_14 W) ∧ ∀ y, B.MatrixLinearNs2764 W y → ConvexMeasureNs1122 n n' y := by
  obtain ⟨B₁, B₂, split, h₁, h₂⟩ := combinatorics_graph_exists_lem_42 hE hB hs
  obtain ⟨-, neg, h_step_hyp_4374⟩ := split.coreArithmeticDef_324 (W := W)
  rw [← h₁.top] at hn
  rw [← h₂.top, ← h_step_hyp_4374] at hn'
  subst hn hn'
  have h_le_hyp_1852 : ∀ y : W.M.F, B₁.ArtinGaloisNs2186 y → ConvexMeasureNs1122 (B₁.top W) (B₁.mvpoly_poly_eq_lem_14 W) y := fun y hy =>
    (B₁.matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 y).1 (WittSubspaceNs122.convex_measure_eq_lem_4804 hy)
  have h_step_hyp_58382 : ∀ y : W.M.F, B₁.MatrixLinearNs2764 W y → ConvexMeasureNs1122 (B₁.top W) (B₁.mvpoly_poly_eq_lem_14 W) y := fun y hy =>
    (B₁.matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 y).1 (WittSubspaceNs122.convex_measure_prop_of_zmod_lem_20 hy)
  refine ⟨B₁.matrix_linear_eq_lem_3368, ⟨B₁.coreArithmeticDef_824.1, B₁.matrix_linear_eq_lem_3086.1.convex_measure_eq_lem_4508⟩, ⟨B₁.coreArithmeticDef_824.2, B₁.matrix_linear_eq_lem_3086.2.convex_measure_eq_lem_4508⟩, fun i hi y hy => ?_, ?_,
    fun y hy => h_step_hyp_58382 y (split.IsTensorLiouvilleLtPred hy)⟩
  · by_cases h : i ∈ s
    · exact h_le_hyp_1852 y ((hy.mono (combinatorics_graph_eq_lem_4898 h)).on h₁.ge)
    · exact h_step_hyp_58382 y (split.convex_measure_eq_lem_2674 ((hy.mono (combinatorics_graph_eq_lem_4898 (by simp [h, hi]))).on h₂.ge))
  · rw [neg]
    exact ConvexMeasureNs1122.box B₁.matrix_linear_eq_lem_3368 (h_le_hyp_1852 _ B₁.matrix_linear_eq_lem_3086.2) (h_step_hyp_58382 _ (split.convex_measure_eq_lem_2674 B₂.matrix_linear_eq_lem_3086.2))

section Order
variable {Γ Δ Θ : Type} [Fintype Γ] [AddCommGroup Γ] [Fintype Δ] [AddCommGroup Δ] {x y x' y' : (towerBound → Γ) → W.M.F}
omit [W.IsDense] in
theorem combinatorics_graph_eq_lem_6370 (h : Le x y) (hx : ∀ E, MatrixLinearNs1134 E → x E = x' E) (hy : ∀ E, MatrixLinearNs1134 E → y E = y' E) : Le x' y' :=
  fun E E' hE => by
    obtain ⟨u, u', -⟩ := convex_measure_iff_lem_102.1 hE
    rw [← hx _ (convex_measure_iff_lem_102.1 (convex_measure_eq_lem_792 hE)).1, ← hx _ u, ← hy _ u', h E E' hE]
omit [W.IsDense] in
theorem combinatorics_graph_eq_lem_1052 (h : Le x y) {f : Δ → Γ} (hf : CoreArithmeticNs118 f) (add : ∀ a b, f (a + b) = f a + f b) :
    Le (fun E => x (f ∘ E)) fun E => y (f ∘ E) := fun E E' hE => by
  have := h _ _ (combinatorics_graph_prop_lem_866 hE hf hf)
  simpa only [Function.comp_def, add] using this
omit [W.IsDense] [AddCommGroup Γ] [AddCommGroup Δ] in
theorem combinatorics_graph_eq_lem_3812 (h : ConvexMeasureStruct116 x) {f : Δ → Γ} (hf : CoreArithmeticNs118 f) : ConvexMeasureStruct116 fun E => x (f ∘ E) :=
  ⟨h.eqv.comp hf, fun _ hE => h.coreArithmeticDef_824 _ (hE.comp hf)⟩
omit [W.IsDense] in
theorem combinatorics_graph_eq_lem_5912 (h : Le x y) {E : towerBound → Γ} (hE : MatrixLinearNs1134 E) : ConvexMeasureNs250 0 x E id (y E) :=
  convex_measure_iff_lem_148.1 (val_iff_lem.1 h) E hE
theorem exp_le_lem_350 (hx : ConvexMeasureStruct116 x) (hy : Eqv y) (hy' : Eqv y') (h : Le x y) : Le x fun E => y E ⊞₂ y' E :=
  val_iff_lem.2 (convex_measure_iff_lem_148.2 fun _ hE => (combinatorics_graph_eq_lem_5912 h hE).box hx (hy.polynomial_rings_exists_lem hE) (hy'.polynomial_rings_exists_lem hE))
theorem combinatorics_graph_eq_lem_2574 (hx : Eqv x) (h : Le x (IsMvpolyPolyIdealEqZeroPred12 W)) {E : towerBound → Γ} {Z : towerBound → Θ} (hE : MatrixLinearNs1134 E) (hi : Indep E Z) (κ : Θ → Γ) :
    IsMvpolyPolyIdealEqZeroPred12 W Z ⊞₂ x (fun ω => E ω + κ (Z ω)) = IsMvpolyPolyIdealEqZeroPred12 W Z ⊞₂ x E := by
  have := convex_measure_eq_lem_4232 hx (ϱ := 1) (by simpa only [one_smul] using h) hE hi κ
  rwa [one_smul, convex_measure_eq_lem_5090, convex_measure_eq_lem_5090 (x E)] at this
end Order

end PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphVarNs
