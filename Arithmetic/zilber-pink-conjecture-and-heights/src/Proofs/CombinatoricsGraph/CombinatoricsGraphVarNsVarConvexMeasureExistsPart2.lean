module

public import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsConeAbsMem326Part2
public import Proofs.MatrixLinear.MatrixLinearNs370DigitsZmodZmodPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs250Part2

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphVarNs
open CoreArithmeticNs3666 CoreArithmeticNs176

section Var
variable {Γ Δ Γ' Δ' : Type}
theorem convex_measure_exists_lem_434 (f : Γ → Δ) (Z : towerBound → Γ) : IsConvexMeasureEqPred184 (f ∘ Z) Z := fun _ _ e => congrArg f e
theorem convex_measure_eq_lem_7102 (Z : towerBound → Γ) (Z' : towerBound → Δ) : IsConvexMeasureEqPred184 Z (mvpoly_poly_eq_lem_28 Z Z') :=
  fun _ _ e => congrArg Prod.fst e
theorem inj_eq_lem_156 (Z : towerBound → Γ) (Z' : towerBound → Δ) : IsConvexMeasureEqPred184 Z' (mvpoly_poly_eq_lem_28 Z Z') :=
  fun _ _ e => congrArg Prod.snd e
variable [Fintype Γ] [Fintype Δ] [Fintype Γ'] [Fintype Δ']
theorem convex_measure_prop_of_bij_lem_18 {E : towerBound → Γ} (h : MatrixLinearNs1134 E) {f : Γ → Δ} (hf : Function.Bijective f) : MatrixLinearNs1134 (f ∘ E) :=
  h.comp (convex_measure_eq_lem_4216 (Equiv.ofBijective f hf))
theorem combinatorics_graph_prop_lem_866 {E : towerBound → Γ} {E' : towerBound → Δ} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) {f : Γ → Γ'} {f' : Δ → Δ'}
    (hf : CoreArithmeticNs118 f) (hf' : CoreArithmeticNs118 f') : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (f ∘ E) (f' ∘ E')) := by
  obtain ⟨u, u', i⟩ := convex_measure_iff_lem_102.1 h
  exact convex_measure_iff_lem_102.2 ⟨u.comp hf, u'.comp hf', i.mono (convex_measure_exists_lem_434 f E) (convex_measure_exists_lem_434 f' E')⟩
theorem convex_measure_eq_lem_792 [AddCommGroup Γ] {E E' : towerBound → Γ} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => E ω + E' ω) E') := convex_measure_prop_of_bij_lem_18 h (f := fun x => (x.1 + x.2, x.2))
    (Function.bijective_iff_has_inverse.2
      ⟨fun x => (x.1 - x.2, x.2), fun x => by simp, fun x => by simp⟩)
theorem matrix_linear_eq_lem_10900 {E : towerBound → Γ} (h : MatrixLinearNs1134 E) : ∃ B : WittSubspaceNs122, B.Is E :=
  (MatrixLinearNs1134.core_arithmetic_ne_zero_lem_424 h (sum_eq_zero_of_submodule_card_lem Unit h.1).choose_spec.2.symm).imp fun _ hB => hB.1
end Var

variable {p : ℕ} [Fact p.Prime] {j : ℕ}
variable (p) in
def IsZmodZmodLtPred10 (s : Finset ℕ) {q : ℕ} (E : towerBound → ZMod q) : towerBound → s → ZMod p := fun ω i => zmodZmodDef_58 p i (E ω)
theorem zmod_iff_lem_80 {x y : ZMod (p ^ j)} (h : ∀ i < j, zmodZmodDef_58 p i x = zmodZmodDef_58 p i y) : x = y :=
  (bij_zmod_eq_lem_2 _).1 (funext fun i => h i i.2)
theorem combinatorics_graph_iff_of_zmod_lem_6 {i : ℕ} (hi : i ≤ j) {x y : ZMod (p ^ j)} :
    zmodZmodDef p i x = zmodZmodDef p i y ↔ ∀ l < i, zmodZmodDef_58 p l x = zmodZmodDef_58 p l y := by
  refine ⟨fun e l hl => ?_, fun h => zmod_iff_lem_80 fun l hl => ?_⟩
  · rw [← zmod_eq_lem_558 hl hi x, e, zmod_eq_lem_558 hl hi y]
  · rw [zmod_eq_lem_558 hl hi, zmod_eq_lem_558 hl hi]; exact h l hl
theorem combinatorics_graph_iff_of_zmod_lem_4 {i : ℕ} (hi : i ≤ j) {x y : ZMod (p ^ j)} :
    x.val / p ^ i = y.val / p ^ i ↔ ∀ l, i ≤ l → l < j → zmodZmodDef_58 p l x = zmodZmodDef_58 p l y := by
  have hp := (Fact.out : p.Prime).pos
  refine ⟨fun h l hl _ => by
    rw [← Nat.add_sub_cancel' hl]
    simp only [zmodZmodDef_58, pow_add, ← Nat.div_div_eq_div_mul, h], fun h => ?_⟩
  have val : ∀ z : ZMod (p ^ j), ((z.val / p ^ i : ℕ) : ZMod (p ^ (j - i))).val = z.val / p ^ i :=
    fun z => by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (pow_pos hp _)).2
      (by rw [← pow_add, Nat.sub_add_cancel hi]; exact z.val_lt))]
  rw [← val x, ← val y]
  refine congrArg ZMod.val (zmod_iff_lem_80 fun m hm => ?_)
  simpa only [zmodZmodDef_58, val, Nat.div_div_eq_div_mul, ← pow_add] using h (i + m) (by omega) (by omega)
theorem combinatorics_graph_eq_of_zmod_lem_108 {n : ℕ} (h : j ≤ n) (x : ZMod (p ^ (n + 1))) :
    zmodZmodDef p j (zmodZmodDef_138 p n x) = zmodZmodDef_138 p j (zmodZmodDef p (j + 1) x) := zmod_iff_lem_80 fun l hl => by
  rw [zmod_eq_lem_558 hl h, zmod_eq_lem_1126, zmod_eq_lem_1126, zmod_eq_lem_558 (by omega : l + 1 < j + 1) (by omega)]
variable {E : towerBound → ZMod (p ^ j)} {s t : Finset ℕ}
omit [Fact p.Prime] in
theorem combinatorics_graph_iff_lem_84 {Γ : Type} {Z : towerBound → Γ} : IsConvexMeasureEqPred184 (IsZmodZmodLtPred10 p s E) Z ↔
    ∀ ω ω', Z ω = Z ω' → ∀ i ∈ s, zmodZmodDef_58 p i (E ω) = zmodZmodDef_58 p i (E ω') :=
      ⟨fun h ω ω' e i hi => congrFun (h ω ω' e) ⟨i, hi⟩,
        fun h ω ω' e => funext fun i => h ω ω' e i i.2⟩
omit [Fact p.Prime] in
theorem combinatorics_graph_prop_lem_1318 {Γ : Type} {Z : towerBound → Γ}
    (h : ∀ ω ω', (∀ i ∈ s, zmodZmodDef_58 p i (E ω) = zmodZmodDef_58 p i (E ω')) → Z ω = Z ω') : IsConvexMeasureEqPred184 Z (IsZmodZmodLtPred10 p s E) :=
      fun ω ω' e => h ω ω' fun i hi => congrFun e ⟨i, hi⟩
omit [Fact p.Prime] in
theorem prime_mem_lem_46 (h : s ⊆ t) : IsConvexMeasureEqPred184 (IsZmodZmodLtPred10 p s E) (IsZmodZmodLtPred10 p t E) :=
  combinatorics_graph_iff_lem_84.2 fun _ _ e i hi => congrFun e ⟨i, h hi⟩
omit [Fact p.Prime] in
theorem combinatorics_graph_eq_lem_4898 {i : ℕ} (h : i ∈ s) : IsConvexMeasureEqPred184 (zmodZmodDef_58 p i ∘ E) (IsZmodZmodLtPred10 p s E) :=
  fun _ _ e => congrFun e ⟨i, h⟩
private theorem combinatorics_graph_eq_of_zmod_lem_70 {x y : ZMod (p ^ j)} (h : ∀ i ∈ s, zmodZmodDef_58 p i x = zmodZmodDef_58 p i y)
    (h' : ∀ i ∈ Finset.range j \ s, zmodZmodDef_58 p i x = zmodZmodDef_58 p i y) : x = y :=
  zmod_iff_lem_80 fun i hi => if m : i ∈ s then h i m else h' i (by simp [m, hi])
theorem combinatorics_graph_lt_lem_636 (hE : MatrixLinearNs1134 E) : MatrixLinearNs1134 fun ω (i : Fin j) => (zmodZmodDef_58 p i ∘ E) ω :=
  convex_measure_prop_of_bij_lem_18 hE (bij_zmod_eq_lem_2 _)
theorem combinatorics_graph_subset_lem_4 (hE : MatrixLinearNs1134 E) {i : ℕ} (hi : i < j) : MatrixLinearNs1134 (zmodZmodDef_58 p i ∘ E) :=
  hE.comp (zmod_eq_lem_1084 hi)
theorem combinatorics_graph_prop_lem_412 (hE : MatrixLinearNs1134 E) (hs : s ⊆ Finset.range j) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (IsZmodZmodLtPred10 p s E) (IsZmodZmodLtPred10 p (Finset.range j \ s) E)) := by
  refine convex_measure_prop_of_bij_lem_18 hE (f :=
    fun x => (fun i : s => zmodZmodDef_58 p i x, fun i : ↥(Finset.range j \ s) => zmodZmodDef_58 p i x))
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun x y e => combinatorics_graph_eq_of_zmod_lem_70 (fun i hi => congrFun (congrArg Prod.fst e) ⟨i, hi⟩)
    fun i hi => congrFun (congrArg Prod.snd e) ⟨i, hi⟩, ?_⟩)
  have := Finset.card_le_card hs
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, ZMod.card,
    Finset.card_sdiff_of_subset hs, Finset.card_range, ← pow_add] at this ⊢
  rw [Nat.add_sub_cancel' this]
theorem combinatorics_graph_prop_of_disjoint_lem_6 (hE : MatrixLinearNs1134 E) (hs : s ⊆ Finset.range j) (ht : t ⊆ Finset.range j)
    (hd : Disjoint s t) :
    Indep (IsZmodZmodLtPred10 p s E) (IsZmodZmodLtPred10 p t E) :=
      ((convex_measure_iff_lem_102.1 (combinatorics_graph_prop_lem_412 hE hs)).2.2).mono (fun _ _ e => e)
    (prime_mem_lem_46 fun _ hl => Finset.mem_sdiff.2 ⟨ht hl, Finset.disjoint_right.1 hd hl⟩)
theorem combinatorics_graph_eq_lem_2614 (hE : MatrixLinearNs1134 E) {i l : ℕ} (hi : i < j) (hl : l < j) (h : i ≠ l) :
    Indep (zmodZmodDef_58 p i ∘ E) (zmodZmodDef_58 p l ∘ E) :=
  (combinatorics_graph_prop_of_disjoint_lem_6 hE (s := {i}) (t := {l}) (by simpa using hi) (by simpa using hl)
    (Finset.disjoint_singleton.2 h)).mono (combinatorics_graph_eq_lem_4898 (Finset.mem_singleton_self i))
    (combinatorics_graph_eq_lem_4898 (Finset.mem_singleton_self l))
variable {K : Type} [Field K] {W : ConvexMeasureNs210 K}
theorem combinatorics_graph_le_lem_2476 {i : ℕ} (hi : i ≤ j) : IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef p i ∘ E) = IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLtPred10 p (Finset.range i) E) :=
  convex_measure_eq_lem_5488 (combinatorics_graph_prop_lem_1318 fun _ _ e => (combinatorics_graph_iff_of_zmod_lem_6 hi).2 fun l hl => e l (Finset.mem_range.2 hl))
    (combinatorics_graph_iff_lem_84.2 fun _ _ e l hl => (combinatorics_graph_iff_of_zmod_lem_6 hi).1 e l (Finset.mem_range.1 hl))
theorem combinatorics_graph_eq_lem_5148 {i : ℕ} (hi : i ≤ j) :
    IsMvpolyPolyIdealEqZeroPred12 W (fun ω => (E ω).val / p ^ i) = IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLtPred10 p (Finset.range j \ Finset.range i) E) :=
      convex_measure_eq_lem_5488 (combinatorics_graph_prop_lem_1318 fun _ _ e => (combinatorics_graph_iff_of_zmod_lem_4 hi).2 fun l h h' => e l (by simp; omega))
    (combinatorics_graph_iff_lem_84.2 fun _ _ e l hl => by
      simp at hl; exact (combinatorics_graph_iff_of_zmod_lem_4 hi).1 e l (by omega) (by omega))
theorem combinatorics_graph_eq_lem_3016 (hE : MatrixLinearNs1134 E) {a : ℕ} (ha : a ∉ s) (hs : insert a s ⊆ Finset.range j) :
    IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLtPred10 p (insert a s) E) = IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef_58 p a ∘ E) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLtPred10 p s E) := by
  have ind : Indep (zmodZmodDef_58 p a ∘ E) (IsZmodZmodLtPred10 p s E) :=
    (combinatorics_graph_prop_of_disjoint_lem_6 hE (s := {a}) (Finset.singleton_subset_iff.2 (hs (Finset.mem_insert_self a s)))
      ((Finset.subset_insert a s).trans hs) (Finset.disjoint_singleton_left.2 ha)).mono
      (combinatorics_graph_eq_lem_4898 (Finset.mem_singleton_self a)) (fun _ _ e => e)
  rw [← (convex_measure_eq_zero_lem_1022 ind).1]
  exact convex_measure_eq_lem_5488 (combinatorics_graph_iff_lem_84.2 fun _ _ e => Finset.forall_mem_insert _ _ _ |>.2
    ⟨congrArg Prod.fst e, fun l hl => congrFun (congrArg Prod.snd e) ⟨l, hl⟩⟩) fun _ _ e =>
    Prod.ext (combinatorics_graph_eq_lem_4898 (Finset.mem_insert_self a s) _ _ e)
      (prime_mem_lem_46 (Finset.subset_insert a s) _ _ e)
omit [Fact p.Prime] in
theorem combinatorics_graph_eq_zero_lem_444 : IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLtPred10 p ∅ E) = 0 := by
  rw [show IsZmodZmodLtPred10 p ∅ E = fun _ => IsZmodZmodLtPred10 p ∅ E 0 from funext fun _ => Subsingleton.elim _ _, convex_measure_eq_zero_lem_312]
theorem combinatorics_graph_mem_lem_396 (hE : MatrixLinearNs1134 E) {𝒦 : Set W.M.F} (h : ConvexMeasureConeNs22 𝒦)
    (hd : ∀ i < j, IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef_58 p i ∘ E) ∈ 𝒦)
    (hs : s ⊆ Finset.range j) : IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLtPred10 p s E) ∈ 𝒦 := by
  induction s using Finset.induction_on with
  | empty => exact combinatorics_graph_eq_zero_lem_444 (W := W) ▸ h.zero
  | insert a s ha ih =>
    rw [combinatorics_graph_eq_lem_3016 hE ha hs]
    exact h.box _ (hd a (Finset.mem_range.1 (hs (Finset.mem_insert_self a s))))
      _ (ih ((Finset.subset_insert a s).trans hs))
theorem combinatorics_graph_eq_lem_446 (hE : MatrixLinearNs1134 E) {𝒦 : Set W.M.F} (h : CoreArithmeticNs488 𝒦)
    (hd : ∀ i < j, IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef_58 p i ∘ E) ∈ 𝒦)
    (hs : s ⊆ Finset.range j) : IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLtPred10 p s E) = core_arithmetic_prop_lem_1546 s fun i => IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef_58 p i ∘ E) := by
  induction s using Finset.induction_on with
  | empty => rw [combinatorics_graph_eq_zero_lem_444]; simp [core_arithmetic_prop_lem_1546]
  | insert a s ha ih =>
    have mem : ∀ l ∈ insert a s, IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef_58 p l ∘ E) ∈ 𝒦 := fun l hl =>
      hd l (Finset.mem_range.1 (hs hl))
    rw [combinatorics_graph_eq_lem_3016 hE ha hs, convex_measure_eq_lem_5106 h ha mem, ih ((Finset.subset_insert a s).trans hs)]
theorem combinatorics_graph_exists_lem_500 : IsMvpolyPolyIdealEqZeroPred12 W E = IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLtPred10 p (Finset.range j) E) :=
  convex_measure_eq_lem_5488 (combinatorics_graph_prop_lem_1318 fun _ _ e => zmod_iff_lem_80 fun l hl => e l (Finset.mem_range.2 hl))
    (combinatorics_graph_iff_lem_84.2 fun _ _ e _ _ => congrArg _ e)
theorem combinatorics_graph_exists_lem_42 (hE : MatrixLinearNs1134 E) {B : WittSubspaceNs122} (hB : B.Is E) (hs : s ⊆ Finset.range j) :
    ∃ B₁ B₂, B.MatrixLinearNs30 B₁ B₂ ∧ B₁.Is (IsZmodZmodLtPred10 p s E) ∧ B₂.Is (IsZmodZmodLtPred10 p (Finset.range j \ s) E) := by
  refine WittSubspaceNs122.supp_abs_exists_lem ((Setoid.ext fun ω ω' => ?_).trans hB) (combinatorics_graph_prop_lem_412 hE hs)
  exact ⟨fun e => combinatorics_graph_eq_of_zmod_lem_70 (fun i hi => congrFun (congrArg Prod.fst e) ⟨i, hi⟩)
    fun i hi => congrFun (congrArg Prod.snd e) ⟨i, hi⟩,
    fun e => Prod.ext (funext fun i => congrArg (zmodZmodDef_58 p (i : ℕ)) e)
    (funext fun i => congrArg (zmodZmodDef_58 p (i : ℕ)) e)⟩
variable [W.IsDense]
theorem combinatorics_graph_lt_lem_542 (hE : MatrixLinearNs1134 E) :
    ∃ 𝒦 : Set W.M.F, CoreArithmeticNs488 𝒦 ∧ ∀ i < j, IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef_58 p i ∘ E) ∈ 𝒦 := by
  obtain ⟨𝒦, h_step_hyp_13302, hx, -⟩ := convex_measure_mem_lem_294 (W := W) (convex_measure_iff_lem_316.1 (combinatorics_graph_lt_lem_636 hE)).2
    fun _ => ⟨convex_measure_eq_lem_3042 (hE.1.comp _), convex_measure_eq_lem_6708 (hE.1.comp _)⟩
  exact ⟨𝒦, h_step_hyp_13302, fun i hi => hx ⟨i, hi⟩⟩
theorem combinatorics_graph_eq_zero_lem_406 (hE : MatrixLinearNs1134 E) {B : WittSubspaceNs122} (hB : B.Is E) (hs : s ⊆ Finset.range j) {n n' : W.M.F}
    (hn : n = IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLtPred10 p s E)) (hn' : n' = IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLtPred10 p (Finset.range j \ s) E) ⊞₂ B.mvpoly_poly_eq_lem_14 W) :
    n ⊞₂ n' = 0 ∧ (ConvexMeasureConeNs14 n ∧ IsConvexMeasureExistsPred128 n) ∧ (ConvexMeasureConeNs14 n' ∧ IsConvexMeasureExistsPred128 n') ∧
      (∀ i < j, ∀ y, ConvexMeasureConeNs2 (zmodZmodDef_58 p i ∘ E) y → ConvexMeasureNs1122 n n' y) ∧
      ConvexMeasureNs1122 n n' (B.mvpoly_poly_eq_lem_14 W) ∧ ∀ y, B.MatrixLinearNs2764 W y → ConvexMeasureNs1122 n n' y := by
  obtain ⟨B₁, B₂, sp, h₁, h₂⟩ := combinatorics_graph_exists_lem_42 hE hB hs
  obtain ⟨-, h_step_hyp_32556, h_step_hyp_4374⟩ := sp.coreArithmeticDef_324 (W := W)
  subst hn hn'
  rw [← h₁.top, ← h₂.top, ← h_step_hyp_4374]
  have par : ∀ y, B₁.ArtinGaloisNs2186 y ∨ B₁.MatrixLinearNs2764 W y → ConvexMeasureNs1122 (B₁.top W) (B₁.mvpoly_poly_eq_lem_14 W) y := fun y hy =>
    (B₁.matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 y).1 (hy.elim WittSubspaceNs122.convex_measure_eq_lem_4804 WittSubspaceNs122.convex_measure_prop_of_zmod_lem_20)
  refine ⟨B₁.matrix_linear_eq_lem_3368, ⟨B₁.coreArithmeticDef_824.1, B₁.matrix_linear_eq_lem_3086.1.convex_measure_eq_lem_4508⟩, ⟨B₁.coreArithmeticDef_824.2, B₁.matrix_linear_eq_lem_3086.2.convex_measure_eq_lem_4508⟩,
    fun i hi y hy => par y ?_, ?_,
    fun y hy => par y (.inr (sp.IsTensorLiouvilleLtPred hy))⟩
  · by_cases h : i ∈ s
    · exact .inl ((hy.mono (combinatorics_graph_eq_lem_4898 h)).on h₁.ge)
    · exact .inr (sp.convex_measure_eq_lem_2674 ((hy.mono (combinatorics_graph_eq_lem_4898 (by simp [h, hi]))).on h₂.ge))
  · rw [h_step_hyp_32556]
    exact ConvexMeasureNs1122.box B₁.matrix_linear_eq_lem_3368 (par _ (.inl B₁.matrix_linear_eq_lem_3086.2)) (par _ (.inr (sp.convex_measure_eq_lem_2674 B₂.matrix_linear_eq_lem_3086.2)))

section Order
variable {Γ Δ Θ : Type} [Fintype Γ] [AddCommGroup Γ] [Fintype Δ] [AddCommGroup Δ]
  {x y x' y' : (towerBound → Γ) → W.M.F}
omit [W.IsDense] in
theorem combinatorics_graph_eq_lem_6370 (h : Le x y) (hx : ∀ E, MatrixLinearNs1134 E → x E = x' E) (hy : ∀ E, MatrixLinearNs1134 E → y E = y' E) :
    Le x' y' :=
  fun E E' hu => by
  rw [← hx _ (CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (convex_measure_eq_lem_792 hu)), ← hy _ (CombinatoricsGraphNs104.convex_measure_eq_lem_7358 hu),
    ← hx _ (CombinatoricsGraphNs104.convex_measure_eq_lem_6298 hu)]
  exact h E E' hu
omit [W.IsDense] in
theorem combinatorics_graph_eq_lem_1052 (h : Le x y) {f : Δ → Γ} (hf : CoreArithmeticNs118 f) (add : ∀ a b, f (a + b) = f a + f b) :
    Le (fun E => x (f ∘ E)) fun E => y (f ∘ E) := fun _ _ hu => by
  simpa only [Function.comp_def, add] using h _ _ (combinatorics_graph_prop_lem_866 hu hf hf)
omit [W.IsDense] [AddCommGroup Γ] [AddCommGroup Δ] in
theorem combinatorics_graph_eq_lem_3812 (h : ConvexMeasureStruct116 x) {f : Δ → Γ} (hf : CoreArithmeticNs118 f) : ConvexMeasureStruct116 fun E => x (f ∘ E) :=
  ⟨h.eqv.comp hf, fun _ hE => h.coreArithmeticDef_824 _ (hE.comp hf)⟩
omit [W.IsDense] in
theorem combinatorics_graph_eq_lem_5912 (h : Le x y) {E : towerBound → Γ} (hE : MatrixLinearNs1134 E) : ConvexMeasureNs250 0 x E id (y E) :=
  fun E' h_exp_le_hyp_114 hi => (dist_eq_zero.2 (h E' E (convex_measure_iff_lem_102.2 ⟨h_exp_le_hyp_114, hE, hi⟩))).le
theorem exp_le_lem_350 (hx : ConvexMeasureStruct116 x) (hy : Eqv y) (hy' : Eqv y') (h : Le x y) : Le x fun E => y E ⊞₂ y' E :=
  val_iff_lem.2 (convex_measure_iff_lem_148.2 fun E' h_exp_le_hyp_114 =>
    (convex_measure_iff_lem_148.1 (val_iff_lem.1 h) E' h_exp_le_hyp_114).box hx (hy.polynomial_rings_exists_lem h_exp_le_hyp_114) (hy'.polynomial_rings_exists_lem h_exp_le_hyp_114))
theorem combinatorics_graph_eq_lem_2574 (hx : Eqv x) (h : Le x (IsMvpolyPolyIdealEqZeroPred12 W)) {E : towerBound → Γ} {Z : towerBound → Θ} (hE : MatrixLinearNs1134 E)
    (hi : Indep E Z) (κ : Θ → Γ) :
    IsMvpolyPolyIdealEqZeroPred12 W Z ⊞₂ x (fun ω => E ω + κ (Z ω)) = IsMvpolyPolyIdealEqZeroPred12 W Z ⊞₂ x E := by
  have loc := hi.2.1
  have h_step_hyp_31928 : ConvexMeasureNs250 0 (IsMvpolyPolyIdealEqZeroPred12 W) Z κ (IsMvpolyPolyIdealEqZeroPred12 W Z) := fun E' h_exp_le_hyp_114 hi' => by
    have ind : Indep (fun ω => E' ω + κ (Z ω)) Z :=
      (Indep.wittSubspaceDef_454 h_exp_le_hyp_114 hi' fun z => Equiv.addRight (κ z)).2
    refine (dist_eq_zero.2 ?_).le
    rw [← (convex_measure_eq_zero_lem_1022 ind).1, ← (convex_measure_eq_zero_lem_1022 hi').1]
    refine convex_measure_eq_lem_5488 (convex_measure_exists_lem_434 (fun v => (v.1 + κ v.2, v.2)) (mvpoly_poly_eq_lem_28 E' Z)) fun _ _ e => ?_
    simp only [Prod.mk.injEq] at e ⊢
    simpa [e.2] using e
  have := dist_le_zero.1 (SchemesCurvesNs116 hx convex_measure_eq_lem_1964 h loc (convex_measure_eq_lem_6708 loc) h_step_hyp_31928 E hE hi)
  rw [convex_measure_eq_lem_5090, this, convex_measure_eq_lem_5090]
end Order

end PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphVarNs
