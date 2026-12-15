module

public import Proofs.CombinatoricsGraph.CombinatoricsGraphSwapNsSwapCombinatoricsGraphIff

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphSwapNs4
set_option warn.classDefReducibility false

section Sum
variable {A A' : Type} (s : Finset A) (y : A → ConvexMeasureNs406 CombinatoricsGraphNs16)

theorem convex_measure_eq_lem_512 {ξ : ℝ} (hξ : 0 < ξ) : (ConvexMeasureNs406.core_arithmetic_prop_lem_8 s y).tensorLiouvilleDef_6 ξ = ConvexMeasureNs406.core_arithmetic_prop_lem_8 s fun a => (y a).tensorLiouvilleDef_6 ξ := by
  funext t
  simp only [ConvexMeasureNs406.tensorLiouvilleDef_6, ConvexMeasureNs406.core_arithmetic_prop_lem_8, div_le_iff₀ hξ, zero_mul]

theorem abs_mem_lem_328 (g : Equiv.Perm (ConvexMeasureStruct2 CombinatoricsGraphNs16)) : (ConvexMeasureNs406.core_arithmetic_prop_lem_8 s y).move g = ConvexMeasureNs406.core_arithmetic_prop_lem_8 s fun a => (y a).move g := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [ConvexMeasureNs406.convex_measure_eq_lem_6, ConvexMeasureNs406.convex_measure_eq_lem_6, ConvexMeasureNs406.combinatorics_graph_eq_lem_5764]
  | insert a s _ ih => rw [ConvexMeasureNs406.convex_measure_eq_lem_114, ConvexMeasureNs406.convex_measure_eq_lem_114, ConvexMeasureNs406.move_add, ih]

theorem convex_measure_eq_lem_74 {s : Finset A} {y y' : A → ConvexMeasureNs406 CombinatoricsGraphNs16} (h : ∀ a ∈ s, y a = y' a) :
    ConvexMeasureNs406.core_arithmetic_prop_lem_8 s y = ConvexMeasureNs406.core_arithmetic_prop_lem_8 s y' := by
  funext t
  rw [ConvexMeasureNs406.core_arithmetic_prop_lem_8, ConvexMeasureNs406.core_arithmetic_prop_lem_8, sup_congr rfl fun a ha => congrFun (h a ha) t,
    inf_congr rfl fun a ha => congrFun (h a ha) t]

theorem combinatorics_graph_eq_lem_16 [DecidableEq A] (s' : Finset A) :
    ConvexMeasureNs406.core_arithmetic_prop_lem_8 (s ∪ s') y = (ConvexMeasureNs406.core_arithmetic_prop_lem_8 s y).add (ConvexMeasureNs406.core_arithmetic_prop_lem_8 s' y) := by
  funext t
  by_cases ht : t ≤ 0 <;> simp only [ConvexMeasureNs406.core_arithmetic_prop_lem_8, ConvexMeasureNs406.add, ht, ite_true, ite_false, sup_union, inf_union]

theorem combinatorics_graph_eq_lem_38 [DecidableEq A'] (e : A → A') (y : A' → ConvexMeasureNs406 CombinatoricsGraphNs16) :
    ConvexMeasureNs406.core_arithmetic_prop_lem_8 (s.image e) y = ConvexMeasureNs406.core_arithmetic_prop_lem_8 s fun a => y (e a) := by
  funext t
  simp only [ConvexMeasureNs406.core_arithmetic_prop_lem_8, sup_image, inf_image, Function.comp_def]

theorem combinatorics_graph_eq_lem_40 {T : A → Type} (t : ∀ a, Finset (T a)) (y : Sigma T → ConvexMeasureNs406 CombinatoricsGraphNs16) :
    ConvexMeasureNs406.core_arithmetic_prop_lem_8 (s.sigma t) y = ConvexMeasureNs406.core_arithmetic_prop_lem_8 s fun a => ConvexMeasureNs406.core_arithmetic_prop_lem_8 (t a) fun b => y ⟨a, b⟩ := by
  funext r
  by_cases hr : r ≤ 0 <;> simp only [ConvexMeasureNs406.core_arithmetic_prop_lem_8, hr, ite_true, ite_false, sup_sigma, inf_sigma]

theorem combinatorics_graph_eq_lem_12 (t : Finset A') (y : A × A' → ConvexMeasureNs406 CombinatoricsGraphNs16) :
    ConvexMeasureNs406.core_arithmetic_prop_lem_8 (s ×ˢ t) y = ConvexMeasureNs406.core_arithmetic_prop_lem_8 s fun a => ConvexMeasureNs406.core_arithmetic_prop_lem_8 t fun b => y (a, b) := by
  funext r
  by_cases hr : r ≤ 0 <;> simp only [ConvexMeasureNs406.core_arithmetic_prop_lem_8, hr, ite_true, ite_false, sup_product_left, inf_product_left]

variable {s y} {B : A → Finset CombinatoricsGraphNs16}

private theorem combinatorics_graph_prop_of_disjoint_lem_2 [DecidableEq A] (h : ∀ a ∈ s, (y a).ConvexMeasureNs1992 (B a)) (hd : (s : Set A).PairwiseDisjoint B)
    {p : Finset A → Prop} (empty : p ∅) (step : ∀ a s I I', a ∉ s → (y a).ConvexMeasureNs1992 I → (ConvexMeasureNs406.core_arithmetic_prop_lem_8 s y).ConvexMeasureNs1992 I' →
      Disjoint I I' → p s → p (insert a s)) : p s := by
  induction s using Finset.induction_on with
  | empty => exact empty
  | insert a s ha ih =>
    have h' := fun b hb => h b (mem_insert_of_mem hb)
    have hd' : (s : Set A).PairwiseDisjoint B := hd.subset (by simp)
    exact step a s _ _ ha (h a (mem_insert_self _ _)) (ConvexMeasureNs406.convex_measure_prop_of_disjoint_lem_14 s y B h' hd')
      ((disjoint_biUnion_right _ _ _).2 fun b hb => hd (by simp) (by simp [hb]) fun e => ha (e ▸ hb)) (ih h' hd')

theorem sum_mem_of_disjoint_lem (h : ∀ a ∈ s, (y a).ConvexMeasureNs1992 (B a)) (hd : (s : Set A).PairwiseDisjoint B) :
    (ConvexMeasureNs406.core_arithmetic_prop_lem_8 s y).norm ^ 2 = ∑ a ∈ s, (y a).norm ^ 2 := by
  classical
  refine combinatorics_graph_prop_of_disjoint_lem_2 h hd (p := fun s => (ConvexMeasureNs406.core_arithmetic_prop_lem_8 s y).norm ^ 2 = ∑ a ∈ s, (y a).norm ^ 2) ?_ ?_
  · rw [ConvexMeasureNs406.convex_measure_eq_lem_6, (ConvexMeasureNs406.CombinatoricsGraphNs34.inf_place_abs_iff_lem ⟨∅, ConvexMeasureNs406.combinatorics_graph_prop_lem_654⟩).2 rfl]
    simp
  · intro a s I I' ha on val_fld_6358 hd ih
    rw [ConvexMeasureNs406.convex_measure_eq_lem_114, ConvexMeasureNs406.combinatorics_graph_eq_of_disjoint_lem on val_fld_6358 hd, ih, sum_insert ha]

theorem combinatorics_graph_eq_of_disjoint_lem_8 (W : ConvexMeasureNs1854) (h : ∀ a ∈ s, (y a).ConvexMeasureNs1992 (B a)) (hd : (s : Set A).PairwiseDisjoint B) :
    W.MatrixLinearNs98 (ConvexMeasureNs406.core_arithmetic_prop_lem_8 s y) = ConvexMeasureNs406.core_arithmetic_prop_lem_8 s fun a => W.MatrixLinearNs98 (y a) := by
  classical
  refine combinatorics_graph_prop_of_disjoint_lem_2 h hd (p := fun s => W.MatrixLinearNs98 (ConvexMeasureNs406.core_arithmetic_prop_lem_8 s y) = ConvexMeasureNs406.core_arithmetic_prop_lem_8 s fun a => W.MatrixLinearNs98 (y a)) ?_ ?_
  · rw [ConvexMeasureNs406.convex_measure_eq_lem_6, ConvexMeasureNs406.convex_measure_eq_lem_6, W.mvpoly_poly_submodule_eq_zero_lem_2]
  · intro a s I I' _ on val_fld_6358 hd ih
    rw [ConvexMeasureNs406.convex_measure_eq_lem_114, ConvexMeasureNs406.convex_measure_eq_lem_114, W.convex_measure_eq_of_disjoint_lem_70 on val_fld_6358 hd, ih]
end Sum

variable {m : ℕ}

structure AbelianHeightsStateNs (I : Fin m → Finset CombinatoricsGraphNs16) (A : Type) where
  s : Finset A
  j : A → Fin m
  w : A → ℝ
  φ : A → ConvexMeasureNs406 CombinatoricsGraphNs16 → ConvexMeasureNs406 CombinatoricsGraphNs16
  B : A → Finset CombinatoricsGraphNs16
  pos : ∀ a ∈ s, 0 < w a
  copy : ∀ a ∈ s, CombinatoricsGraphSwapNs2 (φ a) (I (j a)) (B a)
  lin_indep_submodule_disjoint_exists_lem : (s : Set A).PairwiseDisjoint B

namespace AbelianHeightsStateNs
variable {I : Fin m → Finset CombinatoricsGraphNs16} {A A' : Type} (𝓕 : AbelianHeightsStateNs I A) {t : Finset A} {x : Fin m → ConvexMeasureNs406 CombinatoricsGraphNs16}

def MatrixLinearNs98 (t : Finset A) (x : Fin m → ConvexMeasureNs406 CombinatoricsGraphNs16) : ConvexMeasureNs406 CombinatoricsGraphNs16 :=
  ConvexMeasureNs406.core_arithmetic_prop_lem_8 t fun a => (𝓕.φ a (x (𝓕.j a))).tensorLiouvilleDef_6 (𝓕.w a)

private theorem combinatorics_graph_prop_lem_1308 (hx : ∀ j, (x j).ConvexMeasureNs1992 (I j)) {a : A} (ha : a ∈ 𝓕.s) :
    ((𝓕.φ a (x (𝓕.j a))).tensorLiouvilleDef_6 (𝓕.w a)).ConvexMeasureNs1992 (𝓕.B a) := ((𝓕.copy a ha).combinatorics_graph_eq_lem_2312 (hx _)).tensorLiouvilleDef_6 (𝓕.pos a ha)

theorem disjoint_eq_lem_48 (hx : ∀ j, (x j).ConvexMeasureNs1992 (I j)) (ht : t ⊆ 𝓕.s) : (𝓕.MatrixLinearNs98 t x).ConvexMeasureNs1992 (t.biUnion 𝓕.B) :=
  ConvexMeasureNs406.convex_measure_prop_of_disjoint_lem_14 t _ _ (fun _ ha => 𝓕.combinatorics_graph_prop_lem_1308 hx (ht ha)) (𝓕.lin_indep_submodule_disjoint_exists_lem.subset ht)

theorem sum_mem_lem_1884 (hx : ∀ j, (x j).ConvexMeasureNs1992 (I j)) (ht : t ⊆ 𝓕.s) :
    (𝓕.MatrixLinearNs98 t x).norm ^ 2 = ∑ a ∈ t, 𝓕.w a ^ 2 * (x (𝓕.j a)).norm ^ 2 := by
  rw [MatrixLinearNs98, sum_mem_of_disjoint_lem (fun _ ha => 𝓕.combinatorics_graph_prop_lem_1308 hx (ht ha)) (𝓕.lin_indep_submodule_disjoint_exists_lem.subset ht)]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [ConvexMeasureNs406.CombinatoricsGraphNs34.combinatorics_graph_eq_lem_6066 ⟨_, (𝓕.copy a (ht ha)).combinatorics_graph_eq_lem_2312 (hx _)⟩ (𝓕.pos a (ht ha)), (𝓕.copy a (ht ha)).norm (hx _),
    mul_pow]

theorem combinatorics_graph_eq_lem_1184 [DecidableEq A] (ht : t ⊆ 𝓕.s) (x : Fin m → ConvexMeasureNs406 CombinatoricsGraphNs16) :
    𝓕.MatrixLinearNs98 𝓕.s x = (𝓕.MatrixLinearNs98 t x).add (𝓕.MatrixLinearNs98 (𝓕.s \ t) x) := by
  rw [MatrixLinearNs98, MatrixLinearNs98, MatrixLinearNs98, ← combinatorics_graph_eq_lem_16, union_sdiff_of_subset ht]

theorem inj_disjoint_exists_lem [DecidableEq A] (ht : t ⊆ 𝓕.s) : Disjoint (t.biUnion 𝓕.B) ((𝓕.s \ t).biUnion 𝓕.B) :=
  (disjoint_biUnion_left _ _ _).2 fun _ ha => (disjoint_biUnion_right _ _ _).2 fun _ hb =>
    𝓕.lin_indep_submodule_disjoint_exists_lem (ht ha) (mem_sdiff.1 hb).1 fun e => (mem_sdiff.1 hb).2 (e ▸ ha)

theorem combinatorics_graph_eq_of_disjoint_lem_38 [DecidableEq A'] (𝓖 : AbelianHeightsStateNs I A') (ht : t ⊆ 𝓕.s) {e : A → A'} (inj : Function.Injective e)
    (mem : t.image e ⊆ 𝓖.s) (hj : ∀ a ∈ t, 𝓖.j (e a) = 𝓕.j a) (hw : ∀ a ∈ t, 𝓖.w (e a) = 𝓕.w a) :
    ∃ g, ConvexMeasureNs1526 g ∧ ∀ x : Fin m → ConvexMeasureNs406 CombinatoricsGraphNs16, (∀ j, (x j).ConvexMeasureNs1992 (I j)) →
      (𝓕.MatrixLinearNs98 t x).move g = 𝓖.MatrixLinearNs98 (t.image e) x := by
  have mem' : ∀ a ∈ t, e a ∈ 𝓖.s := fun a ha => mem (mem_image_of_mem e ha)
  obtain ⟨g, core_arithmetic_eq_lem_22754, hg⟩ := combinatorics_graph_eq_of_disjoint_lem_32 (I := fun a => I (𝓕.j a)) (φ' := fun a => 𝓖.φ (e a))
    (B' := fun a => 𝓖.B (e a)) (fun a ha => 𝓕.copy a (ht ha)) (fun a ha => hj a ha ▸ 𝓖.copy _ (mem' a ha))
    (𝓕.lin_indep_submodule_disjoint_exists_lem.subset ht) fun a ha b hb ne => 𝓖.lin_indep_submodule_disjoint_exists_lem (mem' a ha) (mem' b hb) (inj.ne ne)
  refine ⟨g, core_arithmetic_eq_lem_22754, fun x hx => ?_⟩
  rw [MatrixLinearNs98, MatrixLinearNs98, abs_mem_lem_328, combinatorics_graph_eq_lem_38]
  exact convex_measure_eq_lem_74 fun a ha => by rw [ConvexMeasureNs406.convex_measure_eq_lem_5404, hg a ha _ (hx _), hj a ha, hw a ha]
end AbelianHeightsStateNs

private theorem disjoint_prop_lem_16 {I I' : Finset CombinatoricsGraphNs16} {c c' : ℕ} (h : Disjoint I I' ∨ c ≠ c') :
    Disjoint (I.image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 c)) (I'.image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 c')) := by
  simp only [disjoint_left, mem_image]
  rintro _ ⟨n, hn, rfl⟩ ⟨n', hn', e⟩
  obtain ⟨rfl, rfl⟩ := CombinatoricsGraphNs16.matrix_linear_iff_lem_848 e
  exact h.elim (fun h => disjoint_left.1 h hn hn') fun h => h rfl

variable (W : ConvexMeasureNs1854) (c : ConvexMeasureNs2000 m) {x : Fin m → ConvexMeasureNs406 CombinatoricsGraphNs16}

theorem disjoint_eq_lem_38 : ((univ ×ˢ W.s : Finset (Fin m × ℕ)) : Set (Fin m × ℕ)).PairwiseDisjoint
    fun a => (c.I a.1).image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 a.2) := by
  rintro ⟨j, n⟩ - ⟨j', n'⟩ - ne
  exact disjoint_prop_lem_16 (or_iff_not_imp_right.2 fun e => c.lin_indep_submodule_disjoint_exists_lem fun e' => ne (Prod.ext e' (not_not.1 e)))

def polynomialRingsDef_20 : AbelianHeightsStateNs c.I (Fin m × ℕ) where
  s := univ ×ˢ W.s
  j a := a.1
  w a := W.w a.2
  φ a := ConvexMeasureNs406.IsSumEqPred a.2
  B a := (c.I a.1).image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 a.2)
  pos _ ha := W.pos _ (mem_product.1 ha).2
  copy _ _ := combinatorics_graph_eq_lem_1694 _ _
  lin_indep_submodule_disjoint_exists_lem := disjoint_eq_lem_38 W c

theorem combinatorics_graph_eq_lem_4180 (hx : ∀ j, (x j).ConvexMeasureNs1992 (c.I j)) :
    W.MatrixLinearNs98 (ConvexMeasureNs406.convexMeasureDef_762 (List.ofFn x)) = (polynomialRingsDef_20 W c).MatrixLinearNs98 (polynomialRingsDef_20 W c).s x := by
  rw [ConvexMeasureNs406.abs_lt_lem_82, combinatorics_graph_eq_of_disjoint_lem_8 W (fun j _ => hx j) fun _ _ _ _ ne => c.lin_indep_submodule_disjoint_exists_lem ne]
  exact (combinatorics_graph_eq_lem_12 univ W.s fun a => ((x a.1).IsSumEqPred a.2).tensorLiouvilleDef_6 (W.w a.2)).symm

theorem disjoint_eq_lem_62 (s : Set (Σ j, Fin (c.q j) × ℕ)) :
    s.PairwiseDisjoint fun a => (c.I' a.1 a.2.1).image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 a.2.2) := by
  rintro ⟨j, k, n⟩ - ⟨j', k', n'⟩ - ne
  refine disjoint_prop_lem_16 (or_iff_not_imp_right.2 fun e => c.val_fld_254 (i := ⟨j, k⟩) (j := ⟨j', k'⟩) fun e' => ne ?_)
  cases e'
  cases not_not.1 e
  rfl

theorem sqrt_lt_lem_2 (j : Fin m) : 0 < 1 / √(c.q j) := one_div_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (c.pos j)))

def power_2 : AbelianHeightsStateNs c.I (Σ j, Fin (c.q j) × ℕ) where
  s := univ.sigma fun _ => univ ×ˢ W.s
  j a := a.1
  w a := W.w a.2.2 * (1 / √(c.q a.1))
  φ a x := (x.move (c.g a.1 a.2.1).1).IsSumEqPred a.2.2
  B a := (c.I' a.1 a.2.1).image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 a.2.2)
  pos _ ha := mul_pos (W.pos _ (mem_product.1 (mem_sigma.1 ha).2).2) (sqrt_lt_lem_2 c _)
  copy _ _ := (combinatorics_graph_eq_lem_1694 _ _).comp (combinatorics_graph_prop_lem_1004 c _ _)
  lin_indep_submodule_disjoint_exists_lem := disjoint_eq_lem_62 c _

theorem combinatorics_graph_eq_lem_3430 (hx : ∀ j, (x j).ConvexMeasureNs1992 (c.I j)) : W.MatrixLinearNs98 (c.pow x) = (power_2 W c).MatrixLinearNs98 (power_2 W c).s x := by
  have on : ∀ j k, ((x j).move (c.g j k).1).ConvexMeasureNs1992 (c.I' j k) := fun j k => (combinatorics_graph_prop_lem_1004 c j k).combinatorics_graph_eq_lem_2312 (hx j)
  have lin_indep_submodule_disjoint_exists_lem : ∀ j, ((univ : Finset (Fin (c.q j))) : Set (Fin (c.q j))).PairwiseDisjoint (c.I' j) :=
    fun j k _ k' _ ne => c.val_fld_254 (i := ⟨j, k⟩) (j := ⟨j, k'⟩) fun e => ne (by cases e; rfl)
  have val_fld_254 : ((univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint fun j => univ.biUnion (c.I' j) :=
    fun j _ j' _ ne => (disjoint_biUnion_left _ _ _).2 fun k _ => (disjoint_biUnion_right _ _ _).2 fun k' _ =>
      c.val_fld_254 (i := ⟨j, k⟩) (j := ⟨j', k'⟩) fun e => ne (congrArg Sigma.fst e)
  simp only [ConvexMeasureNs2000.pow, ConvexMeasureNs406.abs_lt_lem_82]
  rw [combinatorics_graph_eq_of_disjoint_lem_8 W (fun j _ => (ConvexMeasureNs406.convex_measure_prop_of_disjoint_lem_14 _ _ _ (fun k _ => on j k) (lin_indep_submodule_disjoint_exists_lem j)).tensorLiouvilleDef_6 (sqrt_lt_lem_2 c j)) val_fld_254]
  refine Eq.trans (convex_measure_eq_lem_74 fun j _ => ?_) (combinatorics_graph_eq_lem_40 _ _ _).symm
  rw [W.disjoint_eq_lem_32 (sqrt_lt_lem_2 c j), combinatorics_graph_eq_of_disjoint_lem_8 W (fun k _ => on j k) (lin_indep_submodule_disjoint_exists_lem j), convex_measure_eq_lem_512 _ _ (sqrt_lt_lem_2 c j),
    combinatorics_graph_eq_lem_12]
  refine convex_measure_eq_lem_74 fun k _ => ?_
  rw [ConvexMeasureNs1854.MatrixLinearNs98, convex_measure_eq_lem_512 _ _ (sqrt_lt_lem_2 c j)]
  exact convex_measure_eq_lem_74 fun n _ => by rw [ConvexMeasureNs406.core_arithmetic_eq_lem_11424, mul_comm]; rfl

end PlacedTensorLiouville.CombinatoricsGraphSwapNs4
