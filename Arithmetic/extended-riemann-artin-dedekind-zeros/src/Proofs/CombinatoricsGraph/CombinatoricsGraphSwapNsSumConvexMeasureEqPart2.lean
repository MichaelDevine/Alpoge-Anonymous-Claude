module
public import Proofs.CombinatoricsGraph.CombinatoricsGraphSwapNsSwapCoreArithmeticNs3616

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphSwapNs4
set_option warn.classDefReducibility false

section Sum
variable {A A' : Type} (s : Finset A) (y : A → ConvexMeasureNs406 CombinatoricsGraphNs16)

theorem convex_measure_eq_lem_512 {ξ : ℝ} (hξ : 0 < ξ) : (ConvexMeasureNs406.core_arithmetic_prop_lem_8 s y).tensorLiouvilleDef_6 ξ = ConvexMeasureNs406.core_arithmetic_prop_lem_8 s fun a => (y a).tensorLiouvilleDef_6 ξ := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [ConvexMeasureNs406.convex_measure_eq_lem_6, ConvexMeasureNs406.convex_measure_eq_lem_6, ConvexMeasureNs406.convex_measure_lt_lem_300 hξ]
  | @insert a s ha ih => rw [ConvexMeasureNs406.convex_measure_eq_lem_114, ConvexMeasureNs406.convex_measure_eq_lem_114, ConvexMeasureNs406.combinatorics_graph_eq_lem_1658 hξ, ih]

theorem abs_mem_lem_328 (g : Equiv.Perm (ConvexMeasureStruct2 CombinatoricsGraphNs16)) : (ConvexMeasureNs406.core_arithmetic_prop_lem_8 s y).move g = ConvexMeasureNs406.core_arithmetic_prop_lem_8 s fun a => (y a).move g := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [ConvexMeasureNs406.convex_measure_eq_lem_6, ConvexMeasureNs406.convex_measure_eq_lem_6, ConvexMeasureNs406.combinatorics_graph_eq_lem_5764]
  | @insert a s ha ih => rw [ConvexMeasureNs406.convex_measure_eq_lem_114, ConvexMeasureNs406.convex_measure_eq_lem_114, ConvexMeasureNs406.move_add, ih]

theorem convex_measure_eq_lem_74 {s : Finset A} {y y' : A → ConvexMeasureNs406 CombinatoricsGraphNs16} (h : ∀ a ∈ s, y a = y' a) :
    ConvexMeasureNs406.core_arithmetic_prop_lem_8 s y = ConvexMeasureNs406.core_arithmetic_prop_lem_8 s y' := by
  funext τ
  simp only [ConvexMeasureNs406.core_arithmetic_prop_lem_8]
  rw [Finset.sup_congr rfl fun a ha => congrFun (h a ha) τ, Finset.inf_congr rfl fun a ha => congrFun (h a ha) τ]

theorem combinatorics_graph_eq_lem_16 [DecidableEq A] (s' : Finset A) :
    ConvexMeasureNs406.core_arithmetic_prop_lem_8 (s ∪ s') y = (ConvexMeasureNs406.core_arithmetic_prop_lem_8 s y).add (ConvexMeasureNs406.core_arithmetic_prop_lem_8 s' y) := by
  funext τ
  by_cases hτ : τ ≤ 0 <;> simp [ConvexMeasureNs406.core_arithmetic_prop_lem_8, ConvexMeasureNs406.add, hτ, Finset.sup_union, Finset.inf_union]

theorem combinatorics_graph_eq_lem_38 [DecidableEq A'] (e : A → A') (y : A' → ConvexMeasureNs406 CombinatoricsGraphNs16) :
    ConvexMeasureNs406.core_arithmetic_prop_lem_8 (s.image e) y = ConvexMeasureNs406.core_arithmetic_prop_lem_8 s fun a => y (e a) := by
  funext τ
  by_cases hτ : τ ≤ 0 <;> simp [ConvexMeasureNs406.core_arithmetic_prop_lem_8, hτ, Finset.sup_image, Finset.inf_image, Function.comp_def]

theorem combinatorics_graph_eq_lem_40 {T : A → Type} (t : ∀ a, Finset (T a)) (y : Sigma T → ConvexMeasureNs406 CombinatoricsGraphNs16) :
    ConvexMeasureNs406.core_arithmetic_prop_lem_8 (s.sigma t) y = ConvexMeasureNs406.core_arithmetic_prop_lem_8 s fun a => ConvexMeasureNs406.core_arithmetic_prop_lem_8 (t a) fun b => y ⟨a, b⟩ := by
  funext τ
  by_cases hτ : τ ≤ 0 <;> simp [ConvexMeasureNs406.core_arithmetic_prop_lem_8, hτ, Finset.sup_sigma, Finset.inf_sigma]

theorem combinatorics_graph_eq_lem_12 (t : Finset A') (y : A × A' → ConvexMeasureNs406 CombinatoricsGraphNs16) :
    ConvexMeasureNs406.core_arithmetic_prop_lem_8 (s ×ˢ t) y = ConvexMeasureNs406.core_arithmetic_prop_lem_8 s fun a => ConvexMeasureNs406.core_arithmetic_prop_lem_8 t fun b => y (a, b) := by
  funext τ
  by_cases hτ : τ ≤ 0 <;> simp [ConvexMeasureNs406.core_arithmetic_prop_lem_8, hτ, Finset.sup_product_left, Finset.inf_product_left]

variable {s y} {B : A → Finset CombinatoricsGraphNs16}

theorem sum_mem_of_disjoint_lem (h : ∀ a ∈ s, (y a).ConvexMeasureNs1992 (B a)) (hd : (s : Set A).PairwiseDisjoint B) :
    (ConvexMeasureNs406.core_arithmetic_prop_lem_8 s y).norm ^ 2 = ∑ a ∈ s, (y a).norm ^ 2 := ConvexMeasureNs406.sum_mem_of_disjoint_lem s y B h hd

theorem combinatorics_graph_eq_of_disjoint_lem_8 (W : ConvexMeasureNs1854) (h : ∀ a ∈ s, (y a).ConvexMeasureNs1992 (B a)) (hd : (s : Set A).PairwiseDisjoint B) :
    W.MatrixLinearNs98 (ConvexMeasureNs406.core_arithmetic_prop_lem_8 s y) = ConvexMeasureNs406.core_arithmetic_prop_lem_8 s fun a => W.MatrixLinearNs98 (y a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [ConvexMeasureNs406.convex_measure_eq_lem_6, ConvexMeasureNs406.convex_measure_eq_lem_6, W.mvpoly_poly_submodule_eq_zero_lem_2]
  | @insert a s ha ih =>
    have h' : ∀ b ∈ s, (y b).ConvexMeasureNs1992 (B b) := fun b hb => h b (mem_insert_of_mem hb)
    have hd' : (s : Set A).PairwiseDisjoint B := hd.subset (by simp)
    have hdis : Disjoint (B a) (s.biUnion B) := (disjoint_biUnion_right _ _ _).2 fun b hb =>
      hd (by simp) (by simp [hb]) fun hab => ha (hab ▸ hb)
    rw [ConvexMeasureNs406.convex_measure_eq_lem_114, ConvexMeasureNs406.convex_measure_eq_lem_114, W.convex_measure_eq_of_disjoint_lem_70 (h a (mem_insert_self a s)) (ConvexMeasureNs406.convex_measure_prop_of_disjoint_lem_14 s y B h' hd') hdis,
      ih h' hd']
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
    ((𝓕.φ a (x (𝓕.j a))).tensorLiouvilleDef_6 (𝓕.w a)).ConvexMeasureNs1992 (𝓕.B a) :=
  ((𝓕.copy a ha).combinatorics_graph_eq_lem_2312 (hx _)).tensorLiouvilleDef_6 (𝓕.pos a ha)

theorem disjoint_eq_lem_48 (hx : ∀ j, (x j).ConvexMeasureNs1992 (I j)) (ht : t ⊆ 𝓕.s) : (𝓕.MatrixLinearNs98 t x).ConvexMeasureNs1992 (t.biUnion 𝓕.B) :=
  ConvexMeasureNs406.convex_measure_prop_of_disjoint_lem_14 t _ 𝓕.B (fun _ ha => 𝓕.combinatorics_graph_prop_lem_1308 hx (ht ha)) (𝓕.lin_indep_submodule_disjoint_exists_lem.subset (coe_subset.2 ht))

theorem sum_mem_lem_1884 (hx : ∀ j, (x j).ConvexMeasureNs1992 (I j)) (ht : t ⊆ 𝓕.s) :
    (𝓕.MatrixLinearNs98 t x).norm ^ 2 = ∑ a ∈ t, 𝓕.w a ^ 2 * (x (𝓕.j a)).norm ^ 2 := by
  unfold MatrixLinearNs98
  rw [sum_mem_of_disjoint_lem (fun _ ha => 𝓕.combinatorics_graph_prop_lem_1308 hx (ht ha)) (𝓕.lin_indep_submodule_disjoint_exists_lem.subset (coe_subset.2 ht))]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hc := 𝓕.copy a (ht ha)
  rw [ConvexMeasureNs406.CombinatoricsGraphNs34.combinatorics_graph_eq_lem_6066 ⟨_, hc.combinatorics_graph_eq_lem_2312 (hx _)⟩ (𝓕.pos a (ht ha)), hc.norm (hx _), mul_pow]

theorem combinatorics_graph_eq_lem_1184 [DecidableEq A] (ht : t ⊆ 𝓕.s) (x : Fin m → ConvexMeasureNs406 CombinatoricsGraphNs16) :
    𝓕.MatrixLinearNs98 𝓕.s x = (𝓕.MatrixLinearNs98 t x).add (𝓕.MatrixLinearNs98 (𝓕.s \ t) x) := by
  unfold MatrixLinearNs98
  rw [← CombinatoricsGraphSwapNs4.combinatorics_graph_eq_lem_16, union_sdiff_of_subset ht]

theorem inj_disjoint_exists_lem [DecidableEq A] (ht : t ⊆ 𝓕.s) : Disjoint (t.biUnion 𝓕.B) ((𝓕.s \ t).biUnion 𝓕.B) := by
  refine (disjoint_biUnion_left _ _ _).2 fun a ha => (disjoint_biUnion_right _ _ _).2 fun b hb => ?_
  have hb' := mem_sdiff.1 hb
  exact 𝓕.lin_indep_submodule_disjoint_exists_lem (ht ha) hb'.1 fun hab => hb'.2 (hab ▸ ha)

theorem combinatorics_graph_eq_of_disjoint_lem_38 [DecidableEq A'] (𝓖 : AbelianHeightsStateNs I A') (ht : t ⊆ 𝓕.s) {e : A → A'} (inj : Function.Injective e)
    (mem : t.image e ⊆ 𝓖.s) (hj : ∀ a ∈ t, 𝓖.j (e a) = 𝓕.j a) (hw : ∀ a ∈ t, 𝓖.w (e a) = 𝓕.w a) :
    ∃ g, ConvexMeasureNs1526 g ∧ ∀ x : Fin m → ConvexMeasureNs406 CombinatoricsGraphNs16, (∀ j, (x j).ConvexMeasureNs1992 (I j)) →
      (𝓕.MatrixLinearNs98 t x).move g = 𝓖.MatrixLinearNs98 (t.image e) x := by
  have he : ∀ a ∈ t, e a ∈ 𝓖.s := fun a ha => mem (mem_image_of_mem e ha)
  obtain ⟨g, hg, hφ⟩ := combinatorics_graph_eq_of_disjoint_lem_32 (s := t) (I := fun a => I (𝓕.j a)) (φ := 𝓕.φ)
    (φ' := fun a => 𝓖.φ (e a)) (B := 𝓕.B) (B' := fun a => 𝓖.B (e a))
    (fun a ha => 𝓕.copy a (ht ha))
    (fun a ha => by rw [← hj a ha]; exact 𝓖.copy (e a) (he a ha))
    (𝓕.lin_indep_submodule_disjoint_exists_lem.subset (coe_subset.2 ht))
    (fun a ha b hb hab => 𝓖.lin_indep_submodule_disjoint_exists_lem (he a ha) (he b hb) (inj.ne hab))
  refine ⟨g, hg, fun x hx => ?_⟩
  unfold MatrixLinearNs98
  rw [abs_mem_lem_328, CombinatoricsGraphSwapNs4.combinatorics_graph_eq_lem_38]
  refine CombinatoricsGraphSwapNs4.convex_measure_eq_lem_74 fun a ha => ?_
  rw [ConvexMeasureNs406.convex_measure_eq_lem_5404, hφ a ha _ (hx _), hj a ha, hw a ha]
end AbelianHeightsStateNs

private theorem disjoint_prop_lem_16 {I I' : Finset CombinatoricsGraphNs16} {c c' : ℕ} (h : Disjoint I I' ∨ c ≠ c') :
    Disjoint (I.image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 c)) (I'.image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 c')) := by
  rw [disjoint_left]
  rintro _ hz hz'
  obtain ⟨n, hn, rfl⟩ := mem_image.1 hz
  obtain ⟨n', hn', he⟩ := mem_image.1 hz'
  have matrix_linear_eq_zero_lem_1192 : ((n'.1, Nat.pair c' n'.2) : ℕ × ℕ) = (n.1, Nat.pair c n.2) := he
  obtain ⟨h1, h2⟩ := Prod.mk.inj matrix_linear_eq_zero_lem_1192
  obtain ⟨rfl, h3⟩ := Nat.pair_eq_pair.1 h2
  obtain rfl : n' = n := @Prod.ext ℕ ℕ n' n h1 h3
  rcases h with h | h
  · exact disjoint_left.1 h hn hn'
  · exact h rfl

variable (W : ConvexMeasureNs1854) (c : ConvexMeasureNs2000 m) {x : Fin m → ConvexMeasureNs406 CombinatoricsGraphNs16}

theorem disjoint_eq_lem_38 : ((univ ×ˢ W.s : Finset (Fin m × ℕ)) : Set (Fin m × ℕ)).PairwiseDisjoint
    fun a => (c.I a.1).image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 a.2) := by
  intro a _ b _ hab
  by_cases h : a.2 = b.2
  · exact disjoint_prop_lem_16 (Or.inl (c.lin_indep_submodule_disjoint_exists_lem fun h1 => hab (Prod.ext h1 h)))
  · exact disjoint_prop_lem_16 (Or.inr h)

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
  rw [ConvexMeasureNs406.abs_lt_lem_82, combinatorics_graph_eq_of_disjoint_lem_8 W (B := c.I) (fun j _ => hx j) (fun _ _ _ _ hab => c.lin_indep_submodule_disjoint_exists_lem hab)]
  unfold AbelianHeightsStateNs.MatrixLinearNs98
  rw [show (polynomialRingsDef_20 W c).s = univ ×ˢ W.s from rfl, CombinatoricsGraphSwapNs4.combinatorics_graph_eq_lem_12]
  rfl

theorem disjoint_eq_lem_62 (s : Set (Σ j, Fin (c.q j) × ℕ)) :
    s.PairwiseDisjoint fun a => (c.I' a.1 a.2.1).image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 a.2.2) := by
  rintro ⟨j, k, n⟩ _ ⟨j', k', n'⟩ _ hab
  by_cases hn : n = n'
  · subst hn
    refine disjoint_prop_lem_16 (Or.inl (@c.val_fld_254 ⟨j, k⟩ ⟨j', k'⟩ ?_))
    rintro ⟨⟩
    exact hab rfl
  · exact disjoint_prop_lem_16 (Or.inr hn)

theorem sqrt_lt_lem_2 (j : Fin m) : 0 < 1 / √(c.q j) :=
  one_div_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (c.pos j)))

def power_2 : AbelianHeightsStateNs c.I (Σ j, Fin (c.q j) × ℕ) where
  s := univ.sigma fun _ => univ ×ˢ W.s
  j a := a.1
  w a := W.w a.2.2 * (1 / √(c.q a.1))
  φ a x := (x.move (c.g a.1 a.2.1).1).IsSumEqPred a.2.2
  B a := (c.I' a.1 a.2.1).image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 a.2.2)
  pos _ ha := mul_pos (W.pos _ (mem_product.1 (mem_sigma.1 ha).2).2) (sqrt_lt_lem_2 c _)
  copy a _ := (combinatorics_graph_eq_lem_1694 a.2.2 _).comp (combinatorics_graph_prop_lem_1004 c a.1 a.2.1)
  lin_indep_submodule_disjoint_exists_lem := disjoint_eq_lem_62 c _

theorem combinatorics_graph_eq_lem_3430 (hx : ∀ j, (x j).ConvexMeasureNs1992 (c.I j)) : W.MatrixLinearNs98 (c.pow x) = (power_2 W c).MatrixLinearNs98 (power_2 W c).s x := by
  have hy : ∀ a ∈ (univ : Finset (Σ j, Fin (c.q j))),
      (((x a.1).move (c.g a.1 a.2).1).tensorLiouvilleDef_6 (1 / √(c.q a.1))).ConvexMeasureNs1992 (c.I' a.1 a.2) :=
    fun a _ => ((combinatorics_graph_prop_lem_1004 c a.1 a.2).combinatorics_graph_eq_lem_2312 (hx a.1)).tensorLiouvilleDef_6 (sqrt_lt_lem_2 c a.1)
  have deriv_coeff_nat_deg_le_lem_6 : c.pow x = ConvexMeasureNs406.core_arithmetic_prop_lem_8 univ fun a : Σ j, Fin (c.q j) =>
      ((x a.1).move (c.g a.1 a.2).1).tensorLiouvilleDef_6 (1 / √(c.q a.1)) := by
    unfold ConvexMeasureNs2000.pow
    rw [ConvexMeasureNs406.abs_lt_lem_82, ← univ_sigma_univ, CombinatoricsGraphSwapNs4.combinatorics_graph_eq_lem_40]
    refine CombinatoricsGraphSwapNs4.convex_measure_eq_lem_74 fun j _ => ?_
    rw [ConvexMeasureNs406.abs_lt_lem_82, convex_measure_eq_lem_512 _ _ (sqrt_lt_lem_2 c j)]
  rw [deriv_coeff_nat_deg_le_lem_6, combinatorics_graph_eq_of_disjoint_lem_8 W hy fun _ _ _ _ hab => c.val_fld_254 hab]
  unfold AbelianHeightsStateNs.MatrixLinearNs98
  rw [show (power_2 W c).s = univ.sigma fun _ => univ ×ˢ W.s from rfl, CombinatoricsGraphSwapNs4.combinatorics_graph_eq_lem_40, ← univ_sigma_univ,
    CombinatoricsGraphSwapNs4.combinatorics_graph_eq_lem_40]
  refine CombinatoricsGraphSwapNs4.convex_measure_eq_lem_74 fun j _ => ?_
  rw [CombinatoricsGraphSwapNs4.combinatorics_graph_eq_lem_12]
  refine CombinatoricsGraphSwapNs4.convex_measure_eq_lem_74 fun k _ => ?_
  rw [W.disjoint_eq_lem_32 (sqrt_lt_lem_2 c j), ConvexMeasureNs1854.MatrixLinearNs98, convex_measure_eq_lem_512 _ _ (sqrt_lt_lem_2 c j)]
  refine CombinatoricsGraphSwapNs4.convex_measure_eq_lem_74 fun n _ => ?_
  rw [ConvexMeasureNs406.core_arithmetic_eq_lem_11424, mul_comm]
  rfl

end PlacedTensorLiouville.CombinatoricsGraphSwapNs4
