module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370

variable {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {K : Set X}

theorem core_arithmetic_mem_lem_690 (h : CoreArithmeticNs488 K) {σ : Type} (s : Finset σ) {u : σ → X} (hu : ∀ i ∈ s, u i ∈ K) :
    core_arithmetic_prop_lem_1546 s u ∈ K := by
  have hl : ∀ l : List X, (∀ x ∈ l, x ∈ K) → l.foldr (· ⊞₂ ·) 0 ∈ K := by
    intro l
    induction l with
    | nil => intro _; exact h.zero
    | cons a l ih =>
      intro matrix_linear_ne_zero_lem_686
      exact h.box _ (matrix_linear_ne_zero_lem_686 a (List.mem_cons_self ..)) _ (ih fun x hx => matrix_linear_ne_zero_lem_686 x (List.mem_cons_of_mem _ hx))
  unfold core_arithmetic_prop_lem_1546
  apply hl
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  exact hu i (Finset.mem_toList.mp hi)

theorem disjoint_eq_zero_lem_2 {σ : Type} (u : σ → X) : core_arithmetic_prop_lem_1546 (∅ : Finset σ) u = 0 := by
  unfold core_arithmetic_prop_lem_1546
  simp

theorem core_arithmetic_eq_of_disjoint_lem_2 (h : CoreArithmeticNs488 K) {σ : Type} [DecidableEq σ] {s s' : Finset σ} (hd : Disjoint s s')
    {u : σ → X} (hu : ∀ i ∈ s ∪ s', u i ∈ K) : core_arithmetic_prop_lem_1546 (s ∪ s') u = core_arithmetic_prop_lem_1546 s u ⊞₂ core_arithmetic_prop_lem_1546 s' u := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.empty_union, disjoint_eq_zero_lem_2, convex_measure_eq_lem_2438]
  | @insert a s ha ih =>
    have hd' : Disjoint s s' := Finset.disjoint_of_subset_left (Finset.subset_insert a s) hd
    have has_deriv_deriv_eq_of_diff_lem_12 : a ∉ s' := Finset.disjoint_left.mp hd (Finset.mem_insert_self a s)
    have hu' : ∀ i ∈ s ∪ s', u i ∈ K := fun i hi => hu i (by
      rcases Finset.mem_union.mp hi with hi | hi
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hi)
      · exact Finset.mem_union_right _ hi)
    have hna : a ∉ s ∪ s' := by
      intro hm
      rcases Finset.mem_union.mp hm with hm | hm
      · exact ha hm
      · exact has_deriv_deriv_eq_of_diff_lem_12 hm
    rw [Finset.insert_union, convex_measure_eq_lem_5106 h hna (fun i hi => hu i (by rw [Finset.insert_union]; exact hi)),
      ih hd' hu', convex_measure_eq_lem_5106 h ha (fun i hi => hu i (Finset.mem_union_left _ hi))]
    have hua : u a ∈ K := hu a (Finset.mem_union_left _ (Finset.mem_insert_self a s))
    have hs : core_arithmetic_prop_lem_1546 s u ∈ K := core_arithmetic_mem_lem_690 h s fun i hi => hu' i (Finset.mem_union_left _ hi)
    have hs' : core_arithmetic_prop_lem_1546 s' u ∈ K := core_arithmetic_mem_lem_690 h s' fun i hi => hu' i (Finset.mem_union_right _ hi)
    exact (h.convex_measure_eq_lem_18 hua hs hs').symm

theorem core_arithmetic_eq_lem_23300 (h : CoreArithmeticNs488 K) {σ τ : Type} [DecidableEq σ] [DecidableEq τ] (e : σ ↪ τ) (s : Finset σ)
    {u : τ → X} (hu : ∀ i ∈ s.map e, u i ∈ K) : core_arithmetic_prop_lem_1546 (s.map e) u = core_arithmetic_prop_lem_1546 s (u ∘ e) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.map_empty, disjoint_eq_zero_lem_2, disjoint_eq_zero_lem_2]
  | @insert a s ha ih =>
    have h_dvd_hyp_70 : e a ∉ s.map e := by simpa using ha
    rw [Finset.map_insert, convex_measure_eq_lem_5106 h h_dvd_hyp_70 (fun i hi => hu i (by rwa [Finset.map_insert])),
      ih (fun i hi => hu i (by rw [Finset.map_insert]; exact Finset.mem_insert_of_mem hi)),
      convex_measure_eq_lem_5106 h ha (fun i hi => by
        obtain rfl | hi := Finset.mem_insert.mp hi
        · exact hu (e i) (by rw [Finset.map_insert]; exact Finset.mem_insert_self _ _)
        · exact hu (e i) (by rw [Finset.map_insert]; exact Finset.mem_insert_of_mem (Finset.mem_map_of_mem e hi)))]
    rfl

theorem core_arithmetic_eq_lem_7622 (h : CoreArithmeticNs488 K) {σ ι : Type} [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι]
    (u : σ × ι → X) (hu : ∀ k, u k ∈ K) :
    core_arithmetic_prop_lem_1546 Finset.univ u = core_arithmetic_prop_lem_1546 Finset.univ fun i => core_arithmetic_prop_lem_1546 Finset.univ fun α => u (α, i) := by
  have key : ∀ t : Finset ι, core_arithmetic_prop_lem_1546 (Finset.univ ×ˢ t) u = core_arithmetic_prop_lem_1546 t fun i => core_arithmetic_prop_lem_1546 Finset.univ fun α => u (α, i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => rw [Finset.product_empty, disjoint_eq_zero_lem_2, disjoint_eq_zero_lem_2]
    | @insert i t hi ih =>
      have hsplit : (Finset.univ : Finset σ) ×ˢ insert i t = (Finset.univ ×ˢ {i}) ∪ (Finset.univ ×ˢ t) := by
        rw [Finset.insert_eq, Finset.product_union]
      have hd : Disjoint ((Finset.univ : Finset σ) ×ˢ {i}) (Finset.univ ×ˢ t) := by
        rw [Finset.disjoint_product]
        right
        exact Finset.disjoint_singleton_left.mpr hi
      rw [hsplit, core_arithmetic_eq_of_disjoint_lem_2 h hd (fun k _ => hu k), ih, Finset.product_singleton, core_arithmetic_eq_lem_23300 h _ _ (fun k _ => hu k),
        convex_measure_eq_lem_5106 h hi (fun j _ => core_arithmetic_mem_lem_690 h _ fun α _ => hu (α, j))]
      rfl
  rw [← key Finset.univ, Finset.univ_product_univ]

end AnalyticZeroFree
