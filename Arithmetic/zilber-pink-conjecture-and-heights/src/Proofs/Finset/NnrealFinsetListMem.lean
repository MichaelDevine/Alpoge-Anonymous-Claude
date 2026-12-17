module

public import Proofs.Measure.MeasureSubgroupTendstoDefs2

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_1256

variable {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {K : Set X}

theorem mem_of_finset_lem_69 (h : AuxNs938 K) {σ : Type} (s : Finset σ) {u : σ → X} (hu : ∀ i ∈ s, u i ∈ K) :
    aux_sym_4518 s u ∈ K := by
  have hl : ∀ l : List X, (∀ x ∈ l, x ∈ K) → l.foldr (· ⊞₂ ·) 0 ∈ K := by
    intro l
    induction l with
    | nil => intro _; exact h.zero
    | cons a l ih =>
      intro aux_sym_8854
      exact h.box _ (aux_sym_8854 a (List.mem_cons_self ..)) _ (ih fun x hx => aux_sym_8854 x (List.mem_cons_of_mem _ hx))
  unfold aux_sym_4518
  apply hl
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  exact hu i (Finset.mem_toList.mp hi)

theorem finset_eq_zero_lem_4 {σ : Type} (u : σ → X) : aux_sym_4518 (∅ : Finset σ) u = 0 := by
  unfold aux_sym_4518
  simp

theorem eq_of_finset_lem_24 (h : AuxNs938 K) {σ : Type} [DecidableEq σ] {s s' : Finset σ} (hd : Disjoint s s')
    {u : σ → X} (hu : ∀ i ∈ s ∪ s', u i ∈ K) : aux_sym_4518 (s ∪ s') u = aux_sym_4518 s u ⊞₂ aux_sym_4518 s' u := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.empty_union, finset_eq_zero_lem_4, aux_sym_3680]
  | @insert a s ha ih =>
    have hd' : Disjoint s s' := Finset.disjoint_of_subset_left (Finset.subset_insert a s) hd
    have aux_sym_8054 : a ∉ s' := Finset.disjoint_left.mp hd (Finset.mem_insert_self a s)
    have hu' : ∀ i ∈ s ∪ s', u i ∈ K := fun i hi => hu i (by
      rcases Finset.mem_union.mp hi with hi | hi
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hi)
      · exact Finset.mem_union_right _ hi)
    have hna : a ∉ s ∪ s' := by
      intro hm
      rcases Finset.mem_union.mp hm with hm | hm
      · exact ha hm
      · exact aux_sym_8054 hm
    rw [Finset.insert_union, eq_of_finset_lem_289 h hna (fun i hi => hu i (by rw [Finset.insert_union]; exact hi)),
      ih hd' hu', eq_of_finset_lem_289 h ha (fun i hi => hu i (Finset.mem_union_left _ hi))]
    have hua : u a ∈ K := hu a (Finset.mem_union_left _ (Finset.mem_insert_self a s))
    have hs : aux_sym_4518 s u ∈ K := mem_of_finset_lem_69 h s fun i hi => hu' i (Finset.mem_union_left _ hi)
    have hs' : aux_sym_4518 s' u ∈ K := mem_of_finset_lem_69 h s' fun i hi => hu' i (Finset.mem_union_right _ hi)
    exact (h.aux_lem_58 hua hs hs').symm

theorem eq_of_finset_lem_402 (h : AuxNs938 K) {σ τ : Type} [DecidableEq σ] [DecidableEq τ] (e : σ ↪ τ) (s : Finset σ)
    {u : τ → X} (hu : ∀ i ∈ s.map e, u i ∈ K) : aux_sym_4518 (s.map e) u = aux_sym_4518 s (u ∘ e) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.map_empty, finset_eq_zero_lem_4, finset_eq_zero_lem_4]
  | @insert a s ha ih =>
    have h_step_15935 : e a ∉ s.map e := by simpa using ha
    rw [Finset.map_insert, eq_of_finset_lem_289 h h_step_15935 (fun i hi => hu i (by rwa [Finset.map_insert])),
      ih (fun i hi => hu i (by rw [Finset.map_insert]; exact Finset.mem_insert_of_mem hi)),
      eq_of_finset_lem_289 h ha (fun i hi => by
        obtain rfl | hi := Finset.mem_insert.mp hi
        · exact hu (e i) (by rw [Finset.map_insert]; exact Finset.mem_insert_self _ _)
        · exact hu (e i) (by rw [Finset.map_insert]; exact Finset.mem_insert_of_mem (Finset.mem_map_of_mem e hi)))]
    rfl

theorem finset_eq_lem_45 (h : AuxNs938 K) {σ ι : Type} [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι]
    (u : σ × ι → X) (hu : ∀ k, u k ∈ K) :
    aux_sym_4518 Finset.univ u = aux_sym_4518 Finset.univ fun i => aux_sym_4518 Finset.univ fun α => u (α, i) := by
  have key : ∀ t : Finset ι, aux_sym_4518 (Finset.univ ×ˢ t) u = aux_sym_4518 t fun i => aux_sym_4518 Finset.univ fun α => u (α, i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => rw [Finset.product_empty, finset_eq_zero_lem_4, finset_eq_zero_lem_4]
    | @insert i t hi ih =>
      have hsplit : (Finset.univ : Finset σ) ×ˢ insert i t = (Finset.univ ×ˢ {i}) ∪ (Finset.univ ×ˢ t) := by
        rw [Finset.insert_eq, Finset.product_union]
      have hd : Disjoint ((Finset.univ : Finset σ) ×ˢ {i}) (Finset.univ ×ˢ t) := by
        rw [Finset.disjoint_product]
        right
        exact Finset.disjoint_singleton_left.mpr hi
      rw [hsplit, eq_of_finset_lem_24 h hd (fun k _ => hu k), ih, Finset.product_singleton, eq_of_finset_lem_402 h _ _ (fun k _ => hu k),
        eq_of_finset_lem_289 h hi (fun j _ => mem_of_finset_lem_69 h _ fun α _ => hu (α, j))]
      rfl
  rw [← key Finset.univ, Finset.univ_product_univ]

end aux_sym_9833
