module
public import Proofs.Measure.MeasureZmodPrime195
public import Proofs.Measure.MeasureZmodDist67
public import Proofs.Measure.MeasureSubgroupZmodEq3
public import Proofs.Finset.NnrealFinsetCard19

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

section Flat
variable {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {𝒦 : Set X}

theorem aux_eq_lem_5952 (h : AuxNs938 𝒦) {x y z : X} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦) (hz : z ∈ 𝒦) :
    x ⊞₂ (y ⊞₂ z) = (x ⊞₂ y) ⊞₂ z := by
  have h1 := aux_sym_4366.aux_eq_lem_11881 h hy hz hx h.zero
  rw [aux_sym_4274, aux_sym_4274] at h1
  rw [aux_sym_7494 x (y ⊞₂ z), h1, aux_sym_7494 y x]

theorem mem_of_finset_lem_32 (h : AuxNs938 𝒦) {ι : Type} (s : Finset ι) {u : ι → X} (hu : ∀ i, u i ∈ 𝒦) :
    aux_sym_4518 s u ∈ 𝒦 := by
  unfold aux_sym_4518
  induction s.toList with
  | nil => exact h.zero
  | cons b l ih => exact h.box _ (hu b) _ ih

theorem eq_of_finset_lem_230 (h : AuxNs938 𝒦) {ι : Type} [DecidableEq ι] {s t : Finset ι} (hst : Disjoint s t)
    {u : ι → X} (hu : ∀ i, u i ∈ 𝒦) : aux_sym_4518 (s ∪ t) u = aux_sym_4518 s u ⊞₂ aux_sym_4518 t u := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hat : a ∉ s ∪ t := by
      simp only [Finset.mem_union, not_or]
      exact ⟨ha, Finset.disjoint_left.1 hst (Finset.mem_insert_self a s)⟩
    rw [Finset.insert_union, eq_of_finset_lem_289 h hat (fun i _ => hu i), eq_of_finset_lem_289 h ha (fun i _ => hu i),
      ih (Finset.disjoint_of_subset_left (Finset.subset_insert a s) hst)]
    exact aux_eq_lem_5952 h (hu a) (mem_of_finset_lem_32 h s hu) (mem_of_finset_lem_32 h t hu)

theorem finset_eq_lem_92 (h : AuxNs938 𝒦) {σ τ : Type} [Fintype σ] [Fintype τ] [DecidableEq σ]
    [DecidableEq τ] {u : σ ⊕ τ → X} (hu : ∀ i, u i ∈ 𝒦) :
    aux_sym_4518 Finset.univ u = aux_sym_4518 Finset.univ (fun α => u (Sum.inl α)) ⊞₂ aux_sym_4518 Finset.univ (fun β => u (Sum.inr β)) := by
  have huniv : (Finset.univ : Finset (σ ⊕ τ)) =
      Finset.univ.map Function.Embedding.inl ∪ Finset.univ.map Function.Embedding.inr := by
    ext x
    cases x <;> simp
  have hd : Disjoint (Finset.univ.map (Function.Embedding.inl : σ ↪ σ ⊕ τ))
      (Finset.univ.map (Function.Embedding.inr : τ ↪ σ ⊕ τ)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_map, Finset.mem_univ, true_and] at hx hx'
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, hb⟩ := hx'
    cases hb
  rw [huniv, eq_of_finset_lem_230 h hd hu, aux_sym_4366.eq_of_finset_lem_98 h _ (fun i _ => hu _),
    aux_sym_4366.eq_of_finset_lem_98 h _ (fun i _ => hu _)]
  rfl

end Flat

end aux_sym_9833
