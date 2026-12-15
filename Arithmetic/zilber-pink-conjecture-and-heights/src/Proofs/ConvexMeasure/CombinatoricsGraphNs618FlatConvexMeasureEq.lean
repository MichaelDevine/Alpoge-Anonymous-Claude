module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart59
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618FamilyArtinGalois72
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618FieldConvexMeasureEq
public import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsConeAbsMem326Part2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

section Flat
variable {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {𝒦 : Set X}

theorem convex_measure_eq_lem_2750 (h : CoreArithmeticNs488 𝒦) {x y z : X} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦) (hz : z ∈ 𝒦) :
    x ⊞₂ (y ⊞₂ z) = (x ⊞₂ y) ⊞₂ z := by
  have h1 := CombinatoricsGraphVarNs.convex_measure_eq_lem_5384 h hy hz hx h.zero
  rw [convex_measure_eq_lem_2852, convex_measure_eq_lem_2852] at h1
  rw [convex_measure_eq_lem_5090 x (y ⊞₂ z), h1, convex_measure_eq_lem_5090 y x]

theorem convex_measure_mem_lem_126 (h : CoreArithmeticNs488 𝒦) {ι : Type} (s : Finset ι) {u : ι → X} (hu : ∀ i, u i ∈ 𝒦) :
    core_arithmetic_prop_lem_1546 s u ∈ 𝒦 := by
  unfold core_arithmetic_prop_lem_1546
  induction s.toList with
  | nil => exact h.zero
  | cons b l ih => exact h.box _ (hu b) _ ih

theorem convex_measure_eq_of_disjoint_lem_36 (h : CoreArithmeticNs488 𝒦) {ι : Type} [DecidableEq ι] {s t : Finset ι} (hst : Disjoint s t)
    {u : ι → X} (hu : ∀ i, u i ∈ 𝒦) : core_arithmetic_prop_lem_1546 (s ∪ t) u = core_arithmetic_prop_lem_1546 s u ⊞₂ core_arithmetic_prop_lem_1546 t u := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hat : a ∉ s ∪ t := by
      simp only [Finset.mem_union, not_or]
      exact ⟨ha, Finset.disjoint_left.1 hst (Finset.mem_insert_self a s)⟩
    rw [Finset.insert_union, convex_measure_eq_lem_5106 h hat (fun i _ => hu i), convex_measure_eq_lem_5106 h ha (fun i _ => hu i),
      ih (Finset.disjoint_of_subset_left (Finset.subset_insert a s) hst)]
    exact convex_measure_eq_lem_2750 h (hu a) (convex_measure_mem_lem_126 h s hu) (convex_measure_mem_lem_126 h t hu)

theorem convex_measure_eq_lem_4132 (h : CoreArithmeticNs488 𝒦) {σ τ : Type} [Fintype σ] [Fintype τ] [DecidableEq σ]
    [DecidableEq τ] {u : σ ⊕ τ → X} (hu : ∀ i, u i ∈ 𝒦) :
    core_arithmetic_prop_lem_1546 Finset.univ u = core_arithmetic_prop_lem_1546 Finset.univ (fun α => u (Sum.inl α)) ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ (fun β => u (Sum.inr β)) := by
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
  rw [huniv, convex_measure_eq_of_disjoint_lem_36 h hd hu, CombinatoricsGraphVarNs.core_arithmetic_eq_lem_5520 h _ (fun i _ => hu _),
    CombinatoricsGraphVarNs.core_arithmetic_eq_lem_5520 h _ (fun i _ => hu _)]
  rfl

end Flat

end AnalyticZeroFree
