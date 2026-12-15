module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasure746
public import Proofs.CoreArithmetic.MatrixLinearNs370ConvexMeasureEq

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370
variable {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {σ τ : Type}

namespace CoreArithmeticNs3666.CoreArithmeticNs488
variable {𝒦 : Set X} (h : CoreArithmeticNs488 𝒦)
include h
theorem core_arithmetic_eq_of_sum_lem_12 {s : Finset σ} {t : Finset τ} {u : σ → X} {v : τ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦)
    (core_arithmetic_eq_lem_15176 : ∀ i ∈ t, v i ∈ 𝒦) (e : ∀ z ∈ 𝒦, ∑ i ∈ s, tensorLiouvilleDef_126 z (u i) = ∑ i ∈ t, tensorLiouvilleDef_126 z (v i)) : core_arithmetic_prop_lem_1546 s u = core_arithmetic_prop_lem_1546 t v :=
  h.ext (h.core_arithmetic_mem_lem_430 hu) (h.core_arithmetic_mem_lem_430 core_arithmetic_eq_lem_15176) fun z hz => by rw [h.abs_sum_le_lem_160 hz hu, h.abs_sum_le_lem_160 hz core_arithmetic_eq_lem_15176, e z hz]
theorem core_arithmetic_eq_lem_3778 {s : Finset σ} {t : Finset τ} {u : σ → τ → X} (hu : ∀ i ∈ s, ∀ k ∈ t, u i k ∈ 𝒦) :
    (core_arithmetic_prop_lem_1546 s fun i => core_arithmetic_prop_lem_1546 t fun k => u i k) = core_arithmetic_prop_lem_1546 t fun k => core_arithmetic_prop_lem_1546 s fun i => u i k := by
  refine h.core_arithmetic_eq_of_sum_lem_12 (fun i hi => h.core_arithmetic_mem_lem_430 (hu i hi)) (fun k hk => h.core_arithmetic_mem_lem_430 fun i hi => hu i hi k hk) fun z hz => ?_
  rw [Finset.sum_congr rfl fun i hi => h.abs_sum_le_lem_160 hz (hu i hi),
    Finset.sum_congr rfl fun k hk => h.abs_sum_le_lem_160 hz fun i hi => hu i hi k hk, Finset.sum_comm]
theorem core_arithmetic_eq_of_disjoint_lem_6 [DecidableEq σ] {s t : Finset σ} (hd : Disjoint s t) {u : σ → X} (hu : ∀ i ∈ s ∪ t, u i ∈ 𝒦) :
    core_arithmetic_prop_lem_1546 (s ∪ t) u = core_arithmetic_prop_lem_1546 s u ⊞₂ core_arithmetic_prop_lem_1546 t u := by
  have hs : ∀ i ∈ s, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_union_left t hi)
  have ht : ∀ i ∈ t, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_union_right s hi)
  refine h.ext (h.core_arithmetic_mem_lem_430 hu) (h.box _ (h.core_arithmetic_mem_lem_430 hs) _ (h.core_arithmetic_mem_lem_430 ht)) fun z hz => ?_
  rw [h.add _ (h.core_arithmetic_mem_lem_430 hs) _ (h.core_arithmetic_mem_lem_430 ht) _ hz, h.abs_sum_le_lem_160 hz hu, h.abs_sum_le_lem_160 hz hs, h.abs_sum_le_lem_160 hz ht,
    Finset.sum_union hd]
theorem core_arithmetic_eq_lem_5520 (f : τ ↪ σ) {t : Finset τ} {u : σ → X} (hu : ∀ i ∈ t, u (f i) ∈ 𝒦) :
    core_arithmetic_prop_lem_1546 (t.map f) u = core_arithmetic_prop_lem_1546 t fun i => u (f i) :=
  h.core_arithmetic_eq_of_sum_lem_12 (by simpa using hu) hu fun z _ => Finset.sum_map t f fun i => tensorLiouvilleDef_126 z (u i)
theorem sum_mem_lem_946 {s : Finset σ} {t : Finset τ} {u : σ → X} {v : τ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦)
    (core_arithmetic_eq_lem_15176 : ∀ i ∈ t, v i ∈ 𝒦) : tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 s u) (core_arithmetic_prop_lem_1546 t v) = ∑ i ∈ s, ∑ k ∈ t, tensorLiouvilleDef_126 (u i) (v k) := by
  rw [convex_measure_eq_lem_500, h.abs_sum_le_lem_160 (h.core_arithmetic_mem_lem_430 core_arithmetic_eq_lem_15176) hu]
  exact Finset.sum_congr rfl fun i hi => by rw [convex_measure_eq_lem_500, h.abs_sum_le_lem_160 (hu i hi) core_arithmetic_eq_lem_15176]
end CoreArithmeticNs3666.CoreArithmeticNs488

namespace MatrixLinearNs370
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}
theorem card_eq_lem_654 (s : Finset σ) (x : M.F) : (core_arithmetic_prop_lem_1546 s fun _ => x) = (s.card : ℝ≥0) • x := by
  have flat := abs_exists_lem_396 x x
  have mem : x ∈ {y | ∃ a b : ℝ≥0, y = a • x ⊞₂ b • x} := ⟨1, 0, by simp⟩
  refine flat.ext (flat.core_arithmetic_mem_lem_430 fun _ _ => mem) (flat.smul _ _ mem) fun z hz => ?_
  rw [flat.abs_sum_le_lem_160 hz fun _ _ => mem, convex_measure_eq_lem_5064]
  simp
theorem core_arithmetic_eq_lem_11726 (u : Fin 2 → M.F) : core_arithmetic_prop_lem_1546 Finset.univ u = u 0 ⊞₂ u 1 := by
  have flat := abs_exists_lem_396 (u 0) (u 1)
  have m₀ : u 0 ∈ {y | ∃ a b : ℝ≥0, y = a • u 0 ⊞₂ b • u 1} := ⟨1, 0, by simp⟩
  have m₁ : u 1 ∈ {y | ∃ a b : ℝ≥0, y = a • u 0 ⊞₂ b • u 1} := ⟨0, 1, by simp⟩
  have mem := fun (i : Fin 2) (_ : i ∈ Finset.univ) => (Fin.forall_fin_two (p := fun i => u i ∈ _)).2 ⟨m₀, m₁⟩ i
  refine flat.ext (flat.core_arithmetic_mem_lem_430 mem) (flat.box _ m₀ _ m₁) fun z hz => ?_
  rw [flat.abs_sum_le_lem_160 hz mem, flat.add _ m₀ _ m₁ _ hz, Fin.sum_univ_two]
end MatrixLinearNs370

end PlacedTensorLiouville
