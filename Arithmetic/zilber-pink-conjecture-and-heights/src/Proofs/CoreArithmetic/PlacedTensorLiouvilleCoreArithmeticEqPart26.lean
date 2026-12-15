module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasure746Part2
public import Proofs.CoreArithmetic.MatrixLinearNs370ArtinGaloisEq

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
    (core_arithmetic_eq_lem_15176 : ∀ i ∈ t, v i ∈ 𝒦) (e : ∀ z ∈ 𝒦, ∑ i ∈ s, tensorLiouvilleDef_126 z (u i) = ∑ i ∈ t, tensorLiouvilleDef_126 z (v i)) :
    core_arithmetic_prop_lem_1546 s u = core_arithmetic_prop_lem_1546 t v :=
  h.ext (h.core_arithmetic_mem_lem_430 hu) (h.core_arithmetic_mem_lem_430 core_arithmetic_eq_lem_15176) fun z hz => by
    rw [h.abs_sum_le_lem_160 hz hu, h.abs_sum_le_lem_160 hz core_arithmetic_eq_lem_15176, e z hz]
theorem core_arithmetic_eq_lem_3778 {s : Finset σ} {t : Finset τ} {u : σ → τ → X}
    (hu : ∀ i ∈ s, ∀ k ∈ t, u i k ∈ 𝒦) :
    (core_arithmetic_prop_lem_1546 s fun i => core_arithmetic_prop_lem_1546 t fun k => u i k) = core_arithmetic_prop_lem_1546 t fun k => core_arithmetic_prop_lem_1546 s fun i => u i k := by
  refine h.core_arithmetic_eq_of_sum_lem_12 (fun i hi => h.core_arithmetic_mem_lem_430 (hu i hi))
    (fun k hk => h.core_arithmetic_mem_lem_430 fun i hi => hu i hi k hk) fun z hz => ?_
  rw [Finset.sum_congr rfl fun i hi => h.abs_sum_le_lem_160 hz (hu i hi),
    Finset.sum_congr rfl fun k hk => h.abs_sum_le_lem_160 hz fun i hi => hu i hi k hk, Finset.sum_comm]
theorem core_arithmetic_eq_of_disjoint_lem_6 [DecidableEq σ] {s t : Finset σ} (hd : Disjoint s t) {u : σ → X}
    (hu : ∀ i ∈ s ∪ t, u i ∈ 𝒦) : core_arithmetic_prop_lem_1546 (s ∪ t) u = core_arithmetic_prop_lem_1546 s u ⊞₂ core_arithmetic_prop_lem_1546 t u := by
  have hs : ∀ i ∈ s, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_union_left t hi)
  have ht : ∀ i ∈ t, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_union_right s hi)
  refine h.ext (h.core_arithmetic_mem_lem_430 hu) (h.box _ (h.core_arithmetic_mem_lem_430 hs) _ (h.core_arithmetic_mem_lem_430 ht)) fun z hz => ?_
  rw [h.add _ (h.core_arithmetic_mem_lem_430 hs) _ (h.core_arithmetic_mem_lem_430 ht) z hz, h.abs_sum_le_lem_160 hz hu, h.abs_sum_le_lem_160 hz hs,
    h.abs_sum_le_lem_160 hz ht, Finset.sum_union hd]
theorem core_arithmetic_eq_lem_5520 (f : τ ↪ σ) {t : Finset τ} {u : σ → X} (hu : ∀ i ∈ t, u (f i) ∈ 𝒦) :
    core_arithmetic_prop_lem_1546 (t.map f) u = core_arithmetic_prop_lem_1546 t fun i => u (f i) := by
  have hu' : ∀ i ∈ t.map f, u i ∈ 𝒦 := by
    simpa only [Finset.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] using hu
  exact h.core_arithmetic_eq_of_sum_lem_12 hu' hu fun z _ => Finset.sum_map t f _
theorem sum_mem_lem_946 {s : Finset σ} {t : Finset τ} {u : σ → X} {v : τ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦)
    (core_arithmetic_eq_lem_15176 : ∀ i ∈ t, v i ∈ 𝒦) : tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 s u) (core_arithmetic_prop_lem_1546 t v) = ∑ i ∈ s, ∑ k ∈ t, tensorLiouvilleDef_126 (u i) (v k) := by
  rw [h.abs_sum_le_lem_160 (h.core_arithmetic_mem_lem_430 hu) core_arithmetic_eq_lem_15176, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [convex_measure_eq_lem_500, h.abs_sum_le_lem_160 (core_arithmetic_eq_lem_15176 k hk) hu]
  exact Finset.sum_congr rfl fun i _ => convex_measure_eq_lem_500 _ _
end CoreArithmeticNs3666.CoreArithmeticNs488

namespace MatrixLinearNs370
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}
theorem card_eq_lem_654 (s : Finset σ) (x : M.F) : (core_arithmetic_prop_lem_1546 s fun _ => x) = (s.card : ℝ≥0) • x := by
  have hp := abs_exists_lem_396 x x
  have mem : ∀ c : ℝ≥0, c • x ∈ {y | ∃ a b : ℝ≥0, y = a • x ⊞₂ b • x} :=
    fun c => ⟨c, 0, by rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, convex_measure_eq_lem_2852]⟩
  have hx : x ∈ {y | ∃ a b : ℝ≥0, y = a • x ⊞₂ b • x} := by simpa using mem 1
  refine hp.ext (hp.core_arithmetic_mem_lem_430 fun _ _ => hx) (mem _) fun z hz => ?_
  rw [hp.abs_sum_le_lem_160 hz fun _ _ => hx, convex_measure_eq_lem_5064, Finset.sum_const, nsmul_eq_mul]
  rfl
theorem core_arithmetic_eq_lem_11726 (u : Fin 2 → M.F) : core_arithmetic_prop_lem_1546 Finset.univ u = u 0 ⊞₂ u 1 := by
  have hp := abs_exists_lem_396 (u 0) (u 1)
  have h0 : u 0 ∈ {y | ∃ a b : ℝ≥0, y = a • u 0 ⊞₂ b • u 1} :=
    ⟨1, 0, by rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, convex_measure_eq_lem_2852, one_smul]⟩
  have h1 : u 1 ∈ {y | ∃ a b : ℝ≥0, y = a • u 0 ⊞₂ b • u 1} :=
    ⟨0, 1, by rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, convex_measure_eq_lem_2438, one_smul]⟩
  have hu : ∀ i, u i ∈ {y | ∃ a b : ℝ≥0, y = a • u 0 ⊞₂ b • u 1} := fun i => by
    fin_cases i
    exacts [h0, h1]
  rw [show (Finset.univ : Finset (Fin 2)) = insert 0 {1} by decide,
    convex_measure_eq_lem_5106 hp (by decide) fun i _ => hu i, convex_measure_mem_lem_64]
end MatrixLinearNs370

end PlacedTensorLiouville
