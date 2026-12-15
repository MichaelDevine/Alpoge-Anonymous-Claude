module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleAbelianHeightsMemPart2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleSum476Part2
import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleOrbitCombinatoricsGraphMemPart2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart20

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace CoreArithmeticNs176
variable {X : Type*} [MetricSpace X] [CoreArithmeticNs176 X]

theorem sum_le_lem_418 (q : ℕ) (x : (Fin q → Bool) → X) :
    ∑ s, dist (x s) (x fun i => !s i) ^ 2 ≤
      ∑ s, ∑ i, dist (x s) (x (Function.update s i (!s i))) ^ 2 :=
  abs_le_lem_1376 x
theorem card_sum_le_lem_160 {G : Type} [Group G] [Fintype G] [MulAction G X] [IsIsometricSMul G X] (y : X)
    (n : ℕ) :
    (∑ g : Fin (n + 1) → G, dist (IsAbsPropPred60 (fun k => if h : k < n + 1 then g ⟨k, h⟩ • y else y) n)
      (proj (MulAction.fixedPoints G X) y) ^ 2) / (Fintype.card G : ℝ) ^ (n + 1)
      ≤ dist y (proj (MulAction.fixedPoints G X) y) ^ 2 / (n + 1) :=
  card_sum_le_lem_162 y n
theorem convex_measure_le_lem_3612 {K : Set X} (h : ConvexMeasureNs650 K) (u y : X) :
    dist u (proj K y) ^ 2 ≤ dist u (proj K u) ^ 2 + dist u y ^ 2 := by
  have hq := (abelian_heights_mem_of_submodule_lem h y).2 (proj K u) (abelian_heights_mem_of_submodule_lem_2 h u)
  have h_step_hyp_34564 := convexMeasureDef_116 u y (proj K u) (proj K y)
  have hb : dist (proj K u) (proj K y) ≤ dist u y := by
    simpa [dist_comm] using (convex_measure_exists_lem_332 h).dist_le_mul u y
  rw [dist_comm (proj K y) (proj K u)] at hq
  nlinarith [sq_nonneg (dist u y - dist (proj K u) (proj K y)), dist_comm y (proj K u)]
theorem convex_measure_le_lem_3658 {r : Type} [DecidableEq r] {K : Finset r → Set X} (h : CoreArithmeticNs498 K) (y : X)
    (S T : Finset r) :
    dist y (proj (K (S ∩ T)) y) ^ 2 ≤ dist y (proj (K S) y) ^ 2 + dist y (proj (K T) y) ^ 2 := by
  have hb := h.abelian_heights_mem_of_submodule_lem_2 S T (proj (K T) y) (abelian_heights_mem_of_submodule_lem_2 (h.cc T) y)
  have h1 := convex_measure_le_lem_2912 (h.cc (S ∩ T)) y hb
  have h2 := convex_measure_le_lem_3612 (h.cc S) y (proj (K T) y)
  exact (pow_le_pow_left₀ dist_nonneg h1 2).trans h2
theorem convex_measure_le_lem_2448 {γ : ℝ≥0 → X} {c : ℝ} (h : CoreArithmeticNs1718 γ c) : IsConvexMeasureLePred68 (convexMeasureDef_398 γ) :=
  h.core_arithmetic_eq_lem_12474
theorem convex_measure_le_lem_264 {x y : ℕ → X} {r : ℝ} (n : ℕ) (h : ∀ i ≤ n, dist (x i) (y i) ≤ r) :
    dist (IsAbsPropPred60 x n) (IsAbsPropPred60 y n) ≤ r := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    rw [combinatorics_graph_eq_lem_3552, combinatorics_graph_eq_lem_3552]
    have hm := combinatorics_graph_mem_lem_114 n
    refine (convex_measure_le_lem_1080 _ _ _ _ hm).trans ?_
    have a := ih fun i hi => h i (by omega)
    have b := h (n + 1) le_rfl
    nlinarith [hm.1, hm.2]
theorem convex_measure_mem_lem_100 {K : Set X} (hK : ConvexMeasureNs668 K) {x : ℕ → X} (n : ℕ) (h : ∀ i ≤ n, x i ∈ K) :
    IsAbsPropPred60 x n ∈ K := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    rw [combinatorics_graph_eq_lem_3552]
    exact hK _ (ih fun i hi => h i (by omega)) _ (h (n + 1) le_rfl) _ (combinatorics_graph_mem_lem_114 n)
theorem convex_measure_eq_lem_5574 {Y : Type*} [MetricSpace Y] [CoreArithmeticNs176 Y] {f : X → Y} (hf : Isometry f)
    (x : ℕ → X) (n : ℕ) :
    f (IsAbsPropPred60 x n) = IsAbsPropPred60 (fun i => f (x i)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [combinatorics_graph_eq_lem_3552, combinatorics_graph_eq_lem_3552, convex_measure_eq_lem_2566 hf _ _ (combinatorics_graph_mem_lem_114 n), ih]
theorem convex_measure_le_lem_2090 {x : ℕ → X} {p : X} {r : ℝ} (n : ℕ) (hr : ∀ i ≤ n, dist (x i) p ≤ r)
    (h : ∀ i < n, dist (IsAbsPropPred60 x i) p ^ 2 + dist p (x (i + 1)) ^ 2 ≤
      dist (IsAbsPropPred60 x i) (x (i + 1)) ^ 2) :
    dist (IsAbsPropPred60 x n) p ^ 2 ≤ r ^ 2 / (n + 1) := by
  induction n with
  | zero =>
    simpa [IsAbsPropPred60] using pow_le_pow_left₀ dist_nonneg (hr 0 le_rfl) 2
  | succ n ih =>
    have hD := ih (fun i hi => hr i (by omega)) fun i hi => h i (by omega)
    have hs := combinatorics_graph_le_lem_2694 (combinatorics_graph_mem_lem_114 n) (h n (by omega))
    have hu := pow_le_pow_left₀ dist_nonneg (hr (n + 1) le_rfl) 2
    rw [combinatorics_graph_eq_lem_3552]
    have := combinatorics_graph_le_lem_194 n hD (hs.trans (by gcongr))
    simpa using this
end CoreArithmeticNs176

end PlacedTensorLiouville
