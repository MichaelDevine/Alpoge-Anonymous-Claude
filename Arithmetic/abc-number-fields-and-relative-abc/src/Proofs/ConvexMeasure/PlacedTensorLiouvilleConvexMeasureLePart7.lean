module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleAbelianHeightsMem
import Proofs.CoreArithmetic.PlacedTensorLiouvilleSum476
import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleOrbitCombinatoricsGraphMem
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart3

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace CoreArithmeticNs176
variable {X : Type*} [MetricSpace X] [CoreArithmeticNs176 X]

private theorem convex_measure_le_lem_2202 {K : Set X} (h : ConvexMeasureNs650 K) (u y : X) :
    dist u (proj K y) ^ 2 ≤ dist u (proj K u) ^ 2 + dist u y ^ 2 := by
  have four := convex_measure_le_lem_1256 u (proj K u) (proj K y) y
  have angle := (abelian_heights_mem_of_submodule_lem h y).2 _ (abelian_heights_mem_of_submodule_lem_2 h u)
  rw [dist_comm (proj K u) y, dist_comm (proj K u) (proj K y), dist_comm (proj K y) y, dist_comm y u] at four
  linarith

theorem sum_le_lem_418 (q : ℕ) (x : (Fin q → Bool) → X) :
    ∑ s, dist (x s) (x fun i => !s i) ^ 2 ≤
      ∑ s, ∑ i, dist (x s) (x (Function.update s i (!s i))) ^ 2 := abs_le_lem_1376 x
theorem card_sum_le_lem_160 {G : Type} [Group G] [Fintype G] [MulAction G X] [IsIsometricSMul G X] (y : X) (n : ℕ) :
    (∑ g : Fin (n + 1) → G, dist (IsAbsPropPred60 (fun k => if h : k < n + 1 then g ⟨k, h⟩ • y else y) n)
      (proj (MulAction.fixedPoints G X) y) ^ 2) / (Fintype.card G : ℝ) ^ (n + 1)
      ≤ dist y (proj (MulAction.fixedPoints G X) y) ^ 2 / (n + 1) := card_sum_le_lem_162 y n
theorem convex_measure_le_lem_3658 {r : Type} [DecidableEq r] {K : Finset r → Set X} (h : CoreArithmeticNs498 K) (y : X) (S T : Finset r) :
    dist y (proj (K (S ∩ T)) y) ^ 2 ≤ dist y (proj (K S) y) ^ 2 + dist y (proj (K T) y) ^ 2 := by
  have mem := h.abelian_heights_mem_of_submodule_lem_2 S T _ (abelian_heights_mem_of_submodule_lem_2 (h.cc T) y)
  exact (pow_le_pow_left₀ dist_nonneg (convex_measure_le_lem_2912 (h.cc _) y mem) 2).trans (convex_measure_le_lem_2202 (h.cc S) y _)
theorem convex_measure_le_lem_2448 {γ : ℝ≥0 → X} {c : ℝ} (h : CoreArithmeticNs1718 γ c) : IsConvexMeasureLePred68 (convexMeasureDef_398 γ) := h.core_arithmetic_eq_lem_12474
theorem convex_measure_le_lem_3612 {K : Set X} (h : ConvexMeasureNs650 K) (u y : X) :
    dist u (proj K y) ^ 2 ≤ dist u (proj K u) ^ 2 + dist u y ^ 2 := convex_measure_le_lem_2202 h u y
theorem convex_measure_le_lem_264 {x y : ℕ → X} {r : ℝ} (n : ℕ) (h : ∀ i ≤ n, dist (x i) (y i) ≤ r) :
    dist (IsAbsPropPred60 x n) (IsAbsPropPred60 y n) ≤ r := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    have hα := combinatorics_graph_mem_lem_114 n
    have core_arithmetic_eq_lem_15082 := mul_le_mul_of_nonneg_left (ih fun i hi => h i (hi.trans n.le_succ)) (sub_nonneg.2 hα.2)
    have new := mul_le_mul_of_nonneg_left (h _ le_rfl) hα.1
    refine (convex_measure_le_lem_1080 _ _ _ _ hα).trans ?_
    linarith
theorem convex_measure_mem_lem_100 {K : Set X} (hK : ConvexMeasureNs668 K) {x : ℕ → X} (n : ℕ) (h : ∀ i ≤ n, x i ∈ K) :
    IsAbsPropPred60 x n ∈ K := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih => exact hK _ (ih fun i hi => h i (hi.trans n.le_succ)) _ (h _ le_rfl) _ (combinatorics_graph_mem_lem_114 n)
theorem convex_measure_eq_lem_5574 {Y : Type*} [MetricSpace Y] [CoreArithmeticNs176 Y] {f : X → Y} (hf : Isometry f) (x : ℕ → X) (n : ℕ) :
    f (IsAbsPropPred60 x n) = IsAbsPropPred60 (fun i => f (x i)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [combinatorics_graph_eq_lem_3552, combinatorics_graph_eq_lem_3552, convex_measure_eq_lem_2566 hf _ _ (combinatorics_graph_mem_lem_114 n), ih]
theorem convex_measure_le_lem_2090 {x : ℕ → X} {p : X} {r : ℝ} (n : ℕ) (hr : ∀ i ≤ n, dist (x i) p ≤ r)
    (h : ∀ i < n, dist (IsAbsPropPred60 x i) p ^ 2 + dist p (x (i + 1)) ^ 2 ≤ dist (IsAbsPropPred60 x i) (x (i + 1)) ^ 2) :
    dist (IsAbsPropPred60 x n) p ^ 2 ≤ r ^ 2 / (n + 1) := by
  induction n with
  | zero => simpa [IsAbsPropPred60] using pow_le_pow_left₀ dist_nonneg (hr 0 le_rfl) 2
  | succ n ih =>
    refine combinatorics_graph_le_lem_194 n (ih (fun i hi => hr i (hi.trans n.le_succ)) fun i hi => h i (hi.trans n.lt_succ_self)) ?_
    refine (combinatorics_graph_le_lem_2694 (combinatorics_graph_mem_lem_114 n) (h n n.lt_succ_self)).trans ?_
    gcongr
    exact hr _ le_rfl
end CoreArithmeticNs176

end PlacedTensorLiouville
