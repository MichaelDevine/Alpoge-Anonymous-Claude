module

public import Proofs.CoreArithmetic.CoreArithmeticNs2004LimitsAbelianHeightsMemPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumEq1230Part2

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.CoreArithmeticNs176.CoreArithmeticNs2004
variable {X : Type*} [MetricSpace X] [CoreArithmeticNs176 X]

section h_step_hyp_35030
variable [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h0 : ∀ i ∈ s, 0 ≤ w i)
  (h1 : ∑ i ∈ s, w i = 1)
include h0 h1

theorem sum_le_lem_1230 (z : X) : dist z (convexMeasureDef_750 s w x) ^ 2 + ∑ i ∈ s, w i * dist (convexMeasureDef_750 s w x) (x i) ^ 2 ≤
    ∑ i ∈ s, w i * dist z (x i) ^ 2 :=
  (sum_le_lem_562 s w x).choose_spec h0 h1 z

theorem sum_le_lem_128 (z : X) :
    ∑ i ∈ s, w i * dist (convexMeasureDef_750 s w x) (x i) ^ 2 ≤ ∑ i ∈ s, w i * dist z (x i) ^ 2 := by
  linarith [sum_le_lem_1230 s w x h0 h1 z, sq_nonneg (dist z (convexMeasureDef_750 s w x))]

theorem core_arithmetic_eq_of_sum_lem_22 {b : X}
    (h : ∑ i ∈ s, w i * dist b (x i) ^ 2 ≤ ∑ i ∈ s, w i * dist (convexMeasureDef_750 s w x) (x i) ^ 2) :
    b = convexMeasureDef_750 s w x :=
  abs_le_lem_1198 (by linarith [sum_le_lem_1230 s w x h0 h1 b])

theorem core_arithmetic_mem_lem_402 {K : Set X} (hK : ConvexMeasureNs650 K) (hx : ∀ i ∈ s, x i ∈ K) : convexMeasureDef_750 s w x ∈ K := by
  have hp := abelian_heights_mem_of_submodule_lem hK (convexMeasureDef_750 s w x)
  have h : proj K (convexMeasureDef_750 s w x) = convexMeasureDef_750 s w x := by
    refine core_arithmetic_eq_of_sum_lem_22 s w x h0 h1 (Finset.sum_le_sum fun i hi => ?_)
    refine mul_le_mul_of_nonneg_left ?_ (h0 i hi)
    linarith [hp.2 (x i) (hx i hi), sq_nonneg (dist (convexMeasureDef_750 s w x) (proj K (convexMeasureDef_750 s w x)))]
  rw [← h]
  exact hp.1

theorem core_arithmetic_eq_lem_22438 {Y : Type*} [MetricSpace Y] [CoreArithmeticNs176 Y] [Nonempty Y] {f : X → Y}
    (hf : Isometry f) :
    f (convexMeasureDef_750 s w x) = convexMeasureDef_750 s w fun i => f (x i) := by
  obtain ⟨c, hc⟩ := core_arithmetic_mem_lem_402 s w (fun i => f (x i)) h0 h1 (convex_measure_prop_lem_1142 hf) fun i _ => ⟨x i, rfl⟩
  refine core_arithmetic_eq_of_sum_lem_22 s w _ h0 h1 ?_
  rw [← hc]
  simp only [hf.dist_eq]
  exact sum_le_lem_128 s w x h0 h1 c

theorem sum_le_lem_1280 (y : ι → X) :
    dist (convexMeasureDef_750 s w x) (convexMeasureDef_750 s w y) ≤ ∑ i ∈ s, w i * dist (x i) (y i) := by
  have hx := sum_le_lem_1230 s w x h0 h1 (convexMeasureDef_750 s w y)
  have hy := sum_le_lem_1230 s w y h0 h1 (convexMeasureDef_750 s w x)
  have key : ∑ i ∈ s, w i * (dist (convexMeasureDef_750 s w y) (x i) ^ 2 + dist (convexMeasureDef_750 s w x) (y i) ^ 2 -
      dist (convexMeasureDef_750 s w x) (x i) ^ 2 - dist (convexMeasureDef_750 s w y) (y i) ^ 2) ≤
      ∑ i ∈ s, w i * (2 * dist (convexMeasureDef_750 s w x) (convexMeasureDef_750 s w y) * dist (x i) (y i)) :=
    Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (by linarith [convexMeasureDef_116 (convexMeasureDef_750 s w x) (convexMeasureDef_750 s w y) (x i) (y i)]) (h0 i hi)
  have hr : ∑ i ∈ s, w i * (2 * dist (convexMeasureDef_750 s w x) (convexMeasureDef_750 s w y) * dist (x i) (y i)) =
      2 * dist (convexMeasureDef_750 s w x) (convexMeasureDef_750 s w y) * ∑ i ∈ s, w i * dist (x i) (y i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at key
  rw [dist_comm (convexMeasureDef_750 s w y)] at hx
  refine core_arithmetic_le_lem_6000 (Finset.sum_nonneg fun i hi => mul_nonneg (h0 i hi) dist_nonneg) ?_
  linarith

theorem core_arithmetic_eq_lem_22018 {κ : Type*} (t : Finset κ) (e : κ ≃ ι) (he : ∀ k, k ∈ t ↔ e k ∈ s) :
    convexMeasureDef_750 t (fun k => w (e k)) (fun k => x (e k)) = convexMeasureDef_750 s w x := by
  have h_deriv_hyp_28 : ∀ k ∈ t, 0 ≤ w (e k) := fun k hk => h0 _ ((he k).1 hk)
  have h_eq_hyp_8490 : ∑ k ∈ t, w (e k) = 1 := by
    rw [← h1]
    exact Finset.sum_equiv e he fun _ _ => rfl
  have hs : ∀ z : X, ∑ k ∈ t, w (e k) * dist z (x (e k)) ^ 2 = ∑ i ∈ s, w i * dist z (x i) ^ 2 :=
    fun z => Finset.sum_equiv e he fun _ _ => rfl
  refine core_arithmetic_eq_of_sum_lem_22 s w x h0 h1 ?_
  rw [← hs, ← hs]
  exact sum_le_lem_128 t (fun k => w (e k)) (fun k => x (e k)) h_deriv_hyp_28 h_eq_hyp_8490 (convexMeasureDef_750 s w x)

end h_step_hyp_35030

end PlacedTensorLiouville.CoreArithmeticNs176.CoreArithmeticNs2004
