module

public import Proofs.CoreArithmetic.CoreArithmeticNs2004LimitsAbelianHeightsMem
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumEq1230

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
    ∑ i ∈ s, w i * dist z (x i) ^ 2 := (sum_le_lem_562 s w x).choose_spec h0 h1 z

theorem sum_le_lem_128 (z : X) : ∑ i ∈ s, w i * dist (convexMeasureDef_750 s w x) (x i) ^ 2 ≤ ∑ i ∈ s, w i * dist z (x i) ^ 2 :=
  le_trans (le_add_of_nonneg_left (sq_nonneg _)) (sum_le_lem_1230 s w x h0 h1 z)

theorem core_arithmetic_eq_of_sum_lem_22 {b : X}
    (h : ∑ i ∈ s, w i * dist b (x i) ^ 2 ≤ ∑ i ∈ s, w i * dist (convexMeasureDef_750 s w x) (x i) ^ 2) : b = convexMeasureDef_750 s w x :=
  abs_le_lem_1198 (by linarith [sum_le_lem_1230 s w x h0 h1 b])

theorem core_arithmetic_mem_lem_402 {K : Set X} (hK : ConvexMeasureNs650 K) (hx : ∀ i ∈ s, x i ∈ K) : convexMeasureDef_750 s w x ∈ K := by
  have h : proj K (convexMeasureDef_750 s w x) = convexMeasureDef_750 s w x := by
    refine core_arithmetic_eq_of_sum_lem_22 s w x h0 h1 (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (h0 i hi))
    exact le_trans (le_add_of_nonneg_left (sq_nonneg _)) ((abelian_heights_mem_of_submodule_lem hK (convexMeasureDef_750 s w x)).2 _ (hx i hi))
  rw [← h]
  exact abelian_heights_mem_of_submodule_lem_2 hK _

theorem core_arithmetic_eq_lem_22438 {Y : Type*} [MetricSpace Y] [CoreArithmeticNs176 Y] [Nonempty Y] {f : X → Y} (hf : Isometry f) :
    f (convexMeasureDef_750 s w x) = convexMeasureDef_750 s w fun i => f (x i) := by
  obtain ⟨b, hb⟩ := core_arithmetic_mem_lem_402 s w (fun i => f (x i)) h0 h1 (convex_measure_prop_lem_1142 hf) fun i _ => ⟨x i, rfl⟩
  refine core_arithmetic_eq_of_sum_lem_22 s w (fun i => f (x i)) h0 h1 ?_
  rw [← hb]
  simp only [hf.dist_eq]
  exact sum_le_lem_128 s w x h0 h1 b

theorem sum_le_lem_1280 (y : ι → X) : dist (convexMeasureDef_750 s w x) (convexMeasureDef_750 s w y) ≤ ∑ i ∈ s, w i * dist (x i) (y i) := by
  set b := convexMeasureDef_750 s w x with hb
  set c := convexMeasureDef_750 s w y with hc
  refine core_arithmetic_le_lem_6000 (Finset.sum_nonneg fun i hi => mul_nonneg (h0 i hi) dist_nonneg) ?_
  have h₁ := sum_le_lem_1230 s w x h0 h1 c
  have h₂ := sum_le_lem_1230 s w y h0 h1 b
  rw [← hb, dist_comm c b] at h₁
  rw [← hc] at h₂
  have h₃ : ∑ i ∈ s, (w i * dist b (y i) ^ 2 + w i * dist c (x i) ^ 2 - w i * dist b (x i) ^ 2 -
      w i * dist c (y i) ^ 2) ≤ ∑ i ∈ s, 2 * dist b c * (w i * dist (x i) (y i)) :=
    Finset.sum_le_sum fun i hi => by linarith [mul_le_mul_of_nonneg_left (convexMeasureDef_116 b c (x i) (y i)) (h0 i hi)]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h₃
  linarith

theorem core_arithmetic_eq_lem_22018 {κ : Type*} (t : Finset κ) (e : κ ≃ ι) (he : ∀ k, k ∈ t ↔ e k ∈ s) :
    convexMeasureDef_750 t (fun k => w (e k)) (fun k => x (e k)) = convexMeasureDef_750 s w x := by
  have hsum : ∀ F : ι → ℝ, ∑ k ∈ t, F (e k) = ∑ i ∈ s, F i := fun F => Finset.sum_equiv e he fun _ _ => rfl
  refine core_arithmetic_eq_of_sum_lem_22 s w x h0 h1 ?_
  have h := sum_le_lem_128 t (fun k => w (e k)) (fun k => x (e k)) (fun k hk => h0 _ ((he k).1 hk))
    ((hsum w).trans h1) (convexMeasureDef_750 s w x)
  rwa [hsum fun i => w i * dist (convexMeasureDef_750 s w x) (x i) ^ 2,
    hsum fun i => w i * dist (convexMeasureDef_750 t (fun k => w (e k)) fun k => x (e k)) (x i) ^ 2] at h

end h_step_hyp_35030

end PlacedTensorLiouville.CoreArithmeticNs176.CoreArithmeticNs2004
