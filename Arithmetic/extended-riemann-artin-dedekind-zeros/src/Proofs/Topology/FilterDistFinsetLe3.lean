module

public import Proofs.Topology.TendstoEventuallyNhdsLe14
import Proofs.Measure.MeasureFilterDistEq9

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs355.AuxNs3420
variable {X : Type*} [MetricSpace X] [AuxNs355 X]

section h_step_30884
variable [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h0 : ∀ i ∈ s, 0 ≤ w i)
  (h1 : ∑ i ∈ s, w i = 1)
include h0 h1

theorem dist_sum_le_lem_30 (z : X) : dist z (finsetDef_384 s w x) ^ 2 + ∑ i ∈ s, w i * dist (finsetDef_384 s w x) (x i) ^ 2 ≤
    ∑ i ∈ s, w i * dist z (x i) ^ 2 :=
  (sum_le_lem_161 s w x).choose_spec h0 h1 z

theorem dist_sum_le_lem_2 (z : X) :
    ∑ i ∈ s, w i * dist (finsetDef_384 s w x) (x i) ^ 2 ≤ ∑ i ∈ s, w i * dist z (x i) ^ 2 := by
  linarith [dist_sum_le_lem_30 s w x h0 h1 z, sq_nonneg (dist z (finsetDef_384 s w x))]

theorem eq_of_dist_sum_lem {b : X}
    (h : ∑ i ∈ s, w i * dist b (x i) ^ 2 ≤ ∑ i ∈ s, w i * dist (finsetDef_384 s w x) (x i) ^ 2) :
    b = finsetDef_384 s w x :=
  eq_of_dist_lem_7 (by linarith [dist_sum_le_lem_30 s w x h0 h1 b])

theorem aux_mem_lem_805 {K : Set X} (hK : AuxNs2133 K) (hx : ∀ i ∈ s, x i ∈ K) : finsetDef_384 s w x ∈ K := by
  have hp := aux_lem_5750 hK (finsetDef_384 s w x)
  have h : proj K (finsetDef_384 s w x) = finsetDef_384 s w x := by
    refine eq_of_dist_sum_lem s w x h0 h1 (Finset.sum_le_sum fun i hi => ?_)
    refine mul_le_mul_of_nonneg_left ?_ (h0 i hi)
    linarith [hp.2 (x i) (hx i hi), sq_nonneg (dist (finsetDef_384 s w x) (proj K (finsetDef_384 s w x)))]
  rw [← h]
  exact hp.1

theorem aux_eq_lem_14478 {Y : Type*} [MetricSpace Y] [AuxNs355 Y] [Nonempty Y] {f : X → Y}
    (hf : Isometry f) :
    f (finsetDef_384 s w x) = finsetDef_384 s w fun i => f (x i) := by
  obtain ⟨c, hc⟩ := aux_mem_lem_805 s w (fun i => f (x i)) h0 h1 (aux_lem_21583 hf) fun i _ => ⟨x i, rfl⟩
  refine eq_of_dist_sum_lem s w _ h0 h1 ?_
  rw [← hc]
  simp only [hf.dist_eq]
  exact dist_sum_le_lem_2 s w x h0 h1 c

theorem dist_sum_le_lem_31 (y : ι → X) :
    dist (finsetDef_384 s w x) (finsetDef_384 s w y) ≤ ∑ i ∈ s, w i * dist (x i) (y i) := by
  have hx := dist_sum_le_lem_30 s w x h0 h1 (finsetDef_384 s w y)
  have hy := dist_sum_le_lem_30 s w y h0 h1 (finsetDef_384 s w x)
  have key : ∑ i ∈ s, w i * (dist (finsetDef_384 s w y) (x i) ^ 2 + dist (finsetDef_384 s w x) (y i) ^ 2 -
      dist (finsetDef_384 s w x) (x i) ^ 2 - dist (finsetDef_384 s w y) (y i) ^ 2) ≤
      ∑ i ∈ s, w i * (2 * dist (finsetDef_384 s w x) (finsetDef_384 s w y) * dist (x i) (y i)) :=
    Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (by linarith [aux_sym_1413 (finsetDef_384 s w x) (finsetDef_384 s w y) (x i) (y i)]) (h0 i hi)
  have hr : ∑ i ∈ s, w i * (2 * dist (finsetDef_384 s w x) (finsetDef_384 s w y) * dist (x i) (y i)) =
      2 * dist (finsetDef_384 s w x) (finsetDef_384 s w y) * ∑ i ∈ s, w i * dist (x i) (y i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at key
  rw [dist_comm (finsetDef_384 s w y)] at hx
  refine aux_le_lem_9469 (Finset.sum_nonneg fun i hi => mul_nonneg (h0 i hi) dist_nonneg) ?_
  linarith

theorem eq_of_finset_lem_387 {κ : Type*} (t : Finset κ) (e : κ ≃ ι) (he : ∀ k, k ∈ t ↔ e k ∈ s) :
    finsetDef_384 t (fun k => w (e k)) (fun k => x (e k)) = finsetDef_384 s w x := by
  have h_step_51736 : ∀ k ∈ t, 0 ≤ w (e k) := fun k hk => h0 _ ((he k).1 hk)
  have h_step_48525 : ∑ k ∈ t, w (e k) = 1 := by
    rw [← h1]
    exact Finset.sum_equiv e he fun _ _ => rfl
  have hs : ∀ z : X, ∑ k ∈ t, w (e k) * dist z (x (e k)) ^ 2 = ∑ i ∈ s, w i * dist z (x i) ^ 2 :=
    fun z => Finset.sum_equiv e he fun _ _ => rfl
  refine eq_of_dist_sum_lem s w x h0 h1 ?_
  rw [← hs, ← hs]
  exact dist_sum_le_lem_2 t (fun k => w (e k)) (fun k => x (e k)) h_step_51736 h_step_48525 (finsetDef_384 s w x)

end h_step_30884

end aux_sym_4249.AuxNs355.AuxNs3420
