module

public import Proofs.Topology.TendstoNhdsFilterLe16
import Proofs.Measure.MeasureFilterDistEq3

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
    ∑ i ∈ s, w i * dist z (x i) ^ 2 := (sum_le_lem_161 s w x).choose_spec h0 h1 z

theorem dist_sum_le_lem_2 (z : X) : ∑ i ∈ s, w i * dist (finsetDef_384 s w x) (x i) ^ 2 ≤ ∑ i ∈ s, w i * dist z (x i) ^ 2 :=
  le_trans (le_add_of_nonneg_left (sq_nonneg _)) (dist_sum_le_lem_30 s w x h0 h1 z)

theorem eq_of_dist_sum_lem {b : X}
    (h : ∑ i ∈ s, w i * dist b (x i) ^ 2 ≤ ∑ i ∈ s, w i * dist (finsetDef_384 s w x) (x i) ^ 2) : b = finsetDef_384 s w x :=
  eq_of_dist_lem_7 (by linarith [dist_sum_le_lem_30 s w x h0 h1 b])

theorem aux_mem_lem_805 {K : Set X} (hK : AuxNs2133 K) (hx : ∀ i ∈ s, x i ∈ K) : finsetDef_384 s w x ∈ K := by
  have h : proj K (finsetDef_384 s w x) = finsetDef_384 s w x := by
    refine eq_of_dist_sum_lem s w x h0 h1 (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (h0 i hi))
    exact le_trans (le_add_of_nonneg_left (sq_nonneg _)) ((aux_lem_5750 hK (finsetDef_384 s w x)).2 _ (hx i hi))
  rw [← h]
  exact aux_sym_5184 hK _

theorem aux_eq_lem_14478 {Y : Type*} [MetricSpace Y] [AuxNs355 Y] [Nonempty Y] {f : X → Y} (hf : Isometry f) :
    f (finsetDef_384 s w x) = finsetDef_384 s w fun i => f (x i) := by
  obtain ⟨b, hb⟩ := aux_mem_lem_805 s w (fun i => f (x i)) h0 h1 (aux_lem_21583 hf) fun i _ => ⟨x i, rfl⟩
  refine eq_of_dist_sum_lem s w (fun i => f (x i)) h0 h1 ?_
  rw [← hb]
  simp only [hf.dist_eq]
  exact dist_sum_le_lem_2 s w x h0 h1 b

theorem dist_sum_le_lem_31 (y : ι → X) : dist (finsetDef_384 s w x) (finsetDef_384 s w y) ≤ ∑ i ∈ s, w i * dist (x i) (y i) := by
  set b := finsetDef_384 s w x with hb
  set c := finsetDef_384 s w y with hc
  refine aux_le_lem_9469 (Finset.sum_nonneg fun i hi => mul_nonneg (h0 i hi) dist_nonneg) ?_
  have h₁ := dist_sum_le_lem_30 s w x h0 h1 c
  have h₂ := dist_sum_le_lem_30 s w y h0 h1 b
  rw [← hb, dist_comm c b] at h₁
  rw [← hc] at h₂
  have h₃ : ∑ i ∈ s, (w i * dist b (y i) ^ 2 + w i * dist c (x i) ^ 2 - w i * dist b (x i) ^ 2 -
      w i * dist c (y i) ^ 2) ≤ ∑ i ∈ s, 2 * dist b c * (w i * dist (x i) (y i)) :=
    Finset.sum_le_sum fun i hi => by linarith [mul_le_mul_of_nonneg_left (aux_sym_1413 b c (x i) (y i)) (h0 i hi)]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h₃
  linarith

theorem eq_of_finset_lem_387 {κ : Type*} (t : Finset κ) (e : κ ≃ ι) (he : ∀ k, k ∈ t ↔ e k ∈ s) :
    finsetDef_384 t (fun k => w (e k)) (fun k => x (e k)) = finsetDef_384 s w x := by
  have hsum : ∀ F : ι → ℝ, ∑ k ∈ t, F (e k) = ∑ i ∈ s, F i := fun F => Finset.sum_equiv e he fun _ _ => rfl
  refine eq_of_dist_sum_lem s w x h0 h1 ?_
  have h := dist_sum_le_lem_2 t (fun k => w (e k)) (fun k => x (e k)) (fun k hk => h0 _ ((he k).1 hk))
    ((hsum w).trans h1) (finsetDef_384 s w x)
  rwa [hsum fun i => w i * dist (finsetDef_384 s w x) (x i) ^ 2,
    hsum fun i => w i * dist (finsetDef_384 t (fun k => w (e k)) fun k => x (e k)) (x i) ^ 2] at h

end h_step_30884

end aux_sym_4249.AuxNs355.AuxNs3420
