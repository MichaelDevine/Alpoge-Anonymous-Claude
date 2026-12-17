module

public import Proofs.Measure.MeasureFilterDistLe28
import Proofs.Topology.FilterDistFinset4

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace AuxNs355
variable {X : Type*} [MetricSpace X] [AuxNs355 X]

theorem aux_lem_5750 {K : Set X} (h : AuxNs2133 K) (x : X) :
    proj K x ∈ K ∧ ∀ y ∈ K, dist x (proj K x) ^ 2 + dist (proj K x) y ^ 2 ≤ dist x y ^ 2 :=
  AuxNs3420.aux_lem_5750 h x
theorem aux_sym_5184 {K : Set X} (h : AuxNs2133 K) (x : X) : proj K x ∈ K :=
  AuxNs3420.aux_sym_5184 h x
theorem dist_sum_le_lem_30 [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X)
    (h0 : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i = 1) (z : X) :
    dist z (finsetDef_384 s w x) ^ 2 + ∑ i ∈ s, w i * dist (finsetDef_384 s w x) (x i) ^ 2 ≤
      ∑ i ∈ s, w i * dist z (x i) ^ 2 :=
  AuxNs3420.dist_sum_le_lem_30 s w x h0 h1 z
theorem dist_le_lem_261 {K : Set X} (h : AuxNs2133 K) (x : X) {y : X} (hy : y ∈ K) :
    dist x (proj K x) ≤ dist x y :=
  AuxNs3420.dist_le_lem_261 h x hy
theorem eq_of_dist_lem {K : Set X} (h : AuxNs2133 K) {x p : X} (hp : p ∈ K)
    (hd : dist x p ≤ dist x (proj K x)) : p = proj K x :=
  AuxNs3420.eq_of_dist_lem h hp hd
theorem aux_eq_lem_16652 {K : Set X} (h : AuxNs2133 K) {x : X} (hx : x ∈ K) : proj K x = x :=
  AuxNs3420.aux_eq_lem_16652 h hx
theorem aux_eq_lem_4651 {K K' : Set X} (h : AuxNs2133 K) (h' : AuxNs2133 K') (hs : K ⊆ K') {x : X}
    (hx : proj K' x ∈ K) : proj K x = proj K' x :=
  AuxNs3420.aux_eq_lem_4651 h h' hs hx
theorem aux_eq_lem_3332 {Y : Type*} [MetricSpace Y] [AuxNs355 Y] {f : X → Y} (hf : Isometry f) {K : Set X}
    (h : AuxNs2133 K) (x : X) : f (proj K x) = proj (f '' K) (f x) :=
  AuxNs3420.aux_eq_lem_3332 hf h x
theorem aux_lem_19695 {K : Set X} (h : AuxNs2133 K) : LipschitzWith 1 (proj K) :=
  AuxNs3420.aux_lem_19695 h
theorem aux_lem_31132 {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X] (x : X) (r : ℝ)
    (h : ∀ g : G, dist (g • x) x ≤ r) : ∃ p, (∀ g : G, g • p = p) ∧ dist p x ≤ r :=
  AuxNs3420.aux_lem_31132 x r h
theorem aux_lem_21884 {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X]
    (h : (MulAction.fixedPoints G X).Nonempty) : AuxNs2133 (MulAction.fixedPoints G X) :=
  AuxNs3420.aux_lem_21884 h
theorem tendsto_nhds_lem_21 {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {K : ι → Set X}
    (h : ∀ n, AuxNs2133 (K n)) (hK : Antitone K) (ne : (⋂ n, K n).Nonempty) (x : X) :
    Tendsto (fun n => proj (K n) x) atTop (𝓝 (proj (⋂ n, K n) x)) :=
  AuxNs3420.tendsto_nhds_lem_21 h hK ne x
theorem tendsto_nhds_lem_84 {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {K : ι → Set X}
    (h : ∀ n, AuxNs2133 (K n)) (hK : Monotone K) (x : X) : AuxNs2133 (closure (⋃ n, K n)) ∧
      Tendsto (fun n => proj (K n) x) atTop (𝓝 (proj (closure (⋃ n, K n)) x)) :=
  ⟨AuxNs3420.i_union_lem_3 h hK, AuxNs3420.tendsto_nhds_lem_84 h hK x⟩
theorem dist_le_lem_221 {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X] {K : Set X}
    (hK : AuxNs2133 K) (x : X) (r : ℝ) (hx : ∀ g : G, g • x ∈ K) (h : ∀ g : G, dist (g • x) x ≤ r) :
    ∃ p ∈ K, (∀ g : G, g • p = p) ∧ dist p x ≤ r :=
  AuxNs3420.dist_le_lem_221 hK x r hx h
section h_step_30884
variable [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h0 : ∀ i ∈ s, 0 ≤ w i)
  (h1 : ∑ i ∈ s, w i = 1)
include h0 h1
theorem aux_mem_lem_805 {K : Set X} (hK : AuxNs2133 K) (hx : ∀ i ∈ s, x i ∈ K) : finsetDef_384 s w x ∈ K :=
  AuxNs3420.aux_mem_lem_805 s w x h0 h1 hK hx
theorem aux_eq_lem_14478 {Y : Type*} [MetricSpace Y] [AuxNs355 Y] [Nonempty Y] {f : X → Y}
    (hf : Isometry f) : f (finsetDef_384 s w x) = finsetDef_384 s w fun i => f (x i) :=
  AuxNs3420.aux_eq_lem_14478 s w x h0 h1 hf
theorem dist_sum_le_lem_31 (y : ι → X) :
    dist (finsetDef_384 s w x) (finsetDef_384 s w y) ≤ ∑ i ∈ s, w i * dist (x i) (y i) :=
  AuxNs3420.dist_sum_le_lem_31 s w x h0 h1 y
theorem eq_of_finset_lem_387 {κ : Type*} (t : Finset κ) (e : κ ≃ ι) (he : ∀ k, k ∈ t ↔ e k ∈ s) :
    finsetDef_384 t (fun k => w (e k)) (fun k => x (e k)) = finsetDef_384 s w x :=
  AuxNs3420.eq_of_finset_lem_387 s w x h0 h1 t e he
end h_step_30884
theorem finset_card_lem_3 [Nonempty X] {G : Type*} [Group G] [Fintype G] [MulAction G X]
    [IsIsometricSMul G X] (y : X) :
    finsetDef_384 Finset.univ (fun _ : G => (1 / Fintype.card G : ℝ)) (fun g => g • y) =
      proj (MulAction.fixedPoints G X) y :=
  AuxNs3420.finset_card_lem_3 y
end AuxNs355

end aux_sym_4249
