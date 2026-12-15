module

public import Proofs.ConvexMeasure.PlacedTensorLiouvillePolynomialRingsAbsPart2
import Proofs.CoreArithmetic.CoreArithmeticNs2004CoreArithmeticEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace CoreArithmeticNs176
variable {X : Type*} [MetricSpace X] [CoreArithmeticNs176 X]

theorem abelian_heights_mem_of_submodule_lem {K : Set X} (h : ConvexMeasureNs650 K) (x : X) :
    proj K x ∈ K ∧ ∀ y ∈ K, dist x (proj K x) ^ 2 + dist (proj K x) y ^ 2 ≤ dist x y ^ 2 :=
  CoreArithmeticNs2004.abelian_heights_mem_of_submodule_lem h x
theorem abelian_heights_mem_of_submodule_lem_2 {K : Set X} (h : ConvexMeasureNs650 K) (x : X) : proj K x ∈ K :=
  CoreArithmeticNs2004.abelian_heights_mem_of_submodule_lem_2 h x
theorem sum_le_lem_1230 [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X)
    (h0 : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i = 1) (z : X) :
    dist z (convexMeasureDef_750 s w x) ^ 2 + ∑ i ∈ s, w i * dist (convexMeasureDef_750 s w x) (x i) ^ 2 ≤
      ∑ i ∈ s, w i * dist z (x i) ^ 2 :=
  CoreArithmeticNs2004.sum_le_lem_1230 s w x h0 h1 z
theorem convex_measure_le_lem_2912 {K : Set X} (h : ConvexMeasureNs650 K) (x : X) {y : X} (hy : y ∈ K) :
    dist x (proj K x) ≤ dist x y :=
  CoreArithmeticNs2004.convex_measure_le_lem_2912 h x hy
theorem convex_measure_eq_lem_334 {K : Set X} (h : ConvexMeasureNs650 K) {x p : X} (hp : p ∈ K)
    (hd : dist x p ≤ dist x (proj K x)) : p = proj K x :=
  CoreArithmeticNs2004.convex_measure_eq_lem_334 h hp hd
theorem convex_measure_mem_lem_500 {K : Set X} (h : ConvexMeasureNs650 K) {x : X} (hx : x ∈ K) : proj K x = x :=
  CoreArithmeticNs2004.convex_measure_mem_lem_500 h hx
theorem convex_measure_eq_lem_2110 {K K' : Set X} (h : ConvexMeasureNs650 K) (h' : ConvexMeasureNs650 K') (hs : K ⊆ K') {x : X}
    (hx : proj K' x ∈ K) : proj K x = proj K' x :=
  CoreArithmeticNs2004.convex_measure_eq_lem_2110 h h' hs hx
theorem convex_measure_eq_lem_1548 {Y : Type*} [MetricSpace Y] [CoreArithmeticNs176 Y] {f : X → Y} (hf : Isometry f) {K : Set X}
    (h : ConvexMeasureNs650 K) (x : X) : f (proj K x) = proj (f '' K) (f x) :=
  CoreArithmeticNs2004.convex_measure_eq_lem_1548 hf h x
theorem convex_measure_exists_lem_332 {K : Set X} (h : ConvexMeasureNs650 K) : LipschitzWith 1 (proj K) :=
  CoreArithmeticNs2004.convex_measure_exists_lem_332 h
theorem convex_measure_exists_lem_512 {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X] (x : X) (r : ℝ)
    (h : ∀ g : G, dist (g • x) x ≤ r) : ∃ p, (∀ g : G, g • p = p) ∧ dist p x ≤ r :=
  CoreArithmeticNs2004.convex_measure_exists_lem_512 x r h
theorem abs_le_lem_1574 {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X]
    (h : (MulAction.fixedPoints G X).Nonempty) : ConvexMeasureNs650 (MulAction.fixedPoints G X) :=
  CoreArithmeticNs2004.abs_le_lem_1574 h
theorem tendsto_eq_lem_24 {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {K : ι → Set X}
    (h : ∀ n, ConvexMeasureNs650 (K n)) (hK : Antitone K) (ne : (⋂ n, K n).Nonempty) (x : X) :
    Tendsto (fun n => proj (K n) x) atTop (𝓝 (proj (⋂ n, K n) x)) :=
  CoreArithmeticNs2004.tendsto_eq_lem_24 h hK ne x
theorem tendsto_eq_of_mono_lem {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {K : ι → Set X}
    (h : ∀ n, ConvexMeasureNs650 (K n)) (hK : Monotone K) (x : X) : ConvexMeasureNs650 (closure (⋃ n, K n)) ∧
      Tendsto (fun n => proj (K n) x) atTop (𝓝 (proj (closure (⋃ n, K n)) x)) :=
  ⟨CoreArithmeticNs2004.core_arithmetic_prop_of_mono_lem h hK, CoreArithmeticNs2004.tendsto_eq_of_mono_lem h hK x⟩
theorem convex_measure_exists_lem_308 {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X] {K : Set X}
    (hK : ConvexMeasureNs650 K) (x : X) (r : ℝ) (hx : ∀ g : G, g • x ∈ K) (h : ∀ g : G, dist (g • x) x ≤ r) :
    ∃ p ∈ K, (∀ g : G, g • p = p) ∧ dist p x ≤ r :=
  CoreArithmeticNs2004.convex_measure_exists_lem_308 hK x r hx h
section h_step_hyp_35030
variable [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h0 : ∀ i ∈ s, 0 ≤ w i)
  (h1 : ∑ i ∈ s, w i = 1)
include h0 h1
theorem core_arithmetic_mem_lem_402 {K : Set X} (hK : ConvexMeasureNs650 K) (hx : ∀ i ∈ s, x i ∈ K) : convexMeasureDef_750 s w x ∈ K :=
  CoreArithmeticNs2004.core_arithmetic_mem_lem_402 s w x h0 h1 hK hx
theorem core_arithmetic_eq_lem_22438 {Y : Type*} [MetricSpace Y] [CoreArithmeticNs176 Y] [Nonempty Y] {f : X → Y}
    (hf : Isometry f) : f (convexMeasureDef_750 s w x) = convexMeasureDef_750 s w fun i => f (x i) :=
  CoreArithmeticNs2004.core_arithmetic_eq_lem_22438 s w x h0 h1 hf
theorem sum_le_lem_1280 (y : ι → X) :
    dist (convexMeasureDef_750 s w x) (convexMeasureDef_750 s w y) ≤ ∑ i ∈ s, w i * dist (x i) (y i) :=
  CoreArithmeticNs2004.sum_le_lem_1280 s w x h0 h1 y
theorem core_arithmetic_eq_lem_22018 {κ : Type*} (t : Finset κ) (e : κ ≃ ι) (he : ∀ k, k ∈ t ↔ e k ∈ s) :
    convexMeasureDef_750 t (fun k => w (e k)) (fun k => x (e k)) = convexMeasureDef_750 s w x :=
  CoreArithmeticNs2004.core_arithmetic_eq_lem_22018 s w x h0 h1 t e he
end h_step_hyp_35030
theorem card_eq_lem_222 [Nonempty X] {G : Type*} [Group G] [Fintype G] [MulAction G X]
    [IsIsometricSMul G X] (y : X) :
    convexMeasureDef_750 Finset.univ (fun _ : G => (1 / Fintype.card G : ℝ)) (fun g => g • y) =
      proj (MulAction.fixedPoints G X) y :=
  CoreArithmeticNs2004.card_eq_lem_222 y
end CoreArithmeticNs176

end PlacedTensorLiouville
