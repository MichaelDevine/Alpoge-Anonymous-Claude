module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart3
import Proofs.CoreArithmetic.CoreArithmeticNs1706CoreArithmeticNs236Part2
import Proofs.CoreArithmetic.CoreArithmeticNs1706CoreArithmeticEqPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace CoreArithmeticNs176
variable {X : Type*} [MetricSpace X] [CoreArithmeticNs176 X]

theorem convex_measure_le_lem_1080 (x y x' y' : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    dist (polynomial_rings_eq_lem_2166 x y t) (polynomial_rings_eq_lem_2166 x' y' t) ≤ (1 - t) * dist x x' + t * dist y y' :=
  CoreArithmeticNs1706.convex_measure_le_lem_1080 x y x' y' ht
theorem convexMeasureDef_116 (x x' y y' : X) :
    dist x y' ^ 2 + dist x' y ^ 2 - dist x y ^ 2 - dist x' y' ^ 2
    ≤ 2 * dist x x' * dist y y' :=
  CoreArithmeticNs1706.convexMeasureDef_116 x x' y y'
theorem convex_measure_eq_lem_4986 {Y : Type*} [MetricSpace Y] [CoreArithmeticNs176 Y] {f : X → Y} (hf : LipschitzWith 1 f)
    {x y : X} (h : dist (f x) (f y) = dist x y) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    f (polynomial_rings_eq_lem_2166 x y t) = polynomial_rings_eq_lem_2166 (f x) (f y) t :=
  CoreArithmeticNs1706.convex_measure_eq_lem_4986 hf h ht
theorem convex_measure_mem_lem_296 (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    dist x (polynomial_rings_eq_lem_2166 x y t) = t * dist x y :=
  CoreArithmeticNs1706.convex_measure_mem_lem_296 x y ht
theorem convex_measure_eq_lem_434 (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    dist (polynomial_rings_eq_lem_2166 x y t) y = (1 - t) * dist x y :=
  CoreArithmeticNs1706.convex_measure_eq_lem_434 x y ht
theorem convex_measure_eq_lem_4812 {x y p : X} {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (h₁ : dist x p ≤ t * dist x y)
    (h₂ : dist p y ≤ (1 - t) * dist x y) : p = polynomial_rings_eq_lem_2166 x y t :=
  CoreArithmeticNs1706.convex_measure_eq_lem_4812 ht h₁ h₂
theorem convex_measure_le_lem_252 (x y : X) : mid x y = mid y x :=
  CoreArithmeticNs1706.convex_measure_le_lem_252 x y
theorem tendsto_le_lem_12 (x y z : X) :
    dist z (mid x y) ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 :=
  CoreArithmeticNs1706.tendsto_le_lem_12 x y z
theorem tendsto_eq_lem_56 {α : Type*} {l : Filter α} {x y : α → X} {t : α → ℝ} {a b : X} {τ : ℝ}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) (ht : Tendsto t l (𝓝 τ))
    (h : ∀ i, t i ∈ Set.Icc (0:ℝ) 1)
    (hτ : τ ∈ Set.Icc (0:ℝ) 1) : Tendsto (fun i => polynomial_rings_eq_lem_2166 (x i) (y i) (t i)) l (𝓝 (polynomial_rings_eq_lem_2166 a b τ)) :=
  CoreArithmeticNs1706.tendsto_eq_lem_56 hx hy ht h hτ
theorem convex_measure_le_lem_1256 (a b c d : X) :
    dist a c ^ 2 + dist b d ^ 2 ≤ dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2 :=
  CoreArithmeticNs1706.convex_measure_le_lem_1256 a b c d
theorem convex_measure_eq_lem_5480 {x y z : X} {τ : ℝ} (hτ : τ ∈ Set.Ioo (0:ℝ) 1) (h : dist z (polynomial_rings_eq_lem_2166 x y τ) ^ 2 =
    (1 - τ) * dist z x ^ 2 + τ * dist z y ^ 2 - τ * (1 - τ) * dist x y ^ 2) {s t : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) : dist (polynomial_rings_eq_lem_2166 z x s) (polynomial_rings_eq_lem_2166 z y t) ^ 2 =
      s ^ 2 * dist z x ^ 2 + t ^ 2 * dist z y ^ 2
        - s * t * (dist z x ^ 2 + dist z y ^ 2 - dist x y ^ 2) :=
  CoreArithmeticNs1706.convex_measure_eq_lem_5480 hτ h hs ht
theorem convex_measure_eq_lem_2566 {Y : Type*} [MetricSpace Y] [CoreArithmeticNs176 Y] {f : X → Y} (hf : Isometry f)
    (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : f (polynomial_rings_eq_lem_2166 x y t) = polynomial_rings_eq_lem_2166 (f x) (f y) t :=
  convex_measure_eq_lem_4986 hf.lipschitzWith (hf.dist_eq x y) ht
theorem convex_measure_eq_lem_5964 {G : Type*} [SMul G X] [IsIsometricSMul G X] (g : G) (x y : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) : g • polynomial_rings_eq_lem_2166 x y t = polynomial_rings_eq_lem_2166 (g • x) (g • y) t :=
  convex_measure_eq_lem_2566 (isometry_smul X g) x y ht
theorem ConvexMeasureNs668.convex_measure_eq_lem_122 {K : Set X} (h : ConvexMeasureNs668 K) : ConvexMeasureNs668 (closure K) :=
  CoreArithmeticNs1706.core_arithmetic_eq_lem_7796 h
theorem ConvexMeasureNs668.convex_measure_eq_lem_38 {ι : Sort*} {K : ι → Set X} (h : ∀ i, ConvexMeasureNs668 (K i)) :
    ConvexMeasureNs668 (⋂ i, K i) := fun x hx y hy t ht =>
  Set.mem_iInter.2 fun i => h i x (Set.mem_iInter.1 hx i) y (Set.mem_iInter.1 hy i) t ht
theorem ConvexMeasureNs668.convex_measure_eq_lem_2 {K K' : Set X} (h : ConvexMeasureNs668 K) (h' : ConvexMeasureNs668 K') : ConvexMeasureNs668 (K ∩ K') :=
  fun x hx y hy t ht => ⟨h x hx.1 y hy.1 t ht, h' x hx.2 y hy.2 t ht⟩
theorem ConvexMeasureNs650.convex_measure_eq_lem [Nonempty X] : ConvexMeasureNs650 (Set.univ : Set X) :=
  ⟨isClosed_univ, fun _ _ _ _ _ _ => trivial, Set.univ_nonempty⟩
theorem ConvexMeasureNs650.convex_measure_eq_lem_2 {K K' : Set X} (h : ConvexMeasureNs650 K) (h' : ConvexMeasureNs650 K') (ne : (K ∩ K').Nonempty) :
    ConvexMeasureNs650 (K ∩ K') :=
  ⟨h.closed.inter h'.closed, h.convex.convex_measure_eq_lem_2 h'.convex, ne⟩
theorem ConvexMeasureNs650.convex_measure_eq_lem_38 {ι : Sort*} {K : ι → Set X} (h : ∀ i, ConvexMeasureNs650 (K i)) (ne : (⋂ i, K i).Nonempty) :
    ConvexMeasureNs650 (⋂ i, K i) :=
  ⟨isClosed_iInter fun i => (h i).closed, ConvexMeasureNs668.convex_measure_eq_lem_38 fun i => (h i).convex, ne⟩
theorem abs_eq_lem_1400 {Y : Type*} [MetricSpace Y] [CoreArithmeticNs176 Y] {f g : X → Y} (hf : Isometry f)
    (hg : Isometry g) : ConvexMeasureNs668 {x | f x = g x} := fun x hx y hy t ht => by
  simp only [Set.mem_ofPred_eq, convex_measure_eq_lem_2566 hf x y ht, convex_measure_eq_lem_2566 hg x y ht, hx.out, hy.out]
theorem convex_measure_prop_lem_1142 {Y : Type*} [MetricSpace Y] [CoreArithmeticNs176 Y] [Nonempty X] {f : X → Y}
    (hf : Isometry f) : ConvexMeasureNs650 (Set.range f) :=
  CoreArithmeticNs1706.convex_measure_prop_lem_1142 hf
theorem ConvexMeasureNs650.convex_measure_mem_lem_2 {K : Set X} (h : ConvexMeasureNs650 K) : CoreArithmeticNs176 K :=
  CoreArithmeticNs1706.core_arithmetic_prop_lem_2834 h
theorem ConvexMeasureNs650.convex_measure_prop_lem_474 {K : Set X} (h : ConvexMeasureNs650 K) (x y : K) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ((haveI := h.convex_measure_mem_lem_2; polynomial_rings_eq_lem_2166 x y t : K) : X) = polynomial_rings_eq_lem_2166 (x : X) y t :=
  have := h.convex_measure_mem_lem_2; convex_measure_eq_lem_2566 isometry_subtype_coe x y ht
omit [CoreArithmeticNs176 X] in
theorem convex_measure_prop_lem_1622 [CompleteSpace X] {D : Set X} (hD : Dense D) (h : ∀ x ∈ D, ∀ y ∈ D, ∃ m, ∀ z ∈ D,
    dist z m ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4) : CoreArithmeticNs176 X :=
  CoreArithmeticNs1706.convex_measure_prop_lem_1622 hD h
instance (priority := 100) core_arithmetic_prop_lem_1936 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] : CoreArithmeticNs176 E :=
  CoreArithmeticNs1706.core_arithmetic_prop_lem_1936
end CoreArithmeticNs176

end PlacedTensorLiouville
