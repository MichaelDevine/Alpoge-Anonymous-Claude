module

public import Proofs.ConvexMeasure.PlacedTensorLiouvillePolynomialRingsAbsPart2

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.CoreArithmeticNs176.CoreArithmeticNs2004
variable {X : Type*} [MetricSpace X] [CoreArithmeticNs176 X]

theorem abelian_heights_mem_of_submodule_lem {K : Set X} (h : ConvexMeasureNs650 K) (x : X) :
    proj K x ∈ K ∧ ∀ y ∈ K, dist x (proj K x) ^ 2 + dist (proj K x) y ^ 2 ≤ dist x y ^ 2 :=
  (polynomial_rings_prop_of_abs_lem_38 K x).choose_spec h

theorem abelian_heights_mem_of_submodule_lem_2 {K : Set X} (h : ConvexMeasureNs650 K) (x : X) : proj K x ∈ K := (abelian_heights_mem_of_submodule_lem h x).1

theorem convex_measure_le_lem_2912 {K : Set X} (h : ConvexMeasureNs650 K) (x : X) {y : X} (hy : y ∈ K) :
    dist x (proj K x) ≤ dist x y := by
  have := (abelian_heights_mem_of_submodule_lem h x).2 y hy
  exact (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1
    (by nlinarith [sq_nonneg (dist (proj K x) y)])

omit [CoreArithmeticNs176 X] in
theorem abs_le_lem_1198 {x y : X} (h : dist x y ^ 2 ≤ 0) : x = y :=
  dist_le_zero.1 (by nlinarith [dist_nonneg (x := x) (y := y)])

theorem convex_measure_eq_lem_334 {K : Set X} (h : ConvexMeasureNs650 K) {x p : X} (hp : p ∈ K)
    (hd : dist x p ≤ dist x (proj K x)) :
    p = proj K x := by
  have h1 := (abelian_heights_mem_of_submodule_lem h x).2 p hp
  have h2 := pow_le_pow_left₀ dist_nonneg hd 2
  exact (abs_le_lem_1198 (by linarith)).symm

theorem convex_measure_mem_lem_500 {K : Set X} (h : ConvexMeasureNs650 K) {x : X} (hx : x ∈ K) : proj K x = x :=
  (convex_measure_eq_lem_334 h hx (by rw [dist_self]; exact dist_nonneg)).symm

theorem convex_measure_eq_lem_2110 {K K' : Set X} (h : ConvexMeasureNs650 K) (h' : ConvexMeasureNs650 K') (hs : K ⊆ K') {x : X}
    (hx : proj K' x ∈ K) : proj K x = proj K' x :=
  (convex_measure_eq_lem_334 h hx (convex_measure_le_lem_2912 h' x (hs (abelian_heights_mem_of_submodule_lem_2 h x)))).symm

theorem core_arithmetic_prop_lem_3778 {Y : Type*} [MetricSpace Y] [CoreArithmeticNs176 Y] {f : X → Y} (hf : Isometry f)
    {K : Set X} (h : ConvexMeasureNs650 K) : ConvexMeasureNs650 (f '' K) := by
  refine ⟨hf.isClosedEmbedding.isClosedMap K h.closed, ?_, h.ne.image f⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ t ht
  rw [← convex_measure_eq_lem_2566 hf a b ht]
  exact ⟨_, h.convex a ha b hb t ht, rfl⟩

theorem convex_measure_eq_lem_1548 {Y : Type*} [MetricSpace Y] [CoreArithmeticNs176 Y] {f : X → Y} (hf : Isometry f)
    {K : Set X} (h : ConvexMeasureNs650 K) (x : X) : f (proj K x) = proj (f '' K) (f x) := by
  obtain ⟨z, hz, hfz⟩ := abelian_heights_mem_of_submodule_lem_2 (core_arithmetic_prop_lem_3778 hf h) (f x)
  refine convex_measure_eq_lem_334 (core_arithmetic_prop_lem_3778 hf h) (Set.mem_image_of_mem f (abelian_heights_mem_of_submodule_lem_2 h x)) ?_
  rw [← hfz, hf.dist_eq, hf.dist_eq]
  exact convex_measure_le_lem_2912 h x hz

theorem core_arithmetic_le_lem_6000 {d r : ℝ} (hr : 0 ≤ r) (h : 2 * d ^ 2 ≤ 2 * d * r) : d ≤ r := by
  nlinarith

theorem convex_measure_exists_lem_332 {K : Set X} (h : ConvexMeasureNs650 K) : LipschitzWith 1 (proj K) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have h1 := (abelian_heights_mem_of_submodule_lem h x).2 _ (abelian_heights_mem_of_submodule_lem_2 h y)
  have h2 := (abelian_heights_mem_of_submodule_lem h y).2 _ (abelian_heights_mem_of_submodule_lem_2 h x)
  have h3 := convexMeasureDef_116 x y (proj K x) (proj K y)
  rw [dist_comm (proj K y) (proj K x)] at h2
  rw [NNReal.coe_one, one_mul]
  exact core_arithmetic_le_lem_6000 dist_nonneg (by linarith)

section Limits
variable {ι : Type*} [SemilatticeSup ι] [Nonempty ι]

theorem tendsto_exists_of_abs_lem_4 {p : ι → X} {a : ι → ℝ} {l : ℝ} (ha : Tendsto a atTop (𝓝 l))
    (h : ∀ N n, N ≤ n → dist (p n) (p N) ^ 2 ≤ |a n - a N|) :
    ∃ q, Tendsto p atTop (𝓝 q) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 ha.cauchySeq (ε ^ 2) (by positivity)
  refine ⟨N, fun n hn => lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
  calc dist (p n) (p N) ^ 2 ≤ |a n - a N| := h N n hn
    _ < ε ^ 2 := by simpa [Real.dist_eq] using hN n hn

theorem tendsto_exists_lem_12 {K : ι → Set X} (h : ∀ n, ConvexMeasureNs650 (K n)) (hK : Antitone K)
    {x : X} {r : ℝ} (hr : ∀ n, dist x (proj (K n) x) ≤ r) :
    ∃ q ∈ ⋂ n, K n, dist x q ≤ r ∧ Tendsto (fun n => proj (K n) x) atTop (𝓝 q) := by
  have hmem : ∀ N n, N ≤ n → proj (K n) x ∈ K N := fun N n hn => hK hn (abelian_heights_mem_of_submodule_lem_2 (h n) x)
  have hmono : Monotone fun n => dist x (proj (K n) x) ^ 2 := fun N n hn =>
    pow_le_pow_left₀ dist_nonneg (convex_measure_le_lem_2912 (h N) x (hmem N n hn)) 2
  have hbdd : BddAbove (Set.range fun n => dist x (proj (K n) x) ^ 2) :=
    ⟨r ^ 2, by rintro _ ⟨n, rfl⟩; exact pow_le_pow_left₀ dist_nonneg (hr n) 2⟩
  obtain ⟨q, hq⟩ := tendsto_exists_of_abs_lem_4 (tendsto_atTop_ciSup hmono hbdd) fun N n hn => by
    have := (abelian_heights_mem_of_submodule_lem (h N) x).2 _ (hmem N n hn)
    show dist (proj (K n) x) (proj (K N) x) ^ 2 ≤
      |dist x (proj (K n) x) ^ 2 - dist x (proj (K N) x) ^ 2|
    rw [dist_comm (proj (K n) x)]
    exact le_trans (by linarith) (le_abs_self _)
  refine ⟨q, Set.mem_iInter.2 fun N => (h N).closed.mem_of_tendsto hq
    (eventually_atTop.2 ⟨N, fun n hn => hmem N n hn⟩), ?_, hq⟩
  exact le_of_tendsto (tendsto_const_nhds.dist hq) (Eventually.of_forall hr)

theorem tendsto_eq_lem_24 {K : ι → Set X} (h : ∀ n, ConvexMeasureNs650 (K n)) (hK : Antitone K)
    (ne : (⋂ n, K n).Nonempty) (x : X) :
    Tendsto (fun n => proj (K n) x) atTop (𝓝 (proj (⋂ n, K n) x)) := by
  have hc := ConvexMeasureNs650.convex_measure_eq_lem_38 h ne
  obtain ⟨q, hq, hd, hlim⟩ := tendsto_exists_lem_12 h hK (x := x)
    fun n => convex_measure_le_lem_2912 (h n) x (Set.mem_iInter.1 (abelian_heights_mem_of_submodule_lem_2 hc x) n)
  rwa [← convex_measure_eq_lem_334 hc hq hd]

theorem core_arithmetic_prop_of_mono_lem {K : ι → Set X} (h : ∀ n, ConvexMeasureNs650 (K n)) (hK : Monotone K) :
    ConvexMeasureNs650 (closure (⋃ n, K n)) := by
  refine ⟨isClosed_closure, ConvexMeasureNs668.convex_measure_eq_lem_122 ?_, ?_⟩
  · rintro a ha b hb t ht
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 ha
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hb
    exact Set.mem_iUnion.2
      ⟨i ⊔ j, (h _).convex a (hK le_sup_left hi) b (hK le_sup_right hj) t ht⟩
  · obtain ⟨i⟩ := ‹Nonempty ι›
    exact ((h i).ne.mono (Set.subset_iUnion K i)).mono subset_closure

theorem tendsto_eq_of_mono_lem {K : ι → Set X} (h : ∀ n, ConvexMeasureNs650 (K n)) (hK : Monotone K) (x : X) :
    Tendsto (fun n => proj (K n) x) atTop (𝓝 (proj (closure (⋃ n, K n)) x)) := by
  have hc := core_arithmetic_prop_of_mono_lem h hK
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hU : IsOpen {z : X | dist x z ^ 2 <
      dist x (proj (closure (⋃ n, K n)) x) ^ 2 + ε ^ 2} :=
    isOpen_lt ((continuous_const.dist continuous_id).pow 2) continuous_const
  obtain ⟨z, h_mem_hyp_1992, hz⟩ := mem_closure_iff.1 (abelian_heights_mem_of_submodule_lem_2 hc x) _ hU
    (lt_add_of_pos_right _ (pow_pos hε 2))
  obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hz
  refine ⟨m, fun n hn => ?_⟩
  have h1 := pow_le_pow_left₀ dist_nonneg (convex_measure_le_lem_2912 (h n) x (hK hn hm)) 2
  have h2 := (abelian_heights_mem_of_submodule_lem hc x).2 _ (subset_closure (Set.mem_iUnion.2 ⟨n, abelian_heights_mem_of_submodule_lem_2 (h n) x⟩))
  have h3 : dist x z ^ 2 < dist x (proj (closure (⋃ n, K n)) x) ^ 2 + ε ^ 2 := h_mem_hyp_1992
  rw [dist_comm]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (by linarith)

end Limits

end PlacedTensorLiouville.CoreArithmeticNs176.CoreArithmeticNs2004
