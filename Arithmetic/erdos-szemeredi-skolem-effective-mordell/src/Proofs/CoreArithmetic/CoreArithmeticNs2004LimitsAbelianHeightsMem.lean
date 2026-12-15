module

public import Proofs.ConvexMeasure.PlacedTensorLiouvillePolynomialRingsAbs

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

theorem convex_measure_le_lem_2912 {K : Set X} (h : ConvexMeasureNs650 K) (x : X) {y : X} (hy : y ∈ K) : dist x (proj K x) ≤ dist x y := by
  refine (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_
  linarith [(abelian_heights_mem_of_submodule_lem h x).2 y hy, sq_nonneg (dist (proj K x) y)]

omit [CoreArithmeticNs176 X] in
theorem abs_le_lem_1198 {x y : X} (h : dist x y ^ 2 ≤ 0) : x = y :=
  eq_of_dist_eq_zero (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg _)))

theorem convex_measure_eq_lem_334 {K : Set X} (h : ConvexMeasureNs650 K) {x p : X} (hp : p ∈ K) (hd : dist x p ≤ dist x (proj K x)) :
    p = proj K x := by
  refine (abs_le_lem_1198 ?_).symm
  linarith [(abelian_heights_mem_of_submodule_lem h x).2 p hp, pow_le_pow_left₀ dist_nonneg hd 2]

theorem convex_measure_mem_lem_500 {K : Set X} (h : ConvexMeasureNs650 K) {x : X} (hx : x ∈ K) : proj K x = x :=
  (convex_measure_eq_lem_334 h hx (by rw [dist_self]; exact dist_nonneg)).symm

theorem convex_measure_eq_lem_2110 {K K' : Set X} (h : ConvexMeasureNs650 K) (h' : ConvexMeasureNs650 K') (hs : K ⊆ K') {x : X}
    (hx : proj K' x ∈ K) : proj K x = proj K' x :=
  (convex_measure_eq_lem_334 h hx (convex_measure_le_lem_2912 h' x (hs (abelian_heights_mem_of_submodule_lem_2 h x)))).symm

theorem core_arithmetic_prop_lem_3778 {Y : Type*} [MetricSpace Y] [CoreArithmeticNs176 Y] {f : X → Y} (hf : Isometry f) {K : Set X}
    (h : ConvexMeasureNs650 K) : ConvexMeasureNs650 (f '' K) := by
  refine ⟨hf.isClosedEmbedding.isClosedMap K h.closed, ?_, h.ne.image f⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ t ht
  exact ⟨polynomial_rings_eq_lem_2166 x y t, h.convex x hx y hy t ht, convex_measure_eq_lem_2566 hf x y ht⟩

theorem convex_measure_eq_lem_1548 {Y : Type*} [MetricSpace Y] [CoreArithmeticNs176 Y] {f : X → Y} (hf : Isometry f) {K : Set X}
    (h : ConvexMeasureNs650 K) (x : X) : f (proj K x) = proj (f '' K) (f x) := by
  have h' := core_arithmetic_prop_lem_3778 hf h
  refine convex_measure_eq_lem_334 h' ⟨_, abelian_heights_mem_of_submodule_lem_2 h x, rfl⟩ ?_
  obtain ⟨y, hy, hy'⟩ := abelian_heights_mem_of_submodule_lem_2 h' (f x)
  rw [← hy', hf.dist_eq, hf.dist_eq]
  exact convex_measure_le_lem_2912 h x hy

theorem core_arithmetic_le_lem_6000 {d r : ℝ} (hr : 0 ≤ r) (h : 2 * d ^ 2 ≤ 2 * d * r) : d ≤ r := by
  by_contra hlt
  have hlt := not_le.1 hlt
  nlinarith

theorem convex_measure_exists_lem_332 {K : Set X} (h : ConvexMeasureNs650 K) : LipschitzWith 1 (proj K) := by
  refine LipschitzWith.mk_one fun x y => core_arithmetic_le_lem_6000 dist_nonneg ?_
  have h₁ := (abelian_heights_mem_of_submodule_lem h x).2 _ (abelian_heights_mem_of_submodule_lem_2 h y)
  have h₂ := (abelian_heights_mem_of_submodule_lem h y).2 _ (abelian_heights_mem_of_submodule_lem_2 h x)
  have h₃ := convexMeasureDef_116 x y (proj K x) (proj K y)
  rw [dist_comm (proj K y) (proj K x)] at h₂
  linarith

section Limits
variable {ι : Type*} [SemilatticeSup ι] [Nonempty ι]

theorem tendsto_exists_of_abs_lem_4 {p : ι → X} {a : ι → ℝ} {l : ℝ} (ha : Tendsto a atTop (𝓝 l))
    (h : ∀ N n, N ≤ n → dist (p n) (p N) ^ 2 ≤ |a n - a N|) : ∃ q, Tendsto p atTop (𝓝 q) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 ha.cauchySeq (ε ^ 2) (by positivity)
  refine ⟨N, fun n hn => (pow_lt_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1 ?_⟩
  exact (h N n hn).trans_lt (by simpa [Real.dist_eq] using hN n hn)

theorem tendsto_exists_lem_12 {K : ι → Set X} (h : ∀ n, ConvexMeasureNs650 (K n)) (hK : Antitone K) {x : X} {r : ℝ}
    (hr : ∀ n, dist x (proj (K n) x) ≤ r) :
    ∃ q ∈ ⋂ n, K n, dist x q ≤ r ∧ Tendsto (fun n => proj (K n) x) atTop (𝓝 q) := by
  have hspec : ∀ N n, N ≤ n → dist x (proj (K N) x) ^ 2 + dist (proj (K N) x) (proj (K n) x) ^ 2 ≤
      dist x (proj (K n) x) ^ 2 := fun N n hn => (abelian_heights_mem_of_submodule_lem (h N) x).2 _ (hK hn (abelian_heights_mem_of_submodule_lem_2 (h n) x))
  have hmono : Monotone fun n => dist x (proj (K n) x) ^ 2 := fun N n hn =>
    le_trans (le_add_of_nonneg_right (sq_nonneg _)) (hspec N n hn)
  have hbdd : BddAbove (Set.range fun n => dist x (proj (K n) x) ^ 2) :=
    ⟨r ^ 2, by rintro _ ⟨n, rfl⟩; exact pow_le_pow_left₀ dist_nonneg (hr n) 2⟩
  obtain ⟨q, hq⟩ := tendsto_exists_of_abs_lem_4 (p := fun n => proj (K n) x) (tendsto_atTop_ciSup hmono hbdd)
    fun N n hn => le_trans (by rw [dist_comm]; linarith [hspec N n hn]) (le_abs_self _)
  refine ⟨q, Set.mem_iInter.2 fun N => ?_, le_of_tendsto' (tendsto_const_nhds.dist hq) hr, hq⟩
  exact (h N).closed.mem_of_tendsto hq (eventually_atTop.2 ⟨N, fun n hn => hK hn (abelian_heights_mem_of_submodule_lem_2 (h n) x)⟩)

theorem tendsto_eq_lem_24 {K : ι → Set X} (h : ∀ n, ConvexMeasureNs650 (K n)) (hK : Antitone K)
    (ne : (⋂ n, K n).Nonempty) (x : X) :
    Tendsto (fun n => proj (K n) x) atTop (𝓝 (proj (⋂ n, K n) x)) := by
  have hc := ConvexMeasureNs650.convex_measure_eq_lem_38 h ne
  obtain ⟨q, hq, hd, ht⟩ := tendsto_exists_lem_12 h hK (x := x) (r := dist x (proj (⋂ n, K n) x))
    fun n => convex_measure_le_lem_2912 (h n) x (Set.mem_iInter.1 (abelian_heights_mem_of_submodule_lem_2 hc x) n)
  rwa [← convex_measure_eq_lem_334 hc hq hd]

theorem core_arithmetic_prop_of_mono_lem {K : ι → Set X} (h : ∀ n, ConvexMeasureNs650 (K n)) (hK : Monotone K) :
    ConvexMeasureNs650 (closure (⋃ n, K n)) := by
  refine ⟨isClosed_closure, ConvexMeasureNs668.convex_measure_eq_lem_122 fun y hy z hz t ht => ?_, Set.Nonempty.closure ?_⟩
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hy
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hz
    exact Set.mem_iUnion.2 ⟨n ⊔ k, (h _).convex y (hK le_sup_left hn) z (hK le_sup_right hk) t ht⟩
  · obtain ⟨n⟩ := ‹Nonempty ι›
    exact (h n).ne.mono (Set.subset_iUnion K n)

theorem tendsto_eq_of_mono_lem {K : ι → Set X} (h : ∀ n, ConvexMeasureNs650 (K n)) (hK : Monotone K) (x : X) :
    Tendsto (fun n => proj (K n) x) atTop (𝓝 (proj (closure (⋃ n, K n)) x)) := by
  have hc := core_arithmetic_prop_of_mono_lem h hK
  have hspec : ∀ N n, N ≤ n → dist x (proj (K n) x) ^ 2 + dist (proj (K n) x) (proj (K N) x) ^ 2 ≤
      dist x (proj (K N) x) ^ 2 := fun N n hn => (abelian_heights_mem_of_submodule_lem (h n) x).2 _ (hK hn (abelian_heights_mem_of_submodule_lem_2 (h N) x))
  have hanti : Antitone fun n => dist x (proj (K n) x) ^ 2 := fun N n hn =>
    le_trans (le_add_of_nonneg_right (sq_nonneg _)) (hspec N n hn)
  have hbdd : BddBelow (Set.range fun n => dist x (proj (K n) x) ^ 2) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact sq_nonneg _⟩
  obtain ⟨q, hq⟩ := tendsto_exists_of_abs_lem_4 (p := fun n => proj (K n) x) (tendsto_atTop_ciInf hanti hbdd)
    fun N n hn => le_trans (by linarith [hspec N n hn]) (neg_le_abs _)
  have h_step_hyp_29984 : q ∈ closure (⋃ n, K n) :=
    mem_closure_of_tendsto hq (.of_forall fun n => Set.mem_iUnion.2 ⟨n, abelian_heights_mem_of_submodule_lem_2 (h n) x⟩)
  have h_step_hyp_47996 : (⋃ n, K n) ⊆ {y | dist x q ≤ dist x y} := fun y hy => by
    obtain ⟨N, hN⟩ := Set.mem_iUnion.1 hy
    exact le_of_tendsto (tendsto_const_nhds.dist hq)
      (eventually_atTop.2 ⟨N, fun n hn => convex_measure_le_lem_2912 (h n) x (hK hn hN)⟩)
  have polynomial_rings_eq_lem_148 : IsClosed {y | dist x q ≤ dist x y} := isClosed_le continuous_const (by fun_prop)
  rwa [← convex_measure_eq_lem_334 hc h_step_hyp_29984 (closure_minimal h_step_hyp_47996 polynomial_rings_eq_lem_148 (abelian_heights_mem_of_submodule_lem_2 hc x))]

end Limits

end PlacedTensorLiouville.CoreArithmeticNs176.CoreArithmeticNs2004
