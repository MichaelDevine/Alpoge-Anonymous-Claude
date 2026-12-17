module

public import Proofs.Measure.MeasureFilterDistLe28

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs355.AuxNs3420
variable {X : Type*} [MetricSpace X] [AuxNs355 X]

theorem aux_lem_5750 {K : Set X} (h : AuxNs2133 K) (x : X) :
    proj K x ∈ K ∧ ∀ y ∈ K, dist x (proj K x) ^ 2 + dist (proj K x) y ^ 2 ≤ dist x y ^ 2 :=
  (aux_lem_20990 K x).choose_spec h

theorem aux_sym_5184 {K : Set X} (h : AuxNs2133 K) (x : X) : proj K x ∈ K := (aux_lem_5750 h x).1

theorem dist_le_lem_261 {K : Set X} (h : AuxNs2133 K) (x : X) {y : X} (hy : y ∈ K) :
    dist x (proj K x) ≤ dist x y := by
  have := (aux_lem_5750 h x).2 y hy
  exact (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1
    (by nlinarith [sq_nonneg (dist (proj K x) y)])

omit [AuxNs355 X] in
theorem eq_of_dist_lem_7 {x y : X} (h : dist x y ^ 2 ≤ 0) : x = y :=
  dist_le_zero.1 (by nlinarith [dist_nonneg (x := x) (y := y)])

theorem eq_of_dist_lem {K : Set X} (h : AuxNs2133 K) {x p : X} (hp : p ∈ K)
    (hd : dist x p ≤ dist x (proj K x)) :
    p = proj K x := by
  have h1 := (aux_lem_5750 h x).2 p hp
  have h2 := pow_le_pow_left₀ dist_nonneg hd 2
  exact (eq_of_dist_lem_7 (by linarith)).symm

theorem aux_eq_lem_16652 {K : Set X} (h : AuxNs2133 K) {x : X} (hx : x ∈ K) : proj K x = x :=
  (eq_of_dist_lem h hx (by rw [dist_self]; exact dist_nonneg)).symm

theorem aux_eq_lem_4651 {K K' : Set X} (h : AuxNs2133 K) (h' : AuxNs2133 K') (hs : K ⊆ K') {x : X}
    (hx : proj K' x ∈ K) : proj K x = proj K' x :=
  (eq_of_dist_lem h hx (dist_le_lem_261 h' x (hs (aux_sym_5184 h x)))).symm

theorem aux_lem_32092 {Y : Type*} [MetricSpace Y] [AuxNs355 Y] {f : X → Y} (hf : Isometry f)
    {K : Set X} (h : AuxNs2133 K) : AuxNs2133 (f '' K) := by
  refine ⟨hf.isClosedEmbedding.isClosedMap K h.closed, ?_, h.ne.image f⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ t ht
  rw [← aux_eq_lem_5521 hf a b ht]
  exact ⟨_, h.convex a ha b hb t ht, rfl⟩

theorem aux_eq_lem_3332 {Y : Type*} [MetricSpace Y] [AuxNs355 Y] {f : X → Y} (hf : Isometry f)
    {K : Set X} (h : AuxNs2133 K) (x : X) : f (proj K x) = proj (f '' K) (f x) := by
  obtain ⟨z, hz, hfz⟩ := aux_sym_5184 (aux_lem_32092 hf h) (f x)
  refine eq_of_dist_lem (aux_lem_32092 hf h) (Set.mem_image_of_mem f (aux_sym_5184 h x)) ?_
  rw [← hfz, hf.dist_eq, hf.dist_eq]
  exact dist_le_lem_261 h x hz

theorem aux_le_lem_9469 {d r : ℝ} (hr : 0 ≤ r) (h : 2 * d ^ 2 ≤ 2 * d * r) : d ≤ r := by
  nlinarith

theorem aux_lem_19695 {K : Set X} (h : AuxNs2133 K) : LipschitzWith 1 (proj K) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have h1 := (aux_lem_5750 h x).2 _ (aux_sym_5184 h y)
  have h2 := (aux_lem_5750 h y).2 _ (aux_sym_5184 h x)
  have h3 := aux_sym_1413 x y (proj K x) (proj K y)
  rw [dist_comm (proj K y) (proj K x)] at h2
  rw [NNReal.coe_one, one_mul]
  exact aux_le_lem_9469 dist_nonneg (by linarith)

section Limits
variable {ι : Type*} [SemilatticeSup ι] [Nonempty ι]

theorem tendsto_nhds_exists_of_dist_lem {p : ι → X} {a : ι → ℝ} {l : ℝ} (ha : Tendsto a atTop (𝓝 l))
    (h : ∀ N n, N ≤ n → dist (p n) (p N) ^ 2 ≤ |a n - a N|) :
    ∃ q, Tendsto p atTop (𝓝 q) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 ha.cauchySeq (ε ^ 2) (by positivity)
  refine ⟨N, fun n hn => lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
  calc dist (p n) (p N) ^ 2 ≤ |a n - a N| := h N n hn
    _ < ε ^ 2 := by simpa [Real.dist_eq] using hN n hn

theorem tendsto_nhds_le_lem_2 {K : ι → Set X} (h : ∀ n, AuxNs2133 (K n)) (hK : Antitone K)
    {x : X} {r : ℝ} (hr : ∀ n, dist x (proj (K n) x) ≤ r) :
    ∃ q ∈ ⋂ n, K n, dist x q ≤ r ∧ Tendsto (fun n => proj (K n) x) atTop (𝓝 q) := by
  have hmem : ∀ N n, N ≤ n → proj (K n) x ∈ K N := fun N n hn => hK hn (aux_sym_5184 (h n) x)
  have hmono : Monotone fun n => dist x (proj (K n) x) ^ 2 := fun N n hn =>
    pow_le_pow_left₀ dist_nonneg (dist_le_lem_261 (h N) x (hmem N n hn)) 2
  have hbdd : BddAbove (Set.range fun n => dist x (proj (K n) x) ^ 2) :=
    ⟨r ^ 2, by rintro _ ⟨n, rfl⟩; exact pow_le_pow_left₀ dist_nonneg (hr n) 2⟩
  obtain ⟨q, hq⟩ := tendsto_nhds_exists_of_dist_lem (tendsto_atTop_ciSup hmono hbdd) fun N n hn => by
    have := (aux_lem_5750 (h N) x).2 _ (hmem N n hn)
    show dist (proj (K n) x) (proj (K N) x) ^ 2 ≤
      |dist x (proj (K n) x) ^ 2 - dist x (proj (K N) x) ^ 2|
    rw [dist_comm (proj (K n) x)]
    exact le_trans (by linarith) (le_abs_self _)
  refine ⟨q, Set.mem_iInter.2 fun N => (h N).closed.mem_of_tendsto hq
    (eventually_atTop.2 ⟨N, fun n hn => hmem N n hn⟩), ?_, hq⟩
  exact le_of_tendsto (tendsto_const_nhds.dist hq) (Eventually.of_forall hr)

theorem tendsto_nhds_lem_21 {K : ι → Set X} (h : ∀ n, AuxNs2133 (K n)) (hK : Antitone K)
    (ne : (⋂ n, K n).Nonempty) (x : X) :
    Tendsto (fun n => proj (K n) x) atTop (𝓝 (proj (⋂ n, K n) x)) := by
  have hc := AuxNs2133.i_inter_lem h ne
  obtain ⟨q, hq, hd, hlim⟩ := tendsto_nhds_le_lem_2 h hK (x := x)
    fun n => dist_le_lem_261 (h n) x (Set.mem_iInter.1 (aux_sym_5184 hc x) n)
  rwa [← eq_of_dist_lem hc hq hd]

theorem i_union_lem_3 {K : ι → Set X} (h : ∀ n, AuxNs2133 (K n)) (hK : Monotone K) :
    AuxNs2133 (closure (⋃ n, K n)) := by
  refine ⟨isClosed_closure, AuxNs2188.aux_sym_354 ?_, ?_⟩
  · rintro a ha b hb t ht
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 ha
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hb
    exact Set.mem_iUnion.2
      ⟨i ⊔ j, (h _).convex a (hK le_sup_left hi) b (hK le_sup_right hj) t ht⟩
  · obtain ⟨i⟩ := ‹Nonempty ι›
    exact ((h i).ne.mono (Set.subset_iUnion K i)).mono subset_closure

theorem tendsto_nhds_lem_84 {K : ι → Set X} (h : ∀ n, AuxNs2133 (K n)) (hK : Monotone K) (x : X) :
    Tendsto (fun n => proj (K n) x) atTop (𝓝 (proj (closure (⋃ n, K n)) x)) := by
  have hc := i_union_lem_3 h hK
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hU : IsOpen {z : X | dist x z ^ 2 <
      dist x (proj (closure (⋃ n, K n)) x) ^ 2 + ε ^ 2} :=
    isOpen_lt ((continuous_const.dist continuous_id).pow 2) continuous_const
  obtain ⟨z, h_step_25586, hz⟩ := mem_closure_iff.1 (aux_sym_5184 hc x) _ hU
    (lt_add_of_pos_right _ (pow_pos hε 2))
  obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hz
  refine ⟨m, fun n hn => ?_⟩
  have h1 := pow_le_pow_left₀ dist_nonneg (dist_le_lem_261 (h n) x (hK hn hm)) 2
  have h2 := (aux_lem_5750 hc x).2 _ (subset_closure (Set.mem_iUnion.2 ⟨n, aux_sym_5184 (h n) x⟩))
  have h3 : dist x z ^ 2 < dist x (proj (closure (⋃ n, K n)) x) ^ 2 + ε ^ 2 := h_step_25586
  rw [dist_comm]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (by linarith)

end Limits

end aux_sym_4249.AuxNs355.AuxNs3420
