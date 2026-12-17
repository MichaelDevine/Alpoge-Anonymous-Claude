module

public import Proofs.Measure.MeasureFilterDistLe9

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

theorem dist_le_lem_261 {K : Set X} (h : AuxNs2133 K) (x : X) {y : X} (hy : y ∈ K) : dist x (proj K x) ≤ dist x y := by
  refine (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_
  linarith [(aux_lem_5750 h x).2 y hy, sq_nonneg (dist (proj K x) y)]

omit [AuxNs355 X] in
theorem eq_of_dist_lem_7 {x y : X} (h : dist x y ^ 2 ≤ 0) : x = y :=
  eq_of_dist_eq_zero (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg _)))

theorem eq_of_dist_lem {K : Set X} (h : AuxNs2133 K) {x p : X} (hp : p ∈ K) (hd : dist x p ≤ dist x (proj K x)) :
    p = proj K x := by
  refine (eq_of_dist_lem_7 ?_).symm
  linarith [(aux_lem_5750 h x).2 p hp, pow_le_pow_left₀ dist_nonneg hd 2]

theorem aux_eq_lem_16652 {K : Set X} (h : AuxNs2133 K) {x : X} (hx : x ∈ K) : proj K x = x :=
  (eq_of_dist_lem h hx (by rw [dist_self]; exact dist_nonneg)).symm

theorem aux_eq_lem_4651 {K K' : Set X} (h : AuxNs2133 K) (h' : AuxNs2133 K') (hs : K ⊆ K') {x : X}
    (hx : proj K' x ∈ K) : proj K x = proj K' x :=
  (eq_of_dist_lem h hx (dist_le_lem_261 h' x (hs (aux_sym_5184 h x)))).symm

theorem aux_lem_32092 {Y : Type*} [MetricSpace Y] [AuxNs355 Y] {f : X → Y} (hf : Isometry f) {K : Set X}
    (h : AuxNs2133 K) : AuxNs2133 (f '' K) := by
  refine ⟨hf.isClosedEmbedding.isClosedMap K h.closed, ?_, h.ne.image f⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ t ht
  exact ⟨aux_sym_3431 x y t, h.convex x hx y hy t ht, aux_eq_lem_5521 hf x y ht⟩

theorem aux_eq_lem_3332 {Y : Type*} [MetricSpace Y] [AuxNs355 Y] {f : X → Y} (hf : Isometry f) {K : Set X}
    (h : AuxNs2133 K) (x : X) : f (proj K x) = proj (f '' K) (f x) := by
  have h' := aux_lem_32092 hf h
  refine eq_of_dist_lem h' ⟨_, aux_sym_5184 h x, rfl⟩ ?_
  obtain ⟨y, hy, hy'⟩ := aux_sym_5184 h' (f x)
  rw [← hy', hf.dist_eq, hf.dist_eq]
  exact dist_le_lem_261 h x hy

theorem aux_le_lem_9469 {d r : ℝ} (hr : 0 ≤ r) (h : 2 * d ^ 2 ≤ 2 * d * r) : d ≤ r := by
  by_contra hlt
  have hlt := not_le.1 hlt
  nlinarith

theorem aux_lem_19695 {K : Set X} (h : AuxNs2133 K) : LipschitzWith 1 (proj K) := by
  refine LipschitzWith.mk_one fun x y => aux_le_lem_9469 dist_nonneg ?_
  have h₁ := (aux_lem_5750 h x).2 _ (aux_sym_5184 h y)
  have h₂ := (aux_lem_5750 h y).2 _ (aux_sym_5184 h x)
  have h₃ := aux_sym_1413 x y (proj K x) (proj K y)
  rw [dist_comm (proj K y) (proj K x)] at h₂
  linarith

section Limits
variable {ι : Type*} [SemilatticeSup ι] [Nonempty ι]

theorem tendsto_nhds_exists_of_dist_lem {p : ι → X} {a : ι → ℝ} {l : ℝ} (ha : Tendsto a atTop (𝓝 l))
    (h : ∀ N n, N ≤ n → dist (p n) (p N) ^ 2 ≤ |a n - a N|) : ∃ q, Tendsto p atTop (𝓝 q) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 ha.cauchySeq (ε ^ 2) (by positivity)
  refine ⟨N, fun n hn => (pow_lt_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1 ?_⟩
  exact (h N n hn).trans_lt (by simpa [Real.dist_eq] using hN n hn)

theorem tendsto_nhds_le_lem_2 {K : ι → Set X} (h : ∀ n, AuxNs2133 (K n)) (hK : Antitone K) {x : X} {r : ℝ}
    (hr : ∀ n, dist x (proj (K n) x) ≤ r) :
    ∃ q ∈ ⋂ n, K n, dist x q ≤ r ∧ Tendsto (fun n => proj (K n) x) atTop (𝓝 q) := by
  have hspec : ∀ N n, N ≤ n → dist x (proj (K N) x) ^ 2 + dist (proj (K N) x) (proj (K n) x) ^ 2 ≤
      dist x (proj (K n) x) ^ 2 := fun N n hn => (aux_lem_5750 (h N) x).2 _ (hK hn (aux_sym_5184 (h n) x))
  have hmono : Monotone fun n => dist x (proj (K n) x) ^ 2 := fun N n hn =>
    le_trans (le_add_of_nonneg_right (sq_nonneg _)) (hspec N n hn)
  have hbdd : BddAbove (Set.range fun n => dist x (proj (K n) x) ^ 2) :=
    ⟨r ^ 2, by rintro _ ⟨n, rfl⟩; exact pow_le_pow_left₀ dist_nonneg (hr n) 2⟩
  obtain ⟨q, hq⟩ := tendsto_nhds_exists_of_dist_lem (p := fun n => proj (K n) x) (tendsto_atTop_ciSup hmono hbdd)
    fun N n hn => le_trans (by rw [dist_comm]; linarith [hspec N n hn]) (le_abs_self _)
  refine ⟨q, Set.mem_iInter.2 fun N => ?_, le_of_tendsto' (tendsto_const_nhds.dist hq) hr, hq⟩
  exact (h N).closed.mem_of_tendsto hq (eventually_atTop.2 ⟨N, fun n hn => hK hn (aux_sym_5184 (h n) x)⟩)

theorem tendsto_nhds_lem_21 {K : ι → Set X} (h : ∀ n, AuxNs2133 (K n)) (hK : Antitone K)
    (ne : (⋂ n, K n).Nonempty) (x : X) :
    Tendsto (fun n => proj (K n) x) atTop (𝓝 (proj (⋂ n, K n) x)) := by
  have hc := AuxNs2133.i_inter_lem h ne
  obtain ⟨q, hq, hd, ht⟩ := tendsto_nhds_le_lem_2 h hK (x := x) (r := dist x (proj (⋂ n, K n) x))
    fun n => dist_le_lem_261 (h n) x (Set.mem_iInter.1 (aux_sym_5184 hc x) n)
  rwa [← eq_of_dist_lem hc hq hd]

theorem i_union_lem_3 {K : ι → Set X} (h : ∀ n, AuxNs2133 (K n)) (hK : Monotone K) :
    AuxNs2133 (closure (⋃ n, K n)) := by
  refine ⟨isClosed_closure, AuxNs2188.aux_sym_354 fun y hy z hz t ht => ?_, Set.Nonempty.closure ?_⟩
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hy
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hz
    exact Set.mem_iUnion.2 ⟨n ⊔ k, (h _).convex y (hK le_sup_left hn) z (hK le_sup_right hk) t ht⟩
  · obtain ⟨n⟩ := ‹Nonempty ι›
    exact (h n).ne.mono (Set.subset_iUnion K n)

theorem tendsto_nhds_lem_84 {K : ι → Set X} (h : ∀ n, AuxNs2133 (K n)) (hK : Monotone K) (x : X) :
    Tendsto (fun n => proj (K n) x) atTop (𝓝 (proj (closure (⋃ n, K n)) x)) := by
  have hc := i_union_lem_3 h hK
  have hspec : ∀ N n, N ≤ n → dist x (proj (K n) x) ^ 2 + dist (proj (K n) x) (proj (K N) x) ^ 2 ≤
      dist x (proj (K N) x) ^ 2 := fun N n hn => (aux_lem_5750 (h n) x).2 _ (hK hn (aux_sym_5184 (h N) x))
  have hanti : Antitone fun n => dist x (proj (K n) x) ^ 2 := fun N n hn =>
    le_trans (le_add_of_nonneg_right (sq_nonneg _)) (hspec N n hn)
  have hbdd : BddBelow (Set.range fun n => dist x (proj (K n) x) ^ 2) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact sq_nonneg _⟩
  obtain ⟨q, hq⟩ := tendsto_nhds_exists_of_dist_lem (p := fun n => proj (K n) x) (tendsto_atTop_ciInf hanti hbdd)
    fun N n hn => le_trans (by linarith [hspec N n hn]) (neg_le_abs _)
  have h_step_26473 : q ∈ closure (⋃ n, K n) :=
    mem_closure_of_tendsto hq (.of_forall fun n => Set.mem_iUnion.2 ⟨n, aux_sym_5184 (h n) x⟩)
  have h_step_42453 : (⋃ n, K n) ⊆ {y | dist x q ≤ dist x y} := fun y hy => by
    obtain ⟨N, hN⟩ := Set.mem_iUnion.1 hy
    exact le_of_tendsto (tendsto_const_nhds.dist hq)
      (eventually_atTop.2 ⟨N, fun n hn => dist_le_lem_261 (h n) x (hK hn hN)⟩)
  have aux_sym_446 : IsClosed {y | dist x q ≤ dist x y} := isClosed_le continuous_const (by fun_prop)
  rwa [← eq_of_dist_lem hc h_step_26473 (closure_minimal h_step_42453 aux_sym_446 (aux_sym_5184 hc x))]

end Limits

end aux_sym_4249.AuxNs355.AuxNs3420
