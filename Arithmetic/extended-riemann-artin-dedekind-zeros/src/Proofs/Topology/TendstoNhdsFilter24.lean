module

public import Proofs.Measure.MeasureInnerProdTendstoLe2

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs355.AuxNs3420
variable {X : Type*} [MetricSpace X] [AuxNs355 X]

def AuxNs2659 (f : X → ℝ) : Prop := ∀ x y, ∀ t ∈ Set.Icc (0:ℝ) 1,
  f (aux_sym_3431 x y t) ≤ (1 - t) * f x + t * f y - t * (1 - t) * dist x y ^ 2

theorem AuxNs2659.dist_le_lem_4 {K : Set X} (hK : AuxNs2188 K) {f : X → ℝ} (hf : AuxNs2659 f) {p : X}
    (hp : p ∈ K) (aux_sym_2099 : ∀ y ∈ K, f p ≤ f y) {y : X} (hy : y ∈ K) :
    f p + dist p y ^ 2 ≤ f y := by
  have hc : Tendsto (fun t : ℝ => f p + (1 - t) * dist p y ^ 2) (𝓝[>] 0) (𝓝 (f p + dist p y ^ 2)) :=
    by simpa using ((by fun_prop : Continuous fun t : ℝ => f p + (1 - t) * dist p y ^ 2).tendsto
      0).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hc ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  have hI := Set.Ioc_subset_Icc_self ht
  nlinarith [aux_sym_2099 _ (hK p hp y hy t hI), hf p y t hI, ht.1]

theorem AuxNs2659.aux_le_lem_87 {K : Set X} (hK : AuxNs2188 K) {f : X → ℝ} (hf : AuxNs2659 f) {m ε : ℝ}
    (hε : 0 ≤ ε) (hm : ∀ y ∈ K, m ≤ f y) {y z : X} (hy : y ∈ K) (hz : z ∈ K)
    (hfy : f y ≤ m + ε ^ 2) (hfz : f z ≤ m + ε ^ 2) : dist y z ≤ 2 * ε := by
  have h12 : (1 / 2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num
  nlinarith [hm _ (hK y hy z hz _ h12), hf y z _ h12, dist_nonneg (x := y) (y := z)]

theorem AuxNs2659.aux_le_lem_2317 {K : Set X} (hK : AuxNs2133 K) {f : X → ℝ} (hf : AuxNs2659 f)
    (hl : ∀ c, IsClosed {y | f y ≤ c}) (h0 : ∀ y, 0 ≤ f y) : ∃ p ∈ K, ∀ y ∈ K, f p ≤ f y := by
  set m := sInf (f '' K)
  have hbdd : BddBelow (f '' K) := ⟨0, by rintro _ ⟨y, -, rfl⟩; exact h0 y⟩
  have aux_sym_8976 : ∀ y ∈ K, m ≤ f y := fun y hy => csInf_le hbdd (Set.mem_image_of_mem f hy)
  obtain ⟨u, hanti, hlim, hmem⟩ := exists_seq_tendsto_sInf (hK.ne.image f) hbdd
  choose y h_step_15471 hyf using hmem
  have hs : ∀ N, m + √(u N - m) ^ 2 = u N := fun N => by
    rw [Real.sq_sqrt (by rw [← hyf]; linarith [aux_sym_8976 _ (h_step_15471 N)])]; ring
  have h_step_38345 : CauchySeq y := by
    refine cauchySeq_of_le_tendsto_0 (fun N => 2 * √(u N - m)) (fun a b N ha hb => ?_) ?_
    · exact hf.aux_le_lem_87 hK.convex (Real.sqrt_nonneg _) aux_sym_8976 (h_step_15471 a) (h_step_15471 b)
        (by rw [hs, hyf]; exact hanti ha) (by rw [hs, hyf]; exact hanti hb)
    · simpa [m] using ((hlim.sub_const m).sqrt).const_mul 2
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete h_step_38345
  have hpf : ∀ N, f p ≤ u N := fun N => (hl _).mem_of_tendsto hp
    (eventually_atTop.2 ⟨N, fun k hk => (hyf k).le.trans (hanti hk)⟩)
  exact ⟨p, hK.closed.mem_of_tendsto hp (.of_forall h_step_15471),
    fun z hz => (ge_of_tendsto' hlim hpf).trans (aux_sym_8976 z hz)⟩

theorem AuxNs2659.aux_lem_249 {K : Set X} (hK : AuxNs2133 K) {f : X → ℝ} (hf : AuxNs2659 f)
    (hl : ∀ c, IsClosed {y | f y ≤ c}) (h0 : ∀ y, 0 ≤ f y) :
    ∃ p ∈ K, ∀ y ∈ K, f p + dist p y ^ 2 ≤ f y := by
  obtain ⟨p, hp, aux_sym_2099⟩ := hf.aux_le_lem_2317 hK hl h0
  exact ⟨p, hp, fun y hy => hf.dist_le_lem_4 hK.convex hp aux_sym_2099 hy⟩

theorem aux_lem_20990 (K : Set X) (x : X) : ∃ p : X, AuxNs2133 K →
    p ∈ K ∧ ∀ y ∈ K, dist x p ^ 2 + dist p y ^ 2 ≤ dist x y ^ 2 := by
  by_cases hK : AuxNs2133 K
  · obtain ⟨p, hp, h⟩ := AuxNs2659.aux_lem_249 hK (f := fun z => dist x z ^ 2)
      (fun y z t ht => dist_le_lem_306 y z x ht) (fun c => isClosed_le (by fun_prop) continuous_const)
      fun _ => by positivity
    exact ⟨p, fun _ => ⟨hp, h⟩⟩
  · exact ⟨x, fun h => absurd h hK⟩

theorem dist_sum_mem_of_finset_lem {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h0 : ∀ i ∈ s, 0 ≤ w i)
    (h1 : ∑ i ∈ s, w i = 1) : AuxNs2659 fun z => ∑ i ∈ s, w i * dist z (x i) ^ 2 := by
  intro y z t ht
  calc ∑ i ∈ s, w i * dist (aux_sym_3431 y z t) (x i) ^ 2
      ≤ ∑ i ∈ s, w i * ((1 - t) * dist y (x i) ^ 2 + t * dist z (x i) ^ 2
        - t * (1 - t) * dist y z ^ 2) := Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (by simpa only [dist_comm (x i)] using dist_le_lem_306 y z (x i) ht)
            (h0 i hi)
    _ = _ := by
      simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        mul_left_comm (w _), ← Finset.mul_sum, ← Finset.sum_mul, h1, one_mul]

theorem sum_le_lem_161 {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) [Nonempty X] : ∃ b : X,
    (∀ i ∈ s, 0 ≤ w i) → ∑ i ∈ s, w i = 1 → ∀ z,
      dist z b ^ 2 + ∑ i ∈ s, w i * dist b (x i) ^ 2 ≤ ∑ i ∈ s, w i * dist z (x i) ^ 2 := by
  by_cases hw : (∀ i ∈ s, 0 ≤ w i) ∧ ∑ i ∈ s, w i = 1
  · obtain ⟨b, -, hb⟩ := (dist_sum_mem_of_finset_lem s w x hw.1 hw.2).aux_lem_249 AuxNs2133.aux_decl
      (fun c => isClosed_le (by fun_prop) continuous_const)
      fun y => Finset.sum_nonneg fun i hi => mul_nonneg (hw.1 i hi) (by positivity)
    refine ⟨b, fun _ _ z => ?_⟩
    have h := hb z trivial
    simp only [dist_comm b z] at h
    linarith
  · exact ⟨Classical.arbitrary X, fun h1 h2 => absurd ⟨h1, h2⟩ hw⟩

end aux_sym_4249.AuxNs355.AuxNs3420
