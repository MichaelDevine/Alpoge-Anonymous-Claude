module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart36

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.CoreArithmeticNs176.CoreArithmeticNs2004
variable {X : Type*} [MetricSpace X] [CoreArithmeticNs176 X]

def CoreArithmeticNs1538 (f : X → ℝ) : Prop := ∀ x y, ∀ t ∈ Set.Icc (0:ℝ) 1,
  f (polynomial_rings_eq_lem_2166 x y t) ≤ (1 - t) * f x + t * f y - t * (1 - t) * dist x y ^ 2

theorem CoreArithmeticNs1538.core_arithmetic_le_lem_118 {K : Set X} (hK : ConvexMeasureNs668 K) {f : X → ℝ} (hf : CoreArithmeticNs1538 f) {p : X}
    (hp : p ∈ K) (artin_galois_exists_of_submodule_matrix_lem : ∀ y ∈ K, f p ≤ f y) {y : X} (hy : y ∈ K) :
    f p + dist p y ^ 2 ≤ f y := by
  have hc : Tendsto (fun t : ℝ => f p + (1 - t) * dist p y ^ 2) (𝓝[>] 0) (𝓝 (f p + dist p y ^ 2)) :=
    by simpa using ((by fun_prop : Continuous fun t : ℝ => f p + (1 - t) * dist p y ^ 2).tendsto
      0).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hc ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  have hI := Set.Ioc_subset_Icc_self ht
  nlinarith [artin_galois_exists_of_submodule_matrix_lem _ (hK p hp y hy t hI), hf p y t hI, ht.1]

theorem CoreArithmeticNs1538.integral_le_lem {K : Set X} (hK : ConvexMeasureNs668 K) {f : X → ℝ} (hf : CoreArithmeticNs1538 f) {m ε : ℝ}
    (hε : 0 ≤ ε) (hm : ∀ y ∈ K, m ≤ f y) {y z : X} (hy : y ∈ K) (hz : z ∈ K)
    (hfy : f y ≤ m + ε ^ 2) (hfz : f z ≤ m + ε ^ 2) : dist y z ≤ 2 * ε := by
  have h12 : (1 / 2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num
  nlinarith [hm _ (hK y hy z hz _ h12), hf y z _ h12, dist_nonneg (x := y) (y := z)]

theorem CoreArithmeticNs1538.core_arithmetic_exists_of_closed_abs_lem_2 {K : Set X} (hK : ConvexMeasureNs650 K) {f : X → ℝ} (hf : CoreArithmeticNs1538 f)
    (hl : ∀ c, IsClosed {y | f y ≤ c}) (h0 : ∀ y, 0 ≤ f y) : ∃ p ∈ K, ∀ y ∈ K, f p ≤ f y := by
  set m := sInf (f '' K)
  have hbdd : BddBelow (f '' K) := ⟨0, by rintro _ ⟨y, -, rfl⟩; exact h0 y⟩
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ y ∈ K, m ≤ f y := fun y hy => csInf_le hbdd (Set.mem_image_of_mem f hy)
  obtain ⟨u, hanti, hlim, hmem⟩ := exists_seq_tendsto_sInf (hK.ne.image f) hbdd
  choose y h_step_hyp_17542 hyf using hmem
  have hs : ∀ N, m + √(u N - m) ^ 2 = u N := fun N => by
    rw [Real.sq_sqrt (by rw [← hyf]; linarith [polynomial_rings_le_of_mvpoly_poly_lem_152 _ (h_step_hyp_17542 N)])]; ring
  have h_step_hyp_43414 : CauchySeq y := by
    refine cauchySeq_of_le_tendsto_0 (fun N => 2 * √(u N - m)) (fun a b N ha hb => ?_) ?_
    · exact hf.integral_le_lem hK.convex (Real.sqrt_nonneg _) polynomial_rings_le_of_mvpoly_poly_lem_152 (h_step_hyp_17542 a) (h_step_hyp_17542 b)
        (by rw [hs, hyf]; exact hanti ha) (by rw [hs, hyf]; exact hanti hb)
    · simpa [m] using ((hlim.sub_const m).sqrt).const_mul 2
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete h_step_hyp_43414
  have hpf : ∀ N, f p ≤ u N := fun N => (hl _).mem_of_tendsto hp
    (eventually_atTop.2 ⟨N, fun k hk => (hyf k).le.trans (hanti hk)⟩)
  exact ⟨p, hK.closed.mem_of_tendsto hp (.of_forall h_step_hyp_17542),
    fun z hz => (ge_of_tendsto' hlim hpf).trans (polynomial_rings_le_of_mvpoly_poly_lem_152 z hz)⟩

theorem CoreArithmeticNs1538.core_arithmetic_exists_of_closed_abs_lem {K : Set X} (hK : ConvexMeasureNs650 K) {f : X → ℝ} (hf : CoreArithmeticNs1538 f)
    (hl : ∀ c, IsClosed {y | f y ≤ c}) (h0 : ∀ y, 0 ≤ f y) :
    ∃ p ∈ K, ∀ y ∈ K, f p + dist p y ^ 2 ≤ f y := by
  obtain ⟨p, hp, artin_galois_exists_of_submodule_matrix_lem⟩ := hf.core_arithmetic_exists_of_closed_abs_lem_2 hK hl h0
  exact ⟨p, hp, fun y hy => hf.core_arithmetic_le_lem_118 hK.convex hp artin_galois_exists_of_submodule_matrix_lem hy⟩

theorem polynomial_rings_prop_of_abs_lem_38 (K : Set X) (x : X) : ∃ p : X, ConvexMeasureNs650 K →
    p ∈ K ∧ ∀ y ∈ K, dist x p ^ 2 + dist p y ^ 2 ≤ dist x y ^ 2 := by
  by_cases hK : ConvexMeasureNs650 K
  · obtain ⟨p, hp, h⟩ := CoreArithmeticNs1538.core_arithmetic_exists_of_closed_abs_lem hK (f := fun z => dist x z ^ 2)
      (fun y z t ht => convex_measure_le_lem_3406 y z x ht) (fun c => isClosed_le (by fun_prop) continuous_const)
      fun _ => by positivity
    exact ⟨p, fun _ => ⟨hp, h⟩⟩
  · exact ⟨x, fun h => absurd h hK⟩

theorem sum_mem_lem_112 {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h0 : ∀ i ∈ s, 0 ≤ w i)
    (h1 : ∑ i ∈ s, w i = 1) : CoreArithmeticNs1538 fun z => ∑ i ∈ s, w i * dist z (x i) ^ 2 := by
  intro y z t ht
  calc ∑ i ∈ s, w i * dist (polynomial_rings_eq_lem_2166 y z t) (x i) ^ 2
      ≤ ∑ i ∈ s, w i * ((1 - t) * dist y (x i) ^ 2 + t * dist z (x i) ^ 2
        - t * (1 - t) * dist y z ^ 2) := Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (by simpa only [dist_comm (x i)] using convex_measure_le_lem_3406 y z (x i) ht)
            (h0 i hi)
    _ = _ := by
      simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        mul_left_comm (w _), ← Finset.mul_sum, ← Finset.sum_mul, h1, one_mul]

theorem sum_le_lem_562 {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) [Nonempty X] : ∃ b : X,
    (∀ i ∈ s, 0 ≤ w i) → ∑ i ∈ s, w i = 1 → ∀ z,
      dist z b ^ 2 + ∑ i ∈ s, w i * dist b (x i) ^ 2 ≤ ∑ i ∈ s, w i * dist z (x i) ^ 2 := by
  by_cases hw : (∀ i ∈ s, 0 ≤ w i) ∧ ∑ i ∈ s, w i = 1
  · obtain ⟨b, -, hb⟩ := (sum_mem_lem_112 s w x hw.1 hw.2).core_arithmetic_exists_of_closed_abs_lem ConvexMeasureNs650.convex_measure_eq_lem
      (fun c => isClosed_le (by fun_prop) continuous_const)
      fun y => Finset.sum_nonneg fun i hi => mul_nonneg (hw.1 i hi) (by positivity)
    refine ⟨b, fun _ _ z => ?_⟩
    have h := hb z trivial
    simp only [dist_comm b z] at h
    linarith
  · exact ⟨Classical.arbitrary X, fun h1 h2 => absurd ⟨h1, h2⟩ hw⟩

end PlacedTensorLiouville.CoreArithmeticNs176.CoreArithmeticNs2004
