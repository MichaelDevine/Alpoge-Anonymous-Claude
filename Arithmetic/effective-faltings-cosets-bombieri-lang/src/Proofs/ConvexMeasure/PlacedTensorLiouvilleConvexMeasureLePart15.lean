module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart25

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace PlacedTensorLiouville
namespace FilteredRingGrading
open ConvexMeasureNs2062
variable {L : Type*} [CoreArithmeticExtendNs4 L] (hm : mass_2 L = 1)
include hm

theorem convex_measure_le_lem_1262 (x y : FilteredRingGrading L) {a b : ℝ} (h : b ≤ a) :
    (a - b) * rel (x.step a) (y.step b) ≤ dist x y := by
  have int := integrable_eq_lem_178 x y
  calc (a - b) * rel (x.step a) (y.step b) = ∫ _ in Icc b a, rel (x.step a) (y.step b) := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le h, smul_eq_mul]
    _ ≤ ∫ c in Icc b a, rel (x.step c) (y.step c) :=
        setIntegral_mono_on (integrableOn_const (by simp)) int.integrableOn measurableSet_Icc fun c hc =>
          (convex_measure_le_lem_3936 _ (y.anti hc.1)).trans (convex_measure_le_lem_2076 (x.anti hc.2) _)
    _ ≤ ∫ c, rel (x.step c) (y.step c) := setIntegral_le_integral int (.of_forall fun c => convex_measure_le_lem_3808 _ _)
    _ ≤ dist x y := integral_le_lem_114 hm x y

variable {I : Type*} {l : Filter I} {x : I → FilteredRingGrading L} {y : FilteredRingGrading L} (h : Tendsto x l (𝓝 y))
include h

theorem tendsto_eq_of_prime_lem_2 {a b : ℝ} (lt : b < a) :
    Tendsto (fun i => rel ((x i).step a) (y.step b)) l (𝓝 0) ∧
      Tendsto (fun i => rel (y.step a) ((x i).step b)) l (𝓝 0) := by
  have lim : Tendsto (fun i => dist (x i) y / (a - b)) l (𝓝 0) := by
    simpa using (tendsto_iff_dist_tendsto_zero.1 h).div_const (a - b)
  refine ⟨squeeze_zero (fun _ => convex_measure_le_lem_3808 _ _) (fun i => ?_) lim,
    squeeze_zero (fun _ => convex_measure_le_lem_3808 _ _) (fun i => ?_) lim⟩
  · exact (le_div_iff₀' (sub_pos.2 lt)).2 (convex_measure_le_lem_1262 hm _ _ lt.le)
  · exact (le_div_iff₀' (sub_pos.2 lt)).2 (dist_comm y (x i) ▸ convex_measure_le_lem_1262 hm _ _ lt.le)

theorem convex_measure_eq_of_cont_tendsto_lem_4 [l.NeBot] {G : ℝ → ℝ} (cont : Continuous G)
    (lim : ∀ b, Tendsto (fun i => val ((x i).step b)) l (𝓝 (G b))) (b : ℝ) : val (y.step b) = G b := by
  have sub : ∀ U V : L, val U ≤ val V + rel U V := fun U V => by linarith [abs_le_lem_1380 U V, convex_measure_le_lem_3808 V U]
  refine le_antisymm (ge_of_tendsto ((cont.tendsto b).mono_left (nhdsWithin_le_nhds (s := Iio b))) ?_)
    (le_of_tendsto ((cont.tendsto b).mono_left (nhdsWithin_le_nhds (s := Ioi b))) ?_)
  · filter_upwards [self_mem_nhdsWithin] with c hc
    simpa using ge_of_tendsto' ((lim c).add (tendsto_eq_of_prime_lem_2 hm h hc).2) fun i => sub _ _
  · filter_upwards [self_mem_nhdsWithin] with c hc
    simpa using le_of_tendsto_of_tendsto' (lim c) ((tendsto_eq_of_prime_lem_2 hm h hc).1.const_add _) fun i => sub _ _

theorem tendsto_eq_of_cont_lem_8 {b : ℝ} (cont : ContinuousAt (fun c => val (y.step c)) b) :
    Tendsto (fun i => convexMeasureDef_34 ((x i).step b) (y.step b)) l (𝓝 0) := by
  have drop : ∀ {a c : ℝ}, c ≤ a → rel (y.step c) (y.step a) = val (y.step c) - val (y.step a) := fun le => by
    rw [rel, inf_eq_right.2 (y.anti le)]
  simp only [convex_measure_le_lem_906]
  rw [← add_zero 0]
  refine Tendsto.add (tendsto_order.2 ⟨fun ε hε => .of_forall fun _ => hε.trans_le (convex_measure_le_lem_3808 _ _), fun ε hε => ?_⟩)
    (tendsto_order.2 ⟨fun ε hε => .of_forall fun _ => hε.trans_le (convex_measure_le_lem_3808 _ _), fun ε hε => ?_⟩)
  · obtain ⟨c, sum_ne_zero_of_abs_lem, lt⟩ := (((cont.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Iio b))).exists
    filter_upwards [(tendsto_eq_of_prime_lem_2 hm h lt).1.eventually_lt_const (sub_pos.2 sum_ne_zero_of_abs_lem)] with i hi
    linarith [convex_measure_le_lem_2974 ((x i).step b) (y.step c) (y.step b), drop (le_of_lt lt)]
  · obtain ⟨c, sum_ne_zero_of_abs_lem, lt⟩ := (((cont.eventually (lt_mem_nhds (sub_lt_self _ hε))).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi b))).exists
    filter_upwards [(tendsto_eq_of_prime_lem_2 hm h lt).2.eventually_lt_const (sub_pos.2 sum_ne_zero_of_abs_lem)] with i hi
    linarith [convex_measure_le_lem_2974 (y.step b) (y.step c) ((x i).step b), drop (le_of_lt lt)]

end FilteredRingGrading
end PlacedTensorLiouville
