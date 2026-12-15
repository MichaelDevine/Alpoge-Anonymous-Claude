module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart56

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace PlacedTensorLiouville
namespace FilteredRingGrading
open ConvexMeasureNs2062

private theorem convex_measure_le_lem_4094 {L : Type*} [CoreArithmeticExtendNs4 L] (p q : L) : val p ≤ val q + rel p q := by
  have := convex_measure_le_lem_2072 (inf_le_right : p ⊓ q ≤ q); unfold rel; linarith

variable {L : Type*} [CoreArithmeticExtendNs4 L] (hm : mass_2 L = 1)
include hm

theorem convex_measure_le_lem_1262 (x y : FilteredRingGrading L) {a b : ℝ} (h : b ≤ a) :
    (a - b) * rel (x.step a) (y.step b) ≤ dist x y := by
  have hi := integrable_eq_lem_178 x y
  have matrix_linear_exists_lem_288 : ∀ c ∈ Icc b a, rel (x.step a) (y.step b) ≤ rel (x.step c) (y.step c) :=
    fun c hc => (convex_measure_le_lem_2076 (x.anti hc.2) _).trans (convex_measure_le_lem_3936 _ (y.anti hc.1))
  calc (a - b) * rel (x.step a) (y.step b) = ∫ _ in Icc b a, rel (x.step a) (y.step b) := by
        simp [Real.volume_real_Icc_of_le h]
    _ ≤ ∫ c in Icc b a, rel (x.step c) (y.step c) :=
        setIntegral_mono_on (integrableOn_const (by simp)) hi.integrableOn measurableSet_Icc matrix_linear_exists_lem_288
    _ ≤ ∫ c, rel (x.step c) (y.step c) :=
        setIntegral_le_integral hi (Eventually.of_forall fun c => convex_measure_le_lem_3808 _ _)
    _ ≤ dist x y := integral_le_lem_114 hm x y

variable {I : Type*} {l : Filter I} {x : I → FilteredRingGrading L} {y : FilteredRingGrading L} (h : Tendsto x l (𝓝 y))
include h

theorem tendsto_eq_of_prime_lem_2 {a b : ℝ} (lt : b < a) :
    Tendsto (fun i => rel ((x i).step a) (y.step b)) l (𝓝 0) ∧
      Tendsto (fun i => rel (y.step a) ((x i).step b)) l (𝓝 0) := by
  have hd : Tendsto (fun i => dist (x i) y / (a - b)) l (𝓝 0) := by
    simpa using (tendsto_iff_dist_tendsto_zero.1 h).div_const (a - b)
  have hab : 0 < a - b := sub_pos.2 lt
  refine ⟨squeeze_zero (fun _ => convex_measure_le_lem_3808 _ _) (fun i => ?_) hd,
    squeeze_zero (fun _ => convex_measure_le_lem_3808 _ _) (fun i => ?_) hd⟩
  · rw [le_div_iff₀ hab, mul_comm]; exact convex_measure_le_lem_1262 hm _ _ lt.le
  · rw [le_div_iff₀ hab, mul_comm, dist_comm]; exact convex_measure_le_lem_1262 hm _ _ lt.le

theorem convex_measure_eq_of_cont_tendsto_lem_4 [l.NeBot] {G : ℝ → ℝ} (cont : Continuous G)
    (lim : ∀ b, Tendsto (fun i => val ((x i).step b)) l (𝓝 (G b))) (b : ℝ) :
    val (y.step b) = G b := by
  have up : ∀ c d, c < d → val (y.step d) ≤ G c := fun c d hcd =>
    le_of_tendsto_of_tendsto' tendsto_const_nhds
      (by simpa using (lim c).add (tendsto_eq_of_prime_lem_2 hm h hcd).2)
      fun i => convex_measure_le_lem_4094 _ _
  have deriv_norm_integral_le_lem_2 : ∀ c d, c < d → G d ≤ val (y.step c) := fun c d hcd =>
    le_of_tendsto_of_tendsto' (lim d)
      (by simpa using tendsto_const_nhds.add (tendsto_eq_of_prime_lem_2 hm h hcd).1)
      fun i => convex_measure_le_lem_4094 _ _
  apply le_antisymm
  · exact ge_of_tendsto (cont.tendsto b |>.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall (s := Iio b) fun c hc => up c b hc)
  · exact le_of_tendsto (cont.tendsto b |>.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall (s := Ioi b) fun d hd => deriv_norm_integral_le_lem_2 b d hd)

theorem tendsto_eq_of_cont_lem_8 {b : ℝ} (cont : ContinuousAt (fun c => val (y.step c)) b) :
    Tendsto (fun i => convexMeasureDef_34 ((x i).step b) (y.step b)) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, h_step_hyp_60002⟩ := Metric.continuousAt_iff.1 cont (ε / 4) (by positivity)
  have sum_ne_zero_of_abs_lem : ∀ c, |c - b| < δ → |val (y.step c) - val (y.step b)| < ε / 4 := fun c hc => by
    simpa [Real.dist_eq] using h_step_hyp_60002 (by simpa [Real.dist_eq] using hc)
  have h1 := sum_ne_zero_of_abs_lem (b - δ / 2) (by rw [abs_lt]; constructor <;> linarith)
  have h2 := sum_ne_zero_of_abs_lem (b + δ / 2) (by rw [abs_lt]; constructor <;> linarith)
  have e1 := (tendsto_eq_of_prime_lem_2 hm h (a := b) (b := b - δ / 2) (by linarith)).1
  have e2 := (tendsto_eq_of_prime_lem_2 hm h (a := b + δ / 2) (b := b) (by linarith)).2
  filter_upwards [(tendsto_order.1 e1).2 (ε / 4) (by positivity),
    (tendsto_order.1 e2).2 (ε / 4) (by positivity)] with i r1 r2
  have t1 := convex_measure_le_lem_2974 ((x i).step b) (y.step (b - δ / 2)) (y.step b)
  have t2 := convex_measure_le_lem_2974 (y.step b) (y.step (b + δ / 2)) ((x i).step b)
  have s1 : rel (y.step (b - δ / 2)) (y.step b) = val (y.step (b - δ / 2)) - val (y.step b) := by
    rw [convex_measure_eq_zero_lem_872, sup_eq_left.2 (y.anti (by linarith))]
  have s2 : rel (y.step b) (y.step (b + δ / 2)) = val (y.step b) - val (y.step (b + δ / 2)) := by
    rw [convex_measure_eq_zero_lem_872, sup_eq_left.2 (y.anti (by linarith))]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (convex_measure_le_lem_3026 _ _), convex_measure_le_lem_906]
  rw [abs_lt] at h1 h2
  linarith

end FilteredRingGrading
end PlacedTensorLiouville
