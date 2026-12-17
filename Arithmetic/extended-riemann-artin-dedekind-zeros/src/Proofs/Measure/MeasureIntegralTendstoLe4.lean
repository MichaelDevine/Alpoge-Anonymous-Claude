module

public import Proofs.Measure.MeasurableMeasureIntegrableLe64

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace aux_sym_4249
namespace aux_sym_6440
open AuxStruct315

private theorem aux_le_lem_10019 {L : Type*} [aux_sym_7861 L] (p q : L) : val p ≤ val q + rel p q := by
  have := aux_sym_5520 (inf_le_right : p ⊓ q ≤ q); unfold rel; linarith

variable {L : Type*} [aux_sym_7861 L] (hm : aux_sym_127 L = 1)
include hm

theorem dist_le_lem_114 (x y : aux_sym_6440 L) {a b : ℝ} (h : b ≤ a) :
    (a - b) * rel (x.step a) (y.step b) ≤ dist x y := by
  have hi := integrable_lem_73 x y
  have aux_sym_2202 : ∀ c ∈ Icc b a, rel (x.step a) (y.step b) ≤ rel (x.step c) (y.step c) :=
    fun c hc => (aux_le_lem_5168 (x.anti hc.2) _).trans (aux_le_lem_9646 _ (y.anti hc.1))
  calc (a - b) * rel (x.step a) (y.step b) = ∫ _ in Icc b a, rel (x.step a) (y.step b) := by
        simp [Real.volume_real_Icc_of_le h]
    _ ≤ ∫ c in Icc b a, rel (x.step c) (y.step c) :=
        setIntegral_mono_on (integrableOn_const (by simp)) hi.integrableOn measurableSet_Icc aux_sym_2202
    _ ≤ ∫ c, rel (x.step c) (y.step c) :=
        setIntegral_le_integral hi (Eventually.of_forall fun c => aux_le_lem_9282 _ _)
    _ ≤ dist x y := integral_dist_le_lem_6 hm x y

variable {I : Type*} {l : Filter I} {x : I → aux_sym_6440 L} {y : aux_sym_6440 L} (h : Tendsto x l (𝓝 y))
include h

theorem tendsto_nhds_lem_31 {a b : ℝ} (lt : b < a) :
    Tendsto (fun i => rel ((x i).step a) (y.step b)) l (𝓝 0) ∧
      Tendsto (fun i => rel (y.step a) ((x i).step b)) l (𝓝 0) := by
  have hd : Tendsto (fun i => dist (x i) y / (a - b)) l (𝓝 0) := by
    simpa using (tendsto_iff_dist_tendsto_zero.1 h).div_const (a - b)
  have hab : 0 < a - b := sub_pos.2 lt
  refine ⟨squeeze_zero (fun _ => aux_le_lem_9282 _ _) (fun i => ?_) hd,
    squeeze_zero (fun _ => aux_le_lem_9282 _ _) (fun i => ?_) hd⟩
  · rw [le_div_iff₀ hab, mul_comm]; exact dist_le_lem_114 hm _ _ lt.le
  · rw [le_div_iff₀ hab, mul_comm, dist_comm]; exact dist_le_lem_114 hm _ _ lt.le

theorem eq_of_tendsto_nhds_lem_4 [l.NeBot] {G : ℝ → ℝ} (cont : Continuous G)
    (lim : ∀ b, Tendsto (fun i => val ((x i).step b)) l (𝓝 (G b))) (b : ℝ) :
    val (y.step b) = G b := by
  have up : ∀ c d, c < d → val (y.step d) ≤ G c := fun c d hcd =>
    le_of_tendsto_of_tendsto' tendsto_const_nhds
      (by simpa using (lim c).add (tendsto_nhds_lem_31 hm h hcd).2)
      fun i => aux_le_lem_10019 _ _
  have aux_sym_9054 : ∀ c d, c < d → G d ≤ val (y.step c) := fun c d hcd =>
    le_of_tendsto_of_tendsto' (lim d)
      (by simpa using tendsto_const_nhds.add (tendsto_nhds_lem_31 hm h hcd).1)
      fun i => aux_le_lem_10019 _ _
  apply le_antisymm
  · exact ge_of_tendsto (cont.tendsto b |>.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall (s := Iio b) fun c hc => up c b hc)
  · exact le_of_tendsto (cont.tendsto b |>.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall (s := Ioi b) fun d hd => aux_sym_9054 b d hd)

theorem tendsto_nhds_of_continuous_lem_2 {b : ℝ} (cont : ContinuousAt (fun c => val (y.step c)) b) :
    Tendsto (fun i => aux_decl_247 ((x i).step b) (y.step b)) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, h_step_53108⟩ := Metric.continuousAt_iff.1 cont (ε / 4) (by positivity)
  have aux_sym_3679 : ∀ c, |c - b| < δ → |val (y.step c) - val (y.step b)| < ε / 4 := fun c hc => by
    simpa [Real.dist_eq] using h_step_53108 (by simpa [Real.dist_eq] using hc)
  have h1 := aux_sym_3679 (b - δ / 2) (by rw [abs_lt]; constructor <;> linarith)
  have h2 := aux_sym_3679 (b + δ / 2) (by rw [abs_lt]; constructor <;> linarith)
  have e1 := (tendsto_nhds_lem_31 hm h (a := b) (b := b - δ / 2) (by linarith)).1
  have e2 := (tendsto_nhds_lem_31 hm h (a := b + δ / 2) (b := b) (by linarith)).2
  filter_upwards [(tendsto_order.1 e1).2 (ε / 4) (by positivity),
    (tendsto_order.1 e2).2 (ε / 4) (by positivity)] with i r1 r2
  have t1 := aux_le_lem_7259 ((x i).step b) (y.step (b - δ / 2)) (y.step b)
  have t2 := aux_le_lem_7259 (y.step b) (y.step (b + δ / 2)) ((x i).step b)
  have s1 : rel (y.step (b - δ / 2)) (y.step b) = val (y.step (b - δ / 2)) - val (y.step b) := by
    rw [aux_eq_lem_12754, sup_eq_left.2 (y.anti (by linarith))]
  have s2 : rel (y.step b) (y.step (b + δ / 2)) = val (y.step b) - val (y.step (b + δ / 2)) := by
    rw [aux_eq_lem_12754, sup_eq_left.2 (y.anti (by linarith))]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (aux_le_lem_7355 _ _), aux_eq_lem_3486]
  rw [abs_lt] at h1 h2
  linarith

end aux_sym_6440
end aux_sym_4249
