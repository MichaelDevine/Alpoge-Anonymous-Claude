module

public import Proofs.Measure.MeasurableMeasureIntegrableLe13

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace aux_sym_4249
namespace aux_sym_6440
open AuxStruct315
variable {L : Type*} [aux_sym_7861 L] (hm : aux_sym_127 L = 1)
include hm

theorem dist_le_lem_114 (x y : aux_sym_6440 L) {a b : ℝ} (h : b ≤ a) :
    (a - b) * rel (x.step a) (y.step b) ≤ dist x y := by
  have int := integrable_lem_73 x y
  calc (a - b) * rel (x.step a) (y.step b) = ∫ _ in Icc b a, rel (x.step a) (y.step b) := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le h, smul_eq_mul]
    _ ≤ ∫ c in Icc b a, rel (x.step c) (y.step c) :=
        setIntegral_mono_on (integrableOn_const (by simp)) int.integrableOn measurableSet_Icc fun c hc =>
          (aux_le_lem_9646 _ (y.anti hc.1)).trans (aux_le_lem_5168 (x.anti hc.2) _)
    _ ≤ ∫ c, rel (x.step c) (y.step c) := setIntegral_le_integral int (.of_forall fun c => aux_le_lem_9282 _ _)
    _ ≤ dist x y := integral_dist_le_lem_6 hm x y

variable {I : Type*} {l : Filter I} {x : I → aux_sym_6440 L} {y : aux_sym_6440 L} (h : Tendsto x l (𝓝 y))
include h

theorem tendsto_nhds_lem_31 {a b : ℝ} (lt : b < a) :
    Tendsto (fun i => rel ((x i).step a) (y.step b)) l (𝓝 0) ∧
      Tendsto (fun i => rel (y.step a) ((x i).step b)) l (𝓝 0) := by
  have lim : Tendsto (fun i => dist (x i) y / (a - b)) l (𝓝 0) := by
    simpa using (tendsto_iff_dist_tendsto_zero.1 h).div_const (a - b)
  refine ⟨squeeze_zero (fun _ => aux_le_lem_9282 _ _) (fun i => ?_) lim,
    squeeze_zero (fun _ => aux_le_lem_9282 _ _) (fun i => ?_) lim⟩
  · exact (le_div_iff₀' (sub_pos.2 lt)).2 (dist_le_lem_114 hm _ _ lt.le)
  · exact (le_div_iff₀' (sub_pos.2 lt)).2 (dist_comm y (x i) ▸ dist_le_lem_114 hm _ _ lt.le)

theorem eq_of_tendsto_nhds_lem_4 [l.NeBot] {G : ℝ → ℝ} (cont : Continuous G)
    (lim : ∀ b, Tendsto (fun i => val ((x i).step b)) l (𝓝 (G b))) (b : ℝ) : val (y.step b) = G b := by
  have sub : ∀ U V : L, val U ≤ val V + rel U V := fun U V => by linarith [aux_eq_lem_9494 U V, aux_le_lem_9282 V U]
  refine le_antisymm (ge_of_tendsto ((cont.tendsto b).mono_left (nhdsWithin_le_nhds (s := Iio b))) ?_)
    (le_of_tendsto ((cont.tendsto b).mono_left (nhdsWithin_le_nhds (s := Ioi b))) ?_)
  · filter_upwards [self_mem_nhdsWithin] with c hc
    simpa using ge_of_tendsto' ((lim c).add (tendsto_nhds_lem_31 hm h hc).2) fun i => sub _ _
  · filter_upwards [self_mem_nhdsWithin] with c hc
    simpa using le_of_tendsto_of_tendsto' (lim c) ((tendsto_nhds_lem_31 hm h hc).1.const_add _) fun i => sub _ _

theorem tendsto_nhds_of_continuous_lem_2 {b : ℝ} (cont : ContinuousAt (fun c => val (y.step c)) b) :
    Tendsto (fun i => aux_decl_247 ((x i).step b) (y.step b)) l (𝓝 0) := by
  have drop : ∀ {a c : ℝ}, c ≤ a → rel (y.step c) (y.step a) = val (y.step c) - val (y.step a) := fun le => by
    rw [rel, inf_eq_right.2 (y.anti le)]
  simp only [aux_eq_lem_3486]
  rw [← add_zero 0]
  refine Tendsto.add (tendsto_order.2 ⟨fun ε hε => .of_forall fun _ => hε.trans_le (aux_le_lem_9282 _ _), fun ε hε => ?_⟩)
    (tendsto_order.2 ⟨fun ε hε => .of_forall fun _ => hε.trans_le (aux_le_lem_9282 _ _), fun ε hε => ?_⟩)
  · obtain ⟨c, aux_sym_3679, lt⟩ := (((cont.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Iio b))).exists
    filter_upwards [(tendsto_nhds_lem_31 hm h lt).1.eventually_lt_const (sub_pos.2 aux_sym_3679)] with i hi
    linarith [aux_le_lem_7259 ((x i).step b) (y.step c) (y.step b), drop (le_of_lt lt)]
  · obtain ⟨c, aux_sym_3679, lt⟩ := (((cont.eventually (lt_mem_nhds (sub_lt_self _ hε))).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi b))).exists
    filter_upwards [(tendsto_nhds_lem_31 hm h lt).2.eventually_lt_const (sub_pos.2 aux_sym_3679)] with i hi
    linarith [aux_le_lem_7259 (y.step b) (y.step c) ((x i).step b), drop (le_of_lt lt)]

end aux_sym_6440
end aux_sym_4249
