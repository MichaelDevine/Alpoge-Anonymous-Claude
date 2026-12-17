module

public import Proofs.WittVector.WittPrimeFilter3
public import Proofs.ZMod.ZmodPrimeNnrealDefs3
public import Proofs.Measure.MeasurableMeasureAlgHomDefs2
public import Proofs.Measure.MeasureMatrixSubmoduleLe3
public import Proofs.Measure.MeasureAlgHomSubgroup2

@[expose] public section

open Filter Topology
noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs36
open aux_sym_4249 aux_sym_4249.AuxNs4096 aux_sym_10207.AuxNs2450

variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

private theorem i_inf_lem_5 (n : AuxNs5727 M) {ι : Type} (S : ι → M.Sub Unit) (h : ∀ i, n.AuxNs6352 (S i)) :
    n.AuxNs6352 (⨅ i, S i) := by
  obtain ⟨C, -, -, aux_sym_10934⟩ := n.aux_lem_32137
  refine (aux_sym_10934 _).1 (of_measurable_indicator_lem_2 fun E _ => ?_)
  refine le_iInf fun i => (AuxStruct26.Sub.aux_le_lem_3456 _ (iInf_le S i)).trans ?_
  exact aux_lem_24963 ((aux_sym_10934 (S i)).2 (h i)) _

private theorem i_inf_eq_of_tendsto_nhds_lem_2 {L : Type} [aux_sym_7861 L] (z : ℕ → aux_sym_6440 L) (w : aux_sym_6440 L) (e : ℕ → ℝ)
    (he : Tendsto e atTop (𝓝 0)) (aux_sym_3679 : ∀ D, aux_sym_7087 (z D) w (e D)) (a : ℝ) :
    w.step a = ⨅ D, (z D).step (a - e D) := by
  refine le_antisymm (le_iInf fun D => (aux_sym_3679 D).2 a) ?_
  rw [w.left a]
  refine le_iInf₂ fun b hb => ?_
  obtain ⟨D, hD⟩ := (he.eventually (gt_mem_nhds (half_pos (sub_pos.2 (Set.mem_Iio.1 hb))))).exists
  refine (iInf_le _ D).trans (((aux_sym_3679 D).1 (a - e D)).trans (w.anti ?_))
  linarith

private theorem aux_lem_32160 {p : ℕ} (hp : 1 < p) (n : AuxNs5727 M) {z : ℕ → M.F} {w : M.F}
    (hz : ∀ D, n.AuxNs5301 (z D)) (lim : eventuallyFilterDef_6 p z w) : n.AuxNs5301 w := by
  obtain ⟨c, hc⟩ := lim
  obtain ⟨D₀, h_step_19176⟩ := eventually_atTop.1 hc
  have pos : (1 : ℝ) < p := by exact_mod_cast hp
  have he : Tendsto (fun D : ℕ => |c| / (p : ℝ) ^ (D + D₀)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop_atTop_of_one_lt pos).comp (tendsto_add_atTop_nat D₀))
  have aux_sym_3679 : ∀ D, aux_sym_7087 (z (D + D₀)) w (|c| / (p : ℝ) ^ (D + D₀)) := fun D =>
    (h_step_19176 _ (Nat.le_add_left D₀ D)).mono (div_le_div_of_nonneg_right (le_abs_self c) (by positivity))
  intro a
  rw [i_inf_eq_of_tendsto_nhds_lem_2 (fun D => z (D + D₀)) w _ he aux_sym_3679 a]
  exact i_inf_lem_5 n _ fun D => hz (D + D₀) _

theorem aux_lem_24734 : primeDef_105 := by
  intro p _ m Ω κ X 𝒩 x y hx lim M Φ h n hn
  obtain ⟨c, hc⟩ := lim
  exact aux_lem_32160 (Fact.out : p.Prime).one_lt n (fun D => hx D M Φ h n hn)
    ⟨c, hc.mono fun D hD => (aux_iff_lem_240 h).2 hD⟩

end aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs36
