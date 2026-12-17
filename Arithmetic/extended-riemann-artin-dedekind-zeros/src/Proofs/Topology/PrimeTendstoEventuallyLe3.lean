module

public import Proofs.WittVector.WittMatrixDet25
public import Proofs.ZMod.ZmodPrimeNnrealDefs3
public import Proofs.Measure.MeasurableMeasureIntegrableEq50
public import Proofs.Measure.MeasureFilterEnnrealLe7
public import Proofs.Measure.MeasureIntegrableIntegralEqZero8

@[expose] public section

open Filter Topology
noncomputable section
namespace aux_sym_10207.AuxNs2450
open aux_sym_4249 aux_sym_4249.AuxNs4096

namespace AuxNs3848
variable {L : Type} [aux_sym_7861 L]

theorem dist_le_lem_74 {x y : aux_sym_6440 L} {δ : ℝ} (hδ : 0 ≤ δ) (h : aux_sym_7087 x y δ) : dist x y ≤ δ * √(aux_sym_127 L) :=
  aux_sym_6440.dist_le_lem_143 hδ (fun a => h.1 a) fun a => h.2 a

theorem aux_lem_17020 (x : aux_sym_6440 L) (δ : ℝ) : IsClosed {z : aux_sym_6440 L | aux_sym_7087 x z δ} := by
  have eq : {z : aux_sym_6440 L | aux_sym_7087 x z δ} = {z | x.aux_sym_366 (-δ) ≤ z} ∩ {z | z ≤ x.aux_sym_366 δ} := by
    ext z
    refine ⟨fun h => ⟨fun a => ?_, fun a => h.2 a⟩, fun h => ⟨fun a => ?_, fun a => h.2 a⟩⟩
    · simpa only [aux_sym_6440.aux_sym_3903, sub_neg_eq_add, add_sub_cancel_right] using h.1 (a + δ)
    · simpa only [aux_sym_6440.aux_sym_3903, sub_neg_eq_add, sub_add_cancel] using h.1 (a - δ)
  rw [eq]
  exact (aux_sym_6440.aux_sym_320.preimage (continuous_const.prodMk continuous_id)).inter
    (aux_sym_6440.aux_sym_320.preimage (continuous_id.prodMk continuous_const))

theorem aux_sym_7972 (p : ℕ) [Fact p.Prime] (C : ℝ) :
    Tendsto (fun D : ℕ => C / (p : ℝ) ^ D) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (Fact.out : p.Prime).one_lt))

theorem aux_eq_lem_8815 (p : ℕ) [Fact p.Prime] {y y' : aux_sym_6440 L} {c : ℝ}
    (h : ∀ᶠ D in atTop, aux_sym_7087 y y' (c / (p : ℝ) ^ D)) : y = y' := by
  have lim := (aux_sym_7972 p |c|).mul_const √(aux_sym_127 L)
  rw [zero_mul] at lim
  refine dist_le_zero.1 (ge_of_tendsto lim ?_)
  filter_upwards [h] with D hD
  have pos : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D
  exact dist_le_lem_74 (div_nonneg (abs_nonneg c) pos.le)
    (hD.mono (div_le_div_of_nonneg_right (le_abs_self c) pos.le))

end AuxNs3848

open AuxNs3848 in
theorem aux_lem_12912 : AuxNs3848 := by
  intro p _ M x
  refine ⟨fun ⟨c, hc⟩ => ?_, fun y y' ⟨c, hy⟩ ⟨c', hy'⟩ => ?_, fun y y' c hm hc h => ?_⟩
  · have pos : ∀ D : ℕ, (0 : ℝ) < (p : ℝ) ^ D := fun D => pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D
    have aux_sym_3169 : CauchySeq x := by
      refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
      obtain ⟨D, hD, small⟩ := (hc.and ((aux_sym_7972 p |c|).mul_const √(aux_sym_127 (M.Sub Unit))
        |>.eventually (gt_mem_nhds (by rwa [zero_mul])))).exists
      refine ⟨D, fun D' hD' => ?_⟩
      rw [dist_comm]
      exact (dist_le_lem_74 (div_nonneg (abs_nonneg c) (pos D).le)
        ((hD D' hD').mono (div_le_div_of_nonneg_right (le_abs_self c) (pos D).le))).trans_lt small
    have := aux_sym_6440.aux_lem_277 (L := M.Sub Unit)
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete aux_sym_3169
    refine ⟨y, c, ?_⟩
    filter_upwards [hc] with D hD
    exact (aux_lem_17020 (x D) _).mem_of_tendsto hy ((eventually_ge_atTop D).mono hD)
  · refine aux_eq_lem_8815 p (c := c + c') ?_
    filter_upwards [hy, hy'] with D hD hD'
    simpa only [add_div] using hD.symm.trans hD'
  · have bound := dist_le_lem_74 hc h
    rwa [show aux_sym_127 (M.Sub Unit) = 1 from hm, Real.sqrt_one, mul_one] at bound

end aux_sym_10207.AuxNs2450
