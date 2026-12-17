module

public import Proofs.Measure.MeasureIntegrableIntegralEq43
public import Proofs.Measure.MeasureIntegralPrime9

@[expose] public section

namespace aux_sym_9833

open Real MeasureTheory Filter Topology Set

noncomputable def auxDef_4552 (T v : ℝ) : ℝ :=
  auxDef_7455 T v * rexp (-v)

noncomputable def logFinsetSumDef_10 (S : Finset ℕ) (v : ℝ) : ℝ :=
  ∑ p ∈ S, Real.log p * max (v - Real.log p) 0

theorem integral_eq_lem_48 (f : ℝ → ℝ) (a : ℝ) :
    ∫ u in Ioi (0 : ℝ), f u = ∫ v in Ioi a, f (v - a) := by
  have h := (measurePreserving_add_right (volume : Measure ℝ) (-a)).setIntegral_preimage_emb
    (measurableEmbedding_addRight (-a)) f (Ioi 0)
  have hs : (fun x => x + -a) ⁻¹' Ioi (0 : ℝ) = Ioi a := by
    ext x
    simp [← sub_eq_add_neg]
  rw [hs] at h
  rw [← h]
  simp [sub_eq_add_neg]

theorem integral_log_lem_4 {x p L : ℝ} (hx : 0 < x) (hp : 0 < p)
    (hL : L ≤ Real.log x) :
    integralDef_11 (x / p) / x =
      ∫ v in Ioi L, max (v - Real.log p) 0 * auxDef_4552 (Real.log x) v := by
  have hxp : x / p = rexp (-(Real.log p - Real.log x)) := by
    rw [neg_sub, Real.exp_sub, Real.exp_log hx, Real.exp_log hp]
  rw [hxp, integral_lem_24,
    integral_eq_lem_48 _ (Real.log x)]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (Set.Ioi_subset_Ioi hL) (fun v aux_sym_6589 => by
      have hv' : v ≤ Real.log x := not_lt.1 aux_sym_6589.2
      simp [auxDef_4552, aux_eq_zero_lem_1014 hv'])]
  rw [div_eq_iff hx.ne', ← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
  have h1 : auxDef_7455 0 (v - Real.log x) = auxDef_7455 (Real.log x) v := by
    simp only [auxDef_7455]
    ring_nf
  have h2 : rexp (-(v - Real.log x)) = rexp (-v) * x := by
    rw [neg_sub, Real.exp_sub, Real.exp_log hx, div_eq_mul_inv, ← Real.exp_neg]
    ring
  simp only [auxDef_4552]
  rw [h1, h2]
  ring_nf

theorem aux_le_lem_10021 (T v : ℝ) : 0 ≤ auxDef_4552 T v ∧ auxDef_4552 T v ≤ 4 * rexp (-v) := by
  obtain ⟨h0, h4⟩ := aux_le_lem_4038 T v
  have he := Real.exp_pos (-v)
  exact ⟨mul_nonneg h0 he.le, mul_le_mul_of_nonneg_right h4 he.le⟩

theorem aux_le_lem_10273 {t t' : ℝ} (h : t ≤ t') (v : ℝ) :
    0 ≤ auxDef_4552 t v - auxDef_4552 t' v ∧
      auxDef_4552 t v - auxDef_4552 t' v ≤ 12 * rexp (t' - v) * rexp (-v) := by
  obtain ⟨h0, h1⟩ := aux_le_lem_746 h v
  have he := Real.exp_pos (-v)
  simp only [auxDef_4552, ← sub_mul]
  exact ⟨mul_nonneg h0 he.le, mul_le_mul_of_nonneg_right h1 he.le⟩

theorem integrable_lem_29 (a T : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    IntegrableOn (fun v => max (v - a) 0 * auxDef_4552 T v) (Ioi L) := by
  have hc := continuous_lem_142 T
  have hcont : Continuous fun v => max (v - a) 0 * auxDef_4552 T v := by
    unfold auxDef_4552
    fun_prop
  refine IntegrableOn.mono_set ?_ (Set.Ioi_subset_Ioi hL)
  refine (((integrable_lem_38 one_pos).const_mul 4).add
    ((integrable_lem_88 one_pos).const_mul (4 * |a|))).mono'
    hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  obtain ⟨h0, h4⟩ := aux_le_lem_10021 T u
  have hu' : (0 : ℝ) < u := hu
  have hm : max (u - a) 0 ≤ u + |a| := max_le (by linarith [neg_abs_le a])
    (by linarith [abs_nonneg a])
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_max_right _ _) h0)]
  simp only [Pi.add_apply, one_mul]
  calc max (u - a) 0 * auxDef_4552 T u ≤ (u + |a|) * (4 * rexp (-u)) :=
        mul_le_mul hm h4 h0 (by linarith [abs_nonneg a])
    _ = 4 * (u * rexp (-u)) + 4 * |a| * rexp (-u) := by ring

theorem integral_log_mem_of_finset_lem {S : Finset ℕ} (hS : ∀ p ∈ S, 0 < p) {x x' : ℝ}
    (hx : 1 ≤ x) (hxx : x ≤ x') :
    ∑ p ∈ S, Real.log p *
        (integralDef_11 (x / p) / x - integralDef_11 (x' / p) / x') =
      ∫ v in Ioi (Real.log x),
        (auxDef_4552 (Real.log x) v - auxDef_4552 (Real.log x') v) * logFinsetSumDef_10 S v := by
  have hx0 : 0 < x := by linarith
  have hL : 0 ≤ Real.log x := Real.log_nonneg hx
  have h_step_14446 : Real.log x ≤ Real.log x' := Real.log_le_log hx0 hxx
  have h_step_12338 : ∀ p ∈ S, Real.log p *
      (integralDef_11 (x / p) / x - integralDef_11 (x' / p) / x') =
      ∫ v in Ioi (Real.log x), Real.log p * (max (v - Real.log p) 0 * auxDef_4552 (Real.log x) v -
        max (v - Real.log p) 0 * auxDef_4552 (Real.log x') v) := by
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hS p hp
    rw [integral_log_lem_4 hx0 hp0 le_rfl,
      integral_log_lem_4 (hx0.trans_le hxx) hp0 h_step_14446, ← integral_sub
        (integrable_lem_29 _ _ hL) (integrable_lem_29 _ _ hL),
      ← integral_const_mul]
  rw [Finset.sum_congr rfl h_step_12338, ← integral_finsetSum]
  · refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    simp only [logFinsetSumDef_10, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  · intro p _
    exact ((integrable_lem_29 _ _ hL).sub
      (integrable_lem_29 _ _ hL)).const_mul _

theorem aux_le_lem_499 {x x' p : ℝ} (hx : 1 ≤ x) (hxx : x ≤ x')
    (hp : 0 < p) :
    0 ≤ integralDef_11 (x / p) / x - integralDef_11 (x' / p) / x' := by
  have hx0 : 0 < x := by linarith
  have hL : 0 ≤ Real.log x := Real.log_nonneg hx
  have h_step_14446 : Real.log x ≤ Real.log x' := Real.log_le_log hx0 hxx
  rw [integral_log_lem_4 hx0 hp le_rfl,
    integral_log_lem_4 (hx0.trans_le hxx) hp h_step_14446, ← integral_sub
      (integrable_lem_29 _ _ hL) (integrable_lem_29 _ _ hL)]
  refine setIntegral_nonneg measurableSet_Ioi fun v _ => ?_
  rw [← mul_sub]
  exact mul_nonneg (le_max_right _ _) (aux_le_lem_10273 h_step_14446 v).1

end aux_sym_9833
