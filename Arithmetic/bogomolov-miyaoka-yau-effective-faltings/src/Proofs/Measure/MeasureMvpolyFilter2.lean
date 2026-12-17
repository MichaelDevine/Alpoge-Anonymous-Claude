import Proofs.Measure.MeasureMvpolyComplexNeZero2
import Proofs.Measure.MeasureSubmoduleFilter2
import Proofs.Measure.MeasureIntegralComplexEq6

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362
open AuxNs5459 (AuxStruct22 aux_sym_1914)

theorem aux_lem_2333 : auxDef_3061 := by
  intro aux_sym_3546 sh aux_sym_10411 h_step_2333 n X _ U ι _ B hU hB
  obtain ⟨a, ha, h_step_35147⟩ := AuxNs6265.submodule_dist_le_lem h_step_2333 hU hB
  refine ⟨a * n, (U.Δ.totalDegree + 1) * (a * n * 2), fun φ hφ f hf => ?_⟩
  obtain ⟨c, hc, M, hM⟩ := h_step_35147 φ hφ
  obtain ⟨c₀, hc₀, _, -, aux_sym_3898⟩ := mvpoly_dist_ne_zero_of_complex_lem_2 aux_sym_10411 U.Δ
  obtain ⟨K, hK, aux_sym_5406⟩ := aux_le_lem_6205 U.Δ ha
  obtain ⟨C, -, hC⟩ := AuxNs6265.dist_norm_le_of_complex_lem_5 aux_sym_3546 hf M
  have hK₀ : 0 < K := one_pos.trans_le hK
  have hb : 0 < min c (c₀ / K) := lt_min hc (div_pos hc₀ hK₀)
  refine ⟨aux_sym_8660 (aux_lem_31749 (eval_of_mvpoly_complex_lem_15 _) _) hf.1, fun x hx => by simp [hf.2.1 x hx],
    C / min c (c₀ / K) ^ (2 * n), fun x hx => ?_⟩
  have hρ := (mvpoly_eval_iff_lem_2 U.Δ (U.p x)).2 (hU.2.1 x hx)
  have hr : 0 < min c (c₀ / K) * aux_sym_177 U.Δ (U.p x) ^ a := mul_pos hb (pow_pos hρ a)
  have hle : min c (c₀ / K) * aux_sym_177 U.Δ (U.p x) ^ a ≤ c₀ * aux_sym_177 U.Δ (U.p x) :=
    calc _ ≤ c₀ / K * (K * aux_sym_177 U.Δ (U.p x) ^ 1) :=
          mul_le_mul (min_le_right _ _) (aux_sym_5406 _) (pow_pos hρ a).le (div_pos hc₀ hK₀).le
      _ = _ := by field_simp
  obtain ⟨σ, hσ, e⟩ := eq_of_convex_mvpoly_lem_2 sh hU isOpen_ball (convex_ball _ _)
    (fun ζ hζ => (aux_sym_3898 _ ζ (ball_subset_ball hle hζ)).1) hx (mem_ball_self hr)
  have h := hC _ _ σ hr hσ fun ζ hζ => by
    have := hM _ _ σ hσ (mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_pos hρ a).le) ζ hζ
    linarith [(abs_le.1 this).2]
  rw [e] at h
  have hw := pow_pos (lt_of_complex_lem_25 (U.p x)) ((U.Δ.totalDegree + 1) * (a * n * 2))
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.exp_add, exp_eq_lem_40, norm_mul, norm_pow,
    mvpoly_norm_eq_lem, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hb _), ← mul_assoc]
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right h hw.le)
  generalize 1 + aux_sym_1914 (U.p x) = w
  ring

end aux_sym_5167.aux_sym_7962.AuxNs362
