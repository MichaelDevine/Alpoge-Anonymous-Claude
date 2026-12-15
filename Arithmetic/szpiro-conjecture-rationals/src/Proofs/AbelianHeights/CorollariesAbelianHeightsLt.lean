module
public import Proofs.AbelianHeights.CorollariesNumberFieldTwoCubic

@[expose] public section

namespace Corollaries

open Real

private lemma abelian_heights_lt_lem_28 (x k : ℤ) : 0 < prodDef_90 x k := by
  unfold prodDef_90
  refine Finset.prod_pos fun p hp => ?_
  have hp0 := (Nat.prime_of_mem_primeFactors hp).pos
  split_ifs <;> positivity

private lemma abs_le_lem_2074 (W : WeierstrassCurve ℤ) :
    |W.Δ| ≤ max (|W.c₄| ^ 3) (W.c₆ ^ 2) := by
  have hc : 1728 * W.Δ = W.c₄ ^ 3 - W.c₆ ^ 2 := W.c_relation
  have ha : |W.c₄ ^ 3| = |W.c₄| ^ 3 := abs_pow _ _
  have h3 := le_abs_self (W.c₄ ^ 3)
  have h4 := neg_abs_le (W.c₄ ^ 3)
  have core_arithmetic_eq_lem_23628 := sq_nonneg W.c₆
  have m1 := le_max_left (|W.c₄| ^ 3) (W.c₆ ^ 2)
  have log_sum_prod_exists_lem := le_max_right (|W.c₄| ^ 3) (W.c₆ ^ 2)
  rw [ha] at h3 h4
  rw [abs_le]
  constructor <;> linarith

private lemma abs_eq_lem_944 (W : WeierstrassCurve ℤ) :
    normDef (W.map (Int.castRingHom ℂ)) = ((max (|W.c₄| ^ 3) (W.c₆ ^ 2) : ℤ) : ℝ) := by
  simp only [normDef, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, eq_intCast,
    Complex.norm_intCast]
  push_cast
  rw [sq_abs]

private lemma norm_abs_eq_lem_4 (W : WeierstrassCurve ℤ) :
    ‖(W.map (Int.castRingHom ℂ)).Δ‖ = ((|W.Δ| : ℤ) : ℝ) := by
  rw [WeierstrassCurve.map_Δ, eq_intCast, Complex.norm_intCast]
  push_cast
  rfl

private lemma log_le_lem_1452 {δ s : ℝ} (prop_fld_1244 : 0 < δ) (hδ1 : δ ≤ 1) (hs : 0 ≤ s) :
    log (1 + s) ≤ δ * s - log δ := by
  have he : 1 + s ≤ exp (δ * s) / δ := by
    rw [le_div_iff₀ prop_fld_1244]
    have := add_one_le_exp (δ * s)
    nlinarith
  calc log (1 + s) ≤ log (exp (δ * s) / δ) := log_le_log (by linarith) he
    _ = δ * s - log δ := by rw [log_div (exp_pos _).ne' prop_fld_1244.ne', log_exp]

theorem abelian_heights_eq_lem_1974 : IsAbelianHeightsEqPred208 := by
  intro h_le_hyp_4390 hUp h_step_hyp_3342 δ' prop_fld_1140
  obtain ⟨C0, val_fld_5594⟩ := hUp
  set δ : ℝ := min δ' 1 / 100 with hδ
  have prop_fld_1244 : 0 < δ := by positivity
  have hδ1 : 100 * δ ≤ 1 := by rw [hδ]; have := min_le_right δ' 1; linarith
  have hδ2 : 100 * δ ≤ δ' := by rw [hδ]; have := min_le_left δ' 1; linarith
  obtain ⟨C1, val_fld_5610⟩ := h_step_hyp_3342 δ prop_fld_1244
  set K : ℝ := log (max C0 1) + 2 * C1 - log δ with hK
  refine ⟨exp (12 * |K|), fun W hΔ artin_galois_exists_of_submodule_matrix_lem => ?_⟩
  have hM := abs_le_lem_2074 W
  have h_abs_le_hyp_96 : (1 : ℤ) ≤ |W.Δ| := Int.one_le_abs hΔ
  have h_le_hyp_5150 := abs_eq_lem_944 W
  have h_eq_hyp_662 := norm_abs_eq_lem_4 W
  set CoreArithmeticNs2090 := W.map (Int.castRingHom ℂ)
  set S := normDef CoreArithmeticNs2090
  have hS1 : 1 ≤ S := by rw [h_le_hyp_5150]; exact_mod_cast h_abs_le_hyp_96.trans hM
  have hS0 : 0 < S := by linarith
  have h_norm_le_hyp_72 : 1 ≤ ‖CoreArithmeticNs2090.Δ‖ := by rw [h_eq_hyp_662]; exact_mod_cast h_abs_le_hyp_96
  have h_norm_le_hyp_176 : ‖CoreArithmeticNs2090.Δ‖ ≤ S := by rw [h_eq_hyp_662, h_le_hyp_5150]; exact_mod_cast hM
  have h_ne_zero_hyp_32 : CoreArithmeticNs2090.Δ ≠ 0 := by
    intro h
    rw [h, norm_zero] at h_norm_le_hyp_72
    linarith
  set A := curveArea CoreArithmeticNs2090
  have hp : 0 < S ^ (-(1 / 6 : ℝ)) := rpow_pos_of_pos hS0 _
  have h_ne_zero_hyp_1368 : 0 < A := lt_of_lt_of_le hp (h_le_hyp_4390 CoreArithmeticNs2090 h_ne_zero_hyp_32)
  set s := log S with hs
  have hs0 : 0 ≤ s := log_nonneg hS1
  have polynomial_rings_eq_lem_774 : 1 ≤ S / ‖CoreArithmeticNs2090.Δ‖ := by rw [le_div_iff₀ (by linarith)]; linarith
  have polynomial_rings_eq_lem_1442 : 0 ≤ log (S / ‖CoreArithmeticNs2090.Δ‖) := log_nonneg polynomial_rings_eq_lem_774
  have hqs : log (S / ‖CoreArithmeticNs2090.Δ‖) ≤ s := log_le_log (by linarith) (div_le_self hS0.le h_norm_le_hyp_72)
  have h_not_hyp_8 : A ≤ max C0 1 * (S ^ (-(1 / 6 : ℝ)) * (1 + s)) := by
    calc A ≤ C0 * S ^ (-(1 / 6 : ℝ)) * (1 + log (S / ‖CoreArithmeticNs2090.Δ‖)) := val_fld_5594 CoreArithmeticNs2090 h_ne_zero_hyp_32
      _ = C0 * (S ^ (-(1 / 6 : ℝ)) * (1 + log (S / ‖CoreArithmeticNs2090.Δ‖))) := by ring
      _ ≤ max C0 1 * (S ^ (-(1 / 6 : ℝ)) * (1 + s)) := by
        apply mul_le_mul (le_max_left _ _) _ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left (by linarith) hp.le
  have h_log_le_hyp_1004 : log A ≤ log (max C0 1) + -(1 / 6) * s + log (1 + s) := by
    have hm : 0 < max C0 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    calc log A ≤ log (max C0 1 * (S ^ (-(1 / 6 : ℝ)) * (1 + s))) := log_le_log h_ne_zero_hyp_1368 h_not_hyp_8
      _ = log (max C0 1) + -(1 / 6) * s + log (1 + s) := by
        rw [log_mul hm.ne' (by positivity), log_mul hp.ne' (by positivity), log_rpow hS0]
        ring
  have val_fld_1682 := log_le_lem_1452 prop_fld_1244 (by linarith) hs0
  have hN1 : (1 : ℝ) ≤ abelianHeightsDef_422 W := by exact_mod_cast abelian_heights_lt_lem_28 W.c₄ W.Δ
  have hN : 0 < (abelianHeightsDef_422 W : ℝ) := by linarith
  set n := log (abelianHeightsDef_422 W : ℝ) with hn
  have core_arithmetic_le_lem_1142 : 0 ≤ n := log_nonneg hN1
  have hF : -(1 / 2) * log A ≤ (1 / 2 + δ) * n + C1 := val_fld_5610 W hΔ artin_galois_exists_of_submodule_matrix_lem
  have matrixLinearDef_1242 : (1 / 6 - δ) * s ≤ (1 + 2 * δ) * n + K := by rw [hK]; linarith
  have h_le_hyp_14488 := le_abs_self K
  have key : (1 / 6 - δ) * s ≤ (1 / 6 - δ) * ((6 + δ') * n + 12 * |K|) := by
    nlinarith [mul_nonneg (mul_nonneg core_arithmetic_le_lem_1142 (sub_nonneg.2 hδ2)) (by linarith : (0 : ℝ) ≤ 1 / 6 - δ),
      mul_nonneg (abs_nonneg K) (by linarith : (0 : ℝ) ≤ 1 - 12 * δ),
      mul_nonneg (mul_nonneg prop_fld_1244.le core_arithmetic_le_lem_1142) (by linarith : (0 : ℝ) ≤ 26 / 3 - 100 * δ)]
  have hsle : s ≤ (6 + δ') * n + 12 * |K| :=
    le_of_mul_le_mul_left key (by linarith)
  rw [max_eq_left hM, ← h_le_hyp_5150, rpow_def_of_pos hN, ← exp_add, ← exp_log hS0]
  exact exp_le_exp.mpr (by rw [← hs, ← hn]; linarith)

end Corollaries
