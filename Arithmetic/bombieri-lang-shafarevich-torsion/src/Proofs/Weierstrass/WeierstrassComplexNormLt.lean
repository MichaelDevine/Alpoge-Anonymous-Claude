module
public import Proofs.Weierstrass.MeasureIntegrableIntegral

@[expose] public section

namespace AuxNs3019

open Real

private lemma aux_lt_lem_240 (x k : ℤ) : 0 < prodDef_40 x k := by
  unfold prodDef_40
  refine Finset.prod_pos fun p hp => ?_
  have hp0 := (Nat.prime_of_mem_primeFactors hp).pos
  split_ifs <;> positivity

private lemma le_of_weierstrass_lem_24 (W : WeierstrassCurve ℤ) :
    |W.Δ| ≤ max (|W.c₄| ^ 3) (W.c₆ ^ 2) := by
  have hc : 1728 * W.Δ = W.c₄ ^ 3 - W.c₆ ^ 2 := W.c_relation
  have ha : |W.c₄ ^ 3| = |W.c₄| ^ 3 := abs_pow _ _
  have h3 := le_abs_self (W.c₄ ^ 3)
  have h4 := neg_abs_le (W.c₄ ^ 3)
  have aux_sym_10106 := sq_nonneg W.c₆
  have m1 := le_max_left (|W.c₄| ^ 3) (W.c₆ ^ 2)
  have aux_sym_1112 := le_max_right (|W.c₄| ^ 3) (W.c₆ ^ 2)
  rw [ha] at h3 h4
  rw [abs_le]
  constructor <;> linarith

private lemma complex_of_weierstrass_lem_2 (W : WeierstrassCurve ℤ) :
    auxDef_564 (W.map (Int.castRingHom ℂ)) = ((max (|W.c₄| ^ 3) (W.c₆ ^ 2) : ℤ) : ℝ) := by
  simp only [auxDef_564, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, eq_intCast,
    Complex.norm_intCast]
  push_cast
  rw [sq_abs]

private lemma complex_norm_eq_of_weierstrass_lem_2 (W : WeierstrassCurve ℤ) :
    ‖(W.map (Int.castRingHom ℂ)).Δ‖ = ((|W.Δ| : ℤ) : ℝ) := by
  rw [WeierstrassCurve.map_Δ, eq_intCast, Complex.norm_intCast]
  push_cast
  rfl

private lemma log_le_lem_782 {δ s : ℝ} (aux_sym_6035 : 0 < δ) (hδ1 : δ ≤ 1) (hs : 0 ≤ s) :
    log (1 + s) ≤ δ * s - log δ := by
  have he : 1 + s ≤ exp (δ * s) / δ := by
    rw [le_div_iff₀ aux_sym_6035]
    have := add_one_le_exp (δ * s)
    nlinarith
  calc log (1 + s) ≤ log (exp (δ * s) / δ) := log_le_log (by linarith) he
    _ = δ * s - log δ := by rw [log_div (exp_pos _).ne' aux_sym_6035.ne', log_exp]

theorem aux_lem_20211 : auxDef_2653 := by
  intro h_step_16022 hUp h_step_2900 δ' aux_sym_5513
  obtain ⟨C0, aux_sym_9176⟩ := hUp
  set δ : ℝ := min δ' 1 / 100 with hδ
  have aux_sym_6035 : 0 < δ := by positivity
  have hδ1 : 100 * δ ≤ 1 := by rw [hδ]; have := min_le_right δ' 1; linarith
  have hδ2 : 100 * δ ≤ δ' := by rw [hδ]; have := min_le_left δ' 1; linarith
  obtain ⟨C1, aux_sym_9197⟩ := h_step_2900 δ aux_sym_6035
  set K : ℝ := log (max C0 1) + 2 * C1 - log δ with hK
  refine ⟨exp (12 * |K|), fun W hΔ aux_sym_2099 => ?_⟩
  have hM := le_of_weierstrass_lem_24 W
  have h_step_16249 : (1 : ℤ) ≤ |W.Δ| := Int.one_le_abs hΔ
  have h_step_18485 := complex_of_weierstrass_lem_2 W
  have h_step_4034 := complex_norm_eq_of_weierstrass_lem_2 W
  set aux_sym_5576 := W.map (Int.castRingHom ℂ)
  set S := auxDef_564 aux_sym_5576
  have hS1 : 1 ≤ S := by rw [h_step_18485]; exact_mod_cast h_step_16249.trans hM
  have hS0 : 0 < S := by linarith
  have h_step_22790 : 1 ≤ ‖aux_sym_5576.Δ‖ := by rw [h_step_4034]; exact_mod_cast h_step_16249
  have h_step_54771 : ‖aux_sym_5576.Δ‖ ≤ S := by rw [h_step_4034, h_step_18485]; exact_mod_cast hM
  have h_step_1000 : aux_sym_5576.Δ ≠ 0 := by
    intro h
    rw [h, norm_zero] at h_step_22790
    linarith
  set A := curveArea_2 aux_sym_5576
  have hp : 0 < S ^ (-(1 / 6 : ℝ)) := rpow_pos_of_pos hS0 _
  have h_step_37854 : 0 < A := lt_of_lt_of_le hp (h_step_16022 aux_sym_5576 h_step_1000)
  set s := log S with hs
  have hs0 : 0 ≤ s := log_nonneg hS1
  have aux_sym_1386 : 1 ≤ S / ‖aux_sym_5576.Δ‖ := by rw [le_div_iff₀ (by linarith)]; linarith
  have aux_sym_2439 : 0 ≤ log (S / ‖aux_sym_5576.Δ‖) := log_nonneg aux_sym_1386
  have hqs : log (S / ‖aux_sym_5576.Δ‖) ≤ s := log_le_log (by linarith) (div_le_self hS0.le h_step_22790)
  have h_step_1139 : A ≤ max C0 1 * (S ^ (-(1 / 6 : ℝ)) * (1 + s)) := by
    calc A ≤ C0 * S ^ (-(1 / 6 : ℝ)) * (1 + log (S / ‖aux_sym_5576.Δ‖)) := aux_sym_9176 aux_sym_5576 h_step_1000
      _ = C0 * (S ^ (-(1 / 6 : ℝ)) * (1 + log (S / ‖aux_sym_5576.Δ‖))) := by ring
      _ ≤ max C0 1 * (S ^ (-(1 / 6 : ℝ)) * (1 + s)) := by
        apply mul_le_mul (le_max_left _ _) _ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left (by linarith) hp.le
  have h_step_46586 : log A ≤ log (max C0 1) + -(1 / 6) * s + log (1 + s) := by
    have hm : 0 < max C0 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    calc log A ≤ log (max C0 1 * (S ^ (-(1 / 6 : ℝ)) * (1 + s))) := log_le_log h_step_37854 h_step_1139
      _ = log (max C0 1) + -(1 / 6) * s + log (1 + s) := by
        rw [log_mul hm.ne' (by positivity), log_mul hp.ne' (by positivity), log_rpow hS0]
        ring
  have aux_sym_2961 := log_le_lem_782 aux_sym_6035 (by linarith) hs0
  have hN1 : (1 : ℝ) ≤ aux_sym_5228 W := by exact_mod_cast aux_lt_lem_240 W.c₄ W.Δ
  have hN : 0 < (aux_sym_5228 W : ℝ) := by linarith
  set n := log (aux_sym_5228 W : ℝ) with hn
  have aux_sym_1930 : 0 ≤ n := log_nonneg hN1
  have hF : -(1 / 2) * log A ≤ (1 / 2 + δ) * n + C1 := aux_sym_9197 W hΔ aux_sym_2099
  have aux_sym_8385 : (1 / 6 - δ) * s ≤ (1 + 2 * δ) * n + K := by rw [hK]; linarith
  have h_step_52409 := le_abs_self K
  have key : (1 / 6 - δ) * s ≤ (1 / 6 - δ) * ((6 + δ') * n + 12 * |K|) := by
    nlinarith [mul_nonneg (mul_nonneg aux_sym_1930 (sub_nonneg.2 hδ2)) (by linarith : (0 : ℝ) ≤ 1 / 6 - δ),
      mul_nonneg (abs_nonneg K) (by linarith : (0 : ℝ) ≤ 1 - 12 * δ),
      mul_nonneg (mul_nonneg aux_sym_6035.le aux_sym_1930) (by linarith : (0 : ℝ) ≤ 26 / 3 - 100 * δ)]
  have hsle : s ≤ (6 + δ') * n + 12 * |K| :=
    le_of_mul_le_mul_left key (by linarith)
  rw [max_eq_left hM, ← h_step_18485, rpow_def_of_pos hN, ← exp_add, ← exp_log hS0]
  exact exp_le_exp.mpr (by rw [← hs, ← hn]; linarith)

end AuxNs3019
