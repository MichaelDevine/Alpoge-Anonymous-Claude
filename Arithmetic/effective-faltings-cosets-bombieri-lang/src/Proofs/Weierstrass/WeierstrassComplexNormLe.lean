module
public import Proofs.Weierstrass.WeierstrassCoprimeComplex

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real

private theorem le_of_weierstrass_lem_13 (W : WeierstrassCurve ℤ) :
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

private theorem complex_of_weierstrass_lem (W : WeierstrassCurve ℤ) :
    auxDef_564 (W.map (Int.castRingHom ℂ)) = ((max (|W.c₄| ^ 3) (W.c₆ ^ 2) : ℤ) : ℝ) := by
  simp only [auxDef_564, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, eq_intCast,
    Complex.norm_intCast]
  push_cast
  rw [sq_abs]

private theorem complex_norm_eq_of_weierstrass_lem (W : WeierstrassCurve ℤ) :
    ‖(W.map (Int.castRingHom ℂ)).Δ‖ = ((|W.Δ| : ℤ) : ℝ) := by
  rw [WeierstrassCurve.map_Δ, eq_intCast, Complex.norm_intCast]
  push_cast
  rfl

private theorem log_le_lem_479 {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) :
    log (1 + t) ≤ ε * (1 + t) - 1 - log ε := by
  have h := log_le_sub_one_of_pos (mul_pos hε (by linarith : (0 : ℝ) < 1 + t))
  rw [log_mul hε.ne' (by linarith)] at h
  linarith

private theorem complex_log_le_of_weierstrass_lem_2 (h_step_16022 : weierstrassComplexDef) (C₀ : ℝ)
    (hC₀ : ∀ W : WeierstrassCurve ℂ, W.Δ ≠ 0 →
      curveArea_2 W ≤ C₀ * auxDef_564 W ^ (-(1 / 6 : ℝ)) * (1 + log (auxDef_564 W / ‖W.Δ‖)))
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    0 ≤ log (auxDef_564 (W.map (Int.castRingHom ℂ))) ∧
      log (auxDef_564 (W.map (Int.castRingHom ℂ))) / 12 - 1 / 2 * log C₀ -
          1 / 2 * log (1 + log (auxDef_564 (W.map (Int.castRingHom ℂ)))) ≤
        faltingsHeightIntInternal W := by
  have hM := le_of_weierstrass_lem_13 W
  have h_step_16249 : (1 : ℤ) ≤ |W.Δ| := Int.one_le_abs hΔ
  have h_step_18485 := complex_of_weierstrass_lem W
  have h_step_4034 := complex_norm_eq_of_weierstrass_lem W
  unfold faltingsHeightIntInternal
  set aux_sym_5576 := W.map (Int.castRingHom ℂ) with h_step_28534
  set S := auxDef_564 aux_sym_5576 with hS
  have hS1 : 1 ≤ S := by rw [h_step_18485]; exact_mod_cast h_step_16249.trans hM
  have hS0 : 0 < S := by linarith
  have h_step_22790 : 1 ≤ ‖aux_sym_5576.Δ‖ := by rw [h_step_4034]; exact_mod_cast h_step_16249
  have h_step_54771 : ‖aux_sym_5576.Δ‖ ≤ S := by rw [h_step_4034, h_step_18485]; exact_mod_cast hM
  have h_step_1000 : aux_sym_5576.Δ ≠ 0 := by
    intro h
    rw [h, norm_zero] at h_step_22790
    linarith
  have hp : 0 < S ^ (-(1 / 6 : ℝ)) := rpow_pos_of_pos hS0 _
  have h_step_37854 : 0 < curveArea_2 aux_sym_5576 := lt_of_lt_of_le hp (h_step_16022 aux_sym_5576 h_step_1000)
  have hs0 : 0 ≤ log S := log_nonneg hS1
  have aux_sym_1386 : 1 ≤ S / ‖aux_sym_5576.Δ‖ := by rw [le_div_iff₀ (by linarith)]; linarith
  have aux_sym_2439 : 0 ≤ log (S / ‖aux_sym_5576.Δ‖) := log_nonneg aux_sym_1386
  have hqs : log (S / ‖aux_sym_5576.Δ‖) ≤ log S := log_le_log (by linarith) (div_le_self hS0.le h_step_22790)
  have h_step_1139 := hC₀ aux_sym_5576 h_step_1000
  have aux_sym_9176 : 0 < C₀ := by
    by_contra hlt
    have hneg : C₀ ≤ 0 := not_lt.mp hlt
    have : C₀ * S ^ (-(1 / 6 : ℝ)) * (1 + log (S / ‖aux_sym_5576.Δ‖)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hneg hp.le) (by linarith)
    linarith
  have h_step_46586 : log (curveArea_2 aux_sym_5576) ≤ log C₀ + -(1 / 6) * log S + log (1 + log S) := by
    calc log (curveArea_2 aux_sym_5576) ≤ log (C₀ * S ^ (-(1 / 6 : ℝ)) * (1 + log (S / ‖aux_sym_5576.Δ‖))) :=
          log_le_log h_step_37854 h_step_1139
      _ = log C₀ + -(1 / 6) * log S + log (1 + log (S / ‖aux_sym_5576.Δ‖)) := by
          rw [log_mul (mul_pos aux_sym_9176 hp).ne' (by linarith), log_mul aux_sym_9176.ne' hp.ne',
            log_rpow hS0]
      _ ≤ log C₀ + -(1 / 6) * log S + log (1 + log S) := by
          have := log_le_log (by linarith) (by linarith : 1 + log (S / ‖aux_sym_5576.Δ‖) ≤ 1 + log S)
          linarith
  exact ⟨hs0, by linarith⟩

private theorem complex_log_le_of_weierstrass_lem_4 (W : WeierstrassCurve ℤ) (c : ℕ) (hc : 0 < c)
    (h_step_8279 : (c : ℤ) ^ 2 ≤ 2 * |W.c₄|) :
    6 * log c - log 8 ≤ log (auxDef_564 (W.map (Int.castRingHom ℂ))) := by
  have h_step_18485 := complex_of_weierstrass_lem W
  have hcR : ((c : ℝ)) ^ 2 ≤ 2 * |(W.c₄ : ℝ)| := by exact_mod_cast h_step_8279
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  have aux_sym_10106 : ((c : ℝ) ^ 2) ^ 3 ≤ (2 * |(W.c₄ : ℝ)|) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hcR 3
  have hm : |(W.c₄ : ℝ)| ^ 3 ≤ auxDef_564 (W.map (Int.castRingHom ℂ)) := by
    rw [h_step_18485]
    have := le_max_left (|W.c₄| ^ 3) (W.c₆ ^ 2)
    exact_mod_cast this
  have hle : (c : ℝ) ^ 6 ≤ 8 * auxDef_564 (W.map (Int.castRingHom ℂ)) := by
    have : ((c : ℝ) ^ 2) ^ 3 = (c : ℝ) ^ 6 := by ring
    have h2 : (2 * |(W.c₄ : ℝ)|) ^ 3 = 8 * |(W.c₄ : ℝ)| ^ 3 := by ring
    linarith
  have hS0 : 0 < auxDef_564 (W.map (Int.castRingHom ℂ)) := by
    have : 0 < (c : ℝ) ^ 6 := by positivity
    linarith
  have := log_le_log (by positivity) hle
  rw [log_pow, log_mul (by norm_num) hS0.ne'] at this
  push_cast at this
  linarith

theorem aux_lem_29954 : auxDef_3498 := by
  intro h_step_45995 h_step_16022 hUp η hη a b c ha hb hab habc
  set ε : ℝ := η / (6 * (2 + η)) with hε
  have hε0 : 0 < ε := by positivity
  set K : ℝ := 1 / 2 * log (1152 * π) + ε / 2 - 1 / 2 - 1 / 2 * log ε with hK
  obtain ⟨W, hΔ, aux_sym_2099, -, h_step_8279, h_step_28198⟩ := h_step_45995 a b c ha hb hab habc
  refine ⟨W, hΔ, aux_sym_2099, h_step_28198, ?_⟩
  obtain ⟨hs0, hh⟩ := complex_log_le_of_weierstrass_lem_2 h_step_16022 (1152 * π) hUp W hΔ
  have hc : 0 < c := by omega
  have h_step_13127 := complex_log_le_of_weierstrass_lem_4 W c hc h_step_8279
  set t := log (auxDef_564 (W.map (Int.castRingHom ℂ))) with ht
  have hl := log_le_lem_479 hε0 hs0
  have hk : (2 + η) * (1 / 12 - ε / 2) = 1 / 6 := by
    rw [hε]
    field_simp
    ring
  have aux_sym_8385 : (1 / 12 - ε / 2) * t - K ≤ faltingsHeightIntInternal W := by
    rw [hK]
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left aux_sym_8385 (by linarith : (0 : ℝ) ≤ 2 + η)
  have heq : (2 + η) * ((1 / 12 - ε / 2) * t - K) = t / 6 - (2 + η) * K := by
    rw [mul_sub, ← mul_assoc, hk]
    ring
  rw [heq] at hmul
  linarith

end AuxNs3019
