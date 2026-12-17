module
public import Proofs.Weierstrass.MeasureIntegrableIntegral

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real

private lemma aux_eq_lem_11234 {x : ℝ} (hx : 0 ≤ x) (e : ℝ) :
    (x ^ (e / 6)) ^ 6 = x ^ e := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1
  push_cast
  ring

private lemma aux_lem_30758 {A r : ℝ} (ε : ℝ) (hA : 0 ≤ A) (hr : 0 ≤ r) :
    ((8 * A) ^ (1 / 6 : ℝ) * 4 ^ (1 + ε) * r ^ (1 + ε)) ^ 6 =
      8 * A * (4 * r) ^ (6 + 6 * ε) := by
  have h_step_21241 : ((8 * A) ^ (1 / 6 : ℝ)) ^ 6 = 8 * A := by
    rw [aux_eq_lem_11234 (by positivity) 1, Real.rpow_one]
  have h4 : ((4 : ℝ) ^ (1 + ε)) ^ 6 = 4 ^ (6 + 6 * ε) := by
    rw [show 1 + ε = (6 + 6 * ε) / 6 by ring, aux_eq_lem_11234 (by norm_num)]
  have h_step_40262 : (r ^ (1 + ε)) ^ 6 = r ^ (6 + 6 * ε) := by
    rw [show 1 + ε = (6 + 6 * ε) / 6 by ring, aux_eq_lem_11234 hr]
  rw [mul_pow, mul_pow, h_step_21241, h4, h_step_40262, Real.mul_rpow (by norm_num) hr]
  ring

theorem aux_lem_29924 : auxDef_1445 := by
  intro h_step_2900 h_step_40194 ε hε
  obtain ⟨C, hC⟩ := h_step_40194 (6 * ε) (by positivity)
  refine ⟨(8 * |C|) ^ (1 / 6 : ℝ) * 4 ^ (1 + ε), ?_⟩
  intro a b c ha hb hab habc
  obtain ⟨W, hΔ, aux_sym_2099, hc₄, hN⟩ := h_step_2900 a b c ha hb hab habc
  have hS := hC W hΔ aux_sym_2099
  have hr : (0 : ℝ) ≤ (aux_sym_9553 (a * b * c) : ℝ) := Nat.cast_nonneg _
  have hc : (c : ℝ) ^ 6 ≤ 8 * |(W.c₄ : ℝ)| ^ 3 := by
    have h2 : (c : ℝ) ^ 2 ≤ 2 * |(W.c₄ : ℝ)| := by exact_mod_cast hc₄
    calc (c : ℝ) ^ 6 = ((c : ℝ) ^ 2) ^ 3 := by ring
      _ ≤ (2 * |(W.c₄ : ℝ)|) ^ 3 := pow_le_pow_left₀ (by positivity) h2 3
      _ = 8 * |(W.c₄ : ℝ)| ^ 3 := by ring
  have h_step_16867 : |(W.c₄ : ℝ)| ^ 3 ≤ C * (aux_sym_5228 W : ℝ) ^ (6 + 6 * ε) := by
    refine le_trans ?_ hS
    have hmax : |W.c₄| ^ 3 ≤ max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) |W.Δ| :=
      le_trans (le_max_left _ _) (le_max_left _ _)
    exact_mod_cast hmax
  have hN' : (aux_sym_5228 W : ℝ) ≤ 4 * (aux_sym_9553 (a * b * c) : ℝ) := by exact_mod_cast hN
  have h_step_12645 : C * (aux_sym_5228 W : ℝ) ^ (6 + 6 * ε) ≤
      |C| * (4 * (aux_sym_9553 (a * b * c) : ℝ)) ^ (6 + 6 * ε) :=
    calc C * (aux_sym_5228 W : ℝ) ^ (6 + 6 * ε)
        ≤ |C| * (aux_sym_5228 W : ℝ) ^ (6 + 6 * ε) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ ≤ |C| * (4 * (aux_sym_9553 (a * b * c) : ℝ)) ^ (6 + 6 * ε) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) hN' (by positivity)) (abs_nonneg C)
  have aux_sym_10106 : (c : ℝ) ^ 6 ≤
      ((8 * |C|) ^ (1 / 6 : ℝ) * 4 ^ (1 + ε) * (aux_sym_9553 (a * b * c) : ℝ) ^ (1 + ε)) ^ 6 := by
    rw [aux_lem_30758 ε (abs_nonneg C) hr]
    linarith
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 aux_sym_10106

end AuxNs3019

