module
public import Proofs.Weierstrass.MeasureIntegrableIntegral

public section

namespace AuxNs3019

open aux_sym_4157 Real

private lemma complex_of_weierstrass_lem (W : WeierstrassCurve ℤ) :
    auxDef_564 (W.map (Int.castRingHom ℂ)) = max (|(W.c₄ : ℝ)| ^ 3) ((W.c₆ : ℝ) ^ 2) := by
  simp [auxDef_564, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, Complex.norm_intCast,
    sq_abs]

private lemma le_of_weierstrass_lem_11 (W : WeierstrassCurve ℤ) :
    1728 * |(W.Δ : ℝ)| ≤ 2 * max (|(W.c₄ : ℝ)| ^ 3) ((W.c₆ : ℝ) ^ 2) := by
  have hrel : (1728 : ℝ) * W.Δ = (W.c₄ : ℝ) ^ 3 - (W.c₆ : ℝ) ^ 2 := by
    exact_mod_cast W.c_relation
  have h1 : 1728 * |(W.Δ : ℝ)| ≤ |(W.c₄ : ℝ)| ^ 3 + (W.c₆ : ℝ) ^ 2 := by
    calc 1728 * |(W.Δ : ℝ)| = |(W.c₄ : ℝ) ^ 3 - (W.c₆ : ℝ) ^ 2| := by
          rw [← hrel, abs_mul]; norm_num
      _ ≤ |(W.c₄ : ℝ) ^ 3| + |(W.c₆ : ℝ) ^ 2| := abs_sub _ _
      _ = |(W.c₄ : ℝ)| ^ 3 + (W.c₆ : ℝ) ^ 2 := by rw [abs_pow, abs_pow, sq_abs]
  have h2 := le_max_left (|(W.c₄ : ℝ)| ^ 3) ((W.c₆ : ℝ) ^ 2)
  have h3 := le_max_right (|(W.c₄ : ℝ)| ^ 3) ((W.c₆ : ℝ) ^ 2)
  linarith

private lemma complex_log_le_of_weierstrass_lem_3 (hA : weierstrassComplexDef) (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (hs : 0 < auxDef_564 (W.map (Int.castRingHom ℂ))) :
    faltingsHeightIntInternal W ≤ (1 / 12) * log (auxDef_564 (W.map (Int.castRingHom ℂ))) := by
  set V := W.map (Int.castRingHom ℂ)
  have h_step_4293 : V.Δ ≠ 0 := by simpa [V, WeierstrassCurve.map_Δ] using hΔ
  have aux_sym_8976 := hA V h_step_4293
  have hpos : 0 < auxDef_564 V ^ (-(1 / 6 : ℝ)) := rpow_pos_of_pos hs _
  have aux_sym_5417 := log_le_log hpos aux_sym_8976
  rw [log_rpow hs] at aux_sym_5417
  unfold faltingsHeightIntInternal
  linarith

theorem aux_lem_22029 : auxDef_4954 := by
  intro hA hG ε K hε hε' hK hN W hΔ aux_sym_2099
  have hS := hG ε K hε hε' hK hN W hΔ aux_sym_2099
  set s := auxDef_564 (W.map (Int.castRingHom ℂ))
  have hsize : s = max (|(W.c₄ : ℝ)| ^ 3) ((W.c₆ : ℝ) ^ 2) := complex_of_weierstrass_lem W
  have h_step_48108 : 0 < |(W.Δ : ℝ)| := abs_pos.mpr (by exact_mod_cast hΔ)
  have hs : 0 < s := by
    have := le_of_weierstrass_lem_11 W
    rw [← hsize] at this
    linarith
  have hM :
      s ≤ 6 ^ 12 * (K * (36 * (aux_sym_5228 W : ℝ)) ^ (1 + ε)) ^ (6 / (1 - 5 * ε)) := by
    refine le_trans ?_ hS
    rw [hsize]
    push_cast
    exact le_max_left _ _
  have h5 : 0 < 1 - 5 * ε := by linarith
  have aux_sym_6804 : 0 < (aux_sym_5228 W : ℝ) := by
    rcases (Nat.cast_nonneg (aux_sym_5228 W) : (0 : ℝ) ≤ _).lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h, mul_zero, zero_rpow (by linarith), mul_zero,
        zero_rpow (div_pos (by norm_num) h5).ne', mul_zero] at hM
      linarith
  have h_step_48463 : 0 < 36 * (aux_sym_5228 W : ℝ) := by positivity
  have hK0 : 0 < K := by linarith
  have hX : 0 < K * (36 * (aux_sym_5228 W : ℝ)) ^ (1 + ε) := mul_pos hK0 (rpow_pos_of_pos h_step_48463 _)
  have aux_sym_5417 := log_le_log hs hM
  rw [log_mul (by positivity) (rpow_pos_of_pos hX _).ne', log_rpow hX, log_mul hK0.ne'
    (rpow_pos_of_pos h_step_48463 _).ne', log_rpow h_step_48463, log_pow] at aux_sym_5417
  have hh := complex_log_le_of_weierstrass_lem_3 hA W hΔ hs
  have key : (1 / 12 : ℝ) * (↑(12 : ℕ) * log 6 + 6 / (1 - 5 * ε) *
      (log K + (1 + ε) * log (36 * (aux_sym_5228 W : ℝ)))) =
      log 6 + (log K + (1 + ε) * log (36 * (aux_sym_5228 W : ℝ))) / (2 * (1 - 5 * ε)) := by
    field_simp
    push_cast
    ring
  linarith [key]

end AuxNs3019
