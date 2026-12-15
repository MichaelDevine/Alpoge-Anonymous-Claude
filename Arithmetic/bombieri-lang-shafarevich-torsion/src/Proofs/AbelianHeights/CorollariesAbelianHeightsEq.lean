module
public import Proofs.AbelianHeights.CorollariesNumberFieldTwoCubic

public section

namespace Corollaries

open MeasureTheory

private lemma abelian_heights_eq_lem_2236 (W : WeierstrassCurve ℝ) (x : ℝ) :
    twoCubic W x = 4 * (x + W.b₂ / 12) ^ 3 - W.c₄ / 12 * (x + W.b₂ / 12) - W.c₆ / 216 := by
  simp only [twoCubic, WeierstrassCurve.c₄, WeierstrassCurve.c₆]
  ring

private lemma abs_lt_lem_16 (W : WeierstrassCurve ℝ) (hΔ : W.Δ ≠ 0) :
    0 < max (|W.c₄| ^ 3) (W.c₆ ^ 2) := by
  by_cases h4 : W.c₄ = 0
  · have core_arithmetic_eq_lem_23628 : W.c₆ ≠ 0 := by
      intro core_arithmetic_eq_lem_23628
      apply hΔ
      have h := W.c_relation
      rw [h4, core_arithmetic_eq_lem_23628] at h
      linarith
    exact lt_max_of_lt_right (by positivity)
  · exact lt_max_of_lt_left (by positivity)

private lemma abelian_heights_le_of_abs_lem_4 (W : WeierstrassCurve ℝ) {s x : ℝ} (hs : 0 < s)
    (h4 : |W.c₄| ≤ s ^ 4) (core_arithmetic_eq_lem_23628 : |W.c₆| ≤ s ^ 6)
    (hx : x ∈ Set.Icc (s ^ 2 - W.b₂ / 12) (2 * s ^ 2 - W.b₂ / 12)) :
    0 < twoCubic W x ∧ twoCubic W x ≤ 36 * s ^ 6 := by
  rw [abelian_heights_eq_lem_2236]
  set X := x + W.b₂ / 12 with hX
  have hX1 : s ^ 2 ≤ X := by linarith [hx.1]
  have hX2 : X ≤ 2 * s ^ 2 := by linarith [hx.2]
  have det_eq_lem_132 : 0 < s ^ 2 := by positivity
  have h_step_hyp_61424 : 0 < X := lt_of_lt_of_le det_eq_lem_132 hX1
  have h_eq_hyp_1426 : |W.c₄ * X| ≤ s ^ 4 * (2 * s ^ 2) := by
    rw [abs_mul, abs_of_pos h_step_hyp_61424]
    exact mul_le_mul h4 hX2 h_step_hyp_61424.le (by positivity)
  have h_eq_hyp_458 := abs_le.1 h_eq_hyp_1426
  have h_eq_hyp_4240 := abs_le.1 core_arithmetic_eq_lem_23628
  have h_le_hyp_4114 : (s ^ 2) ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ det_eq_lem_132.le hX1 3
  have h_le_hyp_1402 : X ^ 3 ≤ (2 * s ^ 2) ^ 3 := pow_le_pow_left₀ h_step_hyp_61424.le hX2 3
  have h_lt_hyp_2168 : 0 < s ^ 6 := by positivity
  constructor
  · nlinarith
  · nlinarith

theorem abelian_heights_eq_lem_758 : IsAbelianHeightsEqPred590 := by
  intro hInt W hΔ
  set M := max (|W.c₄| ^ 3) (W.c₆ ^ 2) with hM
  have h_lt_hyp_2154 : 0 < M := abs_lt_lem_16 W hΔ
  set s := M ^ (1 / 12 : ℝ) with h_step_hyp_2560
  have hs : 0 < s := Real.rpow_pos_of_pos h_lt_hyp_2154 _
  have h_step_hyp_28532 : s ^ 12 = M := by
    rw [h_step_hyp_2560, ← Real.rpow_natCast, ← Real.rpow_mul h_lt_hyp_2154.le]
    norm_num
  have hneg : M ^ (-(1 / 12 : ℝ)) = s⁻¹ := Real.rpow_neg h_lt_hyp_2154.le _
  have h4 : |W.c₄| ≤ s ^ 4 := by
    have h : |W.c₄| ^ 3 ≤ (s ^ 4) ^ 3 := by
      rw [← pow_mul, h_step_hyp_28532]
      exact le_max_left _ _
    exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (by norm_num)).1 h
  have core_arithmetic_eq_lem_23628 : |W.c₆| ≤ s ^ 6 := by
    have h : |W.c₆| ^ 2 ≤ (s ^ 6) ^ 2 := by
      rw [← pow_mul, h_step_hyp_28532, sq_abs]
      exact le_max_right _ _
    exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (by norm_num)).1 h
  set I := Set.Icc (s ^ 2 - W.b₂ / 12) (2 * s ^ 2 - W.b₂ / 12) with hI
  have hIS : I ⊆ {x : ℝ | 0 < twoCubic W x} := fun x hx =>
    (abelian_heights_le_of_abs_lem_4 W hs h4 core_arithmetic_eq_lem_23628 hx).1
  have hfI : ∀ x ∈ I, (6 * s ^ 3)⁻¹ ≤ (√(twoCubic W x))⁻¹ := by
    intro x hx
    obtain ⟨hpos, hle⟩ := abelian_heights_le_of_abs_lem_4 W hs h4 core_arithmetic_eq_lem_23628 hx
    apply inv_anti₀ (Real.sqrt_pos.2 hpos)
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hvol : volume.real I = s ^ 2 := by
    rw [hI, Real.volume_real_Icc_of_le (by nlinarith)]
    ring
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : (6 * s ^ 3)⁻¹ * s ^ 2 ≤ ∫ x in I, (√(twoCubic W x))⁻¹ := by
    rw [← hvol]
    exact setIntegral_ge_of_const_le_real measurableSet_Icc (by simp [hI]) hfI
      ((hInt W hΔ).mono_set hIS)
  have hmono : ∫ x in I, (√(twoCubic W x))⁻¹ ≤
      ∫ x in {x : ℝ | 0 < twoCubic W x}, (√(twoCubic W x))⁻¹ :=
    setIntegral_mono_set (hInt W hΔ)
      (Filter.Eventually.of_forall fun x => inv_nonneg.2 (Real.sqrt_nonneg _))
      (Filter.Eventually.of_forall hIS)
  rw [IsAbsIntegralLtPred, hneg]
  have h_eq_hyp_322 : 1 / 3 * s⁻¹ = 2 * ((6 * s ^ 3)⁻¹ * s ^ 2) := by
    field_simp
    ring
  rw [h_eq_hyp_322]
  linarith

end Corollaries
