module
public import Proofs.Weierstrass.MeasureIntegrableIntegral

public section

namespace AuxNs3019

open MeasureTheory

private lemma eq_of_weierstrass_lem_74 (W : WeierstrassCurve ℝ) (x : ℝ) :
    aux_sym_6085 W x = 4 * (x + W.b₂ / 12) ^ 3 - W.c₄ / 12 * (x + W.b₂ / 12) - W.c₆ / 216 := by
  simp only [aux_sym_6085, WeierstrassCurve.c₄, WeierstrassCurve.c₆]
  ring

private lemma lt_of_weierstrass_lem (W : WeierstrassCurve ℝ) (hΔ : W.Δ ≠ 0) :
    0 < max (|W.c₄| ^ 3) (W.c₆ ^ 2) := by
  by_cases h4 : W.c₄ = 0
  · have aux_sym_10106 : W.c₆ ≠ 0 := by
      intro aux_sym_10106
      apply hΔ
      have h := W.c_relation
      rw [h4, aux_sym_10106] at h
      linarith
    exact lt_max_of_lt_right (by positivity)
  · exact lt_max_of_lt_left (by positivity)

private lemma le_of_weierstrass_lem_10 (W : WeierstrassCurve ℝ) {s x : ℝ} (hs : 0 < s)
    (h4 : |W.c₄| ≤ s ^ 4) (aux_sym_10106 : |W.c₆| ≤ s ^ 6)
    (hx : x ∈ Set.Icc (s ^ 2 - W.b₂ / 12) (2 * s ^ 2 - W.b₂ / 12)) :
    0 < aux_sym_6085 W x ∧ aux_sym_6085 W x ≤ 36 * s ^ 6 := by
  rw [eq_of_weierstrass_lem_74]
  set X := x + W.b₂ / 12 with hX
  have hX1 : s ^ 2 ≤ X := by linarith [hx.1]
  have hX2 : X ≤ 2 * s ^ 2 := by linarith [hx.2]
  have aux_sym_4074 : 0 < s ^ 2 := by positivity
  have h_step_54353 : 0 < X := lt_of_lt_of_le aux_sym_4074 hX1
  have h_step_8279 : |W.c₄ * X| ≤ s ^ 4 * (2 * s ^ 2) := by
    rw [abs_mul, abs_of_pos h_step_54353]
    exact mul_le_mul h4 hX2 h_step_54353.le (by positivity)
  have h_step_2916 := abs_le.1 h_step_8279
  have h_step_24054 := abs_le.1 aux_sym_10106
  have h_step_15017 : (s ^ 2) ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ aux_sym_4074.le hX1 3
  have h_step_5140 : X ^ 3 ≤ (2 * s ^ 2) ^ 3 := pow_le_pow_left₀ h_step_54353.le hX2 3
  have h_step_52984 : 0 < s ^ 6 := by positivity
  constructor
  · nlinarith
  · nlinarith

theorem aux_lem_7762 : auxDef_6977 := by
  intro hInt W hΔ
  set M := max (|W.c₄| ^ 3) (W.c₆ ^ 2) with hM
  have h_step_52482 : 0 < M := lt_of_weierstrass_lem W hΔ
  set s := M ^ (1 / 12 : ℝ) with h_step_2211
  have hs : 0 < s := Real.rpow_pos_of_pos h_step_52482 _
  have h_step_25224 : s ^ 12 = M := by
    rw [h_step_2211, ← Real.rpow_natCast, ← Real.rpow_mul h_step_52482.le]
    norm_num
  have hneg : M ^ (-(1 / 12 : ℝ)) = s⁻¹ := Real.rpow_neg h_step_52482.le _
  have h4 : |W.c₄| ≤ s ^ 4 := by
    have h : |W.c₄| ^ 3 ≤ (s ^ 4) ^ 3 := by
      rw [← pow_mul, h_step_25224]
      exact le_max_left _ _
    exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (by norm_num)).1 h
  have aux_sym_10106 : |W.c₆| ≤ s ^ 6 := by
    have h : |W.c₆| ^ 2 ≤ (s ^ 6) ^ 2 := by
      rw [← pow_mul, h_step_25224, sq_abs]
      exact le_max_right _ _
    exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (by norm_num)).1 h
  set I := Set.Icc (s ^ 2 - W.b₂ / 12) (2 * s ^ 2 - W.b₂ / 12) with hI
  have hIS : I ⊆ {x : ℝ | 0 < aux_sym_6085 W x} := fun x hx =>
    (le_of_weierstrass_lem_10 W hs h4 aux_sym_10106 hx).1
  have hfI : ∀ x ∈ I, (6 * s ^ 3)⁻¹ ≤ (√(aux_sym_6085 W x))⁻¹ := by
    intro x hx
    obtain ⟨hpos, hle⟩ := le_of_weierstrass_lem_10 W hs h4 aux_sym_10106 hx
    apply inv_anti₀ (Real.sqrt_pos.2 hpos)
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hvol : volume.real I = s ^ 2 := by
    rw [hI, Real.volume_real_Icc_of_le (by nlinarith)]
    ring
  have aux_sym_8976 : (6 * s ^ 3)⁻¹ * s ^ 2 ≤ ∫ x in I, (√(aux_sym_6085 W x))⁻¹ := by
    rw [← hvol]
    exact setIntegral_ge_of_const_le_real measurableSet_Icc (by simp [hI]) hfI
      ((hInt W hΔ).mono_set hIS)
  have hmono : ∫ x in I, (√(aux_sym_6085 W x))⁻¹ ≤
      ∫ x in {x : ℝ | 0 < aux_sym_6085 W x}, (√(aux_sym_6085 W x))⁻¹ :=
    setIntegral_mono_set (hInt W hΔ)
      (Filter.Eventually.of_forall fun x => inv_nonneg.2 (Real.sqrt_nonneg _))
      (Filter.Eventually.of_forall hIS)
  rw [integralWeierstrassDef, hneg]
  have h_step_2030 : 1 / 3 * s⁻¹ = 2 * ((6 * s ^ 3)⁻¹ * s ^ 2) := by
    field_simp
    ring
  rw [h_step_2030]
  linarith

end AuxNs3019
