module
public import Proofs.CoreArithmetic.ExplicitInequalitiesArtinGaloisNs2184
public import Proofs.ArtinGalois.PolynomialRingsNs518LogHeightFinrank

@[expose] public section

noncomputable section

namespace Arithmetic2.PolynomialRingsNs518.ExplicitInequalities

open Arithmetic2.PolynomialRingsNs518 Arithmetic2.PolynomialRingsNs518.ArtinGaloisNs440 NumberField Height Real Module

namespace AbelianHeightsNs74

theorem log_le_lem_542 (d J : ℝ) (hd : 1 ≤ d) (matrix_eq_zero_lem_168 : 0 ≤ J) :
    2 * (d - 1) * (d + 1) * (d ^ 2 + d ^ 4 + d) * J + d ^ 2 * log 2 * J ≤
      (2 * d ^ 2 * (d ^ 4 + d ^ 2 + d) + d ^ 2) * J := by
  have hX : 0 ≤ (d ^ 2 + d ^ 4 + d) * J := mul_nonneg (by positivity) matrix_eq_zero_lem_168
  have h_log_eq_hyp_6 : log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have h1 : 2 * (d - 1) * (d + 1) * ((d ^ 2 + d ^ 4 + d) * J) ≤ 2 * d ^ 2 * ((d ^ 2 + d ^ 4 + d) * J) :=
    mul_le_mul_of_nonneg_right (by nlinarith) hX
  have h2 : d ^ 2 * J * log 2 ≤ d ^ 2 * J * 1 :=
    mul_le_mul_of_nonneg_left h_log_eq_hyp_6 (mul_nonneg (by positivity) matrix_eq_zero_lem_168)
  nlinarith

end AbelianHeightsNs74

open AbelianHeightsNs74 in
theorem abelian_heights_eq_lem_1876 : AbelianHeightsNs74 := by
  intro hFG h_step_hyp_33864 hDL h_eq_hyp_7458 d F _ _ hd S J matrix_eq_zero_lem_168 hS hgen
  obtain ⟨T, hTS, hTcard, h_step_hyp_39166⟩ := hFG F S hgen
  obtain ⟨c, hc, h_step_hyp_26250⟩ := h_step_hyp_33864 F T h_step_hyp_39166
  obtain ⟨n, hn, hnle, h_step_hyp_38534⟩ := exists_nat_le_mulHeight₁ (∑ t ∈ T, (c t : F) * t)
  have hθ := log_height_finrank_sum_le_lem_4 F T c J matrix_eq_zero_lem_168 (fun t ht => hS t (hTS ht)) hc hTcard
  have hα := log_height_finrank_le_lem_50 F _ n hn hnle
  have h1 := hDL F _ h_step_hyp_38534 (artin_galois_eq_lem_6410 F _ n hn h_step_hyp_26250)
  have h2 := h_eq_hyp_7458 F ((n : F) * ∑ t ∈ T, (c t : F) * t)
  have hdisc : 0 < |(discr F : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero F))
  have diff_on_diff_exists_lem_8 := (log_le_log hdisc h1).trans h2
  subst hd
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_lt_hyp_1466 : (0 : ℝ) ≤ J := zero_le_one.trans matrix_eq_zero_lem_168
  have hA : 2 * ((finrank ℚ F : ℝ) - 1) * logHeight₁ ((n : F) * ∑ t ∈ T, (c t : F) * t) ≤
      2 * ((finrank ℚ F : ℝ) - 1) * ((finrank ℚ F : ℝ) + 1) *
        ((finrank ℚ F : ℝ) ^ 2 + (finrank ℚ F : ℝ) ^ 4 + finrank ℚ F) * J := by
    have h3 : 0 ≤ 2 * ((finrank ℚ F : ℝ) - 1) := by linarith
    calc _ ≤ 2 * ((finrank ℚ F : ℝ) - 1) * (((finrank ℚ F : ℝ) + 1) *
          logHeight₁ (∑ t ∈ T, (c t : F) * t)) := mul_le_mul_of_nonneg_left hα h3
      _ ≤ 2 * ((finrank ℚ F : ℝ) - 1) * (((finrank ℚ F : ℝ) + 1) *
          (((finrank ℚ F : ℝ) ^ 2 + (finrank ℚ F : ℝ) ^ 4 + finrank ℚ F) * J)) := by gcongr
      _ = _ := by ring
  have hB : (finrank ℚ F : ℝ) ^ 2 * log 2 ≤ (finrank ℚ F : ℝ) ^ 2 * log 2 * J :=
    le_mul_of_one_le_right (by positivity) matrix_eq_zero_lem_168
  have hC := log_le_lem_542 (finrank ℚ F : ℝ) J core_arithmetic_eq_lem_3242 h_lt_hyp_1466
  have hD : ((coreArithmeticDef_1570 (finrank ℚ F) : ℕ) : ℝ) =
      2 * (finrank ℚ F : ℝ) ^ 2 * ((finrank ℚ F : ℝ) ^ 4 + (finrank ℚ F : ℝ) ^ 2 + finrank ℚ F) +
        (finrank ℚ F : ℝ) ^ 2 := by
    unfold coreArithmeticDef_1570; push_cast; ring
  rw [hD]
  linarith

end Arithmetic2.PolynomialRingsNs518.ExplicitInequalities
