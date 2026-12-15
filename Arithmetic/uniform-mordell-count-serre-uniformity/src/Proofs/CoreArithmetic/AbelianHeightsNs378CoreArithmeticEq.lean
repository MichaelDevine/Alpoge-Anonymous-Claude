module

public import Proofs.PolynomialRings.AbelianHeightsNs378NcardLePred2
import Proofs.AbelianHeights.AbelianHeightsNs378FinrankLt100

public section

namespace Corollaries.AbelianHeightsNs378

open AbcStatement Corollaries.WittSubspaceNs402

private lemma core_arithmetic_eq_lem_16058 {K : Type} [Field K] {a b c z : K} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (deriv_card_coeff_prop_lem : z ≠ c) :
    z = c + (c - b) / (tensorLiouvilleDef_8 a b c z * ((a - b) / (a - c)) - 1) := by
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
  have h_le_hyp_14182 : a - c ≠ 0 := sub_ne_zero.mpr hac
  have h_le_hyp_12374 : c - b ≠ 0 := sub_ne_zero.mpr hbc.symm
  have h_ne_zero_hyp_748 : z - c ≠ 0 := sub_ne_zero.mpr deriv_card_coeff_prop_lem
  have hw : tensorLiouvilleDef_8 a b c z * ((a - b) / (a - c)) - 1 = (c - b) / (z - c) := by
    unfold tensorLiouvilleDef_8
    field_simp
    ring
  rw [hw, div_div_cancel₀ h_le_hyp_12374]
  ring

theorem core_arithmetic_eq_lem_12568 : IsNcardLePred2 := by
  intro K _ _ a b c z hab hac hbc deriv_card_coeff_prop_lem
  set w := tensorLiouvilleDef_8 a b c z
  set v := w * ((a - b) / (a - c))
  have core_arithmetic_eq_lem_15176 := log_height_le_lem_132 w ((a - b) / (a - c))
  have hd := log_height_le_lem_150 (a - b) (a - c)
  have hv1 : ht (v - 1) ≤ ht v + Real.log 2 := by
    simpa [log_height_log_eq_zero_lem_2] using abelian_heights_le_lem_870 v 1
  have hq : ht ((c - b) / (v - 1)) ≤ ht (c - b) + ht (v - 1) := log_height_le_lem_150 _ _
  have hz : ht z ≤ ht c + ht ((c - b) / (v - 1)) + Real.log 2 := by
    rw [core_arithmetic_eq_lem_16058 hab hac hbc deriv_card_coeff_prop_lem]
    exact log_le_lem_156 _ _
  have hab' := abelian_heights_le_lem_870 a b
  have h_le_hyp_14182 := abelian_heights_le_lem_870 a c
  have h_le_hyp_12374 := abelian_heights_le_lem_870 c b
  have ha := log_height_le_lem_88 a
  have hb := log_height_le_lem_88 b
  have hc := log_height_le_lem_88 c
  have diff_on_diff_exists_lem_8 := Real.log_two_lt_d9
  linarith

end Corollaries.AbelianHeightsNs378
