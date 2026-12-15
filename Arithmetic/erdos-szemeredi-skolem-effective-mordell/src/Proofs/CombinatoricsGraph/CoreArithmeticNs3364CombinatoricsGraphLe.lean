import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticStruct360
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart2

noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3364

theorem combinatorics_graph_le_lem_1732 {b : ℕ} {J t : ℝ} (hb : 20 ≤ b) (ht : 8 ≤ t)
    (matrix_eq_zero_lem_168 : t ^ (10 * (b + 30)) ≤ J) : 8 * t ^ 2 ≤ J := by
  have core_arithmetic_eq_lem_1284 : (1 : ℝ) ≤ t := by linarith
  have h3 : t ^ 3 ≤ t ^ (10 * (b + 30)) := pow_le_pow_right₀ core_arithmetic_eq_lem_1284 (by omega)
  have h_dvd_hyp_98 : 8 * t ^ 2 ≤ t * t ^ 2 := mul_le_mul_of_nonneg_right ht (sq_nonneg t)
  have e : t ^ 3 = t * t ^ 2 := by ring
  linarith

theorem combinatorics_graph_le_lem_330 {Q : ℕ} {t : ℝ} (hQ : 100 ≤ Q) (ht : (Q : ℝ) ^ 200 ≤ t) :
    400 * (Q : ℝ) ^ 14 ≤ t ^ 3 := by
  have hQ' : (100 : ℝ) ≤ Q := by exact_mod_cast hQ
  have h_step_hyp_9322 : (1 : ℝ) ≤ Q := by linarith
  have hsq : (100 : ℝ) ^ 2 ≤ (Q : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hQ' 2
  have h_step_hyp_27294 : 400 * (Q : ℝ) ^ 14 ≤ (Q : ℝ) ^ 2 * (Q : ℝ) ^ 14 :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h_eq_hyp_2928 : (Q : ℝ) ^ 2 * (Q : ℝ) ^ 14 = (Q : ℝ) ^ 16 := by ring
  have h_le_hyp_10710 : (Q : ℝ) ^ 16 ≤ (Q : ℝ) ^ 600 := pow_le_pow_right₀ h_step_hyp_9322 (by norm_num)
  have h_eq_hyp_1072 : (Q : ℝ) ^ 600 = ((Q : ℝ) ^ 200) ^ 3 := by rw [← pow_mul]
  have h_step_hyp_36490 : ((Q : ℝ) ^ 200) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by positivity) ht 3
  linarith

theorem combinatorics_graph_eq_lem_2612 : IsCoreArithmeticEqPred1376 := by
  intro _ n b C Q c₀ J t hB hQ hn ht
  have hQ' : (100 : ℝ) ≤ Q := by exact_mod_cast hQ
  have h_step_hyp_9322 : (1 : ℝ) ≤ Q := by linarith
  have h_step_hyp_45786 : (Q : ℝ) ≤ t := by
    calc (Q : ℝ) = (Q : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (Q : ℝ) ^ 200 := pow_le_pow_right₀ h_step_hyp_9322 (by norm_num)
      _ ≤ t := ht
  have h_eq_hyp_7530 : (8 : ℝ) ≤ t := by linarith
  have matrix_eq_zero_lem_168 : 8 * t ^ 2 ≤ J := combinatorics_graph_le_lem_1732 hB.prop_fld_530 h_eq_hyp_7530 hB.prop_fld_18
  have h_lt_hyp_1466 : (0 : ℝ) ≤ J := by linarith [hB.combinatorics_graph_le_lem_480]
  have h12 : (100 : ℝ) ≤ (Q : ℝ) ^ 12 :=
    hQ'.trans (by simpa using pow_le_pow_right₀ h_step_hyp_9322 (show 1 ≤ 12 by norm_num))
  have h13 : (100 : ℝ) ≤ (Q : ℝ) ^ 13 :=
    hQ'.trans (by simpa using pow_le_pow_right₀ h_step_hyp_9322 (show 1 ≤ 13 by norm_num))
  have h_step_hyp_54138 : J / (Q : ℝ) ^ 12 ≤ J / 100 := div_le_div_of_nonneg_left h_lt_hyp_1466 (by norm_num) h12
  have h_step_hyp_45896 : J / (Q : ℝ) ^ 13 ≤ J / 100 := div_le_div_of_nonneg_left h_lt_hyp_1466 (by norm_num) h13
  have h_le_hyp_14776 : 0 ≤ J / (Q : ℝ) ^ 12 := by positivity
  have h_le_hyp_1096 : 0 ≤ J / (Q : ℝ) ^ 13 := by positivity
  have hmul : (Q : ℝ) ^ 13 * (J / (Q : ℝ) ^ 13) = J := mul_div_cancel₀ _ (by positivity)
  refine ⟨?_, ?_⟩
  · intro z hz
    simp only [coreArithmeticDef_1970, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hz
    rcases hz with rfl | ⟨i, hi, rfl⟩
    · exact ⟨le_rfl, by linarith⟩
    · have hi' : (i : ℝ) ≤ (Q : ℝ) ^ 13 + 1 := by exact_mod_cast (show i ≤ Q ^ 13 + 1 by omega)
      have matrix_linear_eq_zero_lem_1390 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have mvpoly_poly_ideal_exists_lem_42 : (i : ℝ) * (J / (Q : ℝ) ^ 13) ≤ ((Q : ℝ) ^ 13 + 1) * (J / (Q : ℝ) ^ 13) :=
        mul_le_mul_of_nonneg_right hi' h_le_hyp_1096
      have polynomial_rings_le_of_mvpoly_poly_lem_152 : 0 ≤ (i : ℝ) * (J / (Q : ℝ) ^ 13) := mul_nonneg matrix_linear_eq_zero_lem_1390 h_le_hyp_1096
      have e : ((Q : ℝ) ^ 13 + 1) * (J / (Q : ℝ) ^ 13) = J + J / (Q : ℝ) ^ 13 := by
        rw [add_mul, hmul, one_mul]
      have polynomial_rings_eq_lem_2624 : 0 ≤ t ^ 2 := sq_nonneg t
      unfold coreArithmeticDef_784
      constructor <;> linarith
  · have hc : (coreArithmeticDef_1970 J t Q).card ≤ Q ^ 13 + 3 := by
      unfold coreArithmeticDef_1970
      calc _ ≤ ((Finset.range (Q ^ 13 + 2)).image fun i : ℕ => coreArithmeticDef_784 J t Q + i * (J / (Q : ℝ) ^ 13)).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ (Finset.range (Q ^ 13 + 2)).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
        _ = Q ^ 13 + 3 := by rw [Finset.card_range]
    have hc' : ((coreArithmeticDef_1970 J t Q).card : ℝ) ≤ (Q : ℝ) ^ 13 + 3 := by exact_mod_cast hc
    have hn' : (n : ℝ) ≤ Q := by exact_mod_cast hn
    have hp1 : (1 : ℝ) ≤ (Q : ℝ) ^ 13 := le_trans (by norm_num) h13
    have h4 : (Q : ℝ) ^ 13 + 3 ≤ 4 * (Q : ℝ) ^ 13 := by linarith
    have core_arithmetic_exists_lem_630 : 100 * (n : ℝ) * (coreArithmeticDef_1970 J t Q).card ≤ 100 * (Q : ℝ) * (4 * (Q : ℝ) ^ 13) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hn' (by norm_num)) (hc'.trans h4) (Nat.cast_nonneg _)
        (by positivity)
    have e : 100 * (Q : ℝ) * (4 * (Q : ℝ) ^ 13) = 400 * (Q : ℝ) ^ 14 := by ring
    linarith [combinatorics_graph_le_lem_330 hQ ht]

end Arithmetic2.E.CoreArithmeticNs3364
