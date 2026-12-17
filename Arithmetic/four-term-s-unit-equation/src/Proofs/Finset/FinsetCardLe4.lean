import Proofs.General.LogNnrealCardDefs
import Proofs.General.CardLe6

noncomputable section
namespace aux_sym_5167.E.AuxStruct286

theorem aux_le_lem_5800 {b : ℕ} {J t : ℝ} (hb : 20 ≤ b) (ht : 8 ≤ t)
    (aux_sym_5952 : t ^ (10 * (b + 30)) ≤ J) : 8 * t ^ 2 ≤ J := by
  have aux_sym_799 : (1 : ℝ) ≤ t := by linarith
  have h3 : t ^ 3 ≤ t ^ (10 * (b + 30)) := pow_le_pow_right₀ aux_sym_799 (by omega)
  have h_step_21241 : 8 * t ^ 2 ≤ t * t ^ 2 := mul_le_mul_of_nonneg_right ht (sq_nonneg t)
  have e : t ^ 3 = t * t ^ 2 := by ring
  linarith

theorem aux_le_lem_1067 {Q : ℕ} {t : ℝ} (hQ : 100 ≤ Q) (ht : (Q : ℝ) ^ 200 ≤ t) :
    400 * (Q : ℝ) ^ 14 ≤ t ^ 3 := by
  have hQ' : (100 : ℝ) ≤ Q := by exact_mod_cast hQ
  have h_step_8187 : (1 : ℝ) ≤ Q := by linarith
  have hsq : (100 : ℝ) ^ 2 ≤ (Q : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hQ' 2
  have h_step_24143 : 400 * (Q : ℝ) ^ 14 ≤ (Q : ℝ) ^ 2 * (Q : ℝ) ^ 14 :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h_step_16852 : (Q : ℝ) ^ 2 * (Q : ℝ) ^ 14 = (Q : ℝ) ^ 16 := by ring
  have h_step_38250 : (Q : ℝ) ^ 16 ≤ (Q : ℝ) ^ 600 := pow_le_pow_right₀ h_step_8187 (by norm_num)
  have h_step_6219 : (Q : ℝ) ^ 600 = ((Q : ℝ) ^ 200) ^ 3 := by rw [← pow_mul]
  have h_step_32201 : ((Q : ℝ) ^ 200) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by positivity) ht 3
  linarith

theorem aux_lem_14347 : auxDef_6492 := by
  intro _ n b C Q c₀ J t hB hQ hn ht
  have hQ' : (100 : ℝ) ≤ Q := by exact_mod_cast hQ
  have h_step_8187 : (1 : ℝ) ≤ Q := by linarith
  have h_step_40429 : (Q : ℝ) ≤ t := by
    calc (Q : ℝ) = (Q : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (Q : ℝ) ^ 200 := pow_le_pow_right₀ h_step_8187 (by norm_num)
      _ ≤ t := ht
  have h_step_43133 : (8 : ℝ) ≤ t := by linarith
  have aux_sym_5952 : 8 * t ^ 2 ≤ J := aux_le_lem_5800 hB.fld_723 h_step_43133 hB.fld_24
  have h_step_35628 : (0 : ℝ) ≤ J := by linarith [hB.aux_sym_1946]
  have h12 : (100 : ℝ) ≤ (Q : ℝ) ^ 12 :=
    hQ'.trans (by simpa using pow_le_pow_right₀ h_step_8187 (show 1 ≤ 12 by norm_num))
  have h13 : (100 : ℝ) ≤ (Q : ℝ) ^ 13 :=
    hQ'.trans (by simpa using pow_le_pow_right₀ h_step_8187 (show 1 ≤ 13 by norm_num))
  have h_step_47916 : J / (Q : ℝ) ^ 12 ≤ J / 100 := div_le_div_of_nonneg_left h_step_35628 (by norm_num) h12
  have h_step_40530 : J / (Q : ℝ) ^ 13 ≤ J / 100 := div_le_div_of_nonneg_left h_step_35628 (by norm_num) h13
  have h_step_53552 : 0 ≤ J / (Q : ℝ) ^ 12 := by positivity
  have h_step_3950 : 0 ≤ J / (Q : ℝ) ^ 13 := by positivity
  have hmul : (Q : ℝ) ^ 13 * (J / (Q : ℝ) ^ 13) = J := mul_div_cancel₀ _ (by positivity)
  refine ⟨?_, ?_⟩
  · intro z hz
    simp only [finsetDef_304, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hz
    rcases hz with rfl | ⟨i, hi, rfl⟩
    · exact ⟨le_rfl, by linarith⟩
    · have hi' : (i : ℝ) ≤ (Q : ℝ) ^ 13 + 1 := by exact_mod_cast (show i ≤ Q ^ 13 + 1 by omega)
      have aux_sym_8999 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have aux_sym_10764 : (i : ℝ) * (J / (Q : ℝ) ^ 13) ≤ ((Q : ℝ) ^ 13 + 1) * (J / (Q : ℝ) ^ 13) :=
        mul_le_mul_of_nonneg_right hi' h_step_3950
      have aux_sym_8976 : 0 ≤ (i : ℝ) * (J / (Q : ℝ) ^ 13) := mul_nonneg aux_sym_8999 h_step_3950
      have e : ((Q : ℝ) ^ 13 + 1) * (J / (Q : ℝ) ^ 13) = J + J / (Q : ℝ) ^ 13 := by
        rw [add_mul, hmul, one_mul]
      have aux_sym_4050 : 0 ≤ t ^ 2 := sq_nonneg t
      unfold auxDef_3739
      constructor <;> linarith
  · have hc : (finsetDef_304 J t Q).card ≤ Q ^ 13 + 3 := by
      unfold finsetDef_304
      calc _ ≤ ((Finset.range (Q ^ 13 + 2)).image fun i : ℕ => auxDef_3739 J t Q + i * (J / (Q : ℝ) ^ 13)).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ (Finset.range (Q ^ 13 + 2)).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
        _ = Q ^ 13 + 3 := by rw [Finset.card_range]
    have hc' : ((finsetDef_304 J t Q).card : ℝ) ≤ (Q : ℝ) ^ 13 + 3 := by exact_mod_cast hc
    have hn' : (n : ℝ) ≤ Q := by exact_mod_cast hn
    have hp1 : (1 : ℝ) ≤ (Q : ℝ) ^ 13 := le_trans (by norm_num) h13
    have h4 : (Q : ℝ) ^ 13 + 3 ≤ 4 * (Q : ℝ) ^ 13 := by linarith
    have aux_sym_5024 : 100 * (n : ℝ) * (finsetDef_304 J t Q).card ≤ 100 * (Q : ℝ) * (4 * (Q : ℝ) ^ 13) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hn' (by norm_num)) (hc'.trans h4) (Nat.cast_nonneg _)
        (by positivity)
    have e : 100 * (Q : ℝ) * (4 * (Q : ℝ) ^ 13) = 400 * (Q : ℝ) ^ 14 := by ring
    linarith [aux_le_lem_1067 hQ ht]

end aux_sym_5167.E.AuxStruct286
