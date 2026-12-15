import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart22

open NumberField

namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

private theorem discr_abs_le_lem_14 (F : Type) [Field F] [NumberField F] : 0 ≤ discrFinrankLogDef_4 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)

private theorem matrix_linear_prop_of_poly_inj_lem {n Q V a b : ℕ} (hn : 0 < n) (h_le_hyp_4534 : n ≤ Q) (hQ : 100 ≤ Q) (hV : 1 ≤ V)
    (ha : 1 ≤ a) : 100 * n ^ 2 * (6 * n * a + 1) * b ≤ Q ^ 100 * V * (a * b) := by
  have h1 : n ^ 2 ≤ n ^ 3 * a := by
    calc n ^ 2 = n ^ 2 * 1 * 1 := by ring
      _ ≤ n ^ 2 * n * a := Nat.mul_le_mul (Nat.mul_le_mul_left _ hn) ha
      _ = n ^ 3 * a := by ring
  have h2 : 700 * n ^ 3 ≤ Q ^ 100 * V := by
    calc 700 * n ^ 3 ≤ Q ^ 2 * Q ^ 3 := Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_left h_le_hyp_4534 3)
      _ = Q ^ 5 := by ring
      _ ≤ Q ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ Q ^ 100 * V := Nat.le_mul_of_pos_right _ hV
  calc 100 * n ^ 2 * (6 * n * a + 1) * b ≤ 700 * n ^ 3 * a * b := by
        apply Nat.mul_le_mul_right
        nlinarith
    _ ≤ Q ^ 100 * V * a * b := by
        apply Nat.mul_le_mul_right
        exact Nat.mul_le_mul_right _ h2
    _ = Q ^ 100 * V * (a * b) := by ring

theorem core_arithmetic_eq_lem_3262 : IsCoreArithmeticEqPred2934 := by
  intro core_arithmetic_eq_lem_17460 h_step_hyp_30178 h_exists_hyp_322 hInt A n S₀ S b C Q V U p j₀ J t G Ω h
  obtain ⟨-, -, -, ⟨h_step_hyp_14244, h_poly_hyp_18, -⟩, -⟩ := core_arithmetic_eq_lem_17460 h
  obtain ⟨⟨hQ, hn, h_le_hyp_4534, hV, htU⟩, ⟨-, hpU, -⟩, h_card_hyp_132, -, ⟨hH, hds, h_le_hyp_8228, hJX⟩, ⟨-, htJ, -⟩⟩ := h.par
  have hc := h_card_hyp_132 G.r G.r_le
  have h_step_hyp_51620 : 100 * n ^ 2 * (6 * n * (p + 1) ^ n + 1) * (G.r + 1) ^ n ≤ U :=
    (matrix_linear_prop_of_poly_inj_lem hn h_le_hyp_4534 hQ (by omega) (Nat.one_le_pow _ _ (Nat.succ_pos p))).trans hc
  have hc₀ : 6 * n * (p + 1) ^ n ≤ U := by
    refine le_trans ?_ h_step_hyp_51620
    calc 6 * n * (p + 1) ^ n ≤ 6 * n * (p + 1) ^ n + 1 := Nat.le_succ _
      _ ≤ 100 * n ^ 2 * (6 * n * (p + 1) ^ n + 1) := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ 100 * n ^ 2 * (6 * n * (p + 1) ^ n + 1) * (G.r + 1) ^ n :=
        Nat.le_mul_of_pos_right _ (by positivity)
  have val_fld_4958 : (1 : ℝ) ≤ U := by
    have : 1 ≤ Q ^ 100 * V := Nat.one_le_iff_ne_zero.2 (by positivity)
    exact_mod_cast this.trans h_step_hyp_14244
  have h_le_hyp_166 : (100 : ℝ) ≤ U := by
    have : 100 ≤ Q ^ 100 * V :=
      calc 100 ≤ Q := hQ
        _ ≤ Q ^ 100 := Nat.le_self_pow (by norm_num) _
        _ ≤ Q ^ 100 * V := Nat.le_mul_of_pos_right _ (by omega)
    exact_mod_cast this.trans h_step_hyp_14244
  have h_le_hyp_9696 : (U : ℝ) ^ 4 ≤ t := (pow_le_pow_right₀ val_fld_4958 (by norm_num)).trans htU
  have hUt : (U : ℝ) ≤ t := (le_self_pow₀ val_fld_4958 (by norm_num)).trans h_le_hyp_9696
  have ht : (100 : ℝ) ≤ t := h_le_hyp_166.trans hUt
  have hK : 4 ≤ E.CoreArithmeticNs3914.coreArithmeticDef_50 n * 530 := by
    unfold E.CoreArithmeticNs3914.coreArithmeticDef_50
    omega
  have h_le_hyp_4688 : t ^ 4 ≤ J := (pow_le_pow_right₀ (by linarith) hK).trans htJ
  have h_ne_zero_hyp_1308 : 0 ≤ finrankLogDef_16 A.F := (discr_abs_le_lem_14 A.F).trans h_le_hyp_8228
  have val_fld_2864 : 0 ≤ coreArithmeticDef_722 A.F n := by unfold coreArithmeticDef_722; positivity
  have h_step_hyp_9322 : (1 : ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have h_le_hyp_2052 : (8 : ℝ) ≤ V := by exact_mod_cast hV
  have h_lt_hyp_1466 : 0 ≤ J := (by positivity : (0 : ℝ) ≤ t ^ 4).trans h_le_hyp_4688
  have h_le_hyp_11196 : 0 ≤ (V : ℝ) * J := by positivity
  refine ⟨⟨hH, val_fld_2864, ?_, hds⟩, ⟨?_, h_step_hyp_51620⟩, h_exists_hyp_322 h _ ?_, fun i hi => ?_⟩
  ·
    have h_le_hyp_11738 : (n : ℝ) ^ 5 ≤ (Q : ℝ) ^ 5 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast h_le_hyp_4534) 5
    have h_le_hyp_8546 : 2 * (Q : ℝ) ^ 5 ≤ (Q : ℝ) ^ 100 := by
      have h1 : (Q : ℝ) ^ 5 * 2 ≤ (Q : ℝ) ^ 5 * (Q : ℝ) ^ 95 := by
        gcongr
        calc (2 : ℝ) ≤ 100 := by norm_num
          _ ≤ (Q : ℝ) := by exact_mod_cast hQ
          _ ≤ (Q : ℝ) ^ 95 := le_self_pow₀ h_step_hyp_9322 (by norm_num)
      calc 2 * (Q : ℝ) ^ 5 = (Q : ℝ) ^ 5 * 2 := by ring
        _ ≤ (Q : ℝ) ^ 5 * (Q : ℝ) ^ 95 := h1
        _ = (Q : ℝ) ^ 100 := by ring
    have h_le_hyp_4130 : (1 : ℝ) ≤ (Q : ℝ) ^ 5 := one_le_pow₀ h_step_hyp_9322
    have hX : 0 ≤ logDef_62 A.F + finrankLogDef_16 A.F + coreArithmeticDef_722 A.F n := by positivity
    have h1 : (n : ℝ) ^ 5 * logDef_62 A.F + finrankLogDef_16 A.F + 2 * coreArithmeticDef_722 A.F n ≤
        2 * (Q : ℝ) ^ 5 * (logDef_62 A.F + finrankLogDef_16 A.F + coreArithmeticDef_722 A.F n) := by
      nlinarith [mul_le_mul_of_nonneg_right h_le_hyp_11738 hds]
    have h2 : 2 * (Q : ℝ) ^ 5 * (logDef_62 A.F + finrankLogDef_16 A.F + coreArithmeticDef_722 A.F n) ≤ J :=
      (mul_le_mul_of_nonneg_right h_le_hyp_8546 hX).trans hJX
    change 4 * ((n : ℝ) ^ 5 * logDef_62 A.F + finrankLogDef_16 A.F + 2 * coreArithmeticDef_722 A.F n) ≤ (V : ℝ) * J
    nlinarith
  ·
    change 2 * 2 ^ G.r + 2 ≤ 2 ^ (U + 2)
    have h1 : 2 ^ (G.r + 1) ≤ 2 ^ U := Nat.pow_le_pow_right (by norm_num) h_poly_hyp_18
    have h2 : 1 ≤ 2 ^ U := Nat.one_le_two_pow
    rw [pow_succ] at h1
    rw [pow_add]
    omega
  ·
    unfold coreArithmeticDef_1568
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  ·
    have hℓ := G.weight
    have hir : (i : ℝ) ≤ G.r := by exact_mod_cast hi
    have h_le_hyp_8202 : (G.r : ℝ) + 1 ≤ U := by exact_mod_cast h_poly_hyp_18
    have hp : (2 : ℝ) ^ p ≤ 8 * (U : ℝ) ^ 4 := by exact_mod_cast hpU
    have matrix_linear_eq_zero_lem_1390 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    have h_le_hyp_722 : G.ℓ * i ≤ G.ℓ * G.r := mul_le_mul_of_nonneg_left hir hℓ.1
    have polynomial_rings_eq_lem_2624 : 0 ≤ t ^ 2 := by positivity
    have hti : t ^ 2 * i ≤ t ^ 2 * t := mul_le_mul_of_nonneg_left (by linarith) polynomial_rings_eq_lem_2624
    have matrix_linear_exists_lem_288 : (2 : ℝ) ^ p * (10 * t ^ 2) ≤ 80 * t ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_right (hp.trans (by linarith : 8 * (U : ℝ) ^ 4 ≤ 8 * t)) polynomial_rings_eq_lem_2624]
    have polynomial_rings_le_lem_24 : 100 * t ^ 3 ≤ t ^ 4 := by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ t) 3]
    have h_mem_hyp_1362 : 8 * J ≤ (V : ℝ) * J := mul_le_mul_of_nonneg_right h_le_hyp_2052 h_lt_hyp_1466
    have mvpoly_poly_tot_deg_le_lem_206 : 0 ≤ (G.ℓ + 4 * t ^ 2) * i :=
      mul_nonneg (by linarith [hℓ.1]) matrix_linear_eq_zero_lem_1390
    refine hInt (expDef_8 S V U J t) (h_step_hyp_30178 h) p _ ?_ hc₀ ?_ ?_ fun z' hz' => h_exists_hyp_322 h z' ?_
    · change 2 ≤ 2 ^ (U + 2)
      have : 1 ≤ 2 ^ U := Nat.one_le_two_pow
      rw [pow_add]
      omega
    · change (2 : ℝ) ^ p * (10 * t ^ 2) ≤ (V : ℝ) * J - (G.ℓ + 4 * t ^ 2) * i
      nlinarith
    · change (V : ℝ) * J - (G.ℓ + 4 * t ^ 2) * i ≤ 2 * ((V : ℝ) * J)
      linarith
    · unfold coreArithmeticDef_1568
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_le hi), hz'⟩))

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
