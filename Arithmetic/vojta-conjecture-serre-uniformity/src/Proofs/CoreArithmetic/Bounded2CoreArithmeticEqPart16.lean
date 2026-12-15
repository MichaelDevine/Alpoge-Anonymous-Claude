import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart22

noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

open NumberField Module

private theorem core_arithmetic_eq_lem_8386 {J : ℝ} (matrix_eq_zero_lem_168 : 0 ≤ J) (k : ℕ) :
    J ^ ((k : ℝ) / 20) = (J ^ (1 / 20 : ℝ)) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul matrix_eq_zero_lem_168]
  congr 1
  ring

private theorem core_arithmetic_le_lem_5362 (F : Type) [Field F] [NumberField F] (Ω : IsMvpolyPolySumExistsPred F) :
    Ω.r ≤ zmod_eq_of_measurable_lem F := by
  have h1 : finrank ℚ F ≤ 2 ^ Nat.clog 2 (finrank ℚ F) := Nat.le_pow_clog (by norm_num) _
  have h2 : 2 ^ Ω.r ≤ 2 ^ (Nat.clog 2 (finrank ℚ F) + 2) := by
    calc 2 ^ Ω.r ≤ 4 * finrank ℚ F := Ω.card
      _ ≤ 4 * 2 ^ Nat.clog 2 (finrank ℚ F) := Nat.mul_le_mul_left 4 h1
      _ = 2 ^ (Nat.clog 2 (finrank ℚ F) + 2) := by ring
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h2

theorem core_arithmetic_le_lem_3682 : IsCoreArithmeticEqPred2724 := by
  intro A n S₀ S b C Q V U p j₀ J t G Ω h
  obtain ⟨hc₀, -, -, val_fld_4140, -, h_le_hyp_14146, h_eq_hyp_8532, hη⟩ := h.above.eq
  have hb : 20 ≤ b := h.matrix_linear_mem_of_mvpoly_poly_lem_134.prop_fld_530
  have core_arithmetic_eq_lem_4152 : 11 * (n : ℝ) + 20 ≤ t := h.matrix_linear_mem_of_mvpoly_poly_lem_134.prop_fld_270.2.1
  have h_le_hyp_9176 : (20 : ℝ) ≤ t := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have core_arithmetic_eq_lem_1284 : (1 : ℝ) ≤ t := by linarith
  have h_le_hyp_14126 : (20 : ℝ) ≤ J := h.matrix_linear_mem_of_mvpoly_poly_lem_134.combinatorics_graph_le_lem_480
  have h_lt_hyp_1466 : (0 : ℝ) < J := by linarith
  have hp : t ^ (10 * (b + 30)) ≤ J := h.matrix_linear_mem_of_mvpoly_poly_lem_134.prop_fld_18
  have h_eq_hyp_8736 : (S.lam : ℝ) = (S₀.lam : ℝ) := by rw [val_fld_4140]
  have val_fld_1682 : t ^ b ≤ (S.lam : ℝ) := by rw [h_eq_hyp_8736, h.num.lam]; exact Nat.le_ceil _
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : (S.lam : ℝ) ≤ t ^ (b + 1) := by
    have hc : (S.lam : ℝ) < t ^ b + 1 := by
      rw [h_eq_hyp_8736, h.num.lam]; exact Nat.ceil_lt_add_one (by positivity)
    have hm : t ^ b * 2 ≤ t ^ b * t := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e : t ^ (b + 1) = t ^ b * t := pow_succ t b
    nlinarith [one_le_pow₀ (n := b) core_arithmetic_eq_lem_1284]
  set c : ℝ := J ^ (1 / 20 : ℝ)
  have hc0 : 0 ≤ c := by positivity
  have deriv_coeff_nat_deg_le_lem_6 (k : ℕ) (e : ℝ) (he : e = (k : ℝ) / 20) : J ^ e = c ^ k := by
    rw [he, core_arithmetic_eq_lem_8386 h_lt_hyp_1466.le]
  have h_mem_hyp_1720 : J = c ^ 20 := by
    rw [← deriv_coeff_nat_deg_le_lem_6 20 1 (by norm_num), Real.rpow_one]
  have hx : t ^ (b + 30) ≤ c ^ 2 := by
    have h1 : (t ^ (b + 30)) ^ 10 ≤ (c ^ 2) ^ 10 :=
      calc (t ^ (b + 30)) ^ 10 = t ^ (10 * (b + 30)) := by ring
        _ ≤ J := hp
        _ = (c ^ 2) ^ 10 := by rw [h_mem_hyp_1720]; ring
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h1
  have norm_le_lem_26 : 4000 ≤ c ^ 2 := by
    have h3 : (20 : ℝ) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by norm_num) h_le_hyp_9176 3
    have h4 : t ^ 3 ≤ t ^ (b + 30) := pow_le_pow_right₀ core_arithmetic_eq_lem_1284 (by omega)
    linarith
  have hc1 : 2 ≤ c := by nlinarith
  have h_le_hyp_1634 : (S.CombinatoricsGraphNs470 : ℝ) ≤ c ^ 5 := by
    rw [h_le_hyp_14146, h.num.CombinatoricsGraphNs470, ← deriv_coeff_nat_deg_le_lem_6 5 (1 / 4) (by norm_num)]
    exact Nat.floor_le (by positivity)
  have h_le_hyp_6430 : c ^ 4 ≤ (S.CombinatoricsGraphNs470 : ℝ) := by
    have hf := Nat.lt_floor_add_one (c ^ 5)
    rw [← deriv_coeff_nat_deg_le_lem_6 5 (1 / 4) (by norm_num), ← h.num.CombinatoricsGraphNs470, ← h_le_hyp_14146, deriv_coeff_nat_deg_le_lem_6 5 (1 / 4) (by norm_num)] at hf
    have h4 : 1 ≤ c ^ 4 := one_le_pow₀ (by linarith)
    have e : c ^ 5 = c ^ 4 * c := pow_succ c 4
    nlinarith
  have ideal_iff_lem_88 : S.coreArithmeticDef_2634 ≤ c ^ 12 := by
    have hsq : (S.CombinatoricsGraphNs470 : ℝ) ^ 2 ≤ (c ^ 5) ^ 2 := pow_le_pow_left₀ (by positivity) h_le_hyp_1634 2
    have e : c ^ 12 = (c ^ 5) ^ 2 * c ^ 2 := by ring
    rw [CoreArithmeticNs106.coreArithmeticDef_2634, hc₀, e]
    nlinarith [mul_le_mul_of_nonneg_left norm_le_lem_26 (by positivity : (0 : ℝ) ≤ (c ^ 5) ^ 2)]
  have h_le_hyp_696 : 0 ≤ S.coreArithmeticDef_2634 := by rw [CoreArithmeticNs106.coreArithmeticDef_2634, hc₀]; positivity
  have h_le_hyp_11260 : S.coreArithmeticDef_2634 ≤ J ^ 3 := by
    rw [h_mem_hyp_1720, ← pow_mul]
    exact ideal_iff_lem_88.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have h_le_hyp_582 : (S.CombinatoricsGraphNs470 : ℝ) ≤ J := by
    rw [h_mem_hyp_1720]; exact h_le_hyp_1634.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hn : 0 < n := h.par.prop_fld_278.2.1
  have h_card_hyp_132 (r : ℕ) (hr : r ≤ 40 * n * zmod_eq_of_measurable_lem A.F) : Q ^ 100 * V * (r + 1) ≤ U := by
    have h1 : 1 ≤ (p + 1) ^ n := Nat.one_le_pow n (p + 1) (Nat.succ_pos p)
    have h2 : r + 1 ≤ (r + 1) ^ n := Nat.le_self_pow hn.ne' _
    calc Q ^ 100 * V * (r + 1) = Q ^ 100 * V * (1 * (r + 1)) := by ring
      _ ≤ Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
      _ ≤ U := h.par.count r hr
  have h_le_hyp_10380 : 1 ≤ Q ^ 100 * V :=
    Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (pow_ne_zero _ (by have := h.par.prop_fld_278.1; omega))
      (by have := h.par.prop_fld_278.2.2.2.1; omega))
  refine ⟨(pow_le_pow_right₀ core_arithmetic_eq_lem_1284 hb).trans val_fld_1682, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    core_arithmetic_eq_lem_4152⟩
  ·
    rw [deriv_coeff_nat_deg_le_lem_6 2 (1 / 10) (by norm_num)]
    have hm : (S.lam : ℝ) * t ^ 29 ≤ t ^ (b + 1) * t ^ 29 :=
      mul_le_mul_of_nonneg_right polynomial_rings_mem_of_mvpoly_poly_lem_170 (by positivity)
    have e : t ^ (b + 1) * t ^ 29 = t ^ (b + 30) := by ring
    linarith
  ·
    have hle : J ≤ Real.exp t :=
      calc J = Real.exp (Real.log J) := (Real.exp_log h_lt_hyp_1466).symm
        _ ≤ Real.exp t := Real.exp_le_exp.2 h.matrix_linear_mem_of_mvpoly_poly_lem_134.log_le_lem_222
    rw [Real.exp_neg]
    exact inv_anti₀ h_lt_hyp_1466 hle
  ·
    simpa using h_card_hyp_132 0 (Nat.zero_le _)
  ·
    calc G.r + 1 ≤ Q ^ 100 * V * (G.r + 1) := Nat.le_mul_of_pos_left _ h_le_hyp_10380
      _ ≤ U := h_card_hyp_132 G.r G.r_le
  ·
    exact (core_arithmetic_le_lem_5362 A.F Ω).trans h.par.degree.1
  ·
    rw [deriv_coeff_nat_deg_le_lem_6 12 (3 / 5) (by norm_num)]
    exact ideal_iff_lem_88
  ·
    rw [CoreArithmeticNs106.coreArithmeticDef_1400, h_eq_hyp_8532, hη, h.num.AbelianHeightsNs490, h.num.η]
    positivity
  ·
    rw [CoreArithmeticNs106.coreArithmeticDef_1400, h_eq_hyp_8532, hη, h.num.AbelianHeightsNs490, h.num.η, inv_pow, div_inv_eq_mul]
    have e : 24 * J ^ 5 = 12 * (J ^ 3 + J ^ 3) * J ^ 2 := by ring
    rw [e]
    gcongr
  ·
    rw [CoreArithmeticNs106.mvpoly_poly_eq_lem_4, hη, h.num.η]
    have polynomial_rings_le_lem_24 : 8 * t ^ 2 ≤ J := by
      have h3 : t ^ 3 ≤ J := (pow_le_pow_right₀ core_arithmetic_eq_lem_1284 (by omega)).trans hp
      have e : t ^ 3 = t ^ 2 * t := pow_succ t 2
      nlinarith [mul_le_mul_of_nonneg_left h_le_hyp_9176 (by positivity : (0 : ℝ) ≤ t ^ 2)]
    have h' : 8 * (S.CombinatoricsGraphNs470 : ℝ) * J⁻¹ ^ 2 ≤ (1 / t) ^ 2 :=
      calc 8 * (S.CombinatoricsGraphNs470 : ℝ) * J⁻¹ ^ 2 ≤ 8 * J * J⁻¹ ^ 2 := by gcongr
        _ = 8 / J := by field_simp
        _ ≤ (1 / t) ^ 2 := by
          rw [div_pow, one_pow, div_le_div_iff₀ h_lt_hyp_1466 (by positivity)]
          linarith
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / t)]
    exact Real.sqrt_le_sqrt h'
  ·
    have h1 := h.above.card
    have h2 := h.num.card
    have h3 : discrFinrankLogDef_4 A.F ≤ J := by
      obtain ⟨hdiff, hfl, hsum⟩ := h.par.size.2
      have h_eq_hyp_4292 : 0 ≤ coreArithmeticDef_722 A.F n := by unfold coreArithmeticDef_722; positivity
      have hQ : (1 : ℝ) ≤ (Q : ℝ) ^ 100 :=
        one_le_pow₀ (by exact_mod_cast (by have := h.par.prop_fld_278.1; omega : 1 ≤ Q))
      by_cases hs : 0 ≤ logDef_62 A.F + finrankLogDef_16 A.F + coreArithmeticDef_722 A.F n
      · nlinarith
      · linarith
    have h_step_hyp_806 : J ≤ J ^ 8 := le_self_pow₀ (by linarith) (by norm_num)
    have e : J ^ 9 = J ^ 8 * J := pow_succ J 8
    nlinarith [mul_le_mul_of_nonneg_left h_le_hyp_14126 (by positivity : (0 : ℝ) ≤ J ^ 8)]
  ·
    rw [deriv_coeff_nat_deg_le_lem_6 4 (1 / 5) (by norm_num)]
    exact h_le_hyp_6430
  ·
    rw [deriv_coeff_nat_deg_le_lem_6 5 (1 / 4) (by norm_num)]
    exact h_le_hyp_1634

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
