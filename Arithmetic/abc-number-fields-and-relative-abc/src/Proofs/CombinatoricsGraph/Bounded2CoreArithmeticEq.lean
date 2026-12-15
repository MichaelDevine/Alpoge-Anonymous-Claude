import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart36
import Proofs.CoreArithmetic.CoreArithmeticNs42CoreArithmeticEqPart2
import Proofs.CoreArithmetic.ECoreArithmeticEqPart13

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

end

section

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

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField

private theorem sum_le_lem_910 {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (a : Fin n → ℝ≥0) :
    Heights.mass_2 n κ a ≤ n * κ * ∑ j, (a j : ℝ) := by
  unfold Heights.mass_2
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hj : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have ha : (0 : ℝ) ≤ a j := (a j).2
  nlinarith [mul_nonneg (mul_nonneg ha hκ) (sub_nonneg.2 hj)]

private theorem card_le_of_prime_lem_26 (h_step_hyp_16184 : ArtinGaloisNs1008) {A : ConvexMeasureReductionNs} (W : Finset A.CoreArithmeticInjNs2)
    (B : Finset Nat.Primes) : ((W.filter fun P => P.1 ∈ B).card : ℝ) ≤ B.card * A.dim := by
  classical
  have key : (W.filter fun P => P.1 ∈ B).card ≤ B.card * Module.finrank ℚ A.F := by
    have hmaps : ((W.filter fun P => P.1 ∈ B : Finset A.CoreArithmeticInjNs2) : Set A.CoreArithmeticInjNs2).MapsTo Sigma.fst B :=
      fun P hP => (Finset.mem_filter.1 (Finset.mem_coe.1 hP)).2
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc ∑ q ∈ B, ((W.filter fun P => P.1 ∈ B).filter fun P => P.1 = q).card
        ≤ ∑ _q ∈ B, Module.finrank ℚ A.F := Finset.sum_le_sum fun q _ => ?_
      _ = B.card * Module.finrank ℚ A.F := by rw [Finset.sum_const, smul_eq_mul]
    have hinj : Function.Injective (Sigma.mk q : _ → A.CoreArithmeticInjNs2) := sigma_mk_injective
    refine le_trans (Finset.card_le_card (t := (W.preimage (Sigma.mk q)
      (hinj.injOn)).map ⟨Sigma.mk q, hinj⟩) ?_) ?_
    · rintro ⟨q', τ⟩ hx
      simp only [Finset.mem_filter] at hx
      obtain ⟨⟨hW, -⟩, rfl⟩ := hx
      exact Finset.mem_map_of_mem _ (Finset.mem_preimage.2 hW)
    · rw [Finset.card_map]
      exact (h_step_hyp_16184 A.F).1 q _
  unfold ConvexMeasureReductionNs.dim
  exact_mod_cast key

private theorem exp_le_lem_202 {t J : ℝ} (matrix_eq_zero_lem_168 : 100 ≤ J) (matrix_linear_eq_lem_5150 : Real.exp (-t) ≤ J⁻¹) :
    100 * Real.exp (-10 * t) ≤ J ^ (-1 / 3 : ℝ) := by
  have h_lt_hyp_600 : 0 < J := by linarith
  have h_le_hyp_752 : 0 ≤ J⁻¹ := inv_nonneg.2 h_lt_hyp_600.le
  have hJi : J⁻¹ ≤ 1 / 100 := by
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) matrix_eq_zero_lem_168
  have e1 : Real.exp (-10 * t) = Real.exp (-t) ^ 10 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have e2 : Real.exp (-t) ^ 10 ≤ J⁻¹ ^ 10 := pow_le_pow_left₀ (Real.exp_pos _).le matrix_linear_eq_lem_5150 10
  have matrix_linear_eq_lem_9940 : 100 * J⁻¹ ^ 10 ≤ J⁻¹ :=
    calc 100 * J⁻¹ ^ 10 = 100 * (J⁻¹ * J⁻¹ ^ 9) := by ring
      _ ≤ 100 * (J⁻¹ * (1 / 100) ^ 9) := by gcongr
      _ ≤ J⁻¹ := by linarith
  have matrix_linear_eq_lem_662 : J⁻¹ ≤ J ^ (-1 / 3 : ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  rw [e1]
  linarith

private theorem combinatorics_graph_le_lem_2402 {J : ℝ} (matrix_eq_zero_lem_168 : 4 ≤ J) : J ^ 5 ≤ J ^ (11 / 2 : ℝ) / 2 := by
  have h_lt_hyp_600 : 0 < J := by linarith
  have h_le_hyp_5314 : 2 ≤ √J := (Real.le_sqrt (by norm_num) h_lt_hyp_600.le).2 (by linarith)
  have e : J ^ (11 / 2 : ℝ) = J ^ 5 * √J := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add h_lt_hyp_600]
    congr 1
    norm_num
  rw [e]
  nlinarith [pow_pos h_lt_hyp_600 5]

private theorem combinatorics_graph_le_lem_848 {t U n : ℝ} (hU : 100 ≤ U) (h_le_hyp_8254 : 10 * n ≤ U) (hUt : U ^ 60 ≤ t) :
    4 / t ^ 3 + 2 / t ^ 4 + √(2 * n) / t ^ 2 ≤ 1 / (2 * U ^ 5) := by
  have h_lt_hyp_678 : 0 < U := by linarith
  have val_fld_4958 : 1 ≤ U := by linarith
  have core_arithmetic_eq_lem_1284 : 1 ≤ t := (one_le_pow₀ val_fld_4958).trans hUt
  have h_lt_hyp_462 : 0 < t := by linarith
  have hsq : √(2 * n) ≤ U :=
    Real.sqrt_le_iff.2
      ⟨h_lt_hyp_678.le, (show 2 * n ≤ U by linarith).trans (le_self_pow₀ val_fld_4958 (by norm_num))⟩
  have e1 : 4 / t ^ 3 ≤ 4 / t :=
    div_le_div_of_nonneg_left (by norm_num) h_lt_hyp_462 (le_self_pow₀ core_arithmetic_eq_lem_1284 (by norm_num))
  have e2 : 2 / t ^ 4 ≤ 2 / t :=
    div_le_div_of_nonneg_left (by norm_num) h_lt_hyp_462 (le_self_pow₀ core_arithmetic_eq_lem_1284 (by norm_num))
  have matrix_linear_eq_lem_9940 : √(2 * n) / t ^ 2 ≤ U / t :=
    div_le_div₀ h_lt_hyp_678.le hsq h_lt_hyp_462 (le_self_pow₀ core_arithmetic_eq_lem_1284 (by norm_num))
  have h_ne_zero_hyp_394 : (4 : ℝ) ≤ U ^ 54 := by linarith [le_self_pow₀ val_fld_4958 (by norm_num : 54 ≠ 0)]
  have h5 : 0 < U ^ 5 := pow_pos h_lt_hyp_678 5
  have f1 : (6 + U) * (2 * U ^ 5) ≤ 4 * U ^ 6 := by
    have e : U ^ 6 = U * U ^ 5 := by ring
    rw [e]
    nlinarith
  have f2 : 4 * U ^ 6 ≤ U ^ 60 :=
    calc 4 * U ^ 6 ≤ U ^ 54 * U ^ 6 := mul_le_mul_of_nonneg_right h_ne_zero_hyp_394 (by positivity)
      _ = U ^ 60 := by ring
  have matrix_linear_eq_lem_662 : (6 + U) / t ≤ 1 / (2 * U ^ 5) := by
    rw [div_le_div_iff₀ h_lt_hyp_462 (by positivity)]
    linarith
  have matrix_linear_eq_lem_8308 : 4 / t + 2 / t + U / t = (6 + U) / t := by ring
  linarith

private theorem polynomial_rings_le_lem {t U n κ l J V z M : ℝ} (hU : 100 ≤ U) (h_le_hyp_8254 : 10 * n ≤ U) (hUt : U ≤ t)
    (h_le_hyp_5262 : 0 ≤ κ) (hκ : κ ≤ 2 / 5 * l ^ 2) (matrix_eq_zero_lem_168 : 0 ≤ J) (hV : 1 ≤ V) (h_step_hyp_21172 : 0 ≤ z)
    (h_mem_hyp_1992 : z ≤ V * J / U ^ 4) (hM : M ≤ n * κ * z) :
    (1 + 3 / √t) * M + l ^ 2 * J / t ^ 13 ≤ l ^ 2 * (V * J) / U ^ 3 / 2 := by
  have h_lt_hyp_678 : 0 < U := by linarith
  have core_arithmetic_eq_lem_1284 : 1 ≤ t := by linarith
  have h_lt_hyp_462 : 0 < t := by linarith
  have h_mem_hyp_1362 : l ^ 2 * J / t ^ 13 ≤ l ^ 2 * (V * J) / t ^ 13 := by
    gcongr
    nlinarith
  suffices h : (1 + 3 / √t) * M + l ^ 2 * (V * J) / t ^ 13 ≤ l ^ 2 * (V * J) / U ^ 3 / 2 by linarith
  have matrix_eq_zero_lem_168 : 0 ≤ V * J := by positivity
  set X : ℝ := l ^ 2 * (V * J) with hX
  have h_step_hyp_61424 : 0 ≤ X := by positivity
  have h_mem_hyp_2608 : 0 ≤ X / U ^ 3 := by positivity
  have h_le_hyp_15132 : 3 ≤ √t := (Real.le_sqrt (by norm_num) h_lt_hyp_462.le).2 (by linarith)
  have h_le_hyp_11566 : 0 ≤ 1 + 3 / √t := by positivity
  have hfac : 1 + 3 / √t ≤ 2 := by
    have : 3 / √t ≤ 1 := (div_le_one (by linarith)).2 h_le_hyp_15132
    linarith
  have h_le_hyp_7684 : n * κ * z ≤ 1 / 25 * (X / U ^ 3) :=
    calc n * κ * z ≤ (U / 10 * (2 / 5 * l ^ 2)) * (V * J / U ^ 4) :=
          mul_le_mul (mul_le_mul (by linarith) hκ h_le_hyp_5262 (by positivity)) h_mem_hyp_1992 h_step_hyp_21172 (by positivity)
      _ = 1 / 25 * (X / U ^ 3) := by rw [hX]; field_simp; ring
  have h_le_hyp_7904 : 50 * U ^ 3 ≤ t ^ 13 :=
    calc 50 * U ^ 3 ≤ U * U ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = U ^ 4 := by ring
      _ ≤ t ^ 4 := pow_le_pow_left₀ h_lt_hyp_678.le hUt 4
      _ ≤ t ^ 13 := pow_le_pow_right₀ core_arithmetic_eq_lem_1284 (by norm_num)
  have h_le_hyp_6342 : X / t ^ 13 ≤ 1 / 50 * (X / U ^ 3) :=
    calc X / t ^ 13 ≤ X / (50 * U ^ 3) := div_le_div_of_nonneg_left h_step_hyp_61424 (by positivity) h_le_hyp_7904
      _ = 1 / 50 * (X / U ^ 3) := by ring
  have h1 : (1 + 3 / √t) * M ≤ (1 + 3 / √t) * (1 / 25 * (X / U ^ 3)) :=
    mul_le_mul_of_nonneg_left (hM.trans h_le_hyp_7684) h_le_hyp_11566
  have h2 : (1 + 3 / √t) * (1 / 25 * (X / U ^ 3)) ≤ 2 * (1 / 25 * (X / U ^ 3)) :=
    mul_le_mul_of_nonneg_right hfac (by positivity)
  linarith

theorem combinatorics_graph_eq_lem_5546 : IsCoreArithmeticEqPred2940 := by
  classical
  intro h_step_hyp_16184 h_step_hyp_62958 core_arithmetic_eq_lem_17460 A n S₀ S b C Q V U p j₀ J t G Ω hpre z hz j Z IsConvexMeasureExistsPred82
  dsimp only [expDef_8, CoreArithmeticGeneratorsNs.h, CoreArithmeticGeneratorsNs.ε]
  obtain ⟨-, -, matrix_linear_eq_lem_5150, ⟨h_step_hyp_14244, -, -⟩, -, -, -, -, -, -, -, -⟩ := core_arithmetic_eq_lem_17460 hpre
  obtain ⟨hzt, -, h_mem_hyp_1992⟩ := (h_step_hyp_62958 A.F n Q V U p j₀ J t G hpre.par).1 z hz
  obtain ⟨h_le_hyp_14782, -, h_le_hyp_4534, h_le_hyp_2052, hUt⟩ := hpre.par.prop_fld_278
  have h_le_hyp_1918 : Q ^ 100 ≤ U := (Nat.le_mul_of_pos_right _ (by omega)).trans h_step_hyp_14244
  have h_le_hyp_8254 : 10 * n ≤ U :=
    calc 10 * n ≤ Q * Q := Nat.mul_le_mul (by omega) h_le_hyp_4534
      _ = Q ^ 2 := (sq Q).symm
      _ ≤ Q ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ U := h_le_hyp_1918
  have h_mem_hyp_1032 : Q ≤ Q ^ 100 := Nat.le_self_pow (by norm_num) Q
  have h_le_hyp_166 : (100 : ℝ) ≤ U := by exact_mod_cast (show 100 ≤ U by omega)
  have val_fld_4958 : (1 : ℝ) ≤ U := by linarith
  have h_step_hyp_50152 : 10 * (n : ℝ) ≤ U := by exact_mod_cast h_le_hyp_8254
  have h_le_hyp_10596 : (U : ℝ) ≤ t := (le_self_pow₀ val_fld_4958 (by norm_num)).trans hUt
  have core_arithmetic_eq_lem_1284 : (1 : ℝ) ≤ t := by linarith
  have hKW : E.CoreArithmeticNs3914.coreArithmeticDef_50 n * 530 ≠ 0 := by unfold E.CoreArithmeticNs3914.coreArithmeticDef_50; omega
  have htJ : t ≤ J := (le_self_pow₀ core_arithmetic_eq_lem_1284 hKW).trans hpre.par.level.2.1
  have h_le_hyp_7910 : (100 : ℝ) ≤ J := by linarith
  have h_lt_hyp_600 : (0 : ℝ) < J := by linarith
  set a : Unit × Fin n → ℝ≥0 := Pi.single ((), j) 1 with ha
  have hsum : ∑ x, (a x : ℝ) = 1 := by
    rw [← NNReal.coe_sum, ha, Finset.sum_pi_single']
    simp
  have core_arithmetic_mem_lem_832 : (Fintype.card Unit : ℝ) * n ≤ t ^ 7 := by
    rw [Fintype.card_unit, Nat.cast_one, one_mul]
    exact (show (n : ℝ) ≤ t by linarith).trans (le_self_pow₀ core_arithmetic_eq_lem_1284 (by norm_num))
  have hst : ∑ x, (a x : ℝ) ≤ t ^ 3 := by rw [hsum]; exact one_le_pow₀ core_arithmetic_eq_lem_1284
  have h_mem_hyp_406 : z ∈ S₀.sizes := by rw [hpre.sizes]; exact hz
  obtain ⟨y₀, cardDef_78, h_step_hyp_26126, -, hD, h_step_hyp_11990⟩ := E.CoreArithmeticNs42.core_arithmetic_eq_lem_19302.2 S₀ b C J t Z (fun _ => z) 0 a hpre.num
    hpre.matrix_linear_mem_of_mvpoly_poly_lem_134 (fun _ => ⟨h_mem_hyp_406, E.core_arithmetic_eq_lem_19060.2.1 Z _ 0 IsConvexMeasureExistsPred82 ()⟩) (Real.rpow_nonneg h_lt_hyp_600.le _) core_arithmetic_mem_lem_832 hst
  obtain ⟨h_step_hyp_60404, h_step_hyp_4100, hD'⟩ := S.witt_subspace_eq_of_mvpoly_poly_lem_350.box.ext y₀ _ cardDef_78 h_step_hyp_26126
  have val_fld_4140 : S.lam = S₀.lam := hpre.above.eq.2.2.2.1
  refine ⟨A.B.prodDef_38 y₀, _, ⟨h_step_hyp_60404, h_step_hyp_4100, hD'.trans ?_⟩, ?_⟩
  · rw [val_fld_4140]
    have h_step_hyp_21172 : 0 ≤ z := (sq_nonneg t).trans hzt
    have h_sum_hyp_258 : ∑ α : Unit, Heights.mass_2 n S₀.κ (fun j' => a (α, j')) * z ≤ n * S₀.κ * z := by
      rw [Fintype.sum_unique]
      have h1 : ∑ j', (a ((default : Unit), j') : ℝ) = 1 := by
        rw [← hsum, Fintype.sum_prod_type, Fintype.sum_unique fun x : Unit => ∑ y, (a (x, y) : ℝ)]
      have h2 := sum_le_lem_910 S₀.prop_fld_2326 (fun j' => a ((default : Unit), j'))
      rw [h1, mul_one] at h2
      exact mul_le_mul_of_nonneg_right h2 h_step_hyp_21172
    have hV1 : (1 : ℝ) ≤ V := by exact_mod_cast (show 1 ≤ V by omega)
    exact hD.trans (polynomial_rings_le_lem h_le_hyp_166 h_step_hyp_50152 h_le_hyp_10596 S₀.prop_fld_2326
      (hpre.num.ackermannBound.2.1.trans hpre.num.ackermannBound.2.2.2) h_lt_hyp_600.le hV1 h_step_hyp_21172 h_mem_hyp_1992 h_sum_hyp_258)
  · obtain ⟨B, h_card_le_hyp_118, hB⟩ := h_step_hyp_11990
    refine ⟨S.W.filter fun P => P.1 ∈ B, ?_, fun P hP h_le_hyp_15198 => ⟨?_, fun H hH => ?_⟩⟩
    · have hdim : (0 : ℝ) ≤ A.dim := zero_le_one.trans A.finrank_le_lem_336
      calc ((S.W.filter fun P => P.1 ∈ B).card : ℝ) ≤ B.card * A.dim :=
            card_le_of_prime_lem_26 h_step_hyp_16184 S.W B
        _ ≤ J ^ 5 * A.dim := mul_le_mul_of_nonneg_right h_card_le_hyp_118 hdim
        _ ≤ J ^ (11 / 2 : ℝ) / 2 * A.dim :=
            mul_le_mul_of_nonneg_right (combinatorics_graph_le_lem_2402 (by linarith)) hdim
    · unfold ConvexMeasureNs2250 IsFrame
      rw [linearIndependent_unique_iff]
      intro h
      have h1 := congrFun h ()
      simp at h1
    · have hP₀ : P.1 ∈ S₀.W := hpre.above.mem P hP
      have h_step_hyp_32850 : P.1 ∉ B := fun h => h_le_hyp_15198 (Finset.mem_filter.2 ⟨hP, h⟩)
      have h_step_hyp_7714 : E.IsZmodZmodExistsPred4 ((P.1 : ℕ) ^ n) Z H (J ^ (-1 / 3 : ℝ)) :=
        ⟨hH.1, hH.2.trans (exp_le_lem_202 h_le_hyp_7910 matrix_linear_eq_lem_5150)⟩
      have h1 : dist (A.A₀.primeDef_126 P.1 y₀) (S₀.ζ P.1 H a) ≤
          S₀.lam * (4 * ∑ x, (a x : ℝ) / t ^ 3 + (1 + ∑ x, (a x : ℝ)) / t ^ 4) :=
        hB P.1 hP₀ h_step_hyp_32850 H h_step_hyp_7714
      have h2 : dist (S₀.ζ' P.1 H a) (S₀.ζ P.1 H a) ≤ S₀.zmodDef_180 * ∑ x, (a x : ℝ) :=
        S₀.sum_ne_zero_of_abs_lem P.1 hP₀ H a hH.1
      have matrix_linear_exists_lem_288 : S.IsConvexMeasureExistsPred2 (fun _ _ => (1 : A.CoreArithmeticNs16)) a P H = S₀.ζ' P.1 H a := by
        have h_eq_hyp_8270 : (Matrix.of fun (_ : Unit) (_ : Unit) => P.2 (1 : A.CoreArithmeticNs16)) = 1 := by
          ext
          simp
        rw [CoreArithmeticNs106.IsConvexMeasureExistsPred2, h_eq_hyp_8270, (S.cont P hP).IsAbsExistsPred204.base H a hH.1, hpre.above.zeta]
      rw [ConvexMeasureReductionNs.integrable_eq_lem_74, matrix_linear_exists_lem_288, val_fld_4140]
      have h_eq_hyp_8490 : dist (A.A₀.primeDef_126 P.1 y₀) (S₀.ζ P.1 H a) ≤ S₀.lam * (4 / t ^ 3 + 2 / t ^ 4) :=
        h1.trans_eq (by rw [← Finset.sum_div, hsum]; ring)
      rw [hsum, mul_one] at h2
      have hX : S₀.zmodDef_180 ≤ √(2 * n) * S₀.lam / t ^ 2 := hpre.num.zmodDef_180.2
      have h_le_hyp_4022 : (0 : ℝ) ≤ S₀.lam := S₀.lam.2
      have key := mul_le_mul_of_nonneg_left (combinatorics_graph_le_lem_848 h_le_hyp_166 h_step_hyp_50152 hUt) h_le_hyp_4022
      have e : (S₀.lam : ℝ) * (4 / t ^ 3 + 2 / t ^ 4 + √(2 * (n : ℝ)) / t ^ 2) =
          S₀.lam * (4 / t ^ 3 + 2 / t ^ 4) + √(2 * n) * S₀.lam / t ^ 2 := by ring
      have e' : (S₀.lam : ℝ) * (1 / (2 * (U : ℝ) ^ 5)) = S₀.lam / (U : ℝ) ^ 5 / 2 := by ring
      have h3 := dist_triangle (A.A₀.primeDef_126 P.1 y₀) (S₀.ζ P.1 H a) (S₀.ζ' P.1 H a)
      rw [dist_comm (S₀.ζ P.1 H a)] at h3
      linarith only [h_eq_hyp_8490, h2, hX, key, e, e', h3]

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end

end
