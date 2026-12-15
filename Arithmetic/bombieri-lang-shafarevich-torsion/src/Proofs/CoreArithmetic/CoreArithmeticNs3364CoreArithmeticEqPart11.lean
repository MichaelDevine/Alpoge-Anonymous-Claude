import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticStruct360
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart2

open scoped NNReal
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3364
open PlacedTensorLiouville

theorem core_arithmetic_eq_lem_1046 {J : ℝ} (matrix_eq_zero_lem_168 : 0 ≤ J) (k : ℕ) :
    (J ^ (1 / 20 : ℝ)) ^ k = J ^ ((k : ℝ) / 20) := by
  rw [← Real.rpow_mul_natCast matrix_eq_zero_lem_168]
  congr 1
  ring

theorem core_arithmetic_le_lem_622 {c q t w : ℝ} {a k : ℕ} (hc : c ≤ q) (hq : 1 ≤ q) (ha : a < 200)
    (ht : q ^ 200 ≤ t) (h_step_hyp_57022 : t ≤ w) (hw : 1 ≤ w) (hk : k ≠ 0) : c * q ^ a ≤ w ^ k :=
  calc c * q ^ a ≤ q * q ^ a := mul_le_mul_of_nonneg_right hc (pow_nonneg (by linarith) a)
    _ = q ^ (a + 1) := by ring
    _ ≤ q ^ 200 := pow_le_pow_right₀ hq (by omega)
    _ ≤ t := ht
    _ ≤ w := h_step_hyp_57022
    _ ≤ w ^ k := le_self_pow₀ hw hk

theorem core_arithmetic_le_lem_3638 {q t w : ℝ} {a k : ℕ} (hq : 1 ≤ q) (ha : a ≤ 200)
    (ht : q ^ 200 ≤ t) (h_step_hyp_57022 : t ≤ w) (hw : 1 ≤ w) (hk : k ≠ 0) : q ^ a ≤ w ^ k :=
  calc q ^ a ≤ q ^ 200 := pow_le_pow_right₀ hq ha
    _ ≤ t := ht
    _ ≤ w := h_step_hyp_57022
    _ ≤ w ^ k := le_self_pow₀ hw hk

theorem core_arithmetic_le_lem_1540 {n q : ℝ} (hn : n ≤ q) (hq : 1 ≤ q) : 2 * n ≤ (2 * q) ^ 2 := by nlinarith

theorem core_arithmetic_le_lem_4154 {t : ℝ} (ht : 20 ≤ t) : -t ^ 2 ≤ 20 * -t := by nlinarith

theorem core_arithmetic_le_lem_434 {n t : ℝ} (h : 11 * n + 20 ≤ t) (ht : 0 ≤ t) :
    n * (11 * t) - t ^ 2 ≤ 20 * -t := by nlinarith

theorem core_arithmetic_le_lem_394 {t : ℝ} (ht : 4000 ≤ t) : t ^ 2 + 11 * t ≤ t ^ 3 := by nlinarith

theorem core_arithmetic_lt_lem_112 {J : ℝ} (h : 20 ≤ J) : 2 < J ^ 2 := by nlinarith

theorem core_arithmetic_eq_lem_13508 : IsCoreArithmeticEqPred2964 := by
  intro _ pb A d n S b C J t Q hP
  obtain ⟨h_le_hyp_9094, val_fld_4140, h_step_hyp_52562, h_step_hyp_32188, matrix_linear_eq_lem_5150⟩ := pb S b C J t Q hP
  have h_le_hyp_14126 : (20 : ℝ) ≤ J := hP.matrix_linear_mem_of_mvpoly_poly_lem_134.combinatorics_graph_le_lem_480
  have h_lt_hyp_1466 : 0 ≤ J := by linarith
  have h_lt_hyp_600 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hu : J ^ (1 / 10 : ℝ) = (J ^ (1 / 20 : ℝ)) ^ 2 := by rw [core_arithmetic_eq_lem_1046 h_lt_hyp_1466]; norm_num
  have core_arithmetic_eq_lem_15176 : J ^ (1 / 4 : ℝ) = (J ^ (1 / 20 : ℝ)) ^ 5 := by rw [core_arithmetic_eq_lem_1046 h_lt_hyp_1466]; norm_num
  have hD : J ^ (5 / 4 : ℝ) = (J ^ (1 / 20 : ℝ)) ^ 25 := by rw [core_arithmetic_eq_lem_1046 h_lt_hyp_1466]; norm_num
  have hpi : J ^ (-1 / 2 : ℝ) = ((J ^ (1 / 20 : ℝ)) ^ 10)⁻¹ := by
    rw [core_arithmetic_eq_lem_1046 h_lt_hyp_1466, ← Real.rpow_neg h_lt_hyp_1466]; norm_num
  have h_lt_hyp_1398 : J = (J ^ (1 / 20 : ℝ)) ^ 20 := by rw [core_arithmetic_eq_lem_1046 h_lt_hyp_1466]; norm_num
  have hw0 : 0 ≤ J ^ (1 / 20 : ℝ) := Real.rpow_nonneg h_lt_hyp_1466 _
  have hρ : (⌊J ^ (1 / 10 : ℝ)⌋₊ : ℝ) ≤ J ^ (1 / 10 : ℝ) := Nat.floor_le (Real.rpow_nonneg h_lt_hyp_1466 _)
  have h_le_hyp_14146 : (S.CombinatoricsGraphNs470 : ℝ) ≤ J ^ (1 / 4 : ℝ) := by rw [hP.num.CombinatoricsGraphNs470]; exact Nat.floor_le (Real.rpow_nonneg h_lt_hyp_1466 _)
  rw [hu] at hρ h_step_hyp_32188 h_step_hyp_52562
  rw [core_arithmetic_eq_lem_15176] at h_le_hyp_14146
  generalize J ^ (1 / 20 : ℝ) = w at hu core_arithmetic_eq_lem_15176 hD hpi h_lt_hyp_1398 hw0 hρ h_le_hyp_14146 h_step_hyp_32188 h_step_hyp_52562
  have hq : (100 : ℝ) ≤ Q := by exact_mod_cast hP.prop_fld_278
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ Q := by linarith
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < Q := by linarith
  have ht : (Q : ℝ) ^ 200 ≤ t := hP.prop_fld_270
  have core_arithmetic_eq_lem_1284 : 1 ≤ t := by linarith
  have matrix_linear_exists_lem_1318 : 0 ≤ t := by linarith
  have hb : 20 ≤ b := hP.matrix_linear_mem_of_mvpoly_poly_lem_134.prop_fld_530
  have h_le_hyp_13136 : t ^ 50 ≤ w ^ 2 := (pow_le_pow_right₀ core_arithmetic_eq_lem_1284 (by omega)).trans h_step_hyp_32188
  have h_step_hyp_57022 : t ≤ w := by
    have h2 : t ^ 2 ≤ w ^ 2 := (pow_le_pow_right₀ core_arithmetic_eq_lem_1284 (by norm_num)).trans h_le_hyp_13136
    exact (pow_le_pow_iff_left₀ matrix_linear_exists_lem_1318 hw0 (by norm_num)).1 h2
  have hw1 : 1 ≤ w := core_arithmetic_eq_lem_1284.trans h_step_hyp_57022
  have h_lt_hyp_888 : 0 < w := by linarith
  have h_le_hyp_11608 : (0 : ℝ) ≤ S.lam := S.lam.2
  have h_le_hyp_11514 : (S.lam : ℝ) ≤ w ^ 2 :=
    (le_mul_of_one_le_right h_le_hyp_11608 (one_le_pow₀ core_arithmetic_eq_lem_1284)).trans h_step_hyp_52562
  have h_le_hyp_12064 : (Q : ℝ) ^ 200 ≤ J := by
    rw [h_lt_hyp_1398]; exact core_arithmetic_le_lem_3638 polynomial_rings_eq_lem_774 le_rfl ht h_step_hyp_57022 hw1 (by norm_num)
  have hc₀ : S.c₀ ≤ t ^ 2 := hP.num.c₀
  have h_le_hyp_10350 : 0 ≤ S.c₀ := S.hA.nonneg
  have hcR : S.c₀ * (S.CombinatoricsGraphNs470 : ℝ) ^ 2 ≤ J := by
    have h1 : t ^ 2 ≤ w ^ 10 := (pow_le_pow_left₀ matrix_linear_exists_lem_1318 h_step_hyp_57022 2).trans (pow_le_pow_right₀ hw1 (by norm_num))
    calc S.c₀ * (S.CombinatoricsGraphNs470 : ℝ) ^ 2 ≤ t ^ 2 * (w ^ 5) ^ 2 := by gcongr
      _ ≤ w ^ 10 * (w ^ 5) ^ 2 := by gcongr
      _ = J := by rw [h_lt_hyp_1398]; ring
  have hη : S.η = (J ^ 2)⁻¹ := by rw [hP.num.η, inv_pow]
  have h_eq_hyp_656 : (J ^ 2)⁻¹ * J ^ 6 = J ^ 4 := by
    rw [inv_mul_eq_div, div_eq_iff (by positivity)]; ring
  have h_exp_hyp_150 : Real.exp (20 * -t) ≤ (J⁻¹) ^ 20 := by
    rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le matrix_linear_eq_lem_5150 20
  refine
    { prop_fld_278 := hP.prop_fld_278
      core_arithmetic_le_lem_538 := hP.core_arithmetic_le_lem_538
      inj_le_lem_42 := hP.inj_le_lem_42
      combinatorics_graph_le_lem_480 := ?_
      convex_measure_le_lem_2478 := ?_
      ackermannBound := ?_
      zmodDef_180 := ?_
      tr := ?_
      coreArithmeticDef_2634 := ?_
      low := ?_
      coreArithmeticDef_1400 := ?_
      exp_eventually_lem_18 := ?_
      normDef_24 := ?_
      IsSchemesCurvesNeZeroPred10 := ?_
      sizes := ?_
      coreArithmeticDef_804 := ?_
      nodes := ?_ }
  ·
    show (Q : ℝ) ^ 60 ≤ J
    exact (pow_le_pow_right₀ polynomial_rings_eq_lem_774 (by norm_num)).trans h_le_hyp_12064
  ·
    show (Q : ℝ) ^ 60 ≤ (S.lam : ℝ)
    calc (Q : ℝ) ^ 60 ≤ (Q : ℝ) ^ 200 := pow_le_pow_right₀ polynomial_rings_eq_lem_774 (by norm_num)
      _ ≤ t := ht
      _ ≤ t ^ 20 := le_self_pow₀ core_arithmetic_eq_lem_1284 (by norm_num)
      _ ≤ S.lam := val_fld_4140
  · obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, -, linear_recurrence_eq_lem_844⟩ := hP.num.ackermannBound
    exact ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_844⟩
  ·
    show 0 ≤ S.zmodDef_180 ∧ S.zmodDef_180 * (Q : ℝ) ^ 2 ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60
    obtain ⟨e0, e1⟩ := hP.num.zmodDef_180
    refine ⟨e0, ?_⟩
    have hn : (n : ℝ) ≤ Q := by exact_mod_cast hP.inj_le_lem_42
    have hs : √(2 * (n : ℝ)) ≤ 2 * Q := Real.sqrt_le_iff.2 ⟨by positivity, core_arithmetic_le_lem_1540 hn polynomial_rings_eq_lem_774⟩
    have h_le_hyp_13940 : 2 * (Q : ℝ) ^ 63 ≤ t ^ 2 :=
      core_arithmetic_le_lem_622 (by linarith) polynomial_rings_eq_lem_774 (by norm_num) ht le_rfl core_arithmetic_eq_lem_1284 (by norm_num)
    calc S.zmodDef_180 * (Q : ℝ) ^ 2 ≤ (√(2 * (n : ℝ)) * S.lam / t ^ 2) * (Q : ℝ) ^ 2 := by gcongr
      _ ≤ (2 * Q * S.lam / t ^ 2) * (Q : ℝ) ^ 2 := by gcongr
      _ ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        calc 2 * (Q : ℝ) * S.lam * (Q : ℝ) ^ 2 * (Q : ℝ) ^ 60 = S.lam * (2 * (Q : ℝ)     ^ 63) := by ring
          _ ≤ S.lam * t ^ 2 := mul_le_mul_of_nonneg_left h_le_hyp_13940 h_le_hyp_11608
  ·
    show S.mvpoly_poly_eq_lem_4 ≤ 1 / (Q : ℝ) ^ 60 ∧ S.η ≤ 1 / (Q : ℝ) ^ 60
    have h_eq_hyp_4640 : (Q : ℝ) ^ 60 ≤ J ^ 2 :=
      ((pow_le_pow_right₀ polynomial_rings_eq_lem_774 (by norm_num)).trans h_le_hyp_12064).trans (le_self_pow₀ hJ1 (by norm_num))
    refine ⟨?_, ?_⟩
    · unfold ConvexMeasureNs412.mvpoly_poly_eq_lem_4
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have h120 : 8 * (Q : ℝ) ^ 120 ≤ w ^ 35 :=
        core_arithmetic_le_lem_622 (by linarith) polynomial_rings_eq_lem_774 (by norm_num) ht h_step_hyp_57022 hw1 (by norm_num)
      calc 8 * (S.CombinatoricsGraphNs470 : ℝ) * S.η ≤ 8 * w ^ 5 * (J ^ 2)⁻¹ := by rw [hη]; gcongr
        _ = 8 * w ^ 5 / (w ^ 20) ^ 2 := by rw [h_lt_hyp_1398, div_eq_mul_inv]
        _ ≤ (1 / (Q : ℝ) ^ 60) ^ 2 := by
          rw [div_pow, one_pow, div_le_div_iff₀ (by positivity)     (by positivity)]
          calc 8 * w ^ 5 * ((Q : ℝ) ^ 60) ^ 2 = w ^ 5 * (8 * (Q     : ℝ) ^ 120) := by ring
            _ ≤ w ^ 5 * w ^ 35 := by gcongr
            _ = 1 * (w ^ 20) ^ 2 := by ring
    · rw [hη, one_div]
      exact inv_anti₀ (by positivity) h_eq_hyp_4640
  ·
    show 2 * S.c₀ * (S.CombinatoricsGraphNs470 : ℝ) ^ 2 ≤ J / (Q : ℝ) ^ 60
    rw [le_div_iff₀ (by positivity)]
    have h_le_hyp_5506 : 2 * (Q : ℝ) ^ 60 ≤ t ^ 1 :=
      core_arithmetic_le_lem_622 (by linarith) polynomial_rings_eq_lem_774 (by norm_num) ht le_rfl core_arithmetic_eq_lem_1284 (by norm_num)
    calc 2 * S.c₀ * (S.CombinatoricsGraphNs470 : ℝ) ^ 2 * (Q : ℝ) ^ 60 = S.c₀ * (S.CombinatoricsGraphNs470 : ℝ) ^ 2 * (2 * (Q : ℝ) ^ 60) := by ring
      _ ≤ t ^ 2 * (w ^ 5) ^ 2 * t ^ 1 := by gcongr
      _ = w ^ 10 * t ^ 3 := by ring
      _ ≤ w ^ 10 * w ^ 10 := by
        gcongr
        exact (pow_le_pow_left₀ matrix_linear_exists_lem_1318 h_step_hyp_57022 3).trans (pow_le_pow_right₀ hw1 (by norm_num))
      _ = J := by rw [h_lt_hyp_1398]; ring
  ·
    show Q ^ 60 * ⌊J ^ (1 / 10 : ℝ)⌋₊ ≤ S.CombinatoricsGraphNs470 ∧ (Q : ℝ) ^ 60 * (⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) * J ^ 2 ≤ S.AbelianHeightsNs490 ∧
      J ≤ J ^ 2 ∧ (S.lam : ℝ) ≤ (⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ)
    rw [hu]
    have h3 : (Q : ℝ) ^ 60 ≤ w ^ 3 := core_arithmetic_le_lem_3638 polynomial_rings_eq_lem_774 (by norm_num) ht h_step_hyp_57022 hw1 (by norm_num)
    have h_step_hyp_41014 : (Q : ℝ) ^ 60 ≤ w ^ 18 := core_arithmetic_le_lem_3638 polynomial_rings_eq_lem_774 (by norm_num) ht h_step_hyp_57022 hw1 (by norm_num)
    refine ⟨?_, ?_, le_self_pow₀ hJ1 (by norm_num), ?_⟩
    · rw [hP.num.CombinatoricsGraphNs470]
      apply Nat.le_floor
      push_cast
      rw [core_arithmetic_eq_lem_15176]
      calc (Q : ℝ) ^ 60 * (⌊w ^ 2⌋₊ : ℝ) ≤ w ^ 3 * w ^ 2 := by gcongr
        _ = w ^ 5 := by ring
    · rw [hP.num.AbelianHeightsNs490]
      calc (Q : ℝ) ^ 60 * (⌊w ^ 2⌋₊ : ℕ) * J ^ 2 ≤ (w ^ 18 * w ^ 2) * J ^ 2 := by gcongr
        _ = J * J ^ 2 := by rw [h_lt_hyp_1398]; ring
        _ = J ^ 3 := by ring
    · rw [hP.num.lam]
      have hc : ((⌈t ^ b⌉₊ : ℕ) : ℝ) ≤ w ^ 2 := hP.num.lam ▸ h_le_hyp_11514
      exact_mod_cast Nat.le_floor hc
  ·
    show 0 ≤ S.coreArithmeticDef_1400 ∧ S.coreArithmeticDef_1400 ≤ J ^ 6 ∧ (Q : ℝ) ^ 20 * J ^ 2 ≤ S.η * J ^ 6
    have h_le_hyp_4226 : S.coreArithmeticDef_1400 = 4 * (J ^ 3 + S.c₀ * (S.CombinatoricsGraphNs470 : ℝ) ^ 2) / (J ^ 2)⁻¹ := by
      unfold ConvexMeasureNs412.coreArithmeticDef_1400; rw [hP.num.AbelianHeightsNs490, hη]
    refine ⟨?_, ?_, ?_⟩
    · rw [h_le_hyp_4226]
      exact div_nonneg (mul_nonneg (by norm_num) (add_nonneg (by positivity)
        (mul_nonneg h_le_hyp_10350 (sq_nonneg _)))) (by positivity)
    · rw [h_le_hyp_4226, div_le_iff₀ (by positivity), mul_comm (J ^ 6), h_eq_hyp_656]
      have val_fld_5744 : J ≤ J ^ 3 := le_self_pow₀ hJ1 (by norm_num)
      calc 4 * (J ^ 3 + S.c₀ * (S.CombinatoricsGraphNs470 : ℝ) ^ 2) ≤ 4 * (J ^ 3 + J ^ 3) := by gcongr; exact hcR.trans val_fld_5744
        _ = 8 * J ^ 3 := by ring
        _ ≤ J * J ^ 3 := by gcongr; linarith
        _ = J ^ 4 := by ring
    · rw [hη, h_eq_hyp_656]
      have h_le_hyp_11598 : (Q : ℝ) ^ 20 ≤ J ^ 2 :=
        ((pow_le_pow_right₀ polynomial_rings_eq_lem_774 (by norm_num)).trans h_le_hyp_12064).trans (le_self_pow₀ hJ1 (by norm_num))
      calc (Q : ℝ) ^ 20 * J ^ 2 ≤ J ^ 2 * J ^ 2 := by gcongr
        _ = J ^ 4 := by ring
  ·
    show (Q : ℝ) ^ 60 * J ^ 6 < S.W.card
    have hcard : J ^ 9 / 2 ≤ S.W.card := hP.num.card
    have h_le_hyp_4054 : (Q : ℝ) ^ 60 ≤ J := (pow_le_pow_right₀ polynomial_rings_eq_lem_774 (by norm_num)).trans h_le_hyp_12064
    have h2 : 2 * J ^ 7 < J ^ 9 := by
      have hJ2 : (2 : ℝ) < J ^ 2 := core_arithmetic_lt_lem_112 h_le_hyp_14126
      calc 2 * J ^ 7 < J ^ 2 * J ^ 7 := mul_lt_mul_of_pos_right hJ2 (by positivity)
        _ = J ^ 9 := by ring
    calc (Q : ℝ) ^ 60 * J ^ 6 ≤ J * J ^ 6 := by gcongr
      _ = J ^ 7 := by ring
      _ < J ^ 9 / 2 := by linarith
      _ ≤ S.W.card := hcard
  ·
    show 0 < J ^ (-1 / 2 : ℝ) ∧ (Q : ℝ) ^ 60 * Real.exp (-t ^ 2) ≤ J ^ (-1 / 2 : ℝ) ∧
      (Q : ℝ) ^ 60 * Real.exp (n * S.artinGaloisDef_1300 - t ^ 2) ≤ J ^ (-1 / 2 : ℝ)
    have hfin : (Q : ℝ) ^ 60 * Real.exp (20 * -t) ≤ J ^ (-1 / 2 : ℝ) := by
      have h_le_hyp_13188 : (Q : ℝ) ^ 60 ≤ w ^ 390 := core_arithmetic_le_lem_3638 polynomial_rings_eq_lem_774 (by norm_num) ht h_step_hyp_57022 hw1 (by norm_num)
      have h_abs_eq_hyp_10 : w ≠ 0 := h_lt_hyp_888.ne'
      calc (Q : ℝ) ^ 60 * Real.exp (20 * -t) ≤ w ^ 390 * ((w ^ 20)⁻¹) ^ 20 := by
            gcongr
            rw [← h_lt_hyp_1398]; exact h_exp_hyp_150
        _ = J ^ (-1 / 2 : ℝ) := by rw [hpi]; field_simp <;> ring
    refine ⟨Real.rpow_pos_of_pos h_lt_hyp_600 _, ?_, ?_⟩
    · refine le_trans ?_ hfin
      gcongr
      exact core_arithmetic_le_lem_4154 (by linarith)
    · refine le_trans ?_ hfin
      gcongr
      rw [hP.num.artinGaloisDef_1300]
      exact core_arithmetic_le_lem_434 hP.matrix_linear_mem_of_mvpoly_poly_lem_134.prop_fld_270.2.1 matrix_linear_exists_lem_1318
  ·
    show 0 ≤ t ^ 2 ∧ 0 ≤ S.artinGaloisDef_1300 ∧ t ^ 2 + S.artinGaloisDef_1300 ≤ J / (Q : ℝ) ^ 60 ∧
      J / (Q : ℝ) ^ 12 + 2 * t ^ 2 ≤ coreArithmeticDef_784 J t Q ∧ coreArithmeticDef_784 J t Q ≤ 2 * (J / (Q : ℝ) ^ 12)
    have h4 : t ^ 4 ≤ J := by
      rw [h_lt_hyp_1398]
      exact (pow_le_pow_left₀ matrix_linear_exists_lem_1318 h_step_hyp_57022 4).trans (pow_le_pow_right₀ hw1 (by norm_num))
    have polynomial_rings_le_lem_24 : t ^ 2 + 11 * t ≤ t ^ 3 := core_arithmetic_le_lem_394 h_le_hyp_9094
    refine ⟨sq_nonneg t, by rw [hP.num.artinGaloisDef_1300]; linarith, ?_, le_rfl, ?_⟩
    · rw [hP.num.artinGaloisDef_1300, le_div_iff₀ (by positivity)]
      have h_le_hyp_4054 : (Q : ℝ) ^ 60 ≤ t := (pow_le_pow_right₀ polynomial_rings_eq_lem_774 (by norm_num)).trans ht
      calc (t ^ 2 + 11 * t) * (Q : ℝ) ^ 60 ≤ t ^ 3 * t := by gcongr
        _ = t ^ 4 := by ring
        _ ≤ J := h4
    · unfold coreArithmeticDef_784
      have h12 : 2 * (Q : ℝ) ^ 12 ≤ t ^ 1 :=
        core_arithmetic_le_lem_622 (by linarith) polynomial_rings_eq_lem_774 (by norm_num) ht le_rfl core_arithmetic_eq_lem_1284 (by norm_num)
      have h2t : 2 * t ^ 2 ≤ J / (Q : ℝ) ^ 12 := by
        rw [le_div_iff₀ (by positivity)]
        calc 2 * t ^ 2 * (Q : ℝ) ^ 12 = t ^ 2 * (2 * (Q : ℝ) ^ 12) := by ring
          _ ≤ t ^ 2 * t ^ 1 := by gcongr
          _ = t ^ 3 := by ring
          _ ≤ t ^ 4 := pow_le_pow_right₀ core_arithmetic_eq_lem_1284 (by norm_num)
          _ ≤ J := h4
      linarith
  ·
    show t ^ 2 ∈ S.sizes ∧ ∀ i : ℕ, i ≤ Q ^ 13 + 1 → coreArithmeticDef_784 J t Q + i * (J / (Q : ℝ) ^ 13) ∈ S.sizes
    rw [hP.sizes]
    refine ⟨Finset.mem_insert_self _ _, fun i hi => Finset.mem_insert_of_mem ?_⟩
    exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩
  ·
    intro P h_step_hyp_48220
    obtain ⟨p1, p2⟩ := hP.num.coreArithmeticDef_804 P h_step_hyp_48220
    refine ⟨?_, p2⟩
    show (S.lam : ℝ) ^ 3 ≤ ((P : ℕ) : ℝ)
    have h_le_hyp_4776 : (S.lam : ℝ) ≤ J := by
      rw [h_lt_hyp_1398]; exact h_le_hyp_11514.trans (pow_le_pow_right₀ hw1 (by norm_num))
    calc (S.lam : ℝ) ^ 3 ≤ J ^ 3 := pow_le_pow_left₀ h_le_hyp_11608 h_le_hyp_4776 3
      _ ≤ J ^ 10 := pow_le_pow_right₀ hJ1 (by norm_num)
      _ ≤ _ := p1
  ·
    show 2 ≤ Q ^ 122 ∧ Q ^ 122 * ⌊t ^ (b + 16)⌋₊ ≤ ⌊J ^ (1 / 10 : ℝ)⌋₊ ∧
      ((Q ^ 122 : ℕ) : ℝ) * J ^ (5 / 4 : ℝ) ≤ J ^ 2
    rw [hu]
    refine ⟨?_, ?_, ?_⟩
    · have hQ : 100 ≤ Q := hP.prop_fld_278
      calc 2 ≤ Q := by omega
        _ ≤ Q ^ 122 := Nat.le_self_pow (by norm_num) Q
    · apply Nat.le_floor
      push_cast
      have h_step_hyp_12196 : (Q : ℝ) ^ 122 ≤ t := (pow_le_pow_right₀ polynomial_rings_eq_lem_774 (by norm_num)).trans ht
      calc (Q : ℝ) ^ 122 * (⌊t ^ (b + 16)⌋₊ : ℝ) ≤ t * t ^ (b + 16) := by
            gcongr
            exact Nat.floor_le (by positivity)
        _ = t ^ (b + 17) := by ring
        _ ≤ t ^ (b + 30) := pow_le_pow_right₀ core_arithmetic_eq_lem_1284 (by omega)
        _ ≤ w ^ 2 := h_step_hyp_32188
    · push_cast
      rw [hD, h_lt_hyp_1398]
      have h_norm_lt_hyp_10 : (Q : ℝ) ^ 122 ≤ w ^ 15 := core_arithmetic_le_lem_3638 polynomial_rings_eq_lem_774 (by norm_num) ht h_step_hyp_57022 hw1 (by norm_num)
      calc (Q : ℝ) ^ 122 * w ^ 25 ≤ w ^ 15 * w ^ 25 := by gcongr
        _ = (w ^ 20) ^ 2 := by ring

end Arithmetic2.E.CoreArithmeticNs3364
