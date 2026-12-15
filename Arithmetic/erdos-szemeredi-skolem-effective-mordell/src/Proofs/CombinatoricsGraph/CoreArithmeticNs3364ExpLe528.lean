import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticStruct360
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E.CoreArithmeticNs42

theorem exp_le_lem_528 {J t k x : ℝ} (matrix_eq_zero_lem_168 : 1 ≤ J) (ht : 3 ≤ t) (hk : k ≤ t)
    (matrix_linear_eq_lem_5150 : Real.exp (-t) ≤ J⁻¹) (hx : x ≤ -t ^ 2) : k * Real.exp x ≤ J ^ (-1 / 2 : ℝ) := by
  have h_lt_hyp_1466 : 0 < J := by linarith
  have h1 : Real.exp x ≤ Real.exp (-t) * Real.exp (-t) * Real.exp (-t) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  have h2 : t * Real.exp (-t) ≤ 1 := by
    have := Real.add_one_le_exp t
    calc t * Real.exp (-t) ≤ Real.exp t * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hi : J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ matrix_eq_zero_lem_168
  have matrix_linear_eq_zero_lem_1390 : 0 ≤ J⁻¹ := inv_nonneg.2 h_lt_hyp_1466.le
  have h3 : J⁻¹ ≤ J ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le matrix_eq_zero_lem_168 (by norm_num)
  have e0 := (Real.exp_pos (-t)).le
  calc k * Real.exp x ≤ t * Real.exp x := mul_le_mul_of_nonneg_right hk (Real.exp_pos x).le
    _ ≤ t * (Real.exp (-t) * Real.exp (-t) * Real.exp (-t)) := mul_le_mul_of_nonneg_left h1 (by linarith)
    _ = (t * Real.exp (-t)) * (Real.exp (-t) * Real.exp (-t)) := by ring
    _ ≤ 1 * (J⁻¹ * J⁻¹) := mul_le_mul h2 (mul_le_mul matrix_linear_eq_lem_5150 matrix_linear_eq_lem_5150 e0 matrix_linear_eq_zero_lem_1390) (by positivity) zero_le_one
    _ ≤ J⁻¹ := by nlinarith
    _ ≤ _ := h3

theorem combinatorics_graph_le_of_exp_lem_4 {J : ℝ} (matrix_eq_zero_lem_168 : 9 ≤ J) (s : ℕ) (hs : (s : ℝ) ≤ Real.exp (3 * J)) :
    ht (-(s : ℤ), 1) ≤ J ^ (3 / 2 : ℝ) := by
  have h_lt_hyp_1466 : 0 < J := by linarith
  have e : ht (-(s : ℤ), 1) = Real.log ((max s 1 : ℕ) : ℝ) := by simp [ht]
  rw [e]
  have h3 : Real.log ((max s 1 : ℕ) : ℝ) ≤ 3 * J := by
    have hm : (1 : ℝ) ≤ ((max s 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right s 1
    rw [Real.log_le_iff_le_exp (by linarith), Nat.cast_max, Nat.cast_one]
    exact max_le hs (Real.one_le_exp (by linarith))
  have h32 : J ^ (3 / 2 : ℝ) = J * √J := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add h_lt_hyp_1466, Real.rpow_one, Real.sqrt_eq_rpow]
  have hsq : (3 : ℝ) ≤ √J := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  rw [h32]
  nlinarith

theorem log_le_of_exp_lem_36 {J t : ℝ} {k X : ℕ} (ht : 186 ≤ t) (schemes_curves_mem_lem_272 : 1 ≤ k) (hk : (k : ℝ) ≤ t)
    (hX : (X : ℝ) ≤ J ^ (1 / 10 : ℝ)) (h_le_hyp_10858 : t ^ 30 ≤ J ^ (1 / 10 : ℝ)) (matrix_linear_eq_lem_5150 : Real.exp (-t) ≤ J⁻¹)
    (matrix_eq_zero_lem_168 : 1 ≤ J) : 186 * (X : ℝ) ^ 2 * Real.log (2 * k * X) ≤ J := by
  have h_lt_hyp_1466 : 0 < J := by linarith
  set w := J ^ (1 / 10 : ℝ) with hw
  have h_lt_hyp_1398 : J = w ^ 10 := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul h_lt_hyp_1466.le]
    norm_num
  have core_arithmetic_eq_lem_1284 : 1 ≤ t := by linarith
  have polynomial_rings_eq_lem_2624 : t ^ 2 ≤ w := (pow_le_pow_right₀ core_arithmetic_eq_lem_1284 (by norm_num)).trans h_le_hyp_10858
  have hw1 : 1 ≤ w := (one_le_pow₀ core_arithmetic_eq_lem_1284).trans polynomial_rings_eq_lem_2624
  have h_log_le_hyp_1168 : Real.log J ≤ t := by
    rw [Real.log_le_iff_le_exp h_lt_hyp_1466]
    rw [Real.exp_neg] at matrix_linear_eq_lem_5150
    exact (inv_le_inv₀ (Real.exp_pos t) h_lt_hyp_1466).1 matrix_linear_eq_lem_5150
  rcases Nat.eq_zero_or_pos X with h_step_hyp_61424 | h_norm_lt_hyp_42
  · subst h_step_hyp_61424
    have e : (186 : ℝ) * ((0 : ℕ) : ℝ) ^ 2 * Real.log (2 * k * ((0 : ℕ) : ℝ)) = 0 := by simp
    linarith
  have h_le_hyp_3308 : (1 : ℝ) ≤ k := by exact_mod_cast schemes_curves_mem_lem_272
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast h_norm_lt_hyp_42
  have h_le_hyp_7734 : (1 : ℝ) ≤ 2 * k * X := by nlinarith
  have a1 : 2 * (k : ℝ) ≤ t * t := by nlinarith
  have a2 : 2 * (k : ℝ) * X ≤ t * t * w := mul_le_mul a1 hX (Nat.cast_nonneg _) (by positivity)
  have a3 : t * t * w ≤ w * w := mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  have polynomial_rings_le_lem_1128 : w * w ≤ w ^ 10 := by
    rw [← pow_two]
    exact pow_le_pow_right₀ hw1 (by norm_num)
  have diff_on_diff_exists_lem_8 : Real.log (2 * k * X) ≤ t :=
    (Real.log_le_log (by linarith) (by rw [h_lt_hyp_1398]; linarith)).trans h_log_le_hyp_1168
  have h_log_le_hyp_998 : 0 ≤ Real.log (2 * k * X) := Real.log_nonneg h_le_hyp_7734
  have h_le_hyp_7524 : (X : ℝ) ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hX 2
  calc 186 * (X : ℝ) ^ 2 * Real.log (2 * k * X) ≤ 186 * w ^ 2 * t :=
        mul_le_mul (by linarith) diff_on_diff_exists_lem_8 h_log_le_hyp_998 (by positivity)
    _ ≤ t * w ^ 2 * t :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht (sq_nonneg w)) (by linarith)
    _ = t ^ 2 * w ^ 2 := by ring
    _ ≤ w * w ^ 2 := mul_le_mul_of_nonneg_right polynomial_rings_eq_lem_2624 (sq_nonneg w)
    _ ≤ w ^ 10 := by
        rw [← pow_succ']
        exact pow_le_pow_right₀ hw1 (by norm_num)
    _ = J := h_lt_hyp_1398.symm


namespace CoreArithmeticNs104
variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {K : CoreArithmeticNs104 d n}

theorem combinatorics_graph_le_lem_176 (h : K.CoreArithmeticNs1444) (val_fld_4140 : (K.Q : ℝ) ^ 61 ≤ K.lam) (hk : (K.k : ℝ) = (K.Q : ℝ) ^ 122) :
    K.coreArithmeticDef_1504 60 + 1 + K.S.lam * √(n / K.k) ≤ 2 * K.coreArithmeticDef_1504 60 := by
  have h_le_hyp_4910 : 1 ≤ K.coreArithmeticDef_1504 61 := (one_le_div (h.core_arithmetic_le_lem_4584 61)).2 val_fld_4140
  have m := h.core_arithmetic_le_lem_574 (i := 60) (j := 61) (by norm_num)
  have hQ := h.core_arithmetic_le_lem_4584 120
  have h_le_hyp_4054 : (0 : ℝ) < 1 / (10 * (K.Q : ℝ) ^ 60) := div_pos one_pos (mul_pos (by norm_num) (h.core_arithmetic_le_lem_4584 60))
  have hsq : (1 / (10 * (K.Q : ℝ) ^ 60)) ^ 2 = 1 / (100 * (K.Q : ℝ) ^ 120) := by ring
  have hq : (n : ℝ) / K.k ≤ (1 / (10 * (K.Q : ℝ) ^ 60)) ^ 2 := by
    rw [hsq, hk, div_le_div_iff₀ (h.core_arithmetic_le_lem_4584 122) (mul_pos (by norm_num) hQ)]
    calc (n : ℝ) * (100 * (K.Q : ℝ) ^ 120) ≤ K.Q * (K.Q * (K.Q : ℝ) ^ 120) :=
          mul_le_mul h.core_arithmetic_le_lem_5030 (mul_le_mul_of_nonneg_right h.core_arithmetic_le_lem_2252 hQ.le) (mul_pos (by norm_num) hQ).le h.core_arithmetic_le_lem_6550.le
      _ = 1 * (K.Q : ℝ) ^ 122 := by ring
  have hs : √((n : ℝ) / K.k) ≤ 1 / (10 * (K.Q : ℝ) ^ 60) :=
    (Real.sqrt_le_sqrt hq).trans_eq (Real.sqrt_sq h_le_hyp_4054.le)
  have hl : K.S.lam * √((n : ℝ) / K.k) ≤ K.coreArithmeticDef_1504 60 / 10 := by
    calc K.S.lam * √((n : ℝ) / K.k) ≤ K.S.lam * (1 / (10 * (K.Q : ℝ) ^ 60)) :=
          mul_le_mul_of_nonneg_left hs h.tendsto_eventually_lem_46.le
      _ = K.coreArithmeticDef_1504 60 / 10 := by simp only [CoreArithmeticNs104.coreArithmeticDef_1504]; ring
  linarith

end CoreArithmeticNs104

theorem combinatorics_graph_eq_lem_2232 : IsCoreArithmeticEqPred2014 := by
  intro core_arithmetic_prop_lem_3032 h_le_hyp_15198 h_eq_zero_hyp_4 A d n S b C J t Q hpre
  have h_le_hyp_2940 : CoreArithmeticNs216.IsExpInjAbsNePred := by have k := core_arithmetic_prop_lem_3032.fib; unfold CoreArithmeticNs216.IsWittSubspaceEqPred1234 at k; casesm* _ ∧ _; assumption
  have zmodZmodDef_144 : CoreArithmeticNs216.IsWittSubspaceEqPred1260 := by have k := core_arithmetic_prop_lem_3032.fib; unfold CoreArithmeticNs216.IsWittSubspaceEqPred1234 at k; casesm* _ ∧ _; assumption
  have cardDef_78 : CoreArithmeticNs216.CoreArithmeticNs714 := by have k := core_arithmetic_prop_lem_3032.fib; unfold CoreArithmeticNs216.IsWittSubspaceEqPred1234 at k; casesm* _ ∧ _; assumption
  have h_step_hyp_34918 : IsCoreArithmeticLePred224 := by have k := core_arithmetic_prop_lem_3032.rep; unfold IsCoreArithmeticEqPred1736 at k; casesm* _ ∧ _; assumption
  have h_step_hyp_60222 : IsCoreArithmeticEqPred430 := by have k := core_arithmetic_prop_lem_3032.rep; unfold IsCoreArithmeticEqPred1736 at k; casesm* _ ∧ _; assumption
  have hNF : CoreArithmeticNs216.IsSumNePred4 := core_arithmetic_prop_lem_3032.core_arithmetic_eq_lem_15508
  have h_le_hyp_4848 : PolynomialRingsNs34.PolynomialRingsNs2174 := core_arithmetic_prop_lem_3032.exact.polynomial_rings_prop_lem_1164
  have hN := h_eq_zero_hyp_4 S b C J t Q hpre
  obtain ⟨h_step_hyp_47672, h_step_hyp_3868, -, htJ, matrix_linear_eq_lem_5150⟩ := h_le_hyp_15198 S b C J t Q hpre
  set K := coreArithmeticDef_2936 S b J t Q with hK
  have h_step_hyp_9322 : (1 : ℝ) ≤ Q := by exact_mod_cast (le_trans (by norm_num) hpre.prop_fld_278 : 1 ≤ Q)
  have h_step_hyp_45786 : ∀ i, i ≤ 200 → (Q : ℝ) ^ i ≤ t := fun i hi => (pow_le_pow_right₀ h_step_hyp_9322 hi).trans hpre.prop_fld_270
  have core_arithmetic_eq_lem_1284 : (1 : ℝ) ≤ t := by linarith
  have h_le_hyp_14672 : (K.k : ℝ) = (Q : ℝ) ^ 122 := by show ((Q ^ 122 : ℕ) : ℝ) = _; push_cast; rfl
  have core_arithmetic_eq_lem_17526 : (K.k : ℝ) ≤ t := h_le_hyp_14672 ▸ h_step_hyp_45786 122 (by norm_num)
  have core_arithmetic_eq_lem_1694 : 2 ≤ K.k := hN.nodes.1
  have h_lt_hyp_660 : 0 < K.k := by omega
  have h_le_hyp_6572 : (Q : ℝ) ^ 60 ≤ J := hN.combinatorics_graph_le_lem_480
  have hJ1 : (1 : ℝ) ≤ J := (one_le_pow₀ h_step_hyp_9322).trans h_le_hyp_6572
  have h_le_hyp_12550 : (9 : ℝ) ≤ J := by
    have h_le_hyp_11280 : (100 : ℝ) ≤ Q := by exact_mod_cast hpre.prop_fld_278
    have := pow_le_pow_right₀ h_step_hyp_9322 (by norm_num : 1 ≤ 60)
    rw [pow_one] at this
    linarith
  have h_le_hyp_4030 : (K.Q : ℝ) ^ 61 ≤ K.lam :=
    (h_step_hyp_45786 61 (by norm_num)).trans ((le_self_pow₀ core_arithmetic_eq_lem_1284 (by norm_num)).trans h_step_hyp_3868)
  intro σ _ _ Z z α γ a y core_arithmetic_prop_lem_2620
  have hfin : A.ConvexMeasureReductionNs2 y := core_arithmetic_prop_lem_2620.IsMvpolyPolyCoeffEventuallyPred.1.1
  obtain ⟨F⟩ := h_le_hyp_2940 Z z α γ y K.ρ₀ K.k K.k (fun v : Fin K.k => ((v : ℕ) : ℤ) + 1) 0 core_arithmetic_prop_lem_2620.val_fld_160 core_arithmetic_prop_lem_2620.ne
    (fun v w e => Fin.ext (by simpa using e))
    (fun v => by
      have := v.isLt
      rw [abs_of_nonneg (by positivity)]
      omega)
    h_lt_hyp_660 hfin core_arithmetic_prop_lem_2620.card_eq_lem_318.1
  have h_step_hyp_7150 : ∀ s : ℕ, F.ConvexMeasureSitesNs2 (-(s : ℤ), 1) := fun s =>
    ⟨isCoprime_one_right, one_ne_zero, fun v => by dsimp only; omega⟩
  refine ⟨fun s => F.convex_measure_eq_lem_120 (-(s : ℤ), 1), fun s hs => ?_, fun s u G L a₀ hs hu hL => ?_⟩
  · have hπ : (K.k : ℝ) * Real.exp (z γ - z α) ≤ K.π := by
      have val_fld_2332 : z γ + t ^ 2 ≤ z α := core_arithmetic_prop_lem_2620.abelian_heights_eq_lem_3072
      exact exp_le_lem_528 hJ1 (by linarith) core_arithmetic_eq_lem_17526 matrix_linear_eq_lem_5150 (by linarith)
    have h_eq_hyp_7622 : ht (-(s : ℤ), 1) ≤ J ^ (3 / 2 : ℝ) := combinatorics_graph_le_of_exp_lem_4 h_le_hyp_12550 s hs
    have hsum : ∑ x, (a x : ℝ) ≤ t ^ 3 :=
      core_arithmetic_prop_lem_2620.sum.trans ((h_step_hyp_45786 28 (by norm_num)).trans (le_self_pow₀ core_arithmetic_eq_lem_1284 (by norm_num)))
    have h_lt_hyp_160 : (K.k : ℝ) ≤ t ^ 9 := core_arithmetic_eq_lem_17526.trans (le_self_pow₀ core_arithmetic_eq_lem_1284 (by norm_num))
    have h_le_hyp_6414 : (K.k : ℝ) ≤ t ^ 10 := core_arithmetic_eq_lem_17526.trans (le_self_pow₀ core_arithmetic_eq_lem_1284 (by norm_num))
    have hρ : (K.ρ₀ : ℝ) ≤ t ^ (b + 16) := Nat.floor_le (by positivity)
    obtain ⟨-, hD, -, hrep⟩ := hNF F S b C J t a _ _ _ (-(s : ℤ), 1) hpre.num hpre.matrix_linear_mem_of_mvpoly_poly_lem_134 hpre.core_arithmetic_le_lem_538 core_arithmetic_prop_lem_2620.ne
      core_arithmetic_prop_lem_2620.val_fld_160.1 hfin core_arithmetic_prop_lem_2620.IsMvpolyPolyCoeffEventuallyPred.2 hsum core_arithmetic_prop_lem_2620.absDef_184 ⟨h_lt_hyp_660, h_lt_hyp_160⟩ h_le_hyp_6414 hρ core_arithmetic_prop_lem_2620.card_eq_lem_318.2 (h_step_hyp_7150 s) h_eq_hyp_7622
    have fib := cardDef_78 F S (-(s : ℤ), 1) hfin (h_step_hyp_7150 s)
    have h2 := h_step_hyp_60222 S _ _ _ _ _ _ (K.k : ℝ≥0) hrep
    rw [smul_inv_smul₀ (by exact_mod_cast h_lt_hyp_660.ne' : (K.k : ℝ≥0) ≠ 0)] at h2
    refine ⟨⟨fib.1, fib.2.1.mono (by have := hN.nodes.2.1; omega), hD.trans ?_⟩, ?_⟩
    · show J ^ 2 ≤ ((2 : ℕ) : ℝ) * J ^ 2
      have := sq_nonneg J
      push_cast
      linarith
    · refine h_step_hyp_34918 S _ _ _ _ _ _ _ _ _ h2 ?_ ?_ ?_
      · rw [NNReal.coe_natCast]
        exact mul_le_mul_of_nonneg_left (CoreArithmeticNs104.combinatorics_graph_le_lem_176 hN h_le_hyp_4030 h_le_hyp_14672) (Nat.cast_nonneg _)
      · push_cast
        linarith
      · have h_le_hyp_344 : J ^ 5 ≤ J ^ 6 := pow_le_pow_right₀ hJ1 (by norm_num)
        show ((1 : ℕ) : ℝ) * J ^ 6 + J ^ 5 ≤ ((2 : ℕ) : ℝ) * J ^ 6
        push_cast
        linarith
  · have artin_galois_eq_lem_252 : F.E.MatrixLinearNs2764 (0, 1) := by simpa [primeDef] using zmodZmodDef_144 F (0, 1) (by simpa using h_step_hyp_7150 0)
    have h_step_hyp_2702 : F.E.MatrixLinearNs2764 (((-(s : ℤ) : ℤ) : ℚ), 1) := by simpa [primeDef] using zmodZmodDef_144 F _ (h_step_hyp_7150 s)
    obtain ⟨c, hc1, norm_le_lem_26, hc3⟩ := h_le_hyp_4848 A d K.k F.E (-(s : ℤ)) u G L a₀ core_arithmetic_eq_lem_1694 (by omega)
      (dvd_neg.2 (Int.natCast_dvd_natCast.2  hu)) artin_galois_eq_lem_252 h_step_hyp_2702 hL
    refine ⟨c, hc1, norm_le_lem_26, ?_⟩
    have e0 : F.convex_measure_eq_lem_120 (-((0 : ℕ) : ℤ),     1) = F.E.convex_measure_eq_lem_120 (0, 1) := by simp [CoreArithmeticNs216.SchemesCurvesNs262.convex_measure_eq_lem_120, primeDef]
    have sum_eq_lem_1098 : F.convex_measure_eq_lem_120 (-(s : ℤ), 1) = F.E.convex_measure_eq_lem_120 (((-(s : ℤ) : ℤ) : ℚ), 1) := by
      simp only [CoreArithmeticNs216.SchemesCurvesNs262.convex_measure_eq_lem_120, primeDef, Int.cast_one]
    show (L : ℝ) * CoreArithmeticNs908.logSumDef_22 A u G     ((F.convex_measure_eq_lem_120 (-((0 : ℕ) : ℤ), 1)).step c)
        ((F.convex_measure_eq_lem_120 (-(s : ℤ), 1)).step      ((c : ℝ) - G * K.k)) ≤ K.k * d.D y - d.D (F.convex_measure_eq_lem_120 (-((0 : ℕ) : ℤ), 1)) + K.J
    rw [e0, sum_eq_lem_1098]
    refine hc3.trans ?_
    have hz : ∀ v, d.D (F.E.z v) = d.D y := fun v => by
      rw [F.convexMeasureDef_462 v]
      exact d.convex_measure_eq_lem_2552 (F.g v) hfin
    have h_eq_hyp_1778 : F.E.PolynomialRingsNs1248 = K.k * K.ρ₀ := by
      simp only [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, F.range, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hX : ((K.k * K.ρ₀ : ℕ) : ℝ) ≤ J ^ (1 / 10 : ℝ) := by
      have h1 : K.k * K.ρ₀ ≤ K.ρ := hN.nodes.2.1
      have h2 : (K.ρ : ℝ) ≤ J ^ (1 / 10 : ℝ) := Nat.floor_le (Real.rpow_nonneg (by linarith) _)
      exact (Nat.cast_le.2 h1).trans h2
    have h_le_hyp_10858 : t ^ 30 ≤ J ^ (1 / 10 : ℝ) := (pow_le_pow_right₀ core_arithmetic_eq_lem_1284 (by omega)).trans htJ
    have htail := log_le_of_exp_lem_36 (by linarith) h_lt_hyp_660 core_arithmetic_eq_lem_17526 hX h_le_hyp_10858 matrix_linear_eq_lem_5150 hJ1
    have h_step_hyp_28052 : K.J = J := rfl
    unfold PolynomialRingsNs34.WittSubspaceNs134
    simp only [hz, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h_eq_hyp_1778, F.convex_measure_eq_lem_4866, h_step_hyp_28052]
    linarith

end Arithmetic2.E.CoreArithmeticNs3364
