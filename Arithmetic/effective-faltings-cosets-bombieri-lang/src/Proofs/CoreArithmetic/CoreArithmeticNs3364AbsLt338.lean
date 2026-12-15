import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticStruct360
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E.CoreArithmeticNs42 Arithmetic2.E.PolynomialRingsNs34

theorem abs_lt_lem_338 : ∀ x : ℕ, x < 2 ^ x
  | 0 => Nat.one_pos
  | x + 1 => by
    have h := abs_lt_lem_338 x
    rw [pow_succ]
    linarith

theorem core_arithmetic_le_lem_6456 (Q : ℕ) : Q ^ 19 ≤ 2 ^ (19 * (Nat.log 2 Q + 1)) := by
  rw [pow_mul']
  exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by norm_num) Q).le 19

theorem core_arithmetic_le_lem_4836 {Q : ℕ} (hQ : 16 ≤ Q) : 2 ^ (2 * (19 * (Nat.log 2 Q + 1))) * 2 ≤ Q ^ 50 := by
  have h1 : 2 ^ (Nat.log 2 Q + 1) ≤ 2 * Q := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  have h2 : 2 ^ 39 ≤ Q ^ 12 := le_trans (by norm_num) (Nat.pow_le_pow_left hQ 12)
  have h3 : 2 * (19 * (Nat.log 2 Q + 1)) = (Nat.log 2 Q + 1) * 38 := by ring
  calc 2 ^ (2 * (19 * (Nat.log 2 Q + 1))) * 2 = (2 ^ (Nat.log 2 Q + 1)) ^ 38 * 2 := by
        rw [h3, pow_mul]
    _ ≤ (2 * Q) ^ 38 * 2 := Nat.mul_le_mul_right 2 (Nat.pow_le_pow_left h1 38)
    _ = 2 ^ 39 * Q ^ 38 := by ring
    _ ≤ Q ^ 12 * Q ^ 38 := Nat.mul_le_mul_right _ h2
    _ = Q ^ 50 := by ring

theorem core_arithmetic_le_lem_4052 {Q : ℕ} (hQ : 1 ≤ Q) : 2 * (19 * (Nat.log 2 Q + 1)) ≤ 38 * Q := by
  have h : Nat.log 2 Q < Q := (abs_lt_lem_338 _).trans_le (Nat.pow_log_le_self 2 (by omega))
  omega

theorem core_arithmetic_eq_lem_7604 : IsCoreArithmeticEqPred638 := by
  intro core_arithmetic_prop_lem_3032 core_arithmetic_eq_lem_6156 val_fld_4674 val_fld_1302 val_fld_4844 A d n ι _ _ K dep τ hN hS R q m hG
  unfold IsCoreArithmeticLePred394
  intro y e h_step_hyp_10188 he h_step_hyp_22496
  have hML : CoreArithmeticStruct174 K := core_arithmetic_eq_lem_6156 K hN
  obtain ⟨h_step_hyp_41950, -, -⟩ := val_fld_4674 K dep τ hN hS R q m hG
  obtain ⟨g, hoff, hdist⟩ := h_step_hyp_41950
  obtain ⟨-, -, -, -, h_step_hyp_18492, -, -, h_step_hyp_40282, -⟩ := core_arithmetic_prop_lem_3032.MatrixLinearNs2798
  have h_step_hyp_22306 : CoreArithmeticNs48.IsCoreArithmeticExistsPred16 K.S R.I (g • y) e ((K.Q : ℝ) ^ 10 * K.μ + 1) := by
    have h := h_step_hyp_40282 K.S R.I R.F g⁻¹ y e (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) 1 h_step_hyp_22496
      (val_fld_1302 K dep τ hN hS R q m g hoff)
    rwa [inv_inv] at h
  have schemes_curves_mem_lem_272 := core_arithmetic_le_lem_6456 K.Q
  have core_arithmetic_eq_lem_1694 := core_arithmetic_le_lem_4836 (le_trans (by norm_num) hN.prop_fld_278)
  have prop_fld_1940 := core_arithmetic_le_lem_4052 (le_trans (by norm_num) hN.prop_fld_278)
  generalize 19 * (Nat.log 2 K.Q + 1) = k at schemes_curves_mem_lem_272 core_arithmetic_eq_lem_1694 prop_fld_1940
  have h_le_hyp_3308 : (K.Q : ℝ) ^ 19 ≤ 2 ^ k := by exact_mod_cast schemes_curves_mem_lem_272
  have h_le_hyp_6212 : (2 : ℝ) ^ (2 * k) * 2 ≤ (K.Q : ℝ) ^ 50 := by exact_mod_cast core_arithmetic_eq_lem_1694
  have h_le_hyp_7428 : ((2 * k : ℕ) : ℝ) ≤ 38 * K.Q := by exact_mod_cast prop_fld_1940
  have h_le_hyp_15132 : Real.sqrt 2 ^ (2 * k) = 2 ^ k := by
    rw [pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h_step_hyp_61964 := hML.mv g y h_step_hyp_10188.1
  have h_step_hyp_26104 : K.CoreArithmeticNs2922 (g • y) := h_step_hyp_61964.2.2.2.2 h_step_hyp_10188
  have hY : 0 ≤ norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := convex_measure_eq_zero_lem_728 _
  have h_le_hyp_14146 : 2 ^ (2 * k) * (K.Q ^ 10 * K.ρ) ≤ K.S.CombinatoricsGraphNs470 :=
    calc 2 ^ (2 * k) * (K.Q ^ 10 * K.ρ) ≤ K.Q ^ 50 * (K.Q ^ 10 * K.ρ) :=
          Nat.mul_le_mul_right _ ((le_mul_of_one_le_right (Nat.zero_le _) (by norm_num)).trans core_arithmetic_eq_lem_1694)
      _ = K.Q ^ 60 * K.ρ := by ring
      _ ≤ K.S.CombinatoricsGraphNs470 := hN.low.1
  have hρ : (1 : ℝ) ≤ K.ρ := by exact_mod_cast hN.convex_measure_le_lem_3906
  have hX : K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
    le_mul_of_one_le_left hN.core_arithmetic_le_lem_4090.le (one_le_mul_of_one_le_of_one_le (hN.convex_measure_le_lem_26 10) hρ)
  have hc : 2 * K.S.c₀ * (K.S.CombinatoricsGraphNs470 : ℝ) ^ 2 ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
    ((hN.coreArithmeticDef_2634.trans (div_le_self hN.core_arithmetic_le_lem_4924.le (hN.convex_measure_le_lem_26 60))).trans hN.low.2.2.1).trans hX
  have h_eq_hyp_8532 : (2 : ℝ) ^ (2 * k) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ + 2 * K.S.c₀ * (K.S.CombinatoricsGraphNs470 : ℝ) ^ 2) ≤ K.S.AbelianHeightsNs490 :=
    calc (2 : ℝ) ^ (2 * k) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ + 2 * K.S.c₀ * (K.S.CombinatoricsGraphNs470 : ℝ) ^ 2)
        ≤ (2 : ℝ) ^ (2 * k) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ + (K.Q : ℝ) ^ 10 * K.ρ * K.D₀) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ((2 : ℝ) ^ (2 * k) * 2) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) := by ring
      _ ≤ (K.Q : ℝ) ^ 50 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) :=
          mul_le_mul_of_nonneg_right h_le_hyp_6212 (by linarith [hN.core_arithmetic_le_lem_4090])
      _ = (K.Q : ℝ) ^ 60 * K.ρ * K.D₀ := by ring
      _ ≤ K.S.AbelianHeightsNs490 := hN.low.2.1
  have hcard : (K.Q : ℝ) ^ 10 * K.μ + 1 + 2 * ((2 * k : ℕ) : ℝ) * K.S.coreArithmeticDef_1400 < K.S.W.card := by
    apply hN.card_le_lem_334
    have e1 : (K.Q : ℝ) ^ 10 + 1 + 76 * K.Q ≤ (K.Q : ℝ) ^ 60 := by
      have a1 := hN.witt_subspace_le_of_submodule_lem_4 (i := 1) (j := 10) (by norm_num)
      have a2 := hN.witt_subspace_le_of_submodule_lem_4 (i := 10) (j := 60) (by norm_num)
      have a3 := hN.convex_measure_le_lem_26 10
      rw [pow_one] at a1
      linarith [hN.core_arithmetic_le_lem_6550]
    have e2 : 2 * ((2 * k : ℕ) : ℝ) * K.S.coreArithmeticDef_1400 ≤ 2 * (38 * K.Q) * K.μ :=
      mul_le_mul (by linarith) hN.coreArithmeticDef_1400.2.1 hN.coreArithmeticDef_1400.1 (by positivity)
    have matrix_linear_eq_lem_9940 := mul_le_mul_of_nonneg_right e1 hN.core_arithmetic_le_lem_5734
    linarith [hN.card_le_lem_364]
  have ha : 0 ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J :=
    mul_nonneg (mul_nonneg (hN.core_arithmetic_le_lem_4584 8).le hN.tendsto_eventually_lem_46.le) hN.core_arithmetic_le_lem_4924.le
  have ha' : 0 ≤ K.coreArithmeticDef_1504 60 * K.J := mul_nonneg (hN.convex_measure_lt_lem_126 60).le hN.core_arithmetic_le_lem_4924.le
  have hμ : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hN.core_arithmetic_le_lem_4924.le (hN.core_arithmetic_le_lem_4584 60).le
  have main : -logPrimeDef_12 d q (R.IsConvexMeasureExistsPred2 q m) (g • y) ≤
      ((K.Q : ℝ) ^ 8 * K.lam * K.J / Real.sqrt 2 ^ (2 * k) + 2 * (K.coreArithmeticDef_1504 60 * K.J)) * norm_integral_eq_of_measurable_lem (g • y).matrix_linear_eq_lem_3254 +
        4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.coreArithmeticDef_1504 60 * K.J)) * (e + K.S.mvpoly_poly_eq_lem_4) +
        K.J / (K.Q : ℝ) ^ 60 :=
    h_step_hyp_18492 K.S R.I _ _ _ _ (val_fld_4844 K dep τ hN hS R q m hG) ha ha' hμ hN.coreArithmeticDef_1400.1 (2 * k) (g • y)
      (K.Q ^ 10 * K.ρ) _ e _ h_step_hyp_26104.1 h_step_hyp_26104.2.1 h_step_hyp_26104.2.2 h_le_hyp_14146 h_eq_hyp_8532 h_step_hyp_22306 he hcard
  rw [h_le_hyp_15132, h_step_hyp_61964.2.1] at main
  have hvol : (A.pl q).convex_measure_eq_lem_7024 (R.IsConvexMeasureExistsPred2 q m) = 0 := ((A.pl q).abs_eq_zero_lem_218 ((m : ℝ≥0) • R.y₀) ((m : ℝ≥0) • R.y₀)).2.1
  have h_eq_zero_hyp_114 : (A.pl q).convex_measure_eq_lem_7024 (g • R.IsConvexMeasureExistsPred2 q m) = 0 := (A.witt_subspace_eq_lem_2598 q g _).1.trans hvol
  have val_fld_5822 : logPrimeDef_12 d q (g • R.IsConvexMeasureExistsPred2 q m) (g • y) = logPrimeDef_12 d q (R.IsConvexMeasureExistsPred2 q m) y :=
    (core_arithmetic_prop_lem_3032.exact.t1 A d q g (R.IsConvexMeasureExistsPred2 q m)).2.2.1 y h_step_hyp_10188.1
  have val_fld_6406 := (core_arithmetic_prop_lem_3032.exact.t2 A d q (g • R.IsConvexMeasureExistsPred2 q m) (R.IsConvexMeasureExistsPred2 q m) h_eq_zero_hyp_114 hvol).2.1 (g • y)
  rw [h_step_hyp_61964.2.1] at val_fld_6406
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  have h_log_supp_eq_hyp_4 : (m : ℝ) * Real.log (q : ℕ) ≤ K.L := hG.hi.trans (by linarith [hN.IsSchemesCurvesNeZeroPred10.1])
  have h_step_hyp_41426 : K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) = 2 * K.coreArithmeticDef_1504 11 * K.J := by
    have h1 := CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_le_lem_6186 (K := K) 0
    have h2 := hN.core_arithmetic_eq_lem_15244 (a := 2) (i := 11) (j := 13) rfl
    rw [CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_lt_lem_878] at h1
    calc K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) = 2 * (K.Q : ℝ) ^ 2 * (K.L * K.lam) := by ring
      _ = 2 * ((K.Q : ℝ) ^ 2 * K.coreArithmeticDef_1504 13) * K.J := by rw [h1]; ring
      _ = 2 * K.coreArithmeticDef_1504 11 * K.J := by rw [h2]
  have matrix_linear_mem_of_ideal_lem_42 : Real.log (q : ℕ) * (norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 * dist (g • R.IsConvexMeasureExistsPred2 q m) (R.IsConvexMeasureExistsPred2 q m)) ≤ 2 * K.coreArithmeticDef_1504 11 * K.J * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 :=
    calc Real.log (q : ℕ) * (norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 * dist (g • R.IsConvexMeasureExistsPred2 q m) (R.IsConvexMeasureExistsPred2 q m))
        ≤ Real.log (q : ℕ) * (norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 * (m * (2 * (K.Q : ℝ) ^ 2 * K.lam))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdist hY) diff_on_diff_exists_lem_8
      _ = ((m : ℝ) * Real.log (q : ℕ)) * (2 * (K.Q : ℝ) ^ 2 * K.lam) * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := by ring
      _ ≤ K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_log_supp_eq_hyp_4
            (mul_nonneg (by positivity) hN.tendsto_eventually_lem_46.le)) hY
      _ = 2 * K.coreArithmeticDef_1504 11 * K.J * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := by rw [h_step_hyp_41426]
  have s1 : -logPrimeDef_12 d q (R.IsConvexMeasureExistsPred2 q m) y ≤ -logPrimeDef_12 d q (R.IsConvexMeasureExistsPred2 q m) (g • y) + 2 * K.coreArithmeticDef_1504 11 * K.J * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := by
    have := (abs_le.1 val_fld_6406).1
    rw [val_fld_5822] at this
    linarith
  have h_ne_zero_hyp_604 : (K.Q : ℝ) ≠ 0 := hN.core_arithmetic_le_lem_6550.ne'
  have c0 : (K.Q : ℝ) ^ 8 * K.lam * K.J / 2 ^ k ≤ K.coreArithmeticDef_1504 11 * K.J :=
    calc (K.Q : ℝ) ^ 8 * K.lam * K.J / 2 ^ k ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / (K.Q : ℝ) ^ 19 :=
          div_le_div_of_nonneg_left ha (hN.core_arithmetic_le_lem_4584 19) h_le_hyp_3308
      _ = K.coreArithmeticDef_1504 11 * K.J := by
          rw [CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_eq_lem_19790]
          field_simp
  have c1 : ((K.Q : ℝ) ^ 8 * K.lam * K.J / 2 ^ k + 2 * (K.coreArithmeticDef_1504 60 * K.J) + 2 * K.coreArithmeticDef_1504 11 * K.J) * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ≤
      K.coreArithmeticDef_1504 10 * K.J * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := by
    apply mul_le_mul_of_nonneg_right _ hY
    have a1 := hN.core_arithmetic_le_lem_574 (i := 11) (j := 60) (by norm_num)
    have a2 := hN.core_arithmetic_le_lem_574 (i := 10) (j := 11) (by norm_num)
    have a3 : K.coreArithmeticDef_1504 60 * K.J ≤ K.coreArithmeticDef_1504 11 * K.J := mul_le_mul_of_nonneg_right (hN.convex_measure_le_lem_3740 (by norm_num)) hN.core_arithmetic_le_lem_4924.le
    have polynomial_rings_le_lem_1128 : 100 * (K.coreArithmeticDef_1504 11 * K.J) ≤ K.coreArithmeticDef_1504 10 * K.J := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right a2 hN.core_arithmetic_le_lem_4924.le
    have polynomial_rings_le_lem_1056 := hN.convex_measure_lt_lem_126 11
    nlinarith [hN.core_arithmetic_le_lem_4924]
  have hB : 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.coreArithmeticDef_1504 60 * K.J)) ≤
      (K.Q : ℝ) ^ 11 * K.lam * K.J := by
    have hP : 0 < K.lam * K.J := mul_pos hN.tendsto_eventually_lem_46 hN.core_arithmetic_le_lem_4924
    have mvpoly_poly_eq_lem_1986 : (K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.coreArithmeticDef_1504 60 * K.J) ≤ 3 * (K.Q : ℝ) ^ 8 * (K.lam * K.J) := by
      have f1 : K.coreArithmeticDef_1504 60 ≤ K.lam := (hN.convex_measure_le_lem_3740 (Nat.zero_le 60)).trans_eq CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_lt_lem_878
      have f2 : K.coreArithmeticDef_1504 60 * K.J ≤ K.lam * K.J := mul_le_mul_of_nonneg_right f1 hN.core_arithmetic_le_lem_4924.le
      have linear_recurrence_eq_lem_228 : K.lam * K.J ≤ (K.Q : ℝ) ^ 8 * (K.lam * K.J) := le_mul_of_one_le_left hP.le (hN.convex_measure_le_lem_26 8)
      linarith
    have polynomial_rings_eq_lem_4406 : 4 * ((2 * k : ℕ) : ℝ) ≤ 152 * K.Q := by linarith
    have polynomial_rings_eq_lem_3516 : 456 * (K.Q : ℝ) ^ 9 ≤ (K.Q : ℝ) ^ 11 := by
      have g1 := hN.witt_subspace_le_of_submodule_lem_4 (i := 9) (j := 10) (by norm_num)
      have g2 := hN.witt_subspace_le_of_submodule_lem_4 (i := 10) (j := 11) (by norm_num)
      have coreArithmeticDef_2204 := hN.core_arithmetic_le_lem_4584 9
      linarith
    calc 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.coreArithmeticDef_1504 60 * K.J))
        ≤ (152 * K.Q) * (3 * (K.Q : ℝ) ^ 8 * (K.lam * K.J)) :=
          mul_le_mul polynomial_rings_eq_lem_4406 mvpoly_poly_eq_lem_1986 (by positivity) (by positivity)
      _ = 456 * (K.Q : ℝ) ^ 9 * (K.lam * K.J) := by ring
      _ ≤ (K.Q : ℝ) ^ 11 * (K.lam * K.J) := mul_le_mul_of_nonneg_right polynomial_rings_eq_lem_3516 hP.le
      _ = (K.Q : ℝ) ^ 11 * K.lam * K.J := by ring
  have hB0 : 0 ≤ 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.coreArithmeticDef_1504 60 * K.J)) := by positivity
  have c2 := mul_le_mul_of_nonneg_right hB he
  have matrix_linear_eq_lem_12938 : 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.coreArithmeticDef_1504 60 * K.J)) * K.S.mvpoly_poly_eq_lem_4 ≤ K.coreArithmeticDef_1504 49 * K.J :=
    calc 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.coreArithmeticDef_1504 60 * K.J)) * K.S.mvpoly_poly_eq_lem_4
        ≤ 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.coreArithmeticDef_1504 60 * K.J)) * (1 / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_left hN.tr.1 hB0
      _ ≤ (K.Q : ℝ) ^ 11 * K.lam * K.J * (1 / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_right hB (by positivity)
      _ = K.coreArithmeticDef_1504 49 * K.J := by
          rw [CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_eq_lem_19790]
          field_simp
  have combinatoricsGraphDef_634 : K.coreArithmeticDef_1504 49 * K.J + K.J / (K.Q : ℝ) ^ 60 ≤ K.coreArithmeticDef_1504 40 * K.J := by
    have f1 : K.J / (K.Q : ℝ) ^ 60 ≤ K.coreArithmeticDef_1504 60 * K.J := by
      rw [CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_eq_lem_19790, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hN.core_arithmetic_le_lem_4924.le hN.convex_measure_eventually_lem_86) (hN.core_arithmetic_le_lem_4584 60).le
    have f2 : K.coreArithmeticDef_1504 49 * K.J ≤ K.coreArithmeticDef_1504 41 * K.J :=
      mul_le_mul_of_nonneg_right (hN.convex_measure_le_lem_3740 (by norm_num)) hN.core_arithmetic_le_lem_4924.le
    have linear_recurrence_eq_lem_228 : K.coreArithmeticDef_1504 60 * K.J ≤ K.coreArithmeticDef_1504 41 * K.J :=
      mul_le_mul_of_nonneg_right (hN.convex_measure_le_lem_3740 (by norm_num)) hN.core_arithmetic_le_lem_4924.le
    have linear_recurrence_eq_lem_836 : 100 * (K.coreArithmeticDef_1504 41 * K.J) ≤ K.coreArithmeticDef_1504 40 * K.J := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hN.core_arithmetic_le_lem_574 (by norm_num)) hN.core_arithmetic_le_lem_4924.le
    have linear_recurrence_eq_lem_360 : 0 ≤ K.coreArithmeticDef_1504 41 * K.J := mul_nonneg (hN.convex_measure_lt_lem_126 41).le hN.core_arithmetic_le_lem_4924.le
    linarith
  linarith [main, s1, c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634]

end Arithmetic2.E.CoreArithmeticNs3364
