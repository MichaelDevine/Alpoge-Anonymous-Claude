import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart30
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLe

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666

namespace CoreArithmeticNs2804

theorem core_arithmetic_le_lem_3752 {Q : ℝ} {j : ℕ} (hQ : 0 ≤ Q) (h : Q ^ 42 ≤ 2 ^ j) :
    Q ^ 21 ≤ √2 ^ j := by
  have e : (√2 ^ j) ^ 2 = 2 ^ j := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h' : (Q ^ 21) ^ 2 ≤ (√2 ^ j) ^ 2 := by
    rw [e, ← pow_mul]
    exact h
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h'

end CoreArithmeticNs2804

open CoreArithmeticNs2804 in
theorem core_arithmetic_eq_lem_7604 : IsCoreArithmeticEqPred638 := by
  intro val_fld_3890 val_fld_5448 core_arithmetic_eq_lem_6156 val_fld_4674 val_fld_1302 val_fld_4844 A n ι _ _ K dep τ
    hN hS R q m hG
  unfold IsCoreArithmeticLePred394
  intro y e h_step_hyp_10188 he h_step_hyp_22496
  have hML : CoreArithmeticStruct174 K := core_arithmetic_eq_lem_6156 K hN
  obtain ⟨h_step_hyp_41950, -, -⟩ := val_fld_4674 K dep τ hN hS R q m hG
  obtain ⟨g, hoff, hdist⟩ := h_step_hyp_41950
  have h_step_hyp_22306 : K.S.IsCoreArithmeticExistsPred332 R.I₀ R.I (g • y) (2 * (norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 + e)) e ((K.Q : ℝ) ^ 10 * K.μ + 1) :=
    val_fld_3890 K.S R.F R.I₀ R.I g y e (10 * K.π) _ 1 h_step_hyp_22496
      (val_fld_1302 K dep τ hN hS R q m g hoff)
  obtain ⟨core_arithmetic_eq_lem_3242, has_deriv_eq_lem_62, h_poly_hyp_102⟩ := hN.depth
  have h_le_hyp_13298 : (K.Q : ℝ) ^ 42 ≤ 2 ^ K.j₀ := by exact_mod_cast core_arithmetic_eq_lem_3242
  have h_deriv_le_hyp_2 : (2 : ℝ) ^ K.j₀ ≤ 2 * (K.Q : ℝ) ^ 42 := by exact_mod_cast has_deriv_eq_lem_62
  have h_le_hyp_5160 : (K.j₀ : ℝ) ≤ (K.Q : ℝ) ^ 2 := by exact_mod_cast h_poly_hyp_102
  have hs : (K.Q : ℝ) ^ 21 ≤ √2 ^ K.j₀ := core_arithmetic_le_lem_3752 hN.core_arithmetic_le_lem_6550.le h_le_hyp_13298
  have hs0 : 0 < √2 ^ K.j₀ := (hN.core_arithmetic_le_lem_4584 21).trans_le hs
  have h_step_hyp_61964 := hML.mv g y h_step_hyp_10188.1
  have h_step_hyp_26104 : K.CoreArithmeticNs2922 (g • y) := h_step_hyp_61964.2.2.2.2 h_step_hyp_10188
  have hY : 0 ≤ norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := convex_measure_eq_zero_lem_728 _
  have hδ : 0 ≤ 2 * (norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 + e) := by positivity
  have h_le_hyp_14146 : 2 ^ K.j₀ * (K.Q ^ 10 * K.ρ) ≤ K.S.CombinatoricsGraphNs470 := by
    have h2 : 2 * K.Q ^ 42 ≤ K.Q ^ 43 :=
      calc 2 * K.Q ^ 42 ≤ K.Q * K.Q ^ 42 := Nat.mul_le_mul_right _ (by have := hN.prop_fld_278; omega)
        _ = K.Q ^ 43 := by ring
    calc 2 ^ K.j₀ * (K.Q ^ 10 * K.ρ) ≤ K.Q ^ 43 * (K.Q ^ 10 * K.ρ) :=
          Nat.mul_le_mul_right _ (has_deriv_eq_lem_62.trans h2)
      _ = K.Q ^ 53 * K.ρ := by ring
      _ ≤ K.Q ^ 200 * K.ρ :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by have := hN.prop_fld_278; omega) (by norm_num))
      _ ≤ K.S.CombinatoricsGraphNs470 := hN.low.1
  have hρ : (1 : ℝ) ≤ K.ρ := by exact_mod_cast hN.convex_measure_le_lem_3906
  have hX : K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
    le_mul_of_one_le_left hN.core_arithmetic_le_lem_4090.le (one_le_mul_of_one_le_of_one_le (hN.convex_measure_le_lem_26 10) hρ)
  have ideal_iff_lem_88 : K.S.coreArithmeticDef_2634 ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
    ((hN.coreArithmeticDef_2634.trans (div_le_self hN.core_arithmetic_le_lem_4924.le (hN.convex_measure_le_lem_26 60))).trans hN.low.2.2.1).trans hX
  have h_le_hyp_696 : 0 ≤ K.S.coreArithmeticDef_2634 := by
    have := K.S.witt_subspace_eq_of_mvpoly_poly_lem_350.nonneg
    unfold CoreArithmeticNs106.coreArithmeticDef_2634
    positivity
  have h_eq_hyp_8532 : (2 : ℝ) ^ K.j₀ * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ + K.S.coreArithmeticDef_2634) ≤ K.S.AbelianHeightsNs490 := by
    have h_step_hyp_61424 : 0 ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := hN.core_arithmetic_le_lem_4090.le.trans hX
    have h4 : 4 * (K.Q : ℝ) ^ 42 ≤ (K.Q : ℝ) ^ 190 :=
      le_trans (by linarith [hN.core_arithmetic_le_lem_4584 42]) (hN.witt_subspace_le_of_submodule_lem_4 (i := 42) (j := 190) (by norm_num))
    calc (2 : ℝ) ^ K.j₀ * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ + K.S.coreArithmeticDef_2634)
        ≤ (2 * (K.Q : ℝ) ^ 42) * (2 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀)) :=
          mul_le_mul h_deriv_le_hyp_2 (by linarith) (by linarith) (by positivity)
      _ = (4 * (K.Q : ℝ) ^ 42) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) := by ring
      _ ≤ (K.Q : ℝ) ^ 190 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) := mul_le_mul_of_nonneg_right h4 h_step_hyp_61424
      _ = (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ := by ring
      _ ≤ K.S.AbelianHeightsNs490 := hN.low.2.1
  have hcard : (K.Q : ℝ) ^ 10 * K.μ + 1 + ((K.j₀ : ℝ) + 1) * K.S.coreArithmeticDef_1400 < K.S.card := by
    apply hN.card_le_lem_334
    have e1 : (K.Q : ℝ) ^ 10 + 1 + ((K.Q : ℝ) ^ 2 + 1) ≤ (K.Q : ℝ) ^ 60 := by
      have a1 := hN.witt_subspace_le_of_submodule_lem_4 (i := 2) (j := 10) (by norm_num)
      have a2 := hN.witt_subspace_le_of_submodule_lem_4 (i := 10) (j := 60) (by norm_num)
      have a3 := hN.convex_measure_le_lem_26 2
      linarith
    have e2 : ((K.j₀ : ℝ) + 1) * K.S.coreArithmeticDef_1400 ≤ ((K.Q : ℝ) ^ 2 + 1) * K.μ :=
      mul_le_mul (by linarith) hN.core_arithmetic_le_lem_1576 hN.coreArithmeticDef_1400.1 (by positivity)
    have matrix_linear_eq_lem_9940 := mul_le_mul_of_nonneg_right e1 hN.core_arithmetic_le_lem_5734
    linarith [hN.card_le_lem_364]
  have ha0 : 0 ≤ K.coreArithmeticDef_1504 11 * K.J := mul_nonneg (hN.convex_measure_lt_lem_126 11).le hN.core_arithmetic_le_lem_4924.le
  have polynomial_rings_lt_lem_106 : 0 ≤ (K.Q : ℝ) ^ 10 * K.lam * K.J :=
    mul_nonneg (mul_nonneg (hN.core_arithmetic_le_lem_4584 10).le hN.tendsto_eventually_lem_46.le) hN.core_arithmetic_le_lem_4924.le
  have ha' : 0 ≤ K.coreArithmeticDef_1504 60 * K.J := mul_nonneg (hN.convex_measure_lt_lem_126 60).le hN.core_arithmetic_le_lem_4924.le
  have hμ : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hN.core_arithmetic_le_lem_4924.le (hN.core_arithmetic_le_lem_4584 60).le
  have main := val_fld_5448 K.S R.I₀ R.I _ _ _ _ _ _ R.side.1 (fun l => R.side.2.2 l)
    (val_fld_4844 K dep τ hN hS R q m hG) ha0 polynomial_rings_lt_lem_106 ha' hμ
    K.j₀ (g • y) (K.Q ^ 10 * K.ρ) ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) (2 * (norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 + e)) e _
    h_step_hyp_26104 h_le_hyp_14146 h_eq_hyp_8532 h_step_hyp_22306 hδ he hcard
  simp only [h_step_hyp_61964.2.1] at main
  have hvol : (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_lem_7024 (R.IsConvexMeasureExistsPred2 q m) = 0 :=
    ((A.mvpoly_poly_coeff_ne_zero_lem q).abs_eq_zero_lem_218 ((m : ℝ≥0) • R.y₀) ((m : ℝ≥0) • R.y₀)).2.1
  have h_eq_zero_hyp_114 : (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_lem_7024 (g • R.IsConvexMeasureExistsPred2 q m) = 0 := (A.witt_subspace_eq_lem_2598 q g _).1.trans hvol
  have val_fld_5822 : A.logPrimeDef_12 q (g • R.IsConvexMeasureExistsPred2 q m) (g • y) = A.logPrimeDef_12 q (R.IsConvexMeasureExistsPred2 q m) y :=
    (K.S.witt_subspace_eq_of_mvpoly_poly_lem_350.twist.inv q g (R.IsConvexMeasureExistsPred2 q m)).2 y h_step_hyp_10188.1
  have val_fld_6406 := (K.S.witt_subspace_eq_of_mvpoly_poly_lem_350.twist.IsSumZmodLePred8 q (g • R.IsConvexMeasureExistsPred2 q m) (R.IsConvexMeasureExistsPred2 q m) h_eq_zero_hyp_114 hvol).2.1 (g • y)
  rw [h_step_hyp_61964.2.1, val_fld_5822] at val_fld_6406
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  have h_log_supp_eq_hyp_4 : (m : ℝ) * Real.log (q : ℕ) ≤ K.L := hG.hi.trans (by linarith [hN.IsSchemesCurvesNeZeroPred10.1])
  have h_step_hyp_41426 : K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) = 2 * K.coreArithmeticDef_1504 11 * K.J := by
    have h1 := CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_le_lem_6186 (K := K) 0
    have h2 := hN.core_arithmetic_eq_lem_15244 (a := 2) (i := 11) (j := 13) rfl
    rw [CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_lt_lem_878] at h1
    calc K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) = 2 * (K.Q : ℝ) ^ 2 * (K.L * K.lam) := by ring
      _ = 2 * ((K.Q : ℝ) ^ 2 * K.coreArithmeticDef_1504 13) * K.J := by rw [h1]; ring
      _ = 2 * K.coreArithmeticDef_1504 11 * K.J := by rw [h2]
  have matrix_linear_mem_of_ideal_lem_42 : Real.log (q : ℕ) * (norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 * dist (g • R.IsConvexMeasureExistsPred2 q m) (R.IsConvexMeasureExistsPred2 q m)) ≤
      2 * K.coreArithmeticDef_1504 11 * K.J * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 :=
    calc Real.log (q : ℕ) * (norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 * dist (g • R.IsConvexMeasureExistsPred2 q m) (R.IsConvexMeasureExistsPred2 q m))
        ≤ Real.log (q : ℕ) * (norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 * (m * (2 * (K.Q : ℝ) ^ 2 * K.lam))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdist hY) diff_on_diff_exists_lem_8
      _ = ((m : ℝ) * Real.log (q : ℕ)) * (2 * (K.Q : ℝ) ^ 2 * K.lam) * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := by ring
      _ ≤ K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_log_supp_eq_hyp_4
            (mul_nonneg (by positivity) hN.tendsto_eventually_lem_46.le)) hY
      _ = 2 * K.coreArithmeticDef_1504 11 * K.J * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := by rw [h_step_hyp_41426]
  have s1 : -A.logPrimeDef_12 q (R.IsConvexMeasureExistsPred2 q m) y ≤
      -A.logPrimeDef_12 q (R.IsConvexMeasureExistsPred2 q m) (g • y) + 2 * K.coreArithmeticDef_1504 11 * K.J * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := by
    have := (abs_le.1 val_fld_6406).1
    linarith
  set P := (K.Q : ℝ) ^ 10 * K.lam * K.J with hP
  set s := √2 ^ K.j₀ with h_step_hyp_21154
  have hJY : 0 ≤ K.J * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := mul_nonneg hN.core_arithmetic_le_lem_4924.le hY
  have c0 : P / s ≤ K.coreArithmeticDef_1504 11 * K.J :=
    calc P / s ≤ P / (K.Q : ℝ) ^ 21 := div_le_div_of_nonneg_left polynomial_rings_lt_lem_106 (hN.core_arithmetic_le_lem_4584 21) hs
      _ = K.coreArithmeticDef_1504 11 * K.J := by
          rw [hP, CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_eq_lem_19790]
          field_simp
  have c1 : (K.j₀ : ℝ) * (K.coreArithmeticDef_1504 60 * K.J) * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ≤ K.coreArithmeticDef_1504 11 * K.J * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := by
    have g1 : (K.j₀ : ℝ) * K.coreArithmeticDef_1504 60 ≤ K.coreArithmeticDef_1504 11 :=
      calc (K.j₀ : ℝ) * K.coreArithmeticDef_1504 60 ≤ (K.Q : ℝ) ^ 2 * K.coreArithmeticDef_1504 60 :=
            mul_le_mul_of_nonneg_right h_le_hyp_5160 (hN.convex_measure_lt_lem_126 60).le
        _ = K.coreArithmeticDef_1504 58 := hN.core_arithmetic_eq_lem_15244 rfl
        _ ≤ K.coreArithmeticDef_1504 11 := hN.convex_measure_le_lem_3740 (by norm_num)
    calc (K.j₀ : ℝ) * (K.coreArithmeticDef_1504 60 * K.J) * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 = ((K.j₀ : ℝ) * K.coreArithmeticDef_1504 60) * (K.J * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254) := by
          ring
      _ ≤ K.coreArithmeticDef_1504 11 * (K.J * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254) := mul_le_mul_of_nonneg_right g1 hJY
      _ = K.coreArithmeticDef_1504 11 * K.J * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := by ring
  have c2 : P * (2 * (2 * (norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 + e)) / s + 2 * (e + K.S.mvpoly_poly_eq_lem_4)) =
      4 * (P / s) * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 + (4 * (P / s) + 2 * P) * e + 2 * (P * K.S.mvpoly_poly_eq_lem_4) := by ring
  have matrix_linear_eq_lem_12938 : 4 * (P / s) * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ≤ 4 * (K.coreArithmeticDef_1504 11 * K.J) * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 :=
    mul_le_mul_of_nonneg_right (by linarith) hY
  have h_le_hyp_15138 : K.coreArithmeticDef_1504 11 * K.J ≤ P := by
    rw [hP, CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_eq_lem_19790, div_mul_eq_mul_div]
    exact (div_le_self (mul_nonneg hN.tendsto_eventually_lem_46.le hN.core_arithmetic_le_lem_4924.le) (hN.convex_measure_le_lem_26 11)).trans
      (by nlinarith [hN.convex_measure_le_lem_26 10, mul_pos hN.tendsto_eventually_lem_46 hN.core_arithmetic_le_lem_4924])
  have combinatoricsGraphDef_634 : (4 * (P / s) + 2 * P) * e ≤ (K.Q : ℝ) ^ 11 * K.lam * K.J * e := by
    apply mul_le_mul_of_nonneg_right _ he
    have mvpoly_poly_eq_lem_1986 := hN.witt_subspace_le_of_submodule_lem_4 (i := 10) (j := 11) (by norm_num)
    have polynomial_rings_eq_lem_4406 : 100 * P ≤ (K.Q : ℝ) ^ 11 * K.lam * K.J := by
      rw [hP]
      have := mul_le_mul_of_nonneg_right mvpoly_poly_eq_lem_1986 (mul_nonneg hN.tendsto_eventually_lem_46.le hN.core_arithmetic_le_lem_4924.le)
      linarith
    linarith
  have combinatoricsGraphDef_290 : P * K.S.mvpoly_poly_eq_lem_4 ≤ K.coreArithmeticDef_1504 50 * K.J :=
    calc P * K.S.mvpoly_poly_eq_lem_4 ≤ P * (1 / (K.Q : ℝ) ^ 60) := mul_le_mul_of_nonneg_left hN.tr.1 polynomial_rings_lt_lem_106
      _ = K.coreArithmeticDef_1504 50 * K.J := by
          rw [hP, CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_eq_lem_19790]
          field_simp
  have polynomial_rings_prop_lem_1164 : 8 * (K.coreArithmeticDef_1504 11 * K.J) * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ≤ K.coreArithmeticDef_1504 10 * K.J * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := by
    apply mul_le_mul_of_nonneg_right _ hY
    have := mul_le_mul_of_nonneg_right (hN.core_arithmetic_le_lem_574 (i := 10) (j := 11) (by norm_num)) hN.core_arithmetic_le_lem_4924.le
    linarith [ha0]
  have matrix_linear_prop_lem_1382 : 2 * (K.coreArithmeticDef_1504 50 * K.J) + K.J / (K.Q : ℝ) ^ 60 ≤ K.coreArithmeticDef_1504 40 * K.J := by
    have f1 : K.J / (K.Q : ℝ) ^ 60 ≤ K.coreArithmeticDef_1504 60 * K.J := by
      rw [CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_eq_lem_19790, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hN.core_arithmetic_le_lem_4924.le hN.convex_measure_eventually_lem_86)
        (hN.core_arithmetic_le_lem_4584 60).le
    have f2 : K.coreArithmeticDef_1504 50 * K.J ≤ K.coreArithmeticDef_1504 41 * K.J :=
      mul_le_mul_of_nonneg_right (hN.convex_measure_le_lem_3740 (by norm_num)) hN.core_arithmetic_le_lem_4924.le
    have linear_recurrence_eq_lem_228 : K.coreArithmeticDef_1504 60 * K.J ≤ K.coreArithmeticDef_1504 41 * K.J :=
      mul_le_mul_of_nonneg_right (hN.convex_measure_le_lem_3740 (by norm_num)) hN.core_arithmetic_le_lem_4924.le
    have linear_recurrence_eq_lem_836 : 100 * (K.coreArithmeticDef_1504 41 * K.J) ≤ K.coreArithmeticDef_1504 40 * K.J := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hN.core_arithmetic_le_lem_574 (by norm_num)) hN.core_arithmetic_le_lem_4924.le
    have linear_recurrence_eq_lem_360 : 0 ≤ K.coreArithmeticDef_1504 41 * K.J := mul_nonneg (hN.convex_measure_lt_lem_126 41).le hN.core_arithmetic_le_lem_4924.le
    linarith
  rw [c2] at main
  linarith [main, s1, c1, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, combinatoricsGraphDef_290, polynomial_rings_prop_lem_1164, matrix_linear_prop_lem_1382]

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
