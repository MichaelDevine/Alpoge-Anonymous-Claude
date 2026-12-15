import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart36
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart4
import Proofs.CoreArithmetic.ECoreArithmeticEqPart13

section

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
  have h_step_hyp_22306 : K.S.IsCoreArithmeticExistsPred16 R.I (g • y) (2 * (norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 + e)) e ((K.Q : ℝ) ^ 10 * K.μ + 1) :=
    (val_fld_3890 K.S R.F).sym R.I g y e (10 * K.π) _ 1 h_step_hyp_22496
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
  have main := val_fld_5448 K.S R.I _ _ _ _ _ _ (val_fld_4844 K dep τ hN hS R q m hG) ha0 polynomial_rings_lt_lem_106 ha' hμ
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

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70
open Arithmetic2.E (convexMeasureDef_52 ConvexMeasureNs2086)
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

section
variable {A : ConvexMeasureReductionNs} {n : ℕ} {K : CoreArithmeticNs104 A n}

private theorem core_arithmetic_le_lem_958 (h : K.CoreArithmeticNs1444) {ℓ N X₀ h_step_hyp_61914 : ℝ} (hN : 1 ≤ N) (hℓ : 0 ≤ ℓ)
    (h_le_hyp_7132 : ℓ ≤ K.L) (h_step_hyp_40824 : 0 ≤ X₀) (h_le_hyp_4282 : K.L * X₀ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2)
    (h_le_hyp_9394 : 0 ≤ h_step_hyp_61914) (h_le_hyp_12756 : h_step_hyp_61914 ≤ N * (K.Q * K.lam)) :
    ℓ * (N * K.coreArithmeticDef_1504 50 * X₀ + K.coreArithmeticDef_1504 60 * (h_step_hyp_61914 + 2 * (N * K.coreArithmeticDef_1504 50)) + 1) ≤
      N * ((K.coreArithmeticDef_1504 9 - 2 * K.coreArithmeticDef_1504 10) * K.lam * K.J) := by
  have matrix_eq_zero_lem_168 := h.core_arithmetic_le_lem_4924
  have val_fld_4140 := h.tendsto_eventually_lem_46
  have hQ := h.core_arithmetic_le_lem_6550
  have hL := h.core_arithmetic_lt_lem_774
  have val_fld_4070 : 0 ≤ N := zero_le_one.trans hN
  have hP : 0 ≤ N * (K.lam * K.J) := mul_nonneg val_fld_4070 (mul_nonneg val_fld_4140.le matrix_eq_zero_lem_168.le)
  have h_eq_hyp_4058 : (K.Q : ℝ) ^ 8 * K.coreArithmeticDef_1504 50 = K.coreArithmeticDef_1504 42 :=
    h.core_arithmetic_eq_lem_15244 (a := 8) (i := 42) (j := 50) (by norm_num)
  have h_eq_hyp_7632 : (K.Q : ℝ) ^ 31 * K.coreArithmeticDef_1504 73 = K.coreArithmeticDef_1504 42 :=
    h.core_arithmetic_eq_lem_15244 (a := 31) (i := 42) (j := 73) (by norm_num)
  have eL : K.L * K.coreArithmeticDef_1504 60 = K.coreArithmeticDef_1504 73 * K.J := CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_le_lem_6186 60
  have b₁ : ℓ * (N * K.coreArithmeticDef_1504 50 * X₀) ≤ K.coreArithmeticDef_1504 42 * (N * (K.lam * K.J)) / 2 := by
    have hX : ℓ * X₀ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2 :=
      (mul_le_mul_of_nonneg_right h_le_hyp_7132 h_step_hyp_40824).trans h_le_hyp_4282
    calc ℓ * (N * K.coreArithmeticDef_1504 50 * X₀) = (N * K.coreArithmeticDef_1504 50) * (ℓ * X₀) := by ring
      _ ≤ (N * K.coreArithmeticDef_1504 50) * ((K.Q : ℝ) ^ 8 * K.lam * K.J / 2) :=
          mul_le_mul_of_nonneg_left hX (mul_nonneg val_fld_4070 (h.convex_measure_lt_lem_126 50).le)
      _ = K.coreArithmeticDef_1504 42 * (N * (K.lam * K.J)) / 2 := by rw [← h_eq_hyp_4058]; ring
  have b₂ : ℓ * (K.coreArithmeticDef_1504 60 * (h_step_hyp_61914 + 2 * (N * K.coreArithmeticDef_1504 50))) ≤ K.coreArithmeticDef_1504 42 * (N * (K.lam * K.J)) := by
    have h_le_hyp_7904 : K.coreArithmeticDef_1504 50 ≤ K.lam := (h.convex_measure_le_lem_3740 (Nat.zero_le 50)).trans_eq CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_lt_lem_878
    have core_arithmetic_prop_lem_2620 : h_step_hyp_61914 + 2 * (N * K.coreArithmeticDef_1504 50) ≤ N * (K.Q * K.lam) + 2 * (N * K.lam) := by
      have := mul_le_mul_of_nonneg_left h_le_hyp_7904 val_fld_4070
      linarith
    have h_le_hyp_5894 : (K.Q : ℝ) + 2 ≤ (K.Q : ℝ) ^ 31 := by
      have h1 := h.witt_subspace_le_of_submodule_lem_4 (i := 1) (j := 31) (by norm_num)
      rw [pow_one] at h1
      linarith [h.core_arithmetic_le_lem_3718]
    have h_le_hyp_4054 := (h.convex_measure_lt_lem_126 60).le
    have h_le_hyp_2322 := (h.convex_measure_lt_lem_126 73).le
    calc ℓ * (K.coreArithmeticDef_1504 60 * (h_step_hyp_61914 + 2 * (N * K.coreArithmeticDef_1504 50)))
        ≤ K.L * (K.coreArithmeticDef_1504 60 * (N * (K.Q * K.lam) + 2 * (N * K.lam))) :=
          mul_le_mul h_le_hyp_7132 (mul_le_mul_of_nonneg_left core_arithmetic_prop_lem_2620 h_le_hyp_4054)
            (mul_nonneg h_le_hyp_4054 (add_nonneg h_le_hyp_9394
              (mul_nonneg zero_le_two (mul_nonneg val_fld_4070 (h.convex_measure_lt_lem_126 50).le)))) hL.le
      _ = (K.coreArithmeticDef_1504 73 * ((K.Q : ℝ) + 2)) * (N * (K.lam * K.J)) := by
          rw [show K.L * (K.coreArithmeticDef_1504 60 * (N * (K.Q * K.lam) + 2 * (N * K.lam))) =
            (K.L * K.coreArithmeticDef_1504 60) * ((K.Q : ℝ) + 2) * (N * K.lam) by ring, eL]; ring
      _ ≤ (K.coreArithmeticDef_1504 73 * (K.Q : ℝ) ^ 31) * (N * (K.lam * K.J)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_le_hyp_5894 h_le_hyp_2322) hP
      _ = K.coreArithmeticDef_1504 42 * (N * (K.lam * K.J)) := by rw [← h_eq_hyp_7632]; ring
  have b₃ : ℓ ≤ K.coreArithmeticDef_1504 42 * (N * (K.lam * K.J)) := by
    have h_coeff_eq_hyp_4 : K.L ≤ K.J := div_le_self matrix_eq_zero_lem_168.le (h.convex_measure_le_lem_26 13)
    have h1 : 1 ≤ K.coreArithmeticDef_1504 42 * N * K.lam :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (h.core_arithmetic_le_lem_5704 (by norm_num)) hN) h.convex_measure_eventually_lem_86
    calc ℓ ≤ K.J := h_le_hyp_7132.trans h_coeff_eq_hyp_4
      _ ≤ (K.coreArithmeticDef_1504 42 * N * K.lam) * K.J := le_mul_of_one_le_left matrix_eq_zero_lem_168.le h1
      _ = K.coreArithmeticDef_1504 42 * (N * (K.lam * K.J)) := by ring
  have hm : 2 * K.coreArithmeticDef_1504 10 + 3 * K.coreArithmeticDef_1504 42 ≤ K.coreArithmeticDef_1504 9 := by
    have c₁ := h.core_arithmetic_le_lem_574 (i := 9) (j := 10) (by norm_num)
    have c₂ := h.core_arithmetic_le_lem_574 (i := 41) (j := 42) (by norm_num)
    have c₃ := h.convex_measure_le_lem_3740 (i := 9) (j := 41) (by norm_num)
    linarith [h.convex_measure_lt_lem_126 9, h.convex_measure_lt_lem_126 10, h.convex_measure_lt_lem_126 42]
  have h_eq_hyp_7688 := mul_le_mul_of_nonneg_right hm hP
  have h_le_hyp_5064 : 0 ≤ K.coreArithmeticDef_1504 42 * (N * (K.lam * K.J)) := mul_nonneg (h.convex_measure_lt_lem_126 42).le hP
  have hsplit : ℓ * (N * K.coreArithmeticDef_1504 50 * X₀ + K.coreArithmeticDef_1504 60 * (h_step_hyp_61914 + 2 * (N * K.coreArithmeticDef_1504 50)) + 1) =
      ℓ * (N * K.coreArithmeticDef_1504 50 * X₀) + ℓ * (K.coreArithmeticDef_1504 60 * (h_step_hyp_61914 + 2 * (N * K.coreArithmeticDef_1504 50))) + ℓ := by ring
  have hgoal : N * ((K.coreArithmeticDef_1504 9 - 2 * K.coreArithmeticDef_1504 10) * K.lam * K.J) =
      K.coreArithmeticDef_1504 9 * (N * (K.lam * K.J)) - 2 * (K.coreArithmeticDef_1504 10 * (N * (K.lam * K.J))) := by ring
  have h_step_hyp_37324 : 2 * (K.coreArithmeticDef_1504 10 * (N * (K.lam * K.J))) + 3 * (K.coreArithmeticDef_1504 42 * (N * (K.lam * K.J))) ≤
      K.coreArithmeticDef_1504 9 * (N * (K.lam * K.J)) := by
    have : (2 * K.coreArithmeticDef_1504 10 + 3 * K.coreArithmeticDef_1504 42) * (N * (K.lam * K.J)) =
        2 * (K.coreArithmeticDef_1504 10 * (N * (K.lam * K.J))) + 3 * (K.coreArithmeticDef_1504 42 * (N * (K.lam * K.J))) := by ring
    linarith
  rw [hsplit, hgoal]
  linarith
end

theorem core_arithmetic_eq_lem_24508 : IsCoreArithmeticEqPred1518 := by
  intro val_fld_5784 val_fld_3550 val_fld_2290 val_fld_5122 val_fld_4644 val_fld_2834 A n ι _ _ K dep τ h hs R q m hg N s t y
    hN hst hy
  have norm_le_lem_972 := val_fld_5784 K dep τ h hs
  have convexMeasureDef_320 := val_fld_3550 K dep τ h hs
  have hq : (1 : ℝ) ≤ ((q : ℕ) : ℝ) := by exact_mod_cast q.2.one_lt.le
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg hq
  have h_step_hyp_7750 : 0 ≤ (m : ℝ) * Real.log ((q : ℕ) : ℝ) := mul_nonneg (Nat.cast_nonneg _) diff_on_diff_exists_lem_8
  have h_le_hyp_7132 : (m : ℝ) * Real.log ((q : ℕ) : ℝ) ≤ K.L := hg.hi.trans (by linarith [h.IsSchemesCurvesNeZeroPred10.1])
  obtain ⟨a, h_step_hyp_54442, h_step_hyp_40300, h_step_hyp_3090, h_step_hyp_55284⟩ :=
    val_fld_2290 K dep τ h hs N s t ((m : ℝ) * Real.log ((q : ℕ) : ℝ)) hst hg.lo
  have h_step_hyp_26204 : K.CoreArithmeticNs3162 R.Z (K.polynomial_rings_eq_lem_4394 (MatrixLinearNs1568 K dep)) a y (N * K.coreArithmeticDef_1504 50) 10 (K.Q ^ 10) :=
    val_fld_5122 K h (ArtinGaloisStruct12 K dep τ) R.Z a ((N : ℝ≥0) • G.wt dep s t) y _ _ _ R.val_fld_160.1 norm_le_lem_972.inj_eq_lem_582 norm_le_lem_972.kind.2
      h_step_hyp_54442 h_step_hyp_40300 hy
  have lin_indep_exists_lem : K.S.ConvexMeasureNs1988 R.Z ((10 : ℕ) * K.π) :=
    ((val_fld_4644 K h).2 R.Z (matrix_linear_le_lem_4 K dep) R.val_fld_160 norm_le_lem_972.card.1).1 (fun α => (norm_le_lem_972.size α).2) 10 (by norm_num)
  have hc : K.Q ^ 10 + 1 ≤ K.Q ^ 59 := by
    have h1 := h.core_arithmetic_le_lem_4868 (i := 10) (j := 59) (by norm_num)
    have h2 := h.core_arithmetic_le_lem_702 10
    omega
  have dst := (val_fld_2834 K h R.Z (K.polynomial_rings_eq_lem_4394 (MatrixLinearNs1568 K dep)) a (absDef_20 K dep τ) y R.y₀ (N * K.coreArithmeticDef_1504 50) (K.coreArithmeticDef_1504 60)
    10 100 (K.Q ^ 10) 1 lin_indep_exists_lem h_step_hyp_26204 R.val_fld_4074 le_rfl (by norm_num) hc).2.1
  have convexMeasureDef_398 := ((A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_zero_lem_526 y ((m : ℝ≥0) • R.y₀)).1
  rw [FilteredRingGrading.abs_eq_lem_792, CoreArithmeticNs3666.convex_measure_eq_lem_5064, NNReal.coe_natCast] at convexMeasureDef_398
  have hb : Real.log ((q : ℕ) : ℝ) * ((m : ℝ) * tensorLiouvilleDef_126 y.matrix_linear_eq_lem_3254 R.y₀.matrix_linear_eq_lem_3254) ≤
      Real.log ((q : ℕ) : ℝ) * (A.mvpoly_poly_coeff_ne_zero_lem q).b y (R.IsConvexMeasureExistsPred2 q m) :=
    mul_le_mul_of_nonneg_left convexMeasureDef_398 diff_on_diff_exists_lem_8
  have h_step_hyp_40824 : 0 ≤ tac_step_4 K.S (absDef_20 K dep τ) 0 := by unfold tac_step_4; exact Real.sqrt_nonneg _
  have h_le_hyp_9394 : 0 ≤ tac_step_4 K.S a 0 := by unfold tac_step_4; exact Real.sqrt_nonneg _
  have hI : (m : ℝ) * Real.log ((q : ℕ) : ℝ) * (polynomialRingsDef_1168 K.S (fun x => (a x : ℝ))
      (fun x => (absDef_20 K dep τ x : ℝ)) - (N * K.coreArithmeticDef_1504 50 * tac_step_4 K.S (absDef_20 K dep τ) 0 +
        K.coreArithmeticDef_1504 60 * (tac_step_4 K.S a 0 + 2 * (N * K.coreArithmeticDef_1504 50)) + 1)) ≤
      (m : ℝ) * Real.log ((q : ℕ) : ℝ) * tensorLiouvilleDef_126 y.matrix_linear_eq_lem_3254 R.y₀.matrix_linear_eq_lem_3254 :=
    mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 dst).1]) h_step_hyp_7750
  have h_sum_hyp_8 := core_arithmetic_le_lem_958 h (N := N) (Nat.one_le_cast.2 hN) h_step_hyp_7750 h_le_hyp_7132 h_step_hyp_40824 convexMeasureDef_320.all h_le_hyp_9394 h_step_hyp_3090
  linarith [h_step_hyp_55284, hI, hb, h_sum_hyp_8]

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70
open Arithmetic2.E (convexMeasureDef_52 ConvexMeasureNs2086 MatrixLinearNs2764 convexMeasureDef_90)
open Arithmetic2.E.CoreArithmeticNs3364 (matrix_linear_exists_lem_20 CoreArithmeticNs82)
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

private theorem core_arithmetic_eq_lem_1230 {σ : Type} [Finite σ] (Z : σ → convexMeasureDef_52) (IsConvexMeasureExistsPred82 : ∀ α, Loc (Z α))
    (f : (σ → ℤ) → ℤ) : Loc fun ω => f fun α => Z α ω :=
  (MatrixLinearNs370.Loc.coreArithmeticDef_34 IsConvexMeasureExistsPred82).comp f

private theorem core_arithmetic_eq_lem_24930 {σ τ : Type} (g : SchemesCurvesNs400) (φ : (σ → ℤ) → τ → ℤ) (Z : σ → convexMeasureDef_52) :
    convexMeasureDef_90 g (matrix_linear_exists_lem_20 φ Z) = matrix_linear_exists_lem_20 φ (convexMeasureDef_90 g Z) :=
  rfl

theorem core_arithmetic_eq_lem_7444 : IsCoreArithmeticEqPred36 := by
  intro h_eq_hyp_7860 h_step_hyp_16870 h_step_hyp_29370 h_step_hyp_5500 A n ι _ _ K dep τ hN hS R q m hG z hz
  obtain ⟨-, -, -, -, h_step_hyp_26678, -, -, -, -, h_step_hyp_61678, hComp, -, -, -, -, -, -, -, -, -, -, -, -, h_step_hyp_38768,
    h_step_hyp_54214, -, -, -, -, -⟩ := Arithmetic2.E.core_arithmetic_eq_lem_19060
  obtain ⟨y, hy, rfl⟩ := hz
  obtain ⟨⟨contDef_50, h_step_hyp_41970, h_eq_hyp_5348⟩, h_step_hyp_18150, -⟩ := h_step_hyp_5500 K dep τ hN hS R q m hG
  have h_step_hyp_21180 := h_eq_hyp_7860 K dep τ hN hS
  have val_fld_5846 := h_step_hyp_16870 K dep τ hN hS
  have IsConvexMeasureExistsPred82 : ∀ α, Loc (R.Z α) := R.val_fld_160.1
  have hπ := hN.normDef_24.1
  have h_step_hyp_9082 : CoreArithmeticNs82 (fun β : WittSubspaceNs122 dep => (Sum.inr (β, false) : MatrixLinearNs1568 K dep)) (fun β => .inr (β, true)) :=
    ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩
  have h_step_hyp_17684 : ∀ (β : WittSubspaceNs122 dep) (I : K.C), |((y (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) I : ℤ) : ℝ)| *
      Real.exp (matrix_linear_le_lem_4 K dep (.inr (β, true)) + 2 * K.x * K.r + K.val_fld_6270) ≤
        Real.exp (matrix_linear_le_lem_4 K dep (.inr (β, false))) := by
    intro β I
    simp only [matrix_linear_le_lem_4]
    calc |((y (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) I : ℤ) : ℝ)| * Real.exp (K.val_fld_6270 + 2 * K.x * K.r + K.val_fld_6270)
        ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) * Real.exp (K.val_fld_6270 + 2 * K.x * K.r + K.val_fld_6270) :=
          mul_le_mul_of_nonneg_right (hy _ _) (Real.exp_pos _).le
      _ = Real.exp (K.J / (K.Q : ℝ) ^ 12 + 2 * K.val_fld_6270 + 2 * K.x * K.r) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp K.val_fld_610 := Real.exp_le_exp.2 (by linarith [hN.IsSchemesCurvesNeZeroPred10.1, hN.IsSchemesCurvesNeZeroPred10.2.2.2.1])
  obtain ⟨IsConvexMeasureExistsPred54, h_integral_le_hyp_12⟩ := ((h_step_hyp_29370 K hN).2 R.Z (matrix_linear_le_lem_4 K dep) R.val_fld_160 h_step_hyp_21180.card.1).2.2
    (fun β : WittSubspaceNs122 dep => (Sum.inr (β, false) : MatrixLinearNs1568 K dep)) (fun β => .inr (β, true))
    (fun β => y (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) h_step_hyp_9082 h_step_hyp_17684
  have hW : MatrixLinearNs2764 (convexMeasureDef_90 IsConvexMeasureExistsPred54 R.Z) (matrix_linear_exists_lem_20 (coreArithmeticDef_2810 K dep y) R.Z) (K.π / 4) := h_integral_le_hyp_12
  have h_step_hyp_1702 : MatrixLinearNs2764 (convexMeasureDef_90 IsConvexMeasureExistsPred54 (R.Z ∘ Prod.map Sum.inl id))
      (fun (x : CoreArithmeticStruct12 K dep × K.C) (ω : towerBound) => matrix_linear_exists_lem_20 (coreArithmeticDef_2810 K dep y) R.Z (.inl x.1, x.2) ω) (K.π / 4) :=
    h_step_hyp_26678 _ _ _ hW fun (x : CoreArithmeticStruct12 K dep × K.C) v => v (.inl x.1, x.2)
  have h_eq_hyp_8080 : (fun (x : CoreArithmeticStruct12 K dep × K.C) (ω : towerBound) => matrix_linear_exists_lem_20 (coreArithmeticDef_2810 K dep y) R.Z (.inl x.1, x.2) ω) =
      R.Z ∘ Prod.map Sum.inl id := by
    funext x ω
    exact val_fld_5846.prop_fld_1944 y _ x.1 x.2
  rw [h_eq_hyp_8080] at h_step_hyp_1702
  have h_nat_deg_eq_hyp : dist (IsConvexMeasureExistsPred54 • R.IsConvexMeasureExistsPred2 q m) (R.IsConvexMeasureExistsPred2 q m) ≤ m * (3 * K.coreArithmeticDef_1504 60) :=
    h_step_hyp_18150 IsConvexMeasureExistsPred54 (le_trans h_step_hyp_1702 (by linarith))
  refine ⟨contDef_50⁻¹ * IsConvexMeasureExistsPred54 * contDef_50, ?_, ?_⟩
  ·
    have hdist : dist ((contDef_50⁻¹ * IsConvexMeasureExistsPred54 * contDef_50) • R.IsConvexMeasureExistsPred2 q m) (R.IsConvexMeasureExistsPred2 q m) ≤
        2 * dist (contDef_50 • R.IsConvexMeasureExistsPred2 q m) (R.IsConvexMeasureExistsPred2 q m) + dist (IsConvexMeasureExistsPred54 • R.IsConvexMeasureExistsPred2 q m) (R.IsConvexMeasureExistsPred2 q m) := by
      calc dist ((contDef_50⁻¹ * IsConvexMeasureExistsPred54 * contDef_50) • R.IsConvexMeasureExistsPred2 q m) (R.IsConvexMeasureExistsPred2 q m)
          = dist (IsConvexMeasureExistsPred54 • contDef_50 • R.IsConvexMeasureExistsPred2 q m) (contDef_50 • R.IsConvexMeasureExistsPred2 q m) := by
            rw [mul_smul, mul_smul, ← _root_.dist_smul contDef_50, smul_inv_smul]
        _ ≤ dist (IsConvexMeasureExistsPred54 • contDef_50 • R.IsConvexMeasureExistsPred2 q m) (IsConvexMeasureExistsPred54 • R.IsConvexMeasureExistsPred2 q m) + dist (IsConvexMeasureExistsPred54 • R.IsConvexMeasureExistsPred2 q m) (R.IsConvexMeasureExistsPred2 q m) +
            dist (R.IsConvexMeasureExistsPred2 q m) (contDef_50 • R.IsConvexMeasureExistsPred2 q m) := dist_triangle4 _ _ _ _
        _ = 2 * dist (contDef_50 • R.IsConvexMeasureExistsPred2 q m) (R.IsConvexMeasureExistsPred2 q m) + dist (IsConvexMeasureExistsPred54 • R.IsConvexMeasureExistsPred2 q m) (R.IsConvexMeasureExistsPred2 q m) := by
            rw [_root_.dist_smul, dist_comm (R.IsConvexMeasureExistsPred2 q m)]; ring
    have diff_on_diff_exists_lem_8 : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have h_log_hyp_228 : (m : ℝ) * Real.log ((q : ℕ) : ℝ) ≤ K.L := hG.hi.trans (by linarith [hN.IsSchemesCurvesNeZeroPred10.1])
    have matrix_eq_zero_lem_168 := hN.core_arithmetic_le_lem_4924
    have h_eq_hyp_3380 : K.L * ((K.Q : ℝ) ^ 2 * K.lam) = K.coreArithmeticDef_1504 11 * K.J := by
      have h1 : K.L * K.coreArithmeticDef_1504 0 = K.coreArithmeticDef_1504 13 * K.J := CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_le_lem_6186 0
      have h2 : (K.Q : ℝ) ^ 2 * K.coreArithmeticDef_1504 13 = K.coreArithmeticDef_1504 11 := hN.core_arithmetic_eq_lem_15244 rfl
      rw [CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_lt_lem_878] at h1
      calc K.L * ((K.Q : ℝ) ^ 2 * K.lam) = (K.Q : ℝ) ^ 2 * (K.L * K.lam) := by ring
        _ = K.coreArithmeticDef_1504 11 * K.J := by rw [h1, ← mul_assoc, h2]
    have h_eq_hyp_7632 : K.L * K.coreArithmeticDef_1504 60 = K.coreArithmeticDef_1504 73 * K.J := CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_le_lem_6186 60
    have h_le_hyp_2322 : K.coreArithmeticDef_1504 73 ≤ K.coreArithmeticDef_1504 11 := hN.convex_measure_le_lem_3740 (by norm_num)
    have h_step_hyp_13094 : 100 * K.coreArithmeticDef_1504 11 ≤ K.coreArithmeticDef_1504 10 := hN.core_arithmetic_le_lem_574 (by norm_num)
    have h_eq_hyp_8510 := hN.convex_measure_lt_lem_126 11
    have hB : 0 ≤ 4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.coreArithmeticDef_1504 60 :=
      add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hN.core_arithmetic_le_lem_6550.le 2) hN.tendsto_eventually_lem_46.le))
        (mul_nonneg (by norm_num) (hN.convex_measure_lt_lem_126 60).le)
    calc Real.log ((q : ℕ) : ℝ) * dist ((contDef_50⁻¹ * IsConvexMeasureExistsPred54 * contDef_50) • R.IsConvexMeasureExistsPred2 q m) (R.IsConvexMeasureExistsPred2 q m)
        ≤ Real.log ((q : ℕ) : ℝ) * (2 * (m * (2 * (K.Q : ℝ) ^ 2 * K.lam)) + m * (3 * K.coreArithmeticDef_1504 60)) :=
          mul_le_mul_of_nonneg_left (hdist.trans (by linarith)) diff_on_diff_exists_lem_8
      _ = ((m : ℝ) * Real.log ((q : ℕ) : ℝ)) * (4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.coreArithmeticDef_1504 60) := by
          ring
      _ ≤ K.L * (4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.coreArithmeticDef_1504 60) := mul_le_mul_of_nonneg_right h_log_hyp_228 hB
      _ = (4 * K.coreArithmeticDef_1504 11 + 3 * K.coreArithmeticDef_1504 73) * K.J := by
          linear_combination 4 * h_eq_hyp_3380 + 3 * h_eq_hyp_7632
      _ ≤ K.coreArithmeticDef_1504 10 * K.J := mul_le_mul_of_nonneg_right (by linarith) matrix_eq_zero_lem_168.le
  ·
    have CoreArithmeticNs3744 : MatrixLinearNs2764 (convexMeasureDef_90 contDef_50 R.F) (fun (x : MatrixLinearNs1586 dep × K.C) (ω : towerBound) =>
        artin_galois_eq_lem_548 (absSumDef_8 K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (ArtinGaloisStruct12 K dep τ x.1, x.2))
        (K.π / 4) :=
      h_step_hyp_26678 _ _ _ h_step_hyp_41970 fun (x : MatrixLinearNs1586 dep × K.C) v => v (ArtinGaloisStruct12 K dep τ x.1, x.2)
    have h_step_hyp_1564 : ∀ x, Loc (convexMeasureDef_90 contDef_50 R.F x) := fun x => (IsConvexMeasureExistsPred82 _).convex_measure_eq_lem_1760 contDef_50
    have h_step_hyp_62470 : ∀ x : MatrixLinearNs1586 dep × K.C, Loc (fun ω : towerBound =>
        artin_galois_eq_lem_548 (absSumDef_8 K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (ArtinGaloisStruct12 K dep τ x.1, x.2)) :=
      fun x => core_arithmetic_eq_lem_1230 R.Z IsConvexMeasureExistsPred82 fun v =>
        artin_galois_eq_lem_548 (absSumDef_8 K dep τ (((q : ℕ) : ℤ) ^ m)) v (ArtinGaloisStruct12 K dep τ x.1, x.2)
    have E2 := h_step_hyp_61678 _ _ _ IsConvexMeasureExistsPred54 h_step_hyp_1564 h_step_hyp_62470 CoreArithmeticNs3744
    have CoreArithmeticNs2568 : MatrixLinearNs2764 (convexMeasureDef_90 IsConvexMeasureExistsPred54 (fun (x : MatrixLinearNs1586 dep × K.C) (ω : towerBound) =>
          artin_galois_eq_lem_548 (absSumDef_8 K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (ArtinGaloisStruct12 K dep τ x.1, x.2)))
        (fun (x : MatrixLinearNs1586 dep × K.C) (ω : towerBound) =>
          artin_galois_eq_lem_548 (absSumDef_8 K dep τ (((q : ℕ) : ℤ) ^ m)) (coreArithmeticDef_2810 K dep y fun α => R.Z α ω)
            (ArtinGaloisStruct12 K dep τ x.1, x.2)) (K.π / 4) :=
      h_step_hyp_26678 _ _ _ hW fun (x : MatrixLinearNs1586 dep × K.C) v =>
        artin_galois_eq_lem_548 (absSumDef_8 K dep τ (((q : ℕ) : ℤ) ^ m)) v (ArtinGaloisStruct12 K dep τ x.1, x.2)
    have ArtinGaloisNs896 : (fun (x : MatrixLinearNs1586 dep × K.C) (ω : towerBound) =>
          artin_galois_eq_lem_548 (absSumDef_8 K dep τ (((q : ℕ) : ℤ) ^ m)) (coreArithmeticDef_2810 K dep y fun α => R.Z α ω)
            (ArtinGaloisStruct12 K dep τ x.1, x.2)) =
        matrix_linear_exists_lem_20 (coreArithmeticDef_356 K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * core_arithmetic_le_lem_14 K τ l))
          (fun (x : MatrixLinearNs1586 dep × K.C) (ω : towerBound) =>
            artin_galois_eq_lem_548 (absSumDef_8 K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (ArtinGaloisStruct12 K dep τ x.1, x.2)) := by
      funext x ω
      have h := congrFun (val_fld_5846.prop_fld_1424 (((q : ℕ) : ℤ) ^ m) y fun α => R.Z α ω) x
      simp only [pow_mul]
      exact h
    rw [ArtinGaloisNs896] at CoreArithmeticNs2568
    have E6 := h_step_hyp_26678 _ _ _ (h_step_hyp_38768 _ _ _ CoreArithmeticNs3744) fun (x : MatrixLinearNs1586 dep × K.C) v =>
      coreArithmeticDef_356 K dep (fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * core_arithmetic_le_lem_14 K τ l)) v x
    have T : MatrixLinearNs2764 (convexMeasureDef_90 IsConvexMeasureExistsPred54 (convexMeasureDef_90 contDef_50 R.F))
        (matrix_linear_exists_lem_20 (coreArithmeticDef_356 K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * core_arithmetic_le_lem_14 K τ l)) (convexMeasureDef_90 contDef_50 R.F))
        (K.π / 4 + K.π / 4 + K.π / 4) :=
      h_step_hyp_54214 _ _ _ _ _ (h_step_hyp_54214 _ _ _ _ _ E2 CoreArithmeticNs2568) E6
    have h_step_hyp_16726 : ∀ x, Loc (convexMeasureDef_90 IsConvexMeasureExistsPred54 (convexMeasureDef_90 contDef_50 R.F) x) := fun x => ((IsConvexMeasureExistsPred82 _).convex_measure_eq_lem_1760 contDef_50).convex_measure_eq_lem_1760 IsConvexMeasureExistsPred54
    have h_step_hyp_51300 : ∀ x, Loc (matrix_linear_exists_lem_20 (coreArithmeticDef_356 K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * core_arithmetic_le_lem_14 K τ l))
        (convexMeasureDef_90 contDef_50 R.F) x) := fun x =>
      core_arithmetic_eq_lem_1230 (convexMeasureDef_90 contDef_50 R.F) h_step_hyp_1564 fun v =>
        coreArithmeticDef_356 K dep (fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * core_arithmetic_le_lem_14 K τ l)) v x
    have E7 := h_step_hyp_61678 _ _ _ contDef_50⁻¹ h_step_hyp_16726 h_step_hyp_51300 T
    have hInv : convexMeasureDef_90 contDef_50⁻¹ (convexMeasureDef_90 contDef_50 R.F) = R.F := by
      rw [← hComp, inv_mul_cancel]
      rfl
    have hH : convexMeasureDef_90 (contDef_50⁻¹ * IsConvexMeasureExistsPred54 * contDef_50) R.F = convexMeasureDef_90 contDef_50⁻¹ (convexMeasureDef_90 IsConvexMeasureExistsPred54 (convexMeasureDef_90 contDef_50 R.F)) := by
      rw [hComp, hComp]
    rw [core_arithmetic_eq_lem_24930, hInv, ← hH] at E7
    exact le_trans E7 (by linarith)

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end

end
