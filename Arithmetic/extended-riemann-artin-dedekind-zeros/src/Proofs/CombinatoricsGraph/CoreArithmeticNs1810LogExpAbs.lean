module

public import Proofs.CombinatoricsGraph.CoreArithmeticNs2558CombinatoricsGraphSum
public import Proofs.ConvexMeasure.CoreArithmeticNs2558SumMem1276
public import Proofs.MatrixLinear.CoreArithmeticNs1810AbsLe260
public import Proofs.ConvexMeasure.CoreArithmeticNs1810SumMem1168
public import Proofs.CombinatoricsGraph.CoreArithmeticNs1810SumEq1744
public import Proofs.CoreArithmetic.CoreArithmeticNs2558CoreArithmeticLe

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs2558

namespace WittSubspaceNs1028

set_option maxHeartbeats 800000 in
theorem log_exp_abs_ne_zero_lem : ∃ C : ℝ, ∀ (A : MatrixLinearNs110) (d : ConvexMeasureNs62 A) (k : ℕ) (F : WittSubspaceNs1028 A k) (a H : ℕ),
    1 ≤ a → 1 ≤ H → (∀ v, |F.node v| ≤ H) → (∀ w v, F.u a w v ≠ 0) →
      (1 / k : ℝ) * ∑ w, d.D (F.E.convex_measure_eq_lem_120 (primeDef (F.IsConvexMeasureExistsPred2 a w))) ≤
        ∑ v, d.D (F.E.z v) + Real.log a * F.CoreArithmeticNs3758 + 1 / 2 * ∑ v, F.MatrixLinearNs596 v * norm_integral_eq_of_measurable_lem (F.IsSchemesCurvesNeZeroPred10 v) ^ 2 -
          A.tau_2 F.MatrixLinearNs16 F.S + C * k * (2 * F.MatrixLinearNs1918 : ℕ) ^ 2 * Real.log (Real.exp 1 * k) +
          C * k ^ 2 * (2 * F.MatrixLinearNs1918 : ℕ) * Real.log (2 * a * H * k * (2 * F.MatrixLinearNs1918 : ℕ)) := by
  obtain ⟨IsLogSumLePred8, hG⟩ := log_le_of_sum_lem
  refine ⟨max IsLogSumLePred8 0 + 5, fun A d k F a H ha hH coreArithmeticDef_2740 hu => ?_⟩
  have core_arithmetic_eq_lem_1694 : 2 ≤ k := F.two_le
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have h_le_hyp_5712 : 0 ≤ Real.log a := Real.log_nonneg (by exact_mod_cast ha)
  have h_le_hyp_6202 : 1 ≤ F.MatrixLinearNs1918 := F.prop_fld_2390
  obtain ⟨polynomial_rings_lt_lem_158⟩ : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hp0 := matrix_linear_prop_lem_1208 F ha hu polynomial_rings_lt_lem_158
  have h_le_hyp_9426 : primeDef (F.IsConvexMeasureExistsPred2 a polynomial_rings_lt_lem_158) ≠ 0 := hp0.1
  have h_le_hyp_6706 := F.E.toData2.convex_measure_ne_zero_lem_170 hp0
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 = (k * (2 * F.MatrixLinearNs1918 : ℕ) ^ 2 * Real.log 4 +
      IsLogSumLePred8 * (k * (2 * F.MatrixLinearNs1918) : ℕ) * Real.log (2 * (k * (2 * F.MatrixLinearNs1918) : ℕ))) + ∑ v, d.D (F.E.z v) -
      A.tau_2 F.MatrixLinearNs16 F.S + Real.log a * (∑ v, ∑ j : Fin (2 * F.MatrixLinearNs1918),
        ((2 * F.MatrixLinearNs1918 - j : ℕ) : ℝ) * ConvexMeasureNs826.matrixLinearDef_900 ((F.E.z v).step ((F.MatrixLinearNs1918 : ℝ) - j))) := ⟨_, rfl⟩
  have hper : ∀ c : Fin k, ∑ n : Fin (k * (2 * F.MatrixLinearNs1918)),
      -d.deg ((F.E.convex_measure_eq_lem_120 (primeDef (F.IsConvexMeasureExistsPred2 a (F.coreArithmeticDef_12 c n)))).step ((F.E.PolynomialRingsNs1248 : ℝ) - (((k * (2 * F.MatrixLinearNs1918)) - n - 1 : ℕ) : ℝ))) ≤
      K0 - ∑ n : Fin (k * (2 * F.MatrixLinearNs1918)), IsLogAbsSumNeZeroPred2 F a n (F.coreArithmeticDef_12 c n) := by
    intro c
    have hg := hG A d k F a ha hu c
    have mvpoly_poly_coeff_eq_lem_106 : ∑ n : Fin (k * (2 * F.MatrixLinearNs1918)), d.deg ((F.CombinatoricsGraphNs172 a c n).map (F.matrixDef_382 a c n) : A.M.Sub Unit) =
        ∑ n : Fin (k * (2 * F.MatrixLinearNs1918)), d.deg ((F.E.convex_measure_eq_lem_120 (primeDef (F.IsConvexMeasureExistsPred2 a (F.coreArithmeticDef_12 c n)))).step
          ((F.E.PolynomialRingsNs1248 : ℝ) - (((k * (2 * F.MatrixLinearNs1918)) - n - 1 : ℕ) : ℝ))) :=
      Finset.sum_congr rfl fun n _ => by rw [(F.core_arithmetic_eq_lem_23724 ha hu c n).1]
    rw [mvpoly_poly_coeff_eq_lem_106, F.log_prop_of_sum_lem_2 d ha hu c, sum_eq_lem_1314 F d] at hg
    have hT : ∑ n : Fin (k * (2 * F.MatrixLinearNs1918)), IsLogAbsSumNeZeroPred2 F a n (F.coreArithmeticDef_12 c n) ≤ ∑ n : Fin (k * (2 * F.MatrixLinearNs1918)),
        (F.E.rho ((k * (2 * F.MatrixLinearNs1918)) - n) * Real.log (F.IsMatrixAbsProdNeZeroPred a c n) +
          A.tau_2 (matrixDef_770 (F.IsConvexMeasureExistsPred2 a (F.coreArithmeticDef_12 c n)) ((k * (2 * F.MatrixLinearNs1918)) - n)) (F.E.polynomialRingsDef_1168 ((k * (2 * F.MatrixLinearNs1918)) - n))) :=
      Finset.sum_le_sum fun n _ => log_le_lem_1340 F d ha hu c n
    rw [Finset.sum_neg_distrib, hK0]
    linarith
  have hsum : ∑ w, d.D (F.E.convex_measure_eq_lem_120 (primeDef (F.IsConvexMeasureExistsPred2 a w))) ≤
      k * K0 - ∑ w, ∑ n : Fin (k * (2 * F.MatrixLinearNs1918)), IsLogAbsSumNeZeroPred2 F a n w := by
    have h := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => hper c
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      combinatorics_graph_prop_of_sum_lem_74 F (k * (2 * F.MatrixLinearNs1918)) (fun n w => IsLogAbsSumNeZeroPred2 F a n w)] at h
    have hW : ∑ c : Fin k, ∑ n : Fin (k * (2 * F.MatrixLinearNs1918)), -d.deg ((F.E.convex_measure_eq_lem_120 (primeDef (F.IsConvexMeasureExistsPred2 a (F.coreArithmeticDef_12 c n)))).step
        ((F.E.PolynomialRingsNs1248 : ℝ) - (((k * (2 * F.MatrixLinearNs1918)) - n - 1 : ℕ) : ℝ))) = ∑ w, d.D (F.E.convex_measure_eq_lem_120 (primeDef (F.IsConvexMeasureExistsPred2 a w))) :=
      (combinatorics_graph_prop_of_sum_lem_74 F (k * (2 * F.MatrixLinearNs1918)) (fun n w => -d.deg ((F.E.convex_measure_eq_lem_120 (primeDef (F.IsConvexMeasureExistsPred2 a w))).step
        ((F.E.PolynomialRingsNs1248 : ℝ) - (((k * (2 * F.MatrixLinearNs1918)) - n - 1 : ℕ) : ℝ))))).trans
        (Finset.sum_congr rfl fun w _ => (core_arithmetic_prop_of_sum_lem_60 F d ha hu w).symm)
    linarith
  rw [log_abs_sum_mem_lem_6 F a] at hsum
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = norm_integral_eq_of_measurable_lem ((F.E.convex_measure_eq_lem_120 (primeDef (F.IsConvexMeasureExistsPred2 a polynomial_rings_lt_lem_158))).convex_measure_eq_lem_126 F.E.PolynomialRingsNs1248) := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by rw [hy]; exact dist_nonneg
  have prop_fld_1538 := F.convex_measure_prop_of_sum_lem_50 hp0
  have hM1 := F.convex_measure_le_of_sum_lem_22 hp0
  have hM2 := F.convex_measure_prop_of_sum_lem_38 hp0
  rw [← hy] at prop_fld_1538 hM1 hM2
  have h_subset_hyp_210 := F.sum_eq_lem_1744 h_le_hyp_9426
  rw [h_le_hyp_6706, ← hy] at h_subset_hyp_210
  have hip : ∀ v, tensorLiouvilleDef_126 (F.IsSchemesCurvesNeZeroPred10 v) ((F.E.matrixLinearDef_38.convex_measure_eq_lem_120 ((F.node v : ℚ), 1)).convex_measure_eq_lem_126 F.E.PolynomialRingsNs1248) ≤ norm_integral_eq_of_measurable_lem (F.IsSchemesCurvesNeZeroPred10 v) * y ∧
      tensorLiouvilleDef_126 (F.IsSchemesCurvesNeZeroPred10 v) ((F.E.matrixLinearDef_38.convex_measure_eq_lem_120 ((F.node v : ℚ), 1)).convex_measure_eq_lem_126 F.E.PolynomialRingsNs1248) ≤
        (2 * F.MatrixLinearNs1918 : ℕ) * ((k * (2 * F.MatrixLinearNs1918)) : ℕ) := fun v => by
    have h := F.convex_measure_le_lem_502 v h_le_hyp_9426
    rw [h_le_hyp_6706, ← hy] at h
    exact h
  have h_log_hyp_544 : Real.log (Real.exp 1 * k) = 1 + Real.log k := by
    rw [Real.log_mul (Real.exp_pos 1).ne' core_arithmetic_exists_lem_758.ne', Real.log_exp]
  have val_fld_5668 : 1 ≤ Real.log (Real.exp 1 * k) := by rw [h_log_hyp_544]; linarith [Real.log_nonneg schemes_curves_mem_lem_272]
  have h_ideal_norm_ideal_ne_zero_hyp_6 : ∀ v, 0 ≤ ∑ n : Fin (k * (2 * F.MatrixLinearNs1918)), F.ackermannBound v n := fun v =>
    Finset.sum_nonneg fun n _ => F.sqrt_le_lem_72 v n
  have hKM : ∀ v, ∑ n : Fin (k * (2 * F.MatrixLinearNs1918)), F.ackermannBound v n -
      ∑ n : Fin (k * (2 * F.MatrixLinearNs1918)), (((n : ℕ) : ℝ) / k - 1) * F.E.rho (k * (2 * F.MatrixLinearNs1918) - n) ≤
      (k : ℝ) / 2 * norm_integral_eq_of_measurable_lem (F.IsSchemesCurvesNeZeroPred10 v) ^ 2 + 2 * k * (2 * F.MatrixLinearNs1918 : ℕ) := fun v => by
    have h1 := F.convex_measure_le_of_sum_lem_2 v
    have h2 := (hip v).1
    have q : norm_integral_eq_of_measurable_lem (F.IsSchemesCurvesNeZeroPred10 v) * y - y ^ 2 / (2 * k) ≤ (k : ℝ) / 2 * norm_integral_eq_of_measurable_lem (F.IsSchemesCurvesNeZeroPred10 v) ^ 2 := by
      have h0 : 0 ≤ ((k : ℝ) * norm_integral_eq_of_measurable_lem (F.IsSchemesCurvesNeZeroPred10 v) - y) ^ 2 / (2 * k) := by positivity
      have e : (k : ℝ) / 2 * norm_integral_eq_of_measurable_lem (F.IsSchemesCurvesNeZeroPred10 v) ^ 2 - (norm_integral_eq_of_measurable_lem (F.IsSchemesCurvesNeZeroPred10 v) * y - y ^ 2 / (2 * k)) =
          ((k : ℝ) * norm_integral_eq_of_measurable_lem (F.IsSchemesCurvesNeZeroPred10 v) - y) ^ 2 / (2 * k) := by
        field_simp
        ring
      linarith
    linarith [hM2]
  have h_step_hyp_25874 : ∀ v, (∑ w ∈ Finset.univ.erase v, (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| +
      1 / |((F.node w - F.node v : ℤ) : ℝ)|)) = ((k : ℝ) - 1) * Real.log a + F.MatrixLinearNs596 v +
      ∑ w ∈ Finset.univ.erase v, 1 / |((F.node w - F.node v : ℤ) : ℝ)| := fun v => by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, log_abs_sum_mem_lem_4]
    have e1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have e2 : ∑ w ∈ Finset.univ.erase v, Real.log |((F.node w - F.node v : ℤ) : ℝ)| =
        ∑ w ∈ Finset.univ.erase v, Real.log |((F.node v - F.node w : ℤ) : ℝ)| :=
      Finset.sum_congr rfl fun w _ => by
        rw [show ((F.node w - F.node v : ℤ) : ℝ) = -((F.node v - F.node w : ℤ) : ℝ) by push_cast; ring, abs_neg]
    rw [e1, e2]
  have core_arithmetic_eq_lem_15176 : ∀ v, (∑ w ∈ Finset.univ.erase v, (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| +
        1 / |((F.node w - F.node v : ℤ) : ℝ)|)) * ∑ n : Fin (k * (2 * F.MatrixLinearNs1918)), F.ackermannBound v n -
      F.MatrixLinearNs596 v * ∑ n : Fin (k * (2 * F.MatrixLinearNs1918)), (((n : ℕ) : ℝ) / k - 1) * F.E.rho (k * (2 * F.MatrixLinearNs1918) - n) ≤
      ((k : ℝ) - 1) * Real.log a * tensorLiouvilleDef_126 (F.IsSchemesCurvesNeZeroPred10 v) ((F.E.matrixLinearDef_38.convex_measure_eq_lem_120 ((F.node v : ℚ), 1)).convex_measure_eq_lem_126 F.E.PolynomialRingsNs1248) +
        F.MatrixLinearNs596 v * ((k : ℝ) / 2 * norm_integral_eq_of_measurable_lem (F.IsSchemesCurvesNeZeroPred10 v) ^ 2 + 2 * k * (2 * F.MatrixLinearNs1918 : ℕ)) +
        2 * Real.log (Real.exp 1 * k) * ((2 * F.MatrixLinearNs1918 : ℕ) * ((k * (2 * F.MatrixLinearNs1918)) : ℕ)) := fun v => by
    rw [h_step_hyp_25874 v]
    have a1 : ((k : ℝ) - 1) * Real.log a * ∑ n : Fin (k * (2 * F.MatrixLinearNs1918)), F.ackermannBound v n ≤
        ((k : ℝ) - 1) * Real.log a * tensorLiouvilleDef_126 (F.IsSchemesCurvesNeZeroPred10 v) ((F.E.matrixLinearDef_38.convex_measure_eq_lem_120 ((F.node v : ℚ), 1)).convex_measure_eq_lem_126 F.E.PolynomialRingsNs1248) :=
      mul_le_mul_of_nonneg_left (F.convex_measure_le_of_sum_lem_2 v) (mul_nonneg (by linarith) h_le_hyp_5712)
    have a2 : (∑ w ∈ Finset.univ.erase v, 1 / |((F.node w - F.node v : ℤ) : ℝ)|) *
        ∑ n : Fin (k * (2 * F.MatrixLinearNs1918)), F.ackermannBound v n ≤
        2 * Real.log (Real.exp 1 * k) * ((2 * F.MatrixLinearNs1918 : ℕ) * ((k * (2 * F.MatrixLinearNs1918)) : ℕ)) :=
      mul_le_mul (F.log_exp_abs_le_lem_28 v) ((F.convex_measure_le_of_sum_lem_2 v).trans (hip v).2) (h_ideal_norm_ideal_ne_zero_hyp_6 v) (by linarith)
    have a3 := mul_le_mul_of_nonneg_left (hKM v) (log_le_lem_232 F v)
    linarith
  have hVs := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => core_arithmetic_eq_lem_15176 v
  have s1 : ∑ v, ((∑ w ∈ Finset.univ.erase v, (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| +
        1 / |((F.node w - F.node v : ℤ) : ℝ)|)) * ∑ n : Fin (k * (2 * F.MatrixLinearNs1918)), F.ackermannBound v n -
      F.MatrixLinearNs596 v * ∑ n : Fin (k * (2 * F.MatrixLinearNs1918)), (((n : ℕ) : ℝ) / k - 1) * F.E.rho (k * (2 * F.MatrixLinearNs1918) - n)) =
      ∑ v, (∑ w ∈ Finset.univ.erase v, (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| +
        1 / |((F.node w - F.node v : ℤ) : ℝ)|)) * ∑ n : Fin (k * (2 * F.MatrixLinearNs1918)), F.ackermannBound v n -
      (∑ v, F.MatrixLinearNs596 v) * ∑ n : Fin (k * (2 * F.MatrixLinearNs1918)), (((n : ℕ) : ℝ) / k - 1) * F.E.rho (k * (2 * F.MatrixLinearNs1918) - n) := by
    rw [Finset.sum_sub_distrib, Finset.sum_mul]
  have t1 : ∑ v, ((k : ℝ) - 1) * Real.log a * tensorLiouvilleDef_126 (F.IsSchemesCurvesNeZeroPred10 v) ((F.E.matrixLinearDef_38.convex_measure_eq_lem_120 ((F.node v : ℚ), 1)).convex_measure_eq_lem_126 F.E.PolynomialRingsNs1248) =
      ((k : ℝ) - 1) * Real.log a * ∑ v, tensorLiouvilleDef_126 (F.IsSchemesCurvesNeZeroPred10 v) ((F.E.matrixLinearDef_38.convex_measure_eq_lem_120 ((F.node v : ℚ), 1)).convex_measure_eq_lem_126 F.E.PolynomialRingsNs1248) :=
    (Finset.mul_sum _ _ _).symm
  have t2 : ∑ v, F.MatrixLinearNs596 v * ((k : ℝ) / 2 * norm_integral_eq_of_measurable_lem (F.IsSchemesCurvesNeZeroPred10 v) ^ 2 + 2 * k * (2 * F.MatrixLinearNs1918 : ℕ)) =
      (k : ℝ) / 2 * ∑ v, F.MatrixLinearNs596 v * norm_integral_eq_of_measurable_lem (F.IsSchemesCurvesNeZeroPred10 v) ^ 2 + 2 * k * (2 * F.MatrixLinearNs1918 : ℕ) * ∑ v, F.MatrixLinearNs596 v := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have matrix_linear_le_lem_2088 : ∑ _v : Fin k, 2 * Real.log (Real.exp 1 * k) * ((2 * F.MatrixLinearNs1918 : ℕ) * ((k * (2 * F.MatrixLinearNs1918)) : ℕ) : ℝ) =
      k * (2 * Real.log (Real.exp 1 * k) * ((2 * F.MatrixLinearNs1918 : ℕ) * ((k * (2 * F.MatrixLinearNs1918)) : ℕ))) := by
    simp
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, t1, t2, matrix_linear_le_lem_2088, s1] at hVs
  have hX : ∑ v, ∑ j : Fin (2 * F.MatrixLinearNs1918), ((2 * F.MatrixLinearNs1918 - j : ℕ) : ℝ) * ConvexMeasureNs826.matrixLinearDef_900 ((F.E.z v).step ((F.MatrixLinearNs1918 : ℝ) - j)) ≤
      1 / 2 * ∑ v, norm_integral_eq_of_measurable_lem (F.IsSchemesCurvesNeZeroPred10 v) ^ 2 + k * F.MatrixLinearNs1918 := by
    calc _ ≤ ∑ v, (1 / 2 * norm_integral_eq_of_measurable_lem (F.IsSchemesCurvesNeZeroPred10 v) ^ 2 + (F.MatrixLinearNs1918 : ℝ)) :=
          Finset.sum_le_sum fun v _ => convex_measure_le_of_sum_lem_44 (F.witt_subspace_eq_lem_1032 v ▸ F.E.int v) (F.E.fin v)
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
  have h_step_hyp_7792 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX h_le_hyp_5712) core_arithmetic_exists_lem_758.le
  have hSE : ∑ n : Fin (k * (2 * F.MatrixLinearNs1918)), ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.rho (k * (2 * F.MatrixLinearNs1918) - n) =
      ∑ n : Fin (k * (2 * F.MatrixLinearNs1918)), (2 * ((n : ℕ) : ℝ) + 1) * F.E.rho (k * (2 * F.MatrixLinearNs1918) - n) -
      ∑ n : Fin (k * (2 * F.MatrixLinearNs1918)), (((n : ℕ) / k : ℕ) : ℝ) * F.E.rho (k * (2 * F.MatrixLinearNs1918) - n) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Nat.cast_sub ((Nat.div_le_self _ _).trans (by omega))]
    push_cast
    ring
  have h_log_hyp_322 : Real.log a * (k * y ^ 2 - y ^ 2 / 2) ≤ k * (Real.log a * ∑ n : Fin (k * (2 * F.MatrixLinearNs1918)),
      ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.rho (k * (2 * F.MatrixLinearNs1918) - n)) := by
    have h : y ^ 2 - y ^ 2 / (2 * k) ≤ ∑ n : Fin (k * (2 * F.MatrixLinearNs1918)),
        ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.rho (k * (2 * F.MatrixLinearNs1918) - n) := by
      rw [hSE]; linarith
    have e : (k : ℝ) * (y ^ 2 - y ^ 2 / (2 * k)) = k * y ^ 2 - y ^ 2 / 2 := by field_simp
    have h2 := mul_le_mul_of_nonneg_left h core_arithmetic_exists_lem_758.le
    rw [e] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 h_le_hyp_5712
    linarith
  have h_log_eq_hyp_16 : (k : ℝ) * (Real.log a * F.CoreArithmeticNs3758) = Real.log a * (((k : ℝ) - 1) *
      ∑ v, tensorLiouvilleDef_126 (F.IsSchemesCurvesNeZeroPred10 v) ((F.E.matrixLinearDef_38.convex_measure_eq_lem_120 ((F.node v : ℚ), 1)).convex_measure_eq_lem_126 F.E.PolynomialRingsNs1248)) -
      Real.log a * (k * y ^ 2 - y ^ 2 / 2) + Real.log a * ((k : ℝ) / 2 * ∑ v, norm_integral_eq_of_measurable_lem (F.IsSchemesCurvesNeZeroPred10 v) ^ 2) := by
    rw [h_subset_hyp_210]
    field_simp
  have val_fld_5846 : ∑ v, F.MatrixLinearNs596 v ≤ k * (k * Real.log (2 * H)) := by
    calc ∑ v, F.MatrixLinearNs596 v ≤ ∑ _v : Fin k, (k : ℝ) * Real.log (2 * H) :=
          Finset.sum_le_sum fun v _ => exp_le_lem_62 F hH coreArithmeticDef_2740 v
      _ = _ := by simp
  have h_exp_eq_hyp_8 := mul_le_mul_of_nonneg_left (core_arithmetic_le_lem_4212 IsLogSumLePred8 (by omega : 1 ≤ k) h_le_hyp_6202 ha hH val_fld_5846) core_arithmetic_exists_lem_758.le
  rw [one_div, inv_mul_le_iff₀ core_arithmetic_exists_lem_758]
  have artin_galois_exists_lem_102 : ∑ w, d.D (F.E.convex_measure_eq_lem_120 (primeDef (F.IsConvexMeasureExistsPred2 a w))) ≤ k * K0 - k * (Real.log a * ∑ n : Fin (k * (2 * F.MatrixLinearNs1918)),
      ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.rho (k * (2 * F.MatrixLinearNs1918) - n)) +
      (((k : ℝ) - 1) * Real.log a * ∑ v, tensorLiouvilleDef_126 (F.IsSchemesCurvesNeZeroPred10 v) ((F.E.matrixLinearDef_38.convex_measure_eq_lem_120 ((F.node v : ℚ), 1)).convex_measure_eq_lem_126 F.E.PolynomialRingsNs1248) +
        ((k : ℝ) / 2 * ∑ v, F.MatrixLinearNs596 v * norm_integral_eq_of_measurable_lem (F.IsSchemesCurvesNeZeroPred10 v) ^ 2 + 2 * k * (2 * F.MatrixLinearNs1918 : ℕ) * ∑ v, F.MatrixLinearNs596 v) +
        k * (2 * Real.log (Real.exp 1 * k) * ((2 * F.MatrixLinearNs1918 : ℕ) * ((k * (2 * F.MatrixLinearNs1918)) : ℕ)))) := by
    linarith only [hsum, hVs]
  have schemes_curves_mem_lem_344 : (k : ℝ) * K0 ≤ k * (k * (2 * F.MatrixLinearNs1918 : ℕ) ^ 2 * Real.log 4 +
      IsLogSumLePred8 * (k * (2 * F.MatrixLinearNs1918) : ℕ) * Real.log (2 * (k * (2 * F.MatrixLinearNs1918) : ℕ))) + k * ∑ v, d.D (F.E.z v) -
      k * A.tau_2 F.MatrixLinearNs16 F.S + k * (Real.log a * (1 / 2 * ∑ v, norm_integral_eq_of_measurable_lem (F.IsSchemesCurvesNeZeroPred10 v) ^ 2 + k * F.MatrixLinearNs1918)) := by
    rw [hK0]; linarith only [h_step_hyp_7792]
  linarith only [artin_galois_exists_lem_102, schemes_curves_mem_lem_344, h_log_hyp_322, h_log_eq_hyp_16, h_exp_eq_hyp_8]

end WittSubspaceNs1028

end ArtinDedekindLSeries.CoreArithmeticNs1810
