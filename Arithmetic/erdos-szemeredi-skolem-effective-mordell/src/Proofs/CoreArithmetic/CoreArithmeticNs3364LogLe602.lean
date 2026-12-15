import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticStruct360
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E.CoreArithmeticNs42 Arithmetic2.E.PolynomialRingsNs34

theorem log_le_lem_602 {c : ℝ} (hc : 0 ≤ c) {R : ℕ} (hR : 1 ≤ R) :
    c * R * Real.log (2 * R) ≤ 2 * c * (R : ℝ) ^ 2 := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have diff_on_diff_exists_lem_8 : Real.log (2 * R) ≤ 2 * R := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * R)
    linarith
  have hcR : 0 ≤ c * R := mul_nonneg hc (by positivity)
  calc c * R * Real.log (2 * R) ≤ c * R * (2 * R) := mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 hcR
    _ = 2 * c * (R : ℝ) ^ 2 := by ring

theorem core_arithmetic_eq_lem_20026 : IsCoreArithmeticEqPred1744 := by
  intro core_arithmetic_prop_lem_3032 lattice A d n ι _ _ K dep τ hK hS R q m hG
  obtain ⟨-, hfix, hlip⟩ := lattice K dep τ hK hS R q m hG
  have hvol : (A.pl q).convex_measure_eq_lem_7024 (R.IsConvexMeasureExistsPred2 q m) = 0 := ((A.pl q).abs_eq_zero_lem_218 _ 0).2.1
  have t1 := core_arithmetic_prop_lem_3032.exact.t1
  have t2 := core_arithmetic_prop_lem_3032.exact.t2
  have matrix_linear_le_lem_2088 := core_arithmetic_prop_lem_3032.exact.matrix_linear_le_lem_2088
  refine ⟨?_, ?_, ?_⟩
  · intro y z hy hz
    have h := (matrix_linear_le_lem_2088 A d q (R.IsConvexMeasureExistsPred2 q m) hvol).2 K.S.c₀ y z K.S.CombinatoricsGraphNs470 K.S.hA.box K.S.one_le hy.1 hz.1 hy.2.1 hz.2.1
    have hm := log_le_lem_602 K.S.hA.nonneg K.S.one_le
    have ideal_iff_lem_88 := hK.coreArithmeticDef_2634
    linarith
  · intro g y hg hy
    obtain ⟨J', hdisj, h_eq_hyp_9790⟩ := hg
    have IsConvexMeasureExistsPred82 : convexMeasureDef_90 g (R.Z ∘ Sum.inl) = R.Z ∘ Sum.inl :=
      funext fun x => MatrixLinearNs370.Renaming.combinatorics_graph_eq_of_disjoint_lem_20 h_eq_hyp_9790 hdisj.symm (R.prop_fld_648 x)
    have h_witt_le_hyp : MatrixLinearNs2764 (convexMeasureDef_90 g (R.Z ∘ Sum.inl)) (R.Z ∘ Sum.inl) K.π := by
      rw [IsConvexMeasureExistsPred82]
      have h0 : MatrixLinearNs2764 (R.Z ∘ Sum.inl) (R.Z ∘ Sum.inl) 0 := by simp [MatrixLinearNs2764, MatrixLinearNs370.card_abs_prod_le_lem]
      exact h0.trans hK.normDef_24.1.le
    have hd := hfix g h_witt_le_hyp
    have e1 := (t1 A d q g (g⁻¹ • R.IsConvexMeasureExistsPred2 q m)).2.2.1 y hy.1
    rw [smul_inv_smul] at e1
    have e2 := (t2 A d q (g⁻¹ • R.IsConvexMeasureExistsPred2 q m) (R.IsConvexMeasureExistsPred2 q m) ((A.witt_subspace_eq_lem_2598 q g⁻¹ _).1.trans hvol) hvol).2.1 y
    have hdist : dist (g⁻¹ • R.IsConvexMeasureExistsPred2 q m) (R.IsConvexMeasureExistsPred2 q m) = dist (g • R.IsConvexMeasureExistsPred2 q m) (R.IsConvexMeasureExistsPred2 q m) := by
      rw [← dist_smul g, smul_inv_smul, dist_comm]
    have h_log_hyp_70 : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have hn : 0 ≤ norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := dist_nonneg
    have matrix_linear_eq_lem_4016 : 0 ≤ K.coreArithmeticDef_1504 60 := (hK.convex_measure_lt_lem_126 60).le
    have prop_fld_212 : 3 * (m * Real.log ((q : ℕ) : ℝ)) ≤ K.J := by
      have h13 : (100 : ℝ) ≤ (K.Q : ℝ) ^ 13 := by simpa using hK.witt_subspace_le_of_submodule_lem_4 (i := 0) (j := 13) (by norm_num)
      have hL := hK.core_arithmetic_eq_lem_2562
      have hLp := hK.core_arithmetic_lt_lem_774
      have h_le_hyp_5998 : 3 * K.L ≤ (K.Q : ℝ) ^ 13 * K.L := mul_le_mul_of_nonneg_right (by linarith) hLp.le
      linarith [hG.hi, hK.IsSchemesCurvesNeZeroPred10.1]
    have core_arithmetic_exists_lem_630 : Real.log ((q : ℕ) : ℝ) * (norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 * dist (g⁻¹ • R.IsConvexMeasureExistsPred2 q m) (R.IsConvexMeasureExistsPred2 q m)) ≤
        K.coreArithmeticDef_1504 60 * K.J * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := by
      rw [hdist]
      calc Real.log ((q : ℕ) : ℝ) * (norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 * dist (g • R.IsConvexMeasureExistsPred2 q m) (R.IsConvexMeasureExistsPred2 q m))
          ≤ Real.log ((q : ℕ) : ℝ) * (norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 * (m * (3 * K.coreArithmeticDef_1504 60))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hn) h_log_hyp_70
        _ = K.coreArithmeticDef_1504 60 * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 * (3 * (m * Real.log ((q : ℕ) : ℝ))) := by ring
        _ ≤ K.coreArithmeticDef_1504 60 * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 * K.J := mul_le_mul_of_nonneg_left prop_fld_212 (mul_nonneg matrix_linear_eq_lem_4016 hn)
        _ = K.coreArithmeticDef_1504 60 * K.J * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := by ring
    have polynomial_rings_eq_of_mvpoly_poly_lem_560 : g • y = A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y := rfl
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_560, e1]
    have := (abs_le.1 e2).2
    linarith
  · intro y hy
    have h4 := (t2 A d q (R.IsConvexMeasureExistsPred2 q m) (R.IsConvexMeasureExistsPred2 q m) hvol hvol).2.2.2.1 y hy.1
    have hn : 0 ≤ norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := dist_nonneg
    calc -logPrimeDef_12 d q (R.IsConvexMeasureExistsPred2 q m) y ≤ Real.log ((q : ℕ) : ℝ) * dist (R.IsConvexMeasureExistsPred2 q m) Chain2.o * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := h4
      _ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := mul_le_mul_of_nonneg_right hlip hn

end Arithmetic2.E.CoreArithmeticNs3364
