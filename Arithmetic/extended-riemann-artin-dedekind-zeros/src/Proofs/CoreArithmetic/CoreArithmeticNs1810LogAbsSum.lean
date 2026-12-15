module

public import Proofs.CoreArithmetic.CoreArithmeticNs1810CoreArithmetic12
public import Proofs.CombinatoricsGraph.CoreArithmeticNs1810LogExpAbs
public import Proofs.WittSubspace.CoreArithmeticNs1810PolynomialRingsNePart2
public import Proofs.ConvexMeasure.ConvexMeasureNs86SumZmodLe
public import Proofs.MatrixLinear.ComplexAnalyticNs2MatrixLinearEq
public import Proofs.CoreArithmetic.CoreArithmeticNs1810MatrixDetMatrix
public import Proofs.WittSubspace.PlacedTensorLiouvilleSumMem2178Part2

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial CoreArithmeticNs3666

namespace WittSubspaceNs1028

theorem log_abs_sum_ne_zero_lem_2 : ∃ C : ℝ, ∀ (A : MatrixLinearNs110) (d : ConvexMeasureNs62 A) (k : ℕ) (F : WittSubspaceNs1028 A k) (a H : ℕ) (c : CoreArithmeticNs2430 A.M)
    (κ : ℝ) (b : ℕ) (a' : Fin k → A.M.F),
    1 ≤ a → 1 ≤ H → (∀ v, |F.node v| ≤ H) → (∀ w v, F.u a w v ≠ 0) → 0 < κ → 1 ≤ b → b ∣ 2 * F.MatrixLinearNs1918 →
      (1 / k : ℝ) * ∑ w, d.D (F.E.convex_measure_eq_lem_120 (primeDef (F.IsConvexMeasureExistsPred2 a w))) ≤
        ∑ v, d.D (F.E.z v) + Real.log a * F.CoreArithmeticNs3758 +
          6 * (2 * F.MatrixLinearNs1918 : ℕ) * ∑ v, F.MatrixLinearNs596 v * IsMatrixDetMatrixNeZeroPred2 c (F.E.g v) κ b (F.E.z v) (a' v) +
          2 * (2 * F.MatrixLinearNs1918 : ℕ) / (κ * b) * ∑ v, ∑ ℓ ∈ CoreArithmeticNs1568.IsDisjointAbsPrimeEventuallyPred (F.matrix_linear_eq_lem_10600 v).natAbs,
            F.padicValLogPrimeDef_2 v ℓ * AnalyticZeroFree.CoreArithmeticNs28 ℓ c (F.node v : ZMod ℓ) b +
          C * k * (2 * F.MatrixLinearNs1918 : ℕ) ^ 2 * Real.log (Real.exp 1 * k) +
          C * k ^ 2 * (2 * F.MatrixLinearNs1918 : ℕ) * Real.log (2 * a * H * k * (2 * F.MatrixLinearNs1918 : ℕ)) := by
  obtain ⟨C, hC⟩ := log_exp_abs_ne_zero_lem
  refine ⟨C, fun A d k F a H c κ b a' ha hH hn hu hκ hb h_step_hyp_29220 => ?_⟩
  have h_le_hyp_1884 : ∀ v ℓ, 0 ≤ F.padicValLogPrimeDef_2 v ℓ := fun v ℓ =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
  obtain ⟨θ, h_ne_zero_hyp_2022, h_step_hyp_32730, hθ⟩ := ConvexMeasureNs86.sum_zmod_le_of_prime_lem c hκ hb F.MatrixLinearNs1918 F.node (fun v ℓ => F.padicValLogPrimeDef_2 v ℓ) h_le_hyp_1884
    (fun v => CoreArithmeticNs1568.IsDisjointAbsPrimeEventuallyPred (F.matrix_linear_eq_lem_10600 v).natAbs)
  have hdisc : ∀ v, F.matrix_linear_eq_lem_10600 v ≠ 0 := by
    intro v
    unfold WittSubspaceNs1028.matrix_linear_eq_lem_10600 WittSubspaceNs1028.polyProdDef_6
    rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
    intro w hw
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact sub_ne_zero.2 fun h => Finset.ne_of_mem_erase hw (F.inj h).symm
  have hΛ : ∀ v, 0 ≤ F.MatrixLinearNs596 v := fun v =>
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (hdisc v))
  have hB : Antitone (matrixDef_394 c κ F.MatrixLinearNs1918 θ) := by
    intro i j hij
    have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
    exact c.anti (mul_le_mul_of_nonneg_left (by linarith) hκ.le)
  have hfin : ∀ i, (matrixDef_394 c κ F.MatrixLinearNs1918 θ i).ConvexMeasureNs128 := fun i => c.deg _
  have hloc := F.sum_zmod_le_lem_10 d hb h_step_hyp_29220 hB hfin
  have h_norm_lt_hyp_26 := hC A d k F a H ha hH hn hu
  have hz : ∀ v, ConvexMeasureNs836 (F.E.z v) F.MatrixLinearNs1918 := fun v => by
    have h := F.E.int v
    rwa [F.witt_subspace_eq_lem_1032 v] at h
  have h_step_hyp_26082 : ∀ v, _ := fun v => core_arithmetic_le_of_matrix_det_lem_12 A.mass c (F.E.det v) hκ hb h_step_hyp_29220 h_ne_zero_hyp_2022 h_step_hyp_32730 (hz v) (a' v)
  have hΔ : ∀ v, 0 ≤ IsMatrixDetMatrixNeZeroPred2 c (F.E.g v) κ b (F.E.z v) (a' v) := fun v => by
    unfold IsMatrixDetMatrixNeZeroPred2
    positivity
  have hR : (0 : ℝ) ≤ ((2 * F.MatrixLinearNs1918 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h1 : ∑ v, F.MatrixLinearNs596 v * norm_integral_eq_of_measurable_lem (F.IsSchemesCurvesNeZeroPred10 v) ^ 2 ≤ sumDef_190 F.MatrixLinearNs1918 b (matrixDef_394 c κ F.MatrixLinearNs1918 θ) * ∑ v, F.MatrixLinearNs596 v +
      2 * ((2 * F.MatrixLinearNs1918 : ℕ) : ℝ) * ∑ v, F.MatrixLinearNs596 v * IsMatrixDetMatrixNeZeroPred2 c (F.E.g v) κ b (F.E.z v) (a' v) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have h := mul_le_mul_of_nonneg_left (h_step_hyp_26082 v).2 (hΛ v)
    have hzs : F.IsSchemesCurvesNeZeroPred10 v = (F.E.z v).convex_measure_eq_lem_126 F.MatrixLinearNs1918 := rfl
    rw [hzs]
    nlinarith [h]
  have h2 : 2 * ((2 * F.MatrixLinearNs1918 : ℕ) : ℝ) * ∑ v, F.MatrixLinearNs596 v * F.delta b (matrixDef_394 c κ F.MatrixLinearNs1918 θ) v ≤
      2 * ((2 * F.MatrixLinearNs1918 : ℕ) : ℝ) * ∑ v, F.MatrixLinearNs596 v * IsMatrixDetMatrixNeZeroPred2 c (F.E.g v) κ b (F.E.z v) (a' v) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h_step_hyp_26082 v).1 (hΛ v))
      (by positivity)
  have h3 : 0 ≤ ((2 * F.MatrixLinearNs1918 : ℕ) : ℝ) * ∑ v, F.MatrixLinearNs596 v * IsMatrixDetMatrixNeZeroPred2 c (F.E.g v) κ b (F.E.z v) (a' v) :=
    mul_nonneg hR (Finset.sum_nonneg fun v _ => mul_nonneg (hΛ v) (hΔ v))
  have h4 := mul_le_mul_of_nonneg_left hθ (by positivity : (0 : ℝ) ≤ 2 * ((2 * F.MatrixLinearNs1918 : ℕ) : ℝ))
  have h5 : 2 * ((2 * F.MatrixLinearNs1918 : ℕ) : ℝ) * ((∑ v, ∑ ℓ ∈ CoreArithmeticNs1568.IsDisjointAbsPrimeEventuallyPred (F.matrix_linear_eq_lem_10600 v).natAbs,
        F.padicValLogPrimeDef_2 v ℓ * AnalyticZeroFree.CoreArithmeticNs28 ℓ c (F.node v : ZMod ℓ) b) / (κ * b)) =
      2 * ((2 * F.MatrixLinearNs1918 : ℕ) : ℝ) / (κ * b) * ∑ v, ∑ ℓ ∈ CoreArithmeticNs1568.IsDisjointAbsPrimeEventuallyPred (F.matrix_linear_eq_lem_10600 v).natAbs,
        F.padicValLogPrimeDef_2 v ℓ * AnalyticZeroFree.CoreArithmeticNs28 ℓ c (F.node v : ZMod ℓ) b := by ring
  linarith [h_norm_lt_hyp_26, hloc, h1, h2, h3, h4, h5]

theorem log_abs_sum_ne_zero_lem : ∃ C : ℝ, ∀ (A : MatrixLinearNs110) (d : ConvexMeasureNs62 A) (k : ℕ) (F : WittSubspaceNs1028 A k) (a H : ℕ) (k' : ℕ)
    (D' : ConvexMeasureNs2026.Data2 A.M k') (b : ℕ),
    1 ≤ a → 1 ≤ H → (∀ v, |F.node v| ≤ H) → (∀ w v, F.u a w v ≠ 0) → 2 ≤ k' → 1 ≤ b → b ∣ 2 * F.MatrixLinearNs1918 →
    (∀ v, D'.MatrixLinearNs2764 (matrixMatrixDef_62 (F.E.g v))) →
      (1 / k : ℝ) * ∑ w, d.D (F.E.convex_measure_eq_lem_120 (primeDef (F.IsConvexMeasureExistsPred2 a w))) ≤
        ∑ v, d.D (F.E.z v) + Real.log a * F.CoreArithmeticNs3758 +
          6 * (2 * F.MatrixLinearNs1918 : ℕ) * ∑ v, F.MatrixLinearNs596 v *
            (2 * dist (F.E.z v) (((k' : NNReal))⁻¹ • D'.matrixLinearDef_38.convex_measure_eq_lem_120 (matrixMatrixDef_62 (F.E.g v))) + b) +
          2 * (2 * F.MatrixLinearNs1918 : ℕ) / ((k' : ℝ) * b) * ∑ v, ∑ ℓ ∈ CoreArithmeticNs1568.IsDisjointAbsPrimeEventuallyPred (F.matrix_linear_eq_lem_10600 v).natAbs,
            F.padicValLogPrimeDef_2 v ℓ * AnalyticZeroFree.CoreArithmeticNs28 ℓ D'.matrixLinearDef_38 (F.node v : ZMod ℓ) b +
          C * k * (2 * F.MatrixLinearNs1918 : ℕ) ^ 2 * Real.log (Real.exp 1 * k) +
          C * k ^ 2 * (2 * F.MatrixLinearNs1918 : ℕ) * Real.log (2 * a * H * k * (2 * F.MatrixLinearNs1918 : ℕ)) := by
  obtain ⟨C, hC⟩ := log_abs_sum_ne_zero_lem_2
  refine ⟨C, fun A d k F a H k' D' b ha hH hn hu hk' hb h_step_hyp_29220 hoff => ?_⟩
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < k' := by exact_mod_cast (by omega : 0 < k')
  have h := hC A d k F a H D'.matrixLinearDef_38 (k' : ℝ) b (fun v => ((k' : NNReal))⁻¹ • D'.matrixLinearDef_38.convex_measure_eq_lem_120 (matrixMatrixDef_62 (F.E.g v)))
    ha hH hn hu core_arithmetic_exists_lem_758 hb h_step_hyp_29220
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ v, IsMatrixDetMatrixNeZeroPred2 D'.matrixLinearDef_38 (F.E.g v) (k' : ℝ) b (F.E.z v)
      (((k' : NNReal))⁻¹ • D'.matrixLinearDef_38.convex_measure_eq_lem_120 (matrixMatrixDef_62 (F.E.g v))) =
        2 * dist (F.E.z v) (((k' : NNReal))⁻¹ • D'.matrixLinearDef_38.convex_measure_eq_lem_120 (matrixMatrixDef_62 (F.E.g v))) + b := by
    intro v
    unfold IsMatrixDetMatrixNeZeroPred2
    have hc := ComplexAnalyticNs2.matrix_linear_eq_zero_of_matrix_det_lem_16 A.mass D' hk' (F.E.det v) (hoff v)
    push_cast at hc ⊢
    rw [hc]
    ring
  simp only [witt_subspace_prop_of_mvpoly_poly_lem_138] at h
  exact h

end WittSubspaceNs1028

end ArtinDedekindLSeries.CoreArithmeticNs1810
