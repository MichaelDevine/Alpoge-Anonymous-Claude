import Proofs.WittSubspace.WittSubspaceNs334WittSubspaceNs1064
import Proofs.CoreArithmetic.CoreArithmeticNs2226TensorLiouvilleLt
import Proofs.WittSubspace.WittSubspaceNs528PolynomialRingsEq
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart37
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

namespace WittSubspaceNs374

theorem sum_mem_lem_308 (A : ConvexMeasureReductionNs) {k : ℕ} (E : A.B.WittSubspaceNs624 k) {p : A.F × A.F} (hp : E.MatrixLinearNs2764 p) :
    norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 p).matrix_linear_eq_lem_3254 ^ 2 =
      2 * ∑ e ∈ Finset.range (2 * E.PolynomialRingsNs1248), ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 (e + 1)) -
        (2 * E.PolynomialRingsNs1248 + 1) * ∑ v, (E.z v).integrable_integral_eq_of_tendsto_lem - E.PolynomialRingsNs1248 * (E.PolynomialRingsNs1248 + 1) * A.M.mass_2 - (∑ v, (E.z v).integrable_integral_eq_of_tendsto_lem) ^ 2 := by
  have a := ConvexMeasureNs2026.Data2.sum_mem_lem_1246 E.toData2 hp.1
  have b := ConvexMeasureNs2026.Data2.sum_eq_lem_2154 E.toData2 hp.1
  rw [ConvexMeasureNs2026.Data2.convex_measure_ne_zero_lem_170 E.toData2 hp] at a b
  have hm : mass_2 (A.M.Sub Unit) = 1 := A.mass_2
  rw [FilteredRingGrading.convex_measure_eq_lem_4926 hm, b]
  linarith

theorem witt_subspace_eq_lem_2240 (A : ConvexMeasureReductionNs) {k : ℕ} (E : A.B.WittSubspaceNs624 k) {p p' : A.F × A.F} (hp : E.MatrixLinearNs2764 p) (hp' : E.MatrixLinearNs2764 p') :
    norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 p).matrix_linear_eq_lem_3254 = norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 p').matrix_linear_eq_lem_3254 := by
  rw [← Real.sqrt_sq (convex_measure_eq_zero_lem_728 (E.convex_measure_eq_lem_120 p).matrix_linear_eq_lem_3254), ← Real.sqrt_sq (convex_measure_eq_zero_lem_728 (E.convex_measure_eq_lem_120 p').matrix_linear_eq_lem_3254),
    sum_mem_lem_308 A E hp, sum_mem_lem_308 A E hp']

end WittSubspaceNs374

open WittSubspaceNs374 in
theorem witt_subspace_lt_lem_108 (h_step_hyp_6654 : WittSubspaceNs334.CombinatoricsGraphNs806) (h_eq_hyp_4186 : WittSubspaceNs334.ConvexMeasureNs1670) : IsPrimeSumExistsPred4 := by
  intro A k R H N z C hk hN
  have kpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h_eq_hyp_1778 : C.E.PolynomialRingsNs1248 = k * R := by simp [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, C.range]
  have hs0 : ∀ v, (0 : A.CoreArithmeticNs16) ≠ N v := fun v h => by
    have e : (0 : ℤ) = N v := by exact_mod_cast h
    linarith [hN v]
  have h_step_hyp_21498 : C.E.MatrixLinearNs2764 (0, 1) := by simpa using CoreArithmeticNs2226.CoreArithmeticNs606.IsTensorLiouvilleLtPred C hs0
  have matrix_log_supp_eq_lem : A.ConvexMeasureReductionNs2 (C.E.convex_measure_eq_lem_120 (0, 1)) := by simpa [ConvexMeasureReductionNs.CoreArithmeticNs2430.convex_measure_eq_lem_120] using CoreArithmeticNs2226.CoreArithmeticNs606.fin C hs0
  have matrix_linear_eq_of_mvpoly_poly_lem_206 : ConvexMeasureNs2026.ConvexMeasureNs836 (C.E.convex_measure_eq_lem_120 (0, 1)) (k * R) := by simpa [ConvexMeasureReductionNs.CoreArithmeticNs2430.convex_measure_eq_lem_120] using CoreArithmeticNs2226.CoreArithmeticNs606.abs_lt_lem_104 C hs0
  refine ⟨WittSubspaceNs334.sumPrimeDef_2 A C.E, ⟨fun ℓ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg, fun s => ?_⟩,
    fun q m => ?_⟩
  · refine (h_step_hyp_6654 A C.E h_step_hyp_21498 s).trans ?_
    have hD := A.convex_measure_eq_zero_lem_348 matrix_log_supp_eq_lem
    have diff_on_diff_exists_lem_8 : 0 ≤ Real.log (2 * H * (k * R : ℝ)) := by
      have h := Real.log_natCast_nonneg (2 * H * (k * R))
      push_cast at h
      exact h
    simp only [logDef_84, C.convexMeasureDef_462, h_eq_hyp_1778, C.convex_measure_eq_lem_4866]
    push_cast
    nlinarith [mul_nonneg (sq_nonneg ((k : ℝ) * R)) diff_on_diff_exists_lem_8]
  have := Fact.mk q.2
  set u : ℤ := (((q : ℕ) ^ m : ℕ) : ℤ) with hu
  have submodule_abs_mem_lem_42 : (0 : ℤ) < u := by rw [hu]; exact_mod_cast pow_pos q.2.pos m
  have hvu : padicValInt q u = m := by rw [hu, padicValInt.of_nat, padicValNat.prime_pow]
  have artin_galois_eq_lem_9628 : ∀ v, (((q : ℕ) ^ m : ℕ) : A.CoreArithmeticNs16) ≠ N v := fun v h => by
    have e : (((q : ℕ) ^ m : ℕ) : ℤ) = N v := by exact_mod_cast h
    linarith [hN v]
  have h_eq_hyp_1732 : C.E.MatrixLinearNs2764 ((u : A.F), 1) := by simpa [hu] using CoreArithmeticNs2226.CoreArithmeticNs606.IsTensorLiouvilleLtPred C artin_galois_eq_lem_9628
  have e0 : C.convex_measure_eq_lem_120 0 = C.E.convex_measure_eq_lem_120 (0, 1) := by simp [ConvexMeasureReductionNs.CoreArithmeticNs2430.convex_measure_eq_lem_120]
  have e1 : C.convex_measure_eq_lem_120 ((q : ℕ) ^ m) = C.E.convex_measure_eq_lem_120 ((u : A.F), 1) := by simp [ConvexMeasureReductionNs.CoreArithmeticNs2430.convex_measure_eq_lem_120, hu]
  obtain ⟨z', abelianHeightsDef_16, IsPolynomialRingsIffPred36, -, mvpoly_poly_tot_deg_le_lem_236⟩ := A.convex_measure_exists_lem_386 matrix_log_supp_eq_lem (ConvexMeasureNs2026.ConvexMeasureNs836.computable_exists_lem_38 matrix_linear_eq_of_mvpoly_poly_lem_206) ((k : ℝ≥0)⁻¹)
  have h_step_hyp_39540 : ConvexMeasureNs2026.ConvexMeasureNs836 z' (R + 1) := by
    have e : ⌈(((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * R : ℕ) : ℝ)⌉₊ = R := by
      rw [show (((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * R : ℕ) : ℝ) = R by push_cast; field_simp]
      exact Nat.ceil_natCast R
    rwa [e] at IsPolynomialRingsIffPred36
  have G := h_eq_hyp_4186 A C.E q h_step_hyp_21498 submodule_abs_mem_lem_42.ne' h_eq_hyp_1732 abelianHeightsDef_16 h_step_hyp_39540
  rw [hvu] at G
  push_cast at G
  have matrix_linear_le_lem_368 := ConvexMeasureNs2026.matrix_linear_le_lem_368 A.mass_2 C.E.toData2 hk 1 (by simp) (by simpa using h_step_hyp_21498) k (by simp)
    (by exact_mod_cast (show k ≠ 0 by omega)) z' (R + 1) h_step_hyp_39540
  simp only [Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, neg_zero,
    NNReal.coe_natCast] at matrix_linear_le_lem_368
  have hm : mass_2 (A.M.Sub Unit) = 1 := A.mass_2
  have short := FilteredRingGrading.abs_le_lem_1176 hm z' ((k : ℝ≥0)⁻¹ • C.E.convex_measure_eq_lem_120 (0, 1))
  rw [FilteredRingGrading.abs_eq_lem_792] at short
  have IsPolynomialRingsExistsPred146 : 0 ≤ norm_integral_eq_of_measurable_lem (C.E.convex_measure_eq_lem_120 (0, 1)).matrix_linear_eq_lem_3254 := convex_measure_eq_zero_lem_728 _
  have hQ : norm_integral_eq_of_measurable_lem (C.E.convex_measure_eq_lem_120 (0, 1)).matrix_linear_eq_lem_3254 ^ 2 / k - 2 * norm_integral_eq_of_measurable_lem (C.E.convex_measure_eq_lem_120 (0, 1)).matrix_linear_eq_lem_3254 ≤
      (C.E.h A.mass_2).matrixDef_630 1 z' (R + 1) - z'.integrable_integral_eq_of_tendsto_lem * ∑ v, (C.E.z v).integrable_integral_eq_of_tendsto_lem := by
    nlinarith [matrix_linear_le_lem_368, mul_le_mul_of_nonneg_right (short.trans mvpoly_poly_tot_deg_le_lem_236) IsPolynomialRingsExistsPred146]
  have hb : ((m : ℝ≥0) : ℝ) * ((norm_integral_eq_of_measurable_lem (C.E.convex_measure_eq_lem_120 (0, 1)).matrix_linear_eq_lem_3254 / k) ^ 2 - 2 * (norm_integral_eq_of_measurable_lem (C.E.convex_measure_eq_lem_120 (0, 1)).matrix_linear_eq_lem_3254 / k)) -
      2 * ((R : ℝ) + 1) * WittSubspaceNs334.sumPrimeDef_2 A C.E q / k ≤
      (A.mvpoly_poly_coeff_ne_zero_lem q).b ((k : ℝ≥0)⁻¹ • C.E.convex_measure_eq_lem_120 ((u : A.F), 1)) ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((m : ℝ≥0) • z')) := by
    have h := (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_lem_1024 (k : ℝ≥0)⁻¹ 0 (C.E.convex_measure_eq_lem_120 ((u : A.F), 1)) ((A.mvpoly_poly_coeff_ne_zero_lem q).nu_2 ((m : ℝ≥0) • z'))
    rw [FilteredRingGrading.convex_measure_eq_lem_2798, NNReal.coe_inv, NNReal.coe_natCast] at h
    rw [h, NNReal.coe_natCast]
    have hm1 := mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg (α := ℝ) m)
    have hG := (sub_le_sub_right hm1 (2 * ((R : ℝ) + 1) * WittSubspaceNs334.sumPrimeDef_2 A C.E q)).trans G
    have := mul_le_mul_of_nonneg_left hG (inv_nonneg.2 kpos.le)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have h_step_hyp_61424 : norm_integral_eq_of_measurable_lem ((k : ℝ≥0)⁻¹ • C.E.convex_measure_eq_lem_120 (0, 1)).matrix_linear_eq_lem_3254 = norm_integral_eq_of_measurable_lem (C.E.convex_measure_eq_lem_120 (0, 1)).matrix_linear_eq_lem_3254 / k := by
    rw [FilteredRingGrading.abs_eq_lem_792, CoreArithmeticNs3666.convex_measure_eq_lem_6884, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
  have hX1 : norm_integral_eq_of_measurable_lem ((k : ℝ≥0)⁻¹ • C.E.convex_measure_eq_lem_120 ((u : A.F), 1)).matrix_linear_eq_lem_3254 = norm_integral_eq_of_measurable_lem (C.E.convex_measure_eq_lem_120 (0, 1)).matrix_linear_eq_lem_3254 / k := by
    rw [FilteredRingGrading.abs_eq_lem_792, CoreArithmeticNs3666.convex_measure_eq_lem_6884, witt_subspace_eq_lem_2240 A C.E h_eq_hyp_1732 h_step_hyp_21498, NNReal.coe_inv, NNReal.coe_natCast,
      inv_mul_eq_div]
  have hX : norm_integral_eq_of_measurable_lem (C.E.convex_measure_eq_lem_120 (0, 1)).matrix_linear_eq_lem_3254 / k ≤ R := by
    rw [div_le_iff₀ kpos]
    have h := ConvexMeasureNs118.convex_measure_le_lem_1234 hm (Nat.cast_nonneg _) (convex_measure_iff_lem_166.2 matrix_linear_eq_of_mvpoly_poly_lem_206)
    push_cast at h
    linarith
  have step := Arithmetic2.E.CoreArithmeticNs216.CombinatoricsGraphNs812.WittSubspaceNs528.polynomial_rings_eq_lem_2166 (A.mvpoly_poly_coeff_ne_zero_lem q) _ _ z' (m : ℝ≥0) _ _ h_step_hyp_61424 hX1 mvpoly_poly_tot_deg_le_lem_236 hb
  rw [NNReal.coe_natCast] at step
  rw [e0, e1]
  refine step.trans ?_
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have core_arithmetic_prop_lem_2620 : (m : ℝ) ^ 2 * (8 * (norm_integral_eq_of_measurable_lem (C.E.convex_measure_eq_lem_120 (0, 1)).matrix_linear_eq_lem_3254 / k) + 4) +
      2 * m * (2 * ((R : ℝ) + 1) * WittSubspaceNs334.sumPrimeDef_2 A C.E q / k) ≤
      (m : ℝ) ^ 2 * (8 * R + 4) + 4 * m * (R + 1) * WittSubspaceNs334.sumPrimeDef_2 A C.E q / k := by
    have h1 : (m : ℝ) ^ 2 * (8 * (norm_integral_eq_of_measurable_lem (C.E.convex_measure_eq_lem_120 (0, 1)).matrix_linear_eq_lem_3254 / k) + 4) ≤ (m : ℝ) ^ 2 * (8 * R + 4) := by gcongr
    have h2 : 2 * (m : ℝ) * (2 * ((R : ℝ) + 1) * WittSubspaceNs334.sumPrimeDef_2 A C.E q / k) =
        4 * m * (R + 1) * WittSubspaceNs334.sumPrimeDef_2 A C.E q / k := by ring
    linarith
  linarith [Real.sqrt_le_sqrt core_arithmetic_prop_lem_2620]

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134
