module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart43
public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticLePart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMapConvexMeasureEq

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026
namespace ConvexMeasureNs894
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} (Λ : ConvexMeasureNs412 K)

def convexMeasureDef_462 (f : ℕ) (x : CoreArithmeticNs2402 M) : CoreArithmeticNs2402 M := (Λ.Q f)⁻¹ • convex_measure_eq_lem_3002 (f * Λ.q ^ f) (Λ.Q f • x)

theorem convex_measure_le_lem_3772 (f : ℕ) (x : CoreArithmeticNs2402 M) : Λ.Q f • convexMeasureDef_462 Λ f x = convex_measure_eq_lem_3002 (f * Λ.q ^ f) (Λ.Q f • x) := by
  rw [convexMeasureDef_462, smul_smul, mul_inv_cancel₀ (Λ.core_arithmetic_le_lem_6550 f).ne', one_smul]

theorem convex_measure_le_lem_496 (f : ℕ) (x : CoreArithmeticNs2402 M) : dist (convexMeasureDef_462 Λ f x) x ≤
    √M.mass_2 / Λ.Q f + dist (x.convex_measure_le_lem_8 f) x := by
  have hQ : Λ.Q f ≠ 0 := (Λ.core_arithmetic_le_lem_6550 f).ne'
  have hR : ((f * Λ.q ^ f : ℕ) : ℝ≥0) = Λ.Q f * f := by simp [ConvexMeasureNs412.Q, mul_comm]
  have h1 : dist (convexMeasureDef_462 Λ f x) (x.convex_measure_le_lem_8 f) ≤ √M.mass_2 / Λ.Q f := by
    calc dist (convexMeasureDef_462 Λ f x) (x.convex_measure_le_lem_8 f)
        = dist ((Λ.Q f)⁻¹ • (Λ.Q f • x.convex_measure_le_lem_8 f).convex_measure_prop_lem 1 0 one_pos)
            ((Λ.Q f)⁻¹ • Λ.Q f • x.convex_measure_le_lem_8 f) := by
          rw [convexMeasureDef_462, convex_measure_eq_lem_3002, hR, FilteredRingGrading.convex_measure_lt_lem_384 hQ, inv_smul_smul₀ hQ]
      _ = (Λ.Q f : ℝ)⁻¹ * dist (Λ.Q f • x.convex_measure_le_lem_8 f) ((Λ.Q f • x.convex_measure_le_lem_8 f).convex_measure_prop_lem 1 0 one_pos) := by
          rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, dist_comm, NNReal.coe_inv]
      _ ≤ (Λ.Q f : ℝ)⁻¹ * (1 * √M.mass_2) := by
          gcongr
          exact FilteredRingGrading.convex_measure_le_lem_3330 one_pos _
      _ = √M.mass_2 / Λ.Q f := by rw [one_mul, div_eq_inv_mul]
  linarith [dist_triangle (convexMeasureDef_462 Λ f x) (x.convex_measure_le_lem_8 f) x]

theorem tendsto_eq_lem_188 (hq : 1 < Λ.q) (x : CoreArithmeticNs2402 M) : Tendsto (convexMeasureDef_462 Λ · x) atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hQ : Tendsto (fun f : ℕ => ((Λ.Q f : ℝ≥0) : ℝ)) atTop atTop := by
    simp only [ConvexMeasureNs412.Q, Nat.cast_pow, NNReal.coe_pow, NNReal.coe_natCast]
    exact tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hq)
  have h_step_hyp_26082 : Tendsto (fun f : ℕ => dist (x.convex_measure_le_lem_8 f) x) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.1 ((FilteredRingGrading.tendsto_abs_integral_eq_lem x).comp tendsto_natCast_atTop_atTop)
  exact squeeze_zero (fun _ => dist_nonneg) (fun f => convex_measure_le_lem_496 Λ f x)
    (by simpa using ((tendsto_const_nhds (x := √M.mass_2)).div_atTop hQ).add h_step_hyp_26082)

private theorem tendsto_eq_lem_564 {a : ℝ≥0} {u : ℕ → CoreArithmeticNs2402 M} {y : CoreArithmeticNs2402 M} (hu : Tendsto u atTop (𝓝 y)) :
    Tendsto (fun n => a • u n) atTop (𝓝 (a • y)) := by
  rw [tendsto_iff_dist_tendsto_zero] at hu ⊢
  simpa [CoreArithmeticNs3666.convex_measure_eq_zero_lem] using hu.const_mul (a : ℝ)

private theorem convex_measure_eq_zero_lem_1032 (u : OnePoint K) : matrixDef_26 u 0 0 * (IsConvexMeasureExistsPred2 u).1 + matrixDef_26 u 0
    1 * (IsConvexMeasureExistsPred2 u).2 = 0 := by
  induction u using OnePoint.rec <;> simp [matrixDef_26, IsConvexMeasureExistsPred2]

private theorem convex_measure_ne_zero_lem_132 (t : OnePoint K) : matrixMatrixDef_62 (matrixDef_26 t) ≠ 0 := by
  induction t using OnePoint.rec <;> simp [matrixMatrixDef_62, matrixDef_26, Prod.ext_iff]

private theorem convex_measure_ne_zero_lem_120 {u t : OnePoint K} (h : u ≠ t) :
    matrixDef_26 u 0 0 * (matrixMatrixDef_62 (matrixDef_26 t)).1 + matrixDef_26 u 0 1 * (matrixMatrixDef_62 (matrixDef_26 t)).2 ≠ 0 := by
  induction u using OnePoint.rec <;> induction t using OnePoint.rec
  · exact absurd rfl h
  all_goals simp_all [matrixMatrixDef_62, matrixDef_26, add_neg_eq_zero, eq_comm]

variable [Infinite K] (N : Finset (OnePoint K)) (z : OnePoint K → CoreArithmeticNs2402 M)

def matrix_linear_exists_lem_20 (f : ℕ) : ConvexMeasureNs1422 Λ M := (Λ.Q f)⁻¹ • (IsInjInjEqZeroPred Λ N z f).matrixLinearDef_38.convexMeasureDef_74 Λ f

theorem convex_measure_eq_lem_6056 (f : ℕ) (s : OnePoint K) : (matrix_linear_exists_lem_20 Λ N z f).convex_measure_eq_lem_120 s = primeDef_116 Λ N z s f := by
  rw [matrix_linear_exists_lem_20, ConvexMeasureNs1422.convex_measure_le_lem_1786, CoreArithmeticNs2430.convex_measure_eq_lem_1782, primeDef_116]

theorem convex_measure_eq_lem_3632 (f : ℕ) : ConvexMeasureNs1422.ConvexMeasureNs996 N (fun v => convexMeasureDef_462 Λ f (z v)) (matrix_linear_exists_lem_20 Λ N z f) := by
  classical
  have h_coeff_sum_eq_hyp_2 : Λ.Q f • ConvexMeasureNs1422.convexMeasureDef_12^[f] (matrix_linear_exists_lem_20 Λ N z f) = (IsInjInjEqZeroPred Λ N z f).matrixLinearDef_38.convexMeasureDef_74 Λ 0 := by
    refine ConvexMeasureNs1422.convex_measure_eq_lem_374 _ _ fun s => ?_
    rw [ConvexMeasureNs1422.convex_measure_le_lem_1786, ConvexMeasureNs2026.ConvexMeasureNs894.abs_eq_lem_1376, convex_measure_eq_lem_6056, primeDef_116, smul_smul,
      mul_inv_cancel₀ (Λ.core_arithmetic_le_lem_6550 f).ne', one_smul, ConvexMeasureNs412.abs_eq_lem_716, CoreArithmeticNs2430.convex_measure_eq_lem_1782]
    simp
  have H := Data2.convex_measure_lt_lem_356 (IsInjInjEqZeroPred Λ N z f) Λ (N.image (Λ.matrix_linear_exists_of_poly_lem f))
      (fun v => Λ.Q f • convexMeasureDef_462 Λ f (z (Λ.up f v)))
    (fun v => ((N.image (Λ.matrix_linear_exists_of_poly_lem f)).equivFin.symm v : OnePoint K))
    (fun v => ⟨fun core_arithmetic_eq_lem_15176 => ⟨(N.image (Λ.matrix_linear_exists_of_poly_lem f)).equivFin ⟨v, core_arithmetic_eq_lem_15176⟩, by simp⟩,
      by rintro ⟨w, rfl⟩; exact ((N.image (Λ.matrix_linear_exists_of_poly_lem f)).equivFin.symm w).2⟩)
    (fun v => convex_measure_eq_zero_lem_1032 _) (fun v => (convex_measure_le_lem_3772 Λ f _).symm)
  rw [← h_coeff_sum_eq_hyp_2] at H
  exact ConvexMeasureNs2026.ConvexMeasureNs894.convex_measure_prop_lem_366 f H

omit [Infinite K] in
theorem abs_eq_lem_240 (c : CoreArithmeticNs2430 M) (s : OnePoint K) : c.convex_measure_eq_lem_120 (matrixMatrixDef_62 (matrixDef_26 s)) = c.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s) := by
  induction s using OnePoint.rec with
  | infty =>
    have h : matrixMatrixDef_62 (matrixDef_26 (OnePoint.infty : OnePoint K)) = (-1 : K) • IsConvexMeasureExistsPred2 OnePoint.infty := by
      simp [matrixMatrixDef_62, matrixDef_26, IsConvexMeasureExistsPred2]
    refine FilteredRingGrading.ext (funext fun a => ?_)
    simp only [CoreArithmeticNs2430.convex_measure_eq_lem_120, ConvexMeasureRingNs.convex_measure_eq_lem_1106, h]
    exact MatrixLinearNs1896.convex_measure_le_lem_1786 _ _ (by norm_num)
  | coe a => simp [matrixMatrixDef_62, matrixDef_26, IsConvexMeasureExistsPred2]

omit [Infinite K] in
theorem convex_measure_prop_lem_30 {s : OnePoint K} (hs : s ∉ N) (f : ℕ) :
    (IsInjInjEqZeroPred Λ N z f).MatrixLinearNs2764 (matrixMatrixDef_62 (matrixDef_26 (Λ.matrix_linear_exists_of_poly_lem f s))) := by
  classical
  refine ⟨convex_measure_ne_zero_lem_132 _, fun v => ?_⟩
  obtain ⟨w, hw, hwv⟩ := Finset.mem_image.1 ((N.image (Λ.matrix_linear_exists_of_poly_lem f)).equivFin.symm v).2
  show matrixDef_26 _ 0 0 * _ + matrixDef_26 _ 0 1 * _ ≠ 0
  refine convex_measure_ne_zero_lem_120 ?_
  rw [← hwv]
  exact fun e => hs (ConvexMeasureNs2026.ConvexMeasureNs894.inj_eq_lem_326 f e ▸ hw)

theorem convex_measure_le_of_card_lem_12 (h2 : 2 ≤ N.card) {s : OnePoint K} (hs : s ∉ N) {ξ : ℝ≥0} (hξ : (N.card : ℝ) - 2 ≤ ξ)
    (h0 : ξ ≠ 0)
    (f : ℕ) (c : CoreArithmeticNs2430 M) :
    tensorLiouvilleDef_126 (matrix_linear_exists_lem_20 Λ N z f) (c.convexMeasureDef_74 Λ f) / ξ ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 s (ξ⁻¹ • primeDef_116 Λ N z s f) (c.convexMeasureDef_74 Λ f) := by
  classical
  have hQ : (0 : ℝ) < Λ.Q f := by exact_mod_cast Λ.core_arithmetic_le_lem_6550 f
  have hcard : (N.image (Λ.matrix_linear_exists_of_poly_lem f)).card = N.card :=
    Finset.card_image_of_injective _ (ConvexMeasureNs2026.ConvexMeasureNs894.inj_eq_lem_326 f)
  have key := convex_measure_le_lem_840 (IsInjInjEqZeroPred Λ N z f) (by rw [hcard]; exact h2)
      (by rw [det_ne_zero_lem_108]; exact one_ne_zero)
    (convex_measure_prop_lem_30 Λ N z hs f) ξ (by rw [hcard]; exact hξ) h0 c
  rw [abs_eq_lem_240] at key
  have hs' : Λ.Q f * ξ⁻¹ * (Λ.Q f)⁻¹ = ξ⁻¹ := by field_simp [(Λ.core_arithmetic_le_lem_6550 f).ne']
  rw [matrix_linear_exists_lem_20, CoreArithmeticNs3666.convex_measure_eq_lem_1146, CoreArithmeticNs2430.convex_measure_eq_lem_408, CoreArithmeticNs2430.convex_measure_eq_lem_1866, primeDef_116, smul_smul, smul_smul, hs',
    NNReal.coe_inv, div_eq_mul_inv, mul_assoc, ← div_eq_mul_inv, inv_mul_eq_div]
  gcongr

theorem tendsto_exists_lem_54 (η : ConvexMeasureNs1422 Λ M) : ∃ (f : ℕ → ℕ) (c : ℕ → CoreArithmeticNs2430 M), Tendsto f atTop atTop ∧
    Tendsto (fun n => (c n).convexMeasureDef_74 Λ (f n)) atTop (𝓝 η) := by
  choose f hf c _ hc _ using fun n : ℕ => ConvexMeasureNs1422.log_eventually_lem_42 η η (Nat.one_div_pos_of_nat (n := n)) n
  refine ⟨f, c, tendsto_atTop_mono hf tendsto_id, tendsto_iff_dist_tendsto_zero.2 ?_⟩
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  exact (dist_comm _ _).trans_le (hc n)

theorem convex_measure_le_of_tendsto_card_lem {h : ConvexMeasureNs1422 Λ M} (hh : Tendsto (matrix_linear_exists_lem_20 Λ N z) atTop (𝓝 h)) (h2 : 2 ≤ N.card)
    {s : OnePoint K}
    (hs : s ∉ N) {x : CoreArithmeticNs2402 M} (hx : Tendsto (primeDef_116 Λ N z s) atTop (𝓝 x)) {ξ : ℝ≥0}
        (hξ : (N.card : ℝ) - 2 ≤ ξ)
    (h0 : ξ ≠ 0) (η : ConvexMeasureNs1422 Λ M) : tensorLiouvilleDef_126 h η / ξ ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 s (ξ⁻¹ • x) η := by
  obtain ⟨f, c, hf, hc⟩ := tendsto_exists_lem_54 Λ η
  have hl : Tendsto (fun n => tensorLiouvilleDef_126 (matrix_linear_exists_lem_20 Λ N z (f n)) ((c n).convexMeasureDef_74 Λ (f n)) / ξ) atTop
      (𝓝 (tensorLiouvilleDef_126 h η / ξ)) :=
    (ConvexMeasureNs2026.ConvexMeasureNs894.tendsto_eq_lem_540 (hh.comp hf) hc).div_const _
  have hr := ConvexMeasureNs2026.ConvexMeasureNs894.tendsto_eq_lem_384 s (tendsto_eq_lem_564 (a := ξ⁻¹) (hx.comp hf)) hc
  exact le_of_tendsto_of_tendsto' hl hr fun n => convex_measure_le_of_card_lem_12 Λ N z h2 hs hξ h0 (f n) (c n)

end ConvexMeasureNs894
end PlacedTensorLiouville.MatrixLinearNs370
