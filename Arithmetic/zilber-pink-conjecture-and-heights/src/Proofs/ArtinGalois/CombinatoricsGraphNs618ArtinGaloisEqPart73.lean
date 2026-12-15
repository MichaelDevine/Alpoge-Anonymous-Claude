module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisNs750
public import Proofs.CoreArithmetic.FieldCoreArithmeticLe
public import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureEq
public import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureLt
public import Proofs.CoreArithmetic.CoreArithmeticNs24ConeCoreArithmeticEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs734

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734] {N : ℕ} [NeZero N]
  {AlgebraicNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {C : Type} [Fintype C] [DecidableEq C] {p : CoreArithmeticNs226 L}
  (D : ArtinGaloisNs750 w sc g c σ₀ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers C p)

theorem artin_galois_eq_lem_1564 {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} (h : CoreArithmeticNs2430 M) (q : K × K) {a : K} (ha : a ≠ 0) :
    h.convex_measure_eq_lem_120 (a • q) = h.convex_measure_eq_lem_120 q := by
  apply FilteredRingGrading.ext
  funext b
  simp only [ConvexMeasureNs2026.CoreArithmeticNs2430.convex_measure_eq_lem_120, ConvexMeasureRingNs.convex_measure_eq_lem_1106]
  exact ConvexMeasureNs2026.MatrixLinearNs1896.convex_measure_le_lem_1786 _ q ha

theorem artin_galois_eq_lem_9616 (a k n Or X : ℝ) (ha : a ≠ 0) (hk : k ≠ 0) :
    (a⁻¹ * (k⁻¹ * n)) ^ 2 + (n / (k * a)) ^ 2 - 2 * ((n ^ 2 / k - Or - 0 * X) / (k * a ^ 2)) =
      (2 * Or / k) / a ^ 2 := by
  field_simp
  ring

theorem artin_galois_le_lem_2748 {Or : ℝ}
    (hOr : ∀ q, 2 * IsArtinGaloisEqPred842 sc g ≤ q → (w.res p).CoreArithmeticNs28 D.cur.D.matrixLinearDef_38 OnePoint.infty q ≤ Or) (x : w.W.M.F)
    (hx : w.ArtinGaloisNs2986 sc (D.MatrixLinearNs2022.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.MatrixLinearNs2022.τ) (some (.inr ()), D.MatrixLinearNs2022.τ))
      D.MatrixLinearNs2022.V x) :
    dist (D.polynomialRingsDef_44.convex_measure_eq_lem_120 OnePoint.infty) (w.primeDef_126 p x) ≤ D.artinGaloisDef_346 + √(2 * Or / D.cur.k) / D.MatrixLinearNs2022.MatrixLinearNs298 := by
  set Z := w.res p with IsConvexMeasureExistsPred82
  set h := D.cur.D.matrixLinearDef_38 with hh
  set k := D.cur.k with h_step_hyp_5224
  set a : ℝ≥0 := D.MatrixLinearNs2022.MatrixLinearNs298.toNNReal with h_step_hyp_44200
  have hβ := g.val_fld_5168
  have h_measurable_hyp_14 : g.β ≤ D.MatrixLinearNs2022.MatrixLinearNs298 := D.MatrixLinearNs2022.prop_fld_398
  have h_le_hyp_13260 : 0 < D.MatrixLinearNs2022.MatrixLinearNs298 := lt_of_lt_of_le hβ h_measurable_hyp_14
  have h_mem_hyp_1580 : (a : ℝ) = D.MatrixLinearNs2022.MatrixLinearNs298 := Real.coe_toNNReal _ h_le_hyp_13260.le
  have ha : 0 < a := by rw [← NNReal.coe_pos, h_mem_hyp_1580]; exact h_le_hyp_13260
  have hT : 100 ≤ sc.T := sc.artin_galois_le_lem_1846
  have core_arithmetic_eq_lem_1694 : 2 ≤ k := by
    have h1 : (2 : ℝ) ≤ sc.T ^ 60 := by
      calc (2 : ℝ) ≤ 100 := by norm_num
        _ ≤ sc.T := hT
        _ = sc.T ^ 1 := (pow_one _).symm
        _ ≤ sc.T ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h2 : (2 : ℝ) ≤ (⌈sc.T ^ 60⌉₊ : ℝ) := h1.trans (Nat.le_ceil _)
    rw [h_step_hyp_5224, D.cur.hk]
    exact_mod_cast h2
  have h_lt_hyp_660 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  set polynomialRingsDef_390 : Matrix (Fin 2) (Fin 2) (𝓞 L) := !![0, 1; -1, 0] with h_le_hyp_15442
  have h_det_lt_hyp_8 : polynomialRingsDef_390.det = 1 := by simp [h_le_hyp_15442, Matrix.det_fin_two]
  have hgx : polynomialRingsDef_390.map p.1.ι = matrixDef_26 (OnePoint.infty : OnePoint (PrimeZmodPrimeStruct p.1.P)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [h_le_hyp_15442, matrixDef_26]
  have witt_subspace_eq_zero_lem_174 : matrixMatrixDef_62 (toF polynomialRingsDef_390 : Matrix (Fin 2) (Fin 2) L) = (-1 : L) • ((1, 0) : L × L) := by
    simp [h_le_hyp_15442, matrixMatrixDef_62, toF]
  have hoff : D.cur.D.MatrixLinearNs2764 (matrixMatrixDef_62 (toF polynomialRingsDef_390 : Matrix (Fin 2) (Fin 2) L)) := by
    rw [witt_subspace_eq_zero_lem_174]
    refine ⟨by simp, fun v => ?_⟩
    simp [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, D.cur.hg v, coreArithmeticDef_198, toF]
  have h_step_hyp_26934 : h.convex_measure_eq_lem_120 (matrixMatrixDef_62 (toF polynomialRingsDef_390 : Matrix (Fin 2) (Fin 2) L)) = h.convex_measure_eq_lem_120 (1, 0) := by
    rw [witt_subspace_eq_zero_lem_174]; exact artin_galois_eq_lem_1564 h _ (by norm_num)
  have hR : ∀ v, D.cur.D.R v ≤ D.MatrixLinearNs2022.R₀ := fun v => (D.cur.hR v).le
  have h_step_hyp_9832 : Z.CoreArithmeticNs28 h OnePoint.infty (max (2 * (D.MatrixLinearNs2022.R₀ + 3)) (2 * IsArtinGaloisEqPred842 sc g)) ≤ Or :=
    hOr _ (le_max_right _ _)
  set u : w.W.M.F := (k : ℝ≥0)⁻¹ • h.convex_measure_eq_lem_120 (1, 0) with hu
  set Φ := a⁻¹ • Z.primeDef_126 u with hΦ
  have h_step_hyp_24348 : a • Φ = Z.primeDef_126 u := by rw [hΦ, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  have he : dist (Z.primeDef_126 ((k : ℝ≥0)⁻¹ • h.convex_measure_eq_lem_120 (matrixMatrixDef_62 (toF polynomialRingsDef_390 : Matrix (Fin 2) (Fin 2) L)))) (a • Φ) ≤ 0 := by
    rw [h_step_hyp_26934, h_step_hyp_24348, dist_self]
  have key := CoreArithmeticNs2216.core_arithmetic_prop_of_matrix_det_lem_2 Z D.cur.D core_arithmetic_eq_lem_1694 hR ha h_det_lt_hyp_8 hgx hoff (le_max_left _ _) h_step_hyp_9832 he
  rw [h_step_hyp_26934] at key
  have h_step_hyp_59244 : norm_integral_eq_of_measurable_lem Φ = (a : ℝ)⁻¹ * ((k : ℝ)⁻¹ * norm_integral_eq_of_measurable_lem (h.convex_measure_eq_lem_120 (1, 0))) := by
    rw [hΦ, CoreArithmeticNs3666.convex_measure_eq_lem_6884, (CoreArithmeticNs2216.convex_measure_eq_lem_1674 Z u).2, hu, CoreArithmeticNs3666.convex_measure_eq_lem_6884]
    simp only [NNReal.coe_inv, NNReal.coe_natCast]
  have h_le_hyp_4676 : norm_integral_eq_of_measurable_lem (Z.IsConvexMeasureEqZeroPred14 h k a) = norm_integral_eq_of_measurable_lem (h.convex_measure_eq_lem_120 (1, 0)) / ((k : ℝ) * a) := by
    rw [CoreArithmeticNs2216.core_arithmetic_eq_lem_3038, CoreArithmeticNs2216.core_arithmetic_eq_lem_15766 Z h (p := ((1, 0) : L × L)) (by simp)]
  rw [h_step_hyp_59244, h_le_hyp_4676] at key
  have artin_galois_eq_lem_4406 : dist ((Z.IsConvexMeasureEqZeroPred14 h k a).convex_measure_eq_lem_120 OnePoint.infty) Φ ^ 2 ≤ (2 * Or / k) / (a : ℝ) ^ 2 := by
    exact key.trans (le_of_eq (artin_galois_eq_lem_9616 (a : ℝ) (k : ℝ) (norm_integral_eq_of_measurable_lem (h.convex_measure_eq_lem_120 (1, 0))) Or (norm_integral_eq_of_measurable_lem (Z.coreArithmeticDef_1930 h))
      (NNReal.coe_pos.2 ha).ne' h_lt_hyp_660.ne'))
  have core_arithmetic_eq_lem_3242 : dist ((Z.IsConvexMeasureEqZeroPred14 h k a).convex_measure_eq_lem_120 OnePoint.infty) Φ ≤ √(2 * Or / k) / a := by
    have hs : √((2 * Or / k) / (a : ℝ) ^ 2) = √(2 * Or / k) / a := by
      rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq (NNReal.coe_nonneg a)]
    rw [← hs, ← abs_of_nonneg (dist_nonneg (x := (Z.IsConvexMeasureEqZeroPred14 h k a).convex_measure_eq_lem_120 OnePoint.infty) (y := Φ))]
    exact Real.abs_le_sqrt artin_galois_eq_lem_4406
  have hfi : dist ((k : ℝ≥0)⁻¹ • (h.convex_measure_eq_lem_120 (1, 0)).matrix_linear_eq_lem_3254) (a • x) ≤ g.β / sc.T ^ 9 := D.cur.prop_fld_2254 x hx
  have h_eq_hyp_8354 : |(h.convex_measure_eq_lem_120 (1, 0)).integrable_integral_eq_of_tendsto_lem| ≤ k * g.β / sc.T ^ 100 := D.cur.mean (1, 0) (by simp)
  have h_mem_hyp_3636 : dist u ((k : ℝ≥0)⁻¹ • (h.convex_measure_eq_lem_120 (1, 0)).matrix_linear_eq_lem_3254) = (k : ℝ)⁻¹ * |(h.convex_measure_eq_lem_120 (1, 0)).integrable_integral_eq_of_tendsto_lem| := by
    rw [hu, CoreArithmeticNs3666.convex_measure_eq_zero_lem, dist_comm, CoreArithmeticNs24.abs_le_lem_2408]
    simp
  have val_fld_2864 : 0 < sc.T := by linarith
  have h_le_hyp_1528 : 0 < sc.T ^ 9 := pow_pos val_fld_2864 9
  have h_le_hyp_13692 : sc.T ^ 9 ≤ sc.T ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_step_hyp_61118 : dist u (a • x) ≤ 2 * g.β / sc.T ^ 9 := by
    have h1 := dist_triangle u ((k : ℝ≥0)⁻¹ • (h.convex_measure_eq_lem_120 (1, 0)).matrix_linear_eq_lem_3254) (a • x)
    have h2 : (k : ℝ)⁻¹ * |(h.convex_measure_eq_lem_120 (1, 0)).integrable_integral_eq_of_tendsto_lem| ≤ g.β / sc.T ^ 9 := by
      calc (k : ℝ)⁻¹ * |(h.convex_measure_eq_lem_120 (1, 0)).integrable_integral_eq_of_tendsto_lem| ≤ (k : ℝ)⁻¹ * (k * g.β / sc.T ^ 100) :=
            mul_le_mul_of_nonneg_left h_eq_hyp_8354 (inv_nonneg.2 h_lt_hyp_660.le)
        _ = g.β / sc.T ^ 100 := by field_simp
        _ ≤ g.β / sc.T ^ 9 := div_le_div_of_nonneg_left hβ.le h_le_hyp_1528 h_le_hyp_13692
    rw [h_mem_hyp_3636] at h1
    have : 2 * g.β / sc.T ^ 9 = g.β / sc.T ^ 9 + g.β / sc.T ^ 9 := by ring
    linarith
  have has_deriv_eq_lem_62 : dist Φ (Z.primeDef_126 x) ≤ D.artinGaloisDef_346 := by
    have h1 : (a : ℝ) * dist Φ (Z.primeDef_126 x) ≤ 2 * g.β / sc.T ^ 9 := by
      rw [← CoreArithmeticNs3666.convex_measure_eq_zero_lem, h_step_hyp_24348, ← CoreArithmeticNs2216.convex_measure_eq_lem_6320]
      exact (CoreArithmeticNs2216.core_arithmetic_le_of_prime_lem_46 Z _ _).trans h_step_hyp_61118
    have h2 : (a : ℝ) * dist Φ (Z.primeDef_126 x) ≤ (a : ℝ) * (2 / sc.T ^ 9) := by
      refine h1.trans ?_
      rw [mul_div_assoc', mul_comm (a : ℝ) 2]
      exact div_le_div_of_nonneg_right (by rw [h_mem_hyp_1580]; linarith) h_le_hyp_1528.le
    have h3 := le_of_mul_le_mul_left h2 (NNReal.coe_pos.2 ha)
    refine h3.trans (le_of_eq_of_le rfl ?_)
    unfold ArtinGaloisNs750.artinGaloisDef_346
    have hz : sc.T ^ (-9 : ℤ) = (sc.T ^ 9)⁻¹ := by rw [zpow_neg]; norm_cast
    rw [hz]
    have : 0 < (sc.T ^ 9)⁻¹ := inv_pos.2 h_le_hyp_1528
    rw [div_eq_mul_inv]
    linarith
  have hξ : D.polynomialRingsDef_44 = Z.IsConvexMeasureEqZeroPred14 h k a := rfl
  have h_step_hyp_26672 : w.primeDef_126 p x = Z.primeDef_126 x := rfl
  rw [hξ, h_step_hyp_26672, ← h_mem_hyp_1580]
  calc dist ((Z.IsConvexMeasureEqZeroPred14 h k a).convex_measure_eq_lem_120 OnePoint.infty) (Z.primeDef_126 x)
      ≤ dist ((Z.IsConvexMeasureEqZeroPred14 h k a).convex_measure_eq_lem_120 OnePoint.infty) Φ + dist Φ (Z.primeDef_126 x) := dist_triangle _ _ _
    _ ≤ √(2 * Or / k) / a + D.artinGaloisDef_346 := add_le_add core_arithmetic_eq_lem_3242 has_deriv_eq_lem_62
    _ = D.artinGaloisDef_346 + √(2 * Or / k) / a := add_comm _ _

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs734
