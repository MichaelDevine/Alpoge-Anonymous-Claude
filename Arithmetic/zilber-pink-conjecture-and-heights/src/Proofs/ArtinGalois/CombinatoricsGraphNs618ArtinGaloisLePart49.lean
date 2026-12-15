module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisNs750
public import Proofs.CoreArithmetic.FieldCoreArithmeticLe
public import Proofs.CoreArithmetic.FieldPrimePrime4
public import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureLt
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2
public import Proofs.CoreArithmetic.AnalyticZeroFreeLineCoreArithmeticEq
public import Proofs.CoreArithmetic.CoreArithmeticNs24ConeCoreArithmeticEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1138

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

theorem artin_galois_le_of_abs_lem_10 {t a X N e ε k Or s : ℝ} (ht : 0 ≤ t) (ha : 0 < a) (hk : 0 < k) (hX : 0 ≤ X)
    (hN : 0 ≤ N) (h_mem_hyp_2742 : |N / k - a * X| ≤ ε) (he : e ≤ ε) (h1 : 3 * ε ≤ a * s) (h2 : 2 * ε ^ 2 ≤ a ^ 2 * s) :
    t * X ^ 2 - t * (X + 1) * s - t * Or / (k * a ^ 2) ≤ t * (N ^ 2 / k - Or - e * N) / (k * a ^ 2) := by
  set F := N / k with hF
  have hF0 : 0 ≤ F := div_nonneg hN hk.le
  obtain ⟨hl, hu⟩ := abs_le.mp h_mem_hyp_2742
  have h_lt_hyp_2120 : 0 ≤ a * X := mul_nonneg ha.le hX
  have hsq : (a * X) ^ 2 - 3 * ε * (a * X) - 2 * ε ^ 2 ≤ F ^ 2 - ε * F := by
    nlinarith [mul_nonneg h_lt_hyp_2120 (by linarith : 0 ≤ F - a * X + ε), sq_nonneg (F - a * X - ε / 2), sq_nonneg ε]
  have heF : F ^ 2 - ε * F ≤ F ^ 2 - e * F := by nlinarith [mul_nonneg hF0 (sub_nonneg.mpr he)]
  have h3 : 3 * ε * (a * X) ≤ a * s * (a * X) := mul_le_mul_of_nonneg_right h1 h_lt_hyp_2120
  have h_eq_hyp_1326 : a ^ 2 * (X ^ 2 - (X + 1) * s) ≤ F ^ 2 - e * F := by nlinarith
  have heq : t * (N ^ 2 / k - Or - e * N) / (k * a ^ 2) = t * (F ^ 2 - e * F) / a ^ 2 - t * Or / (k * a ^ 2) := by
    rw [hF]; field_simp; ring
  have hleft : t * X ^ 2 - t * (X + 1) * s = t * (a ^ 2 * (X ^ 2 - (X + 1) * s)) / a ^ 2 := by
    field_simp
  rw [heq, hleft]
  have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h_eq_hyp_1326 ht) (sq_nonneg a)
  linarith

theorem artin_galois_le_lem_3262 {β a T : ℝ} (hβ : 0 < β) (h_mem_hyp_2266 : β ≤ a) (hT : 100 ≤ T) :
    3 * (β / T ^ 9 + β / T ^ 100) ≤ a * T ^ (-8 : ℤ) ∧ 2 * (β / T ^ 9 + β / T ^ 100) ^ 2 ≤ a ^ 2 * T ^ (-8 : ℤ) := by
  have val_fld_2864 : 0 < T := by linarith
  have val_fld_5822 : 1 ≤ T := by linarith
  have ha : 0 < a := lt_of_lt_of_le hβ h_mem_hyp_2266
  rw [show (-8 : ℤ) = -((8 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
  set u := (T ^ 8)⁻¹ with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ val_fld_5822)
  have h_eq_hyp_32 : β / T ^ 9 = β * u / T := by rw [hu]; field_simp
  have h_eq_hyp_8068 : β / T ^ 9 ≤ a * u / 100 := by
    rw [h_eq_hyp_32, div_le_div_iff₀ val_fld_2864 (by norm_num)]
    have : β * 100 ≤ a * T := mul_le_mul h_mem_hyp_2266 hT (by norm_num) ha.le
    nlinarith
  have h_le_hyp_11280 : β / T ^ 100 ≤ β / T ^ 9 :=
    div_le_div_of_nonneg_left hβ.le (by positivity) (pow_le_pow_right₀ val_fld_5822 (by norm_num))
  have hε0 : 0 ≤ β / T ^ 9 + β / T ^ 100 := by positivity
  have hε : β / T ^ 9 + β / T ^ 100 ≤ a * u / 50 := by linarith
  have hau : 0 ≤ a * u := by positivity
  refine ⟨by linarith, ?_⟩
  have hsq : (β / T ^ 9 + β / T ^ 100) ^ 2 ≤ (a * u / 50) ^ 2 := pow_le_pow_left₀ hε0 hε 2
  have h_step_hyp_24928 : u ^ 2 ≤ u := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h_step_hyp_24928 (sq_nonneg a)]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734] {N : ℕ} [NeZero N]
  {AlgebraicNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {C : Type} [Fintype C] [DecidableEq C] {p : CoreArithmeticNs226 L}
  (D : ArtinGaloisNs750 w sc g c σ₀ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers C p)

theorem artin_galois_prop_lem_2528 {Or : ℝ}
    (hOr : ∀ q, 2 * IsArtinGaloisEqPred842 sc g ≤ q → (w.res p).CoreArithmeticNs28 D.cur.D.matrixLinearDef_38 OnePoint.infty q ≤ Or) (x : w.W.M.F)
    (hx : w.ArtinGaloisNs2986 sc (D.MatrixLinearNs2022.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.MatrixLinearNs2022.τ) (some (.inr ()), D.MatrixLinearNs2022.τ))
      D.MatrixLinearNs2022.V x)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.MatrixLinearNs2022.MatrixLinearNs298) :
    t * norm_integral_eq_of_measurable_lem (w.primeDef_126 p x) ^ 2 - t * (norm_integral_eq_of_measurable_lem (w.primeDef_126 p x) + 1) * sc.T ^ (-8 : ℤ) - t * Or / (D.cur.k * D.MatrixLinearNs2022.MatrixLinearNs298 ^ 2) ≤
      ConvexMeasureNs1422.convex_measure_le_lem_46 OnePoint.infty (t • w.primeDef_126 p x) D.polynomialRingsDef_44 := by
  have hβ : 0 < g.β := g.val_fld_5168
  have h_measurable_hyp_14 : 0 < D.MatrixLinearNs2022.MatrixLinearNs298 := lt_of_lt_of_le hβ D.MatrixLinearNs2022.prop_fld_398
  have ha₀ : ((D.MatrixLinearNs2022.MatrixLinearNs298.toNNReal : ℝ≥0) : ℝ) = D.MatrixLinearNs2022.MatrixLinearNs298 := Real.coe_toNNReal _ h_measurable_hyp_14.le
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have schemes_curves_mem_lem_272 : (1 : ℝ) < sc.T ^ 60 := one_lt_pow₀ (by linarith) (by norm_num)
  have hk : 2 ≤ D.cur.k := by
    rw [D.cur.hk]; exact Nat.lt_ceil.mpr (by exact_mod_cast schemes_curves_mem_lem_272)
  have h_le_hyp_14672 : (0 : ℝ) < D.cur.k := by exact_mod_cast (by omega : 0 < D.cur.k)
  set artinGaloisDef_1108 : Matrix (Fin 2) (Fin 2) (𝓞 L) := !![0, 1; -1, 0] with hgm
  have diff_det_eq_of_matrix_lem_6 : artinGaloisDef_1108.det = 1 := by simp [hgm, Matrix.det_fin_two]
  have hgx : artinGaloisDef_1108.map p.1.ι = matrixDef_26 (OnePoint.infty : OnePoint (PrimeZmodPrimeStruct p.1.P)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hgm, matrixDef_26]
  have hz : matrixMatrixDef_62 (toF artinGaloisDef_1108 : Matrix (Fin 2) (Fin 2) L) = (-1, 0) := by
    simp [hgm, matrixMatrixDef_62, toF]
  have hoff : D.cur.D.MatrixLinearNs2764 (matrixMatrixDef_62 (toF artinGaloisDef_1108 : Matrix (Fin 2) (Fin 2) L)) := by
    rw [hz]
    refine ⟨by simp, fun v => ?_⟩
    simp [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, D.cur.hg v, toF, coreArithmeticDef_198]
  have hR : ∀ v, D.cur.D.R v ≤ D.MatrixLinearNs2022.R₀ := fun v => (D.cur.hR v).le
  have polynomial_rings_eq_lem_774 : 2 * (D.MatrixLinearNs2022.R₀ + 3) ≤ max (2 * (D.MatrixLinearNs2022.R₀ + 3)) (2 * IsArtinGaloisEqPred842 sc g) := le_max_left _ _
  have norm_le_lem_540 : 2 * IsArtinGaloisEqPred842 sc g ≤ max (2 * (D.MatrixLinearNs2022.R₀ + 3)) (2 * IsArtinGaloisEqPred842 sc g) := le_max_right _ _
  have h_norm_le_hyp_118 : t ≤ D.MatrixLinearNs2022.MatrixLinearNs298.toNNReal := by rw [← NNReal.coe_le_coe, ha₀]; exact ht
  have key := (w.res p).core_arithmetic_prop_of_matrix_det_lem (Φ := w.primeDef_126 p x) D.cur.D hk hR D.MatrixLinearNs2022.MatrixLinearNs298.toNNReal diff_det_eq_of_matrix_lem_6 hgx hoff polynomial_rings_eq_lem_774
    (hOr _ norm_le_lem_540) le_rfl h_norm_le_hyp_118
  have hf : D.cur.D.matrixLinearDef_38.convex_measure_eq_lem_120 (matrixMatrixDef_62 (toF artinGaloisDef_1108 : Matrix (Fin 2) (Fin 2) L)) = D.cur.D.matrixLinearDef_38.convex_measure_eq_lem_120 (1, 0) := by
    rw [hz, show ((-1 : L), (0 : L)) = (-1 : L) • ((1 : L), (0 : L)) by simp,
      AnalyticZeroFree.core_arithmetic_eq_lem_770 D.cur.D _ (by norm_num)]
  have coeff_ne_zero_of_val_lem : ((1 : L), (0 : L)) ≠ 0 := by simp
  have h_eq_hyp_4374 : norm_integral_eq_of_measurable_lem ((w.res p).coreArithmeticDef_1930 D.cur.D.matrixLinearDef_38) = norm_integral_eq_of_measurable_lem (D.cur.D.matrixLinearDef_38.convex_measure_eq_lem_120 (1, 0)) := (w.res p).core_arithmetic_eq_lem_15766 _ coeff_ne_zero_of_val_lem
  rw [hf, h_eq_hyp_4374, ha₀] at key
  have hinf := D.cur.prop_fld_2254 x hx
  have h_eq_hyp_8354 := D.cur.mean (1, 0) coeff_ne_zero_of_val_lem
  have h_step_hyp_40180 : (((D.cur.k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (D.cur.k : ℝ)⁻¹ := by simp
  have core_arithmetic_eq_lem_3242 : dist ((D.cur.k : ℝ≥0)⁻¹ • D.cur.D.matrixLinearDef_38.convex_measure_eq_lem_120 (1, 0)) ((D.cur.k : ℝ≥0)⁻¹ • (D.cur.D.matrixLinearDef_38.convex_measure_eq_lem_120 (1, 0)).matrix_linear_eq_lem_3254) ≤
      g.β / sc.T ^ 100 := by
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, h_step_hyp_40180, dist_comm, PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs24.abs_le_lem_2408, inv_mul_le_iff₀ h_le_hyp_14672]
    calc _ ≤ D.cur.k * g.β / sc.T ^ 100 := h_eq_hyp_8354
      _ = _ := by ring
  have hd : dist ((D.cur.k : ℝ≥0)⁻¹ • D.cur.D.matrixLinearDef_38.convex_measure_eq_lem_120 (1, 0)) (D.MatrixLinearNs2022.MatrixLinearNs298.toNNReal • x) ≤
      g.β / sc.T ^ 9 + g.β / sc.T ^ 100 := by
    have := dist_triangle ((D.cur.k : ℝ≥0)⁻¹ • D.cur.D.matrixLinearDef_38.convex_measure_eq_lem_120 (1, 0))
      ((D.cur.k : ℝ≥0)⁻¹ • (D.cur.D.matrixLinearDef_38.convex_measure_eq_lem_120 (1, 0)).matrix_linear_eq_lem_3254) (D.MatrixLinearNs2022.MatrixLinearNs298.toNNReal • x)
    linarith
  have he1 : dist ((w.res p).primeDef_126 ((D.cur.k : ℝ≥0)⁻¹ • D.cur.D.matrixLinearDef_38.convex_measure_eq_lem_120 (1, 0))) (D.MatrixLinearNs2022.MatrixLinearNs298.toNNReal • w.primeDef_126 p x) ≤
      g.β / sc.T ^ 9 + g.β / sc.T ^ 100 := by
    have hs : D.MatrixLinearNs2022.MatrixLinearNs298.toNNReal • w.primeDef_126 p x = (w.res p).primeDef_126 (D.MatrixLinearNs2022.MatrixLinearNs298.toNNReal • x) :=
      ((w.res p).convex_measure_eq_lem_6320 _ _).symm
    rw [hs]
    exact (ConvexMeasureReductionNs.convex_measure_le_lem_2554 w.toConvexMeasureReductionNs p _ _).trans hd
  have hx0 : norm_integral_eq_of_measurable_lem x = norm_integral_eq_of_measurable_lem (w.primeDef_126 p x) := (ConvexMeasureReductionNs.convex_measure_eq_lem_1674 w.toConvexMeasureReductionNs p x).2.symm
  have h_mem_hyp_2742 : |norm_integral_eq_of_measurable_lem (D.cur.D.matrixLinearDef_38.convex_measure_eq_lem_120 (1, 0)) / D.cur.k - D.MatrixLinearNs2022.MatrixLinearNs298 * norm_integral_eq_of_measurable_lem (w.primeDef_126 p x)| ≤
      g.β / sc.T ^ 9 + g.β / sc.T ^ 100 := by
    have h0 := abs_dist_sub_le ((D.cur.k : ℝ≥0)⁻¹ • D.cur.D.matrixLinearDef_38.convex_measure_eq_lem_120 (1, 0)) (D.MatrixLinearNs2022.MatrixLinearNs298.toNNReal • x) 0
    have e1 : dist ((D.cur.k : ℝ≥0)⁻¹ • D.cur.D.matrixLinearDef_38.convex_measure_eq_lem_120 (1, 0)) 0 = norm_integral_eq_of_measurable_lem (D.cur.D.matrixLinearDef_38.convex_measure_eq_lem_120 (1, 0)) / D.cur.k := by
      change norm_integral_eq_of_measurable_lem ((D.cur.k : ℝ≥0)⁻¹ • D.cur.D.matrixLinearDef_38.convex_measure_eq_lem_120 (1, 0)) = _
      rw [CoreArithmeticNs3666.convex_measure_eq_lem_6884, h_step_hyp_40180]; ring
    have e2 : dist (D.MatrixLinearNs2022.MatrixLinearNs298.toNNReal • x) 0 = D.MatrixLinearNs2022.MatrixLinearNs298 * norm_integral_eq_of_measurable_lem (w.primeDef_126 p x) := by
      change norm_integral_eq_of_measurable_lem (D.MatrixLinearNs2022.MatrixLinearNs298.toNNReal • x) = _
      rw [CoreArithmeticNs3666.convex_measure_eq_lem_6884, ha₀, hx0]
    rw [e1, e2] at h0
    exact h0.trans hd
  obtain ⟨h1, h2⟩ := artin_galois_le_lem_3262 hβ D.MatrixLinearNs2022.prop_fld_398 hT
  refine le_trans ?_ key
  exact artin_galois_le_of_abs_lem_10 t.2 h_measurable_hyp_14 h_le_hyp_14672 (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _) h_mem_hyp_2742 he1 h1 h2

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1138
