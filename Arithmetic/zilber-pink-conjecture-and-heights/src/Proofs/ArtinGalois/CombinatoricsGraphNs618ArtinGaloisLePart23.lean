module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisNs750
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableEqMeasurable
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart47
public import Proofs.ConvexMeasure.FieldIntegrableEq136
public import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureLt
public import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureEq
public import Proofs.CoreArithmetic.FieldMatrixDetLe
public import Proofs.CoreArithmetic.CoreArithmeticNs2318MetricConvexMeasureEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs822

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734] {N : ℕ} [NeZero N]
  {AlgebraicNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {C : Type} [Fintype C] [DecidableEq C]
  {p : CoreArithmeticNs226 L} (D : ArtinGaloisNs750 w sc g c σ₀ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers C p)

theorem artin_galois_le_lem_2750 {Or : ℝ}
    (hOr : ∀ q, 2 * IsArtinGaloisEqPred842 sc g ≤ q → (w.res p).CoreArithmeticNs28 D.cur.D.matrixLinearDef_38 OnePoint.infty q ≤ Or)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * D.sumDef_244 - D.o - Or / (D.cur.k * D.MatrixLinearNs2022.MatrixLinearNs298) ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 OnePoint.infty (t • D.CoreArithmeticNs2796 D.Y) D.polynomialRingsDef_44 := by
  classical
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_le_hyp_2972 : 1 ≤ g.β := (one_le_pow₀ val_fld_5822).trans D.exp_eventually_lem_18.1.2.2.2.1
  have h_measurable_hyp_14 : g.β ≤ D.MatrixLinearNs2022.MatrixLinearNs298 := D.MatrixLinearNs2022.prop_fld_398
  have h_le_hyp_13260 : 0 < D.MatrixLinearNs2022.MatrixLinearNs298 := by linarith
  have h_le_hyp_3136 : 1 ≤ D.lo := h_le_hyp_2972.trans D.convex_measure_le_lem_1784
  have h_le_hyp_15048 : 0 < D.lo := by linarith
  have h_exp_hyp_66 : D.lo ≤ g.β * sc.T ^ 2 := D.lo_le.trans D.sum_le_lem_802
  have h_le_hyp_12116 : 0 ≤ Or :=
    ((w.res p).mono_zmod_le_lem D.cur.D.matrixLinearDef_38 OnePoint.infty (2 * IsArtinGaloisEqPred842 sc g)).trans (hOr _ le_rfl)
  have hcard : (Fintype.card (convexMeasureDef_696 w.D (AlgebraicNumbers (.inr ()))) : ℝ) ≤ Real.exp (2 * sc.T) := by
    have hQ : (0 : ℝ) < AlgebraicNumbers (.inr ()) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hs := (D.MatrixLinearNs2022.prop_fld_1736 (.inr ())).2
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, ← Real.exp_log hQ, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by linarith)
  have hpr : card_abs_prod_le_lem (fun o => (fun x => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) x) (D.Y o) ≠ D.MatrixLinearNs2022.V (some (.inr D.MatrixLinearNs2022.j)) o) ≤
      (sc.T ^ 901)⁻¹ := by
    rw [CombinatoricsGraphNs104.convex_measure_eq_zero_lem_50 (fun o h => h rfl)]
    positivity
  obtain ⟨y, hy, hdy, h_eq_hyp_1620⟩ := D.cur.prop_fld_2176 D.lo h_le_hyp_3136 h_exp_hyp_66 (convexMeasureDef_696 w.D (AlgebraicNumbers (.inr ()))) hcard D.Y
    (D.MatrixLinearNs2022.prop_fld_380 _) (fun x => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) x) hpr ∅ (by simp) (by simp)
  rw [ConvexMeasureNs500.convex_measure_eq_lem_5456 D D.lo h_le_hyp_15048.le le_rfl] at h_eq_hyp_1620
  let g₀ : Matrix (Fin 2) (Fin 2) (𝓞 L) := !![0, 1; -1, 0]
  have hg₀ : g₀.det = 1 := by simp [g₀, Matrix.det_fin_two_of]
  have hgx : g₀.map p.1.ι = matrixDef_26 (OnePoint.infty : OnePoint (PrimeZmodPrimeStruct p.1.P)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [g₀, matrixDef_26]
  have constantH : toF (𝔽 := L) g₀ = matrixDef_26 (OnePoint.infty : OnePoint L) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [g₀, matrixDef_26]
  have hw : dist (D.lo.toNNReal • D.CoreArithmeticNs2796 D.Y) ((w.res p).primeDef_126 y) ≤ 3 := by
    have hF : D.CoreArithmeticNs2796 D.Y = (w.res p).primeDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.W D.Y) :=
      (convex_measure_eq_lem_3152 w.toConvexMeasureReductionNs p (D.MatrixLinearNs2022.prop_fld_380 (.inr ())).1).symm
    rw [hF, ← CoreArithmeticNs2216.convex_measure_eq_lem_6320]
    exact ((w.res p).core_arithmetic_le_of_prime_lem_46 _ _).trans (by rw [dist_comm]; exact hdy)
  have coreArithmeticDef_2740 := CoreArithmeticNs2216.core_arithmetic_le_of_matrix_det_lem_8 (Z := w.res p) D.cur.D.matrixLinearDef_38 D.cur.k D.MatrixLinearNs2022.MatrixLinearNs298.toNNReal hg₀ hgx hy hw
    (le_refl (2 * IsArtinGaloisEqPred842 sc g)) (hOr _ le_rfl)
  rw [constantH] at coreArithmeticDef_2740
  have h_eq_hyp_2362 : 6 * norm_integral_eq_of_measurable_lem ((w.res p).coreArithmeticDef_1930 D.cur.D.matrixLinearDef_38) ≤ 2 * D.cur.err := by
    rw [(w.res p).core_arithmetic_eq_lem_15766 D.cur.D.matrixLinearDef_38 (p := ((0 : L), (1 : L))) (by simp)]
    linarith [D.cur.card_abs_le_of_inj_lem]
  have hk : sc.T ^ 60 ≤ (D.cur.k : ℝ) := by rw [D.cur.hk]; exact Nat.le_ceil _
  have hK : 0 < (D.cur.k : ℝ) * D.MatrixLinearNs2022.MatrixLinearNs298 := by
    have : 0 < sc.T ^ 60 := by positivity
    exact mul_pos (by linarith) h_le_hyp_13260
  have h_sum_hyp_8 : 4 * D.cur.err ≤ D.o * ((D.cur.k : ℝ) * D.MatrixLinearNs2022.MatrixLinearNs298) := by
    have h_eq_hyp_5498 : (sc.T ^ 20)⁻¹ * sc.T ^ 60 = sc.T ^ 40 := by
      field_simp
    have h_ne_zero_hyp_1696 : 0 ≤ g.β := by linarith
    have h1 : 20 * g.β ^ 2 * sc.T ^ 40 ≤ D.o * ((D.cur.k : ℝ) * D.MatrixLinearNs2022.MatrixLinearNs298) := by
      calc 20 * g.β ^ 2 * sc.T ^ 40 = 20 * g.β * (sc.T ^ 20)⁻¹ * (sc.T ^ 60 * g.β) := by
            rw [← h_eq_hyp_5498]; ring
        _ ≤ 20 * g.β * (sc.T ^ 20)⁻¹ * ((D.cur.k : ℝ) * D.MatrixLinearNs2022.MatrixLinearNs298) := by
            have val_fld_2864 : 0 < sc.T := by linarith
            exact mul_le_mul_of_nonneg_left (mul_le_mul hk h_measurable_hyp_14 h_ne_zero_hyp_1696 (Nat.cast_nonneg _))
              (mul_nonneg (mul_nonneg (by norm_num) h_ne_zero_hyp_1696) (by positivity))
        _ = D.o * ((D.cur.k : ℝ) * D.MatrixLinearNs2022.MatrixLinearNs298) := by
            rw [ArtinGaloisNs750.o, zpow_neg, zpow_ofNat]
    have h2 : sc.T ^ 30 ≤ sc.T ^ 40 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
    have h3 := D.cur.core_arithmetic_le_lem_4212
    have h4 : 0 ≤ g.β ^ 2 := sq_nonneg _
    have h5 : g.β ^ 2 * sc.T ^ 30 ≤ g.β ^ 2 * sc.T ^ 40 := mul_le_mul_of_nonneg_left h2 h4
    have core_arithmetic_eq_lem_23628 : 0 ≤ g.β ^ 2 * sc.T ^ 40 := mul_nonneg h4 (by positivity)
    linarith
  have h_step_hyp_56588 : ((D.lo.toNNReal : ℝ≥0) : ℝ) = D.lo := Real.coe_toNNReal _ h_le_hyp_15048.le
  have h_eq_hyp_5570 : ((D.MatrixLinearNs2022.MatrixLinearNs298.toNNReal : ℝ≥0) : ℝ) = D.MatrixLinearNs2022.MatrixLinearNs298 := Real.coe_toNNReal _ h_le_hyp_13260.le
  have h_eq_hyp_1326 : D.lo * D.sumDef_244 - D.o - Or / (D.cur.k * D.MatrixLinearNs2022.MatrixLinearNs298) ≤
      ConvexMeasureNs1422.convex_measure_le_lem_46 OnePoint.infty (D.lo.toNNReal • D.CoreArithmeticNs2796 D.Y) D.polynomialRingsDef_44 := by
    refine le_trans ?_ coreArithmeticDef_2740
    rw [h_eq_hyp_5570, le_div_iff₀ hK, sub_mul, sub_mul, div_mul_cancel₀ _ hK.ne']
    have e : D.lo * D.sumDef_244 * ((D.cur.k : ℝ) * D.MatrixLinearNs2022.MatrixLinearNs298) = D.cur.k * (D.lo * D.MatrixLinearNs2022.MatrixLinearNs298 * D.sumDef_244) := by ring
    linarith
  set lo' : ℝ≥0 := D.lo.toNNReal with h_step_hyp_5558
  have h_lt_hyp_2062 : 0 < lo' := by rw [← NNReal.coe_pos, h_step_hyp_56588]; exact h_le_hyp_15048
  set s : ℝ≥0 := t / lo' with h_step_hyp_2560
  have hs1 : s ≤ 1 := by
    rw [h_step_hyp_2560, div_le_one h_lt_hyp_2062, ← NNReal.coe_le_coe, h_step_hyp_56588]; exact ht
  have hst : s * lo' = t := div_mul_cancel₀ _ h_lt_hyp_2062.ne'
  have hcc := ConvexMeasureNs2026.ConvexMeasureNs1422.matrix_linear_eq_lem_7412 D.polynomialRingsDef_44 OnePoint.infty 0 (lo' • D.CoreArithmeticNs2796 D.Y) (s : ℝ)
    ⟨s.2, by exact_mod_cast hs1⟩
  rw [CoreArithmeticNs3666.CoreArithmeticNs2318.core_arithmetic_eq_lem_25250 _ hs1, smul_smul, hst] at hcc
  beta_reduce at hcc
  rw [ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_eq_zero_lem_968] at hcc
  have hsr : (s : ℝ) * D.lo = t := by rw [← h_step_hyp_56588, ← NNReal.coe_mul, hst]
  have hs0 : (0 : ℝ) ≤ s := s.2
  have h_ne_zero_hyp_1010 : (s : ℝ) ≤ 1 := by exact_mod_cast hs1
  have hE : 0 ≤ D.o + Or / (D.cur.k * D.MatrixLinearNs2022.MatrixLinearNs298) := by
    have : 0 ≤ D.o := by
      simp only [ArtinGaloisNs750.o]; have := g.val_fld_5168; positivity
    have : 0 ≤ Or / (D.cur.k * D.MatrixLinearNs2022.MatrixLinearNs298) := div_nonneg h_le_hyp_12116 hK.le
    linarith
  have hm := mul_le_mul_of_nonneg_left h_eq_hyp_1326 hs0
  have e2 : (s : ℝ) * (D.lo * D.sumDef_244 - D.o - Or / (D.cur.k * D.MatrixLinearNs2022.MatrixLinearNs298)) =
      t * D.sumDef_244 - s * (D.o + Or / (D.cur.k * D.MatrixLinearNs2022.MatrixLinearNs298)) := by rw [← hsr]; ring
  rw [e2] at hm
  have matrix_linear_eq_lem_9940 : s * (D.o + Or / (D.cur.k * D.MatrixLinearNs2022.MatrixLinearNs298)) ≤ D.o + Or / (D.cur.k * D.MatrixLinearNs2022.MatrixLinearNs298) :=
    mul_le_of_le_one_left hE h_ne_zero_hyp_1010
  have matrix_linear_eq_lem_662 : (1 - (s : ℝ)) * 0 + s * ConvexMeasureNs1422.convex_measure_le_lem_46 OnePoint.infty (lo' • D.CoreArithmeticNs2796 D.Y) D.polynomialRingsDef_44 =
      s * ConvexMeasureNs1422.convex_measure_le_lem_46 OnePoint.infty (lo' • D.CoreArithmeticNs2796 D.Y) D.polynomialRingsDef_44 := by ring
  rw [matrix_linear_eq_lem_662] at hcc
  linarith

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs822
