module
public import Proofs.ArtinGalois.ArtinGaloisNs66ArtinGaloisNs750
public import Proofs.ArtinGalois.ArtinGaloisNs66ArtinGaloisLePart2
public import Proofs.ArtinGalois.ConvexMeasureIncNsArtinGaloisEq
public import Proofs.CoreArithmetic.PolynomialRingsNs2332CoreArithmeticLePart4
public import Proofs.CoreArithmetic.ArtinGaloisNs66CoreArithmeticLe
public import Proofs.CoreArithmetic.FieldSumLe868
public import Proofs.MatrixLinear.FieldMatrixLinearLe
public import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureEq
public import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureLt
public import Proofs.ArtinGalois.QuantitativeArtinGaloisEqPart10
public import Proofs.CoreArithmetic.CoreArithmeticNs424CoreArithmeticLe
public import Proofs.ArtinGalois.ArtinGaloisNs822ArtinGaloisLe
public import Proofs.ArtinGalois.ArtinGaloisNs734ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs1138ArtinGaloisLe

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ArtinDedekindLSeries.ArtinGaloisNs66
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs750

variable {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734] {N : ℕ} [NeZero N]
  {AlgebraicNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : ArtinGaloisStruct10 w.toExt} {p : CoreArithmeticNs226 L}
  {S : ConvexMeasureIncNs w.toConvexMeasureReductionNs cp p} (D : ArtinGaloisNs750 w sc g c σ₀ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers C S)


def witt_subspace_eq_lem_2268 (val_fld_6330 : ℝ) : ℝ := D.cur.k * D.MatrixLinearNs2022.MatrixLinearNs298 * (D.hi * val_fld_6330 + g.β * sc.T ^ 2 * sc.T ^ (-8 : ℤ))

theorem artin_galois_le_lem_1566 (w₀ : C) (V₀ : towerBound → 𝓞 L) (h_step_hyp_53970 : Loc V₀)
    (hpr : card_abs_prod_le_lem (fun o => V₀ o ≠ D.MatrixLinearNs2022.V none o + D.ul w₀ * D.MatrixLinearNs2022.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.ArtinGaloisNs2986 sc D.MatrixLinearNs2022.a (fun α => α.elim V₀ fun γ => w.artinGaloisDef_1058 1 (D.MatrixLinearNs2022.U γ)) x) (val_fld_6330 : ℝ) (hθ₀ : 0 ≤ val_fld_6330)
    (hθ : tensorLiouvilleDef_126 (S.zmodZmodDef x) (D.CoreArithmeticNs2796 D.MatrixLinearNs2022.X) ≤ D.sumDef_106 + val_fld_6330) (q : ℕ) (hq : 2 * IsArtinGaloisEqPred842 sc g ≤ q) :
    S.res.CoreArithmeticNs28 D.cur.D.matrixLinearDef_38 OnePoint.infty q ≤ D.witt_subspace_eq_lem_2268 val_fld_6330 := by
  classical
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_ne_zero_hyp_1696 : 0 < g.β := g.val_fld_5168
  have h_measurable_hyp_14 : g.β ≤ D.MatrixLinearNs2022.MatrixLinearNs298 := D.MatrixLinearNs2022.prop_fld_398
  have h_le_hyp_13260 : 0 < D.MatrixLinearNs2022.MatrixLinearNs298 := lt_of_lt_of_le h_ne_zero_hyp_1696 h_measurable_hyp_14
  have hk : sc.T ^ 60 ≤ (D.cur.k : ℝ) := by rw [D.cur.hk]; exact Nat.le_ceil _
  have h_le_hyp_2972 : 1 ≤ g.β := le_trans (one_le_pow₀ (by linarith)) D.exp_eventually_lem_18.1.2.2.2.1
  have h_sum_le_hyp_10 : 1 ≤ D.hi := le_trans h_le_hyp_2972 (le_trans D.convex_measure_le_lem_1784 D.lo_le)
  have h_lt_hyp_202 : 0 ≤ D.hi := by linarith
  obtain ⟨h_det_hyp_82, -, -⟩ := convex_measure_iff_lem_102.1 D.MatrixLinearNs2022.deriv_norm_eventually_lem
  have hoff : ∀ v, D.MatrixLinearNs2022.τ • (0 : 𝓞 L) ≠ ((D.cur.cN v : ℤ) : 𝓞 L) := by
    intro v h
    rw [_root_.smul_zero] at h
    have h1 : D.cur.cN v = 0 := by exact_mod_cast h.symm
    have := (D.cur.prop_fld_1922 v).2
    omega
  have h_step_hyp_7268 : Real.log (1 + NumberField.house ((0 : 𝓞 L) : L)) ≤ sc.T ^ 2 := by
    simp [NumberField.house]; positivity
  have hcard : (Fintype.card (convexMeasureDef_696 w.D N) : ℝ) ≤ Real.exp (2 * sc.T) := by
    rw [w.card_le_lem_32, Nat.cast_pow]
    have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    rw [← Real.exp_log (pow_pos hN _), Real.log_pow]
    exact Real.exp_le_exp.2 (by linarith [D.MatrixLinearNs2022.val_fld_5894.2])
  have h_step_hyp_38574 : card_abs_prod_le_lem (fun o => (fun v => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) v) (D.MatrixLinearNs2022.X o) ≠
      D.MatrixLinearNs2022.V none o + (0 : 𝓞 L) * D.MatrixLinearNs2022.V (some (.inr D.MatrixLinearNs2022.j)) o) ≤ (sc.T ^ 901)⁻¹ := by
    have : (fun o => (fun v => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) v) (D.MatrixLinearNs2022.X o) ≠
        D.MatrixLinearNs2022.V none o + (0 : 𝓞 L) * D.MatrixLinearNs2022.V (some (.inr D.MatrixLinearNs2022.j)) o) = fun _ => False := by
      funext o; simp [ArtinGaloisNs2146.V]
    rw [this, PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72.abs_eq_zero_lem_78 (fun _ h => h)]
    positivity
  obtain ⟨y, hy, h_step_hyp_37684, hyc⟩ := D.cur.prop_fld_1622 0 hoff h_step_hyp_7268 D.hi h_sum_le_hyp_10 D.sum_le_lem_802 (convexMeasureDef_696 w.D N) hcard D.MatrixLinearNs2022.X h_det_hyp_82
    (fun v => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) v) h_step_hyp_38574 ∅ (by simp) (by simp)
  have val_fld_1074 : D.MatrixLinearNs2022.polynomialRingsDef_1168 D.hi ∅ = D.hi * D.MatrixLinearNs2022.MatrixLinearNs298 * D.sumDef_106 + D.MatrixLinearNs2022.D₁ := by
    have heq : (∑ m ∈ Finset.range sc.n, ∫ μ in Set.Ioi (0 : ℝ),
        ((D.MatrixLinearNs2022.b (none, D.MatrixLinearNs2022.τ) m μ : ℝ) - D.MatrixLinearNs2022.b (some (.inr D.MatrixLinearNs2022.j), D.MatrixLinearNs2022.τ) m μ) * min D.hi μ / μ) =
        D.MatrixLinearNs2022.D₁ := by
      unfold ArtinGaloisNs2146.D₁ sumIntegralDef_2
      refine Finset.sum_congr rfl fun m _ => ?_
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
      have hμ0 : (0 : ℝ) < μ := hμ
      by_cases hd : (D.MatrixLinearNs2022.a (none, D.MatrixLinearNs2022.τ) m μ : ℝ) - D.MatrixLinearNs2022.a (some (.inr D.MatrixLinearNs2022.j), D.MatrixLinearNs2022.τ) m μ = 0
      · have : (D.MatrixLinearNs2022.b (none, D.MatrixLinearNs2022.τ) m μ : ℝ) - D.MatrixLinearNs2022.b (some (.inr D.MatrixLinearNs2022.j), D.MatrixLinearNs2022.τ) m μ = 0 := by
          simp only [ArtinGaloisNs2146.b, NNReal.coe_mul]; rw [← mul_sub, hd, mul_zero]
        simp [this]
      · have hw := (D.coreArithmeticDef_804 m μ hd).2
        rw [min_eq_right hw, mul_div_assoc, div_self hμ0.ne', mul_one]
    have h_sum_hyp_258 : ∑ τ', IsPrimeSumIntegralNeZeroPred sc.n (D.MatrixLinearNs2022.b (some (.inr D.MatrixLinearNs2022.j), τ')) = D.MatrixLinearNs2022.MatrixLinearNs298 * D.sumDef_106 := by
      unfold ArtinGaloisNs750.sumDef_106
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun τ' _ => ConvexMeasureNs500.convex_measure_eq_lem_386 sc.n h_le_hyp_13260.le _
    unfold ArtinGaloisNs2146.polynomialRingsDef_1168
    rw [heq, h_sum_hyp_258, Finset.sum_empty, mul_zero, add_zero]
    ring
  have hg0 : (coreArithmeticDef_198 (0 : 𝓞 L)).det = 1 := by simp [coreArithmeticDef_198, Matrix.det_fin_two]
  have h_eq_hyp_8026 : (coreArithmeticDef_198 (0 : 𝓞 L)).map p.1.ι = matrixDef_26 (((0 : PrimeZmodPrimeStruct p.1.P)) : OnePoint (PrimeZmodPrimeStruct p.1.P)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [coreArithmeticDef_198, matrixDef_26]
  have hcon := S.res.matrix_linear_le_of_matrix_det_lem_52 D.cur.D.matrixLinearDef_38 hg0 h_eq_hyp_8026 hy hq
  rw [_root_.smul_zero] at hyc
  set a : ℝ≥0 := (D.cur.k : ℝ≥0) * D.MatrixLinearNs2022.MatrixLinearNs298.toNNReal with h_step_hyp_7092
  have ha0 : a ≠ 0 := by
    rw [h_step_hyp_7092]; refine mul_ne_zero ?_ ?_
    · have : (0 : ℝ) < D.cur.k := lt_of_lt_of_le (by positivity) hk
      exact_mod_cast this.ne'
    · exact (Real.toNNReal_pos.2 h_le_hyp_13260).ne'
  have h_mem_hyp_1580 : (a : ℝ) = D.cur.k * D.MatrixLinearNs2022.MatrixLinearNs298 := by
    rw [h_step_hyp_7092, NNReal.coe_mul, Real.coe_toNNReal _ h_le_hyp_13260.le]; simp
  set s : OnePoint (PrimeZmodPrimeStruct p.1.P) := D.IsConvexMeasureExistsPred2 w₀ with h_step_hyp_21154
  have h_step_hyp_26934 : (S.res.coreArithmeticDef_1930 D.cur.D.matrixLinearDef_38).convex_measure_eq_lem_120 s = a • D.polynomialRingsDef_44.convex_measure_eq_lem_120 s := by
    rw [ArtinGaloisNs750.polynomialRingsDef_44, S.res.core_arithmetic_eq_lem_20716, ← h_step_hyp_7092, smul_inv_smul₀ ha0, S.res.core_arithmetic_lt_lem_360]
  have h_step_hyp_47996 := D.artin_galois_prop_of_log_lem_6 (D.ul w₀) (D.off w₀) ?hh w₀ rfl V₀ h_step_hyp_53970 hpr x hx
  case hh =>
    have h1 := D.inf_place_exp_le_lem_6 w₀
    have h0 : 0 ≤ NumberField.house ((D.ul w₀ : 𝓞 L) : L) := NumberField.house_nonneg _
    have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
    have hle : 1 + NumberField.house ((D.ul w₀ : 𝓞 L) : L) ≤ sc.T ^ 63 := by
      have : sc.T ^ 62 * 2 ≤ sc.T ^ 63 := by
        rw [pow_succ]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h_le_hyp_9790 : 1 ≤ sc.T ^ 62 := one_le_pow₀ val_fld_5822
      linarith
    calc Real.log (1 + NumberField.house ((D.ul w₀ : 𝓞 L) : L)) ≤ Real.log (sc.T ^ 63) :=
          Real.log_le_log (by linarith) hle
      _ = 63 * Real.log sc.T := by rw [Real.log_pow]; norm_num
      _ ≤ 63 * (sc.T - 1) := by linarith [Real.log_le_sub_one_of_pos val_fld_2864]
      _ ≤ sc.T ^ 2 := by nlinarith
  set CoreArithmeticNs2796 : S.R.F := D.CoreArithmeticNs2796 D.MatrixLinearNs2022.X with h_step_hyp_11026
  have h_cont_hyp_184 : H D.MatrixLinearNs2022.X ≤ sc.T := by
    rw [h_det_hyp_82.H, w.card_le_lem_32, Nat.cast_pow]
    have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    rw [Real.log_pow]; linarith [D.MatrixLinearNs2022.val_fld_5894.2]
  have h_mem_hyp_3392 : norm_integral_eq_of_measurable_lem CoreArithmeticNs2796 ≤ √sc.T := by
    have h2 : norm_integral_eq_of_measurable_lem CoreArithmeticNs2796 ^ 2 = H D.MatrixLinearNs2022.X := by
      rw [← CoreArithmeticNs3666.convex_measure_eq_zero_lem_266]; exact S.artin_galois_eq_lem_7336 h_det_hyp_82 fun _ _ h => h
    rw [← Real.sqrt_sq (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 CoreArithmeticNs2796)]
    exact Real.sqrt_le_sqrt (by rw [h2]; exact h_cont_hyp_184)
  have h_step_hyp_26672 : D.hi.toNNReal • CoreArithmeticNs2796 = S.zmodZmodDef (D.hi.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.W D.MatrixLinearNs2022.X) :=
    (S.res.convex_measure_eq_lem_6320 _ _).symm
  have hdy : dist (S.zmodZmodDef y) (D.hi.toNNReal • CoreArithmeticNs2796) ≤ 3 := by
    rw [h_step_hyp_26672]; exact le_trans (S.res.core_arithmetic_le_of_prime_lem_46 _ _) h_step_hyp_37684
  set h_step_hyp_50782 := D.polynomialRingsDef_44.convex_measure_eq_lem_120 s with h_mem_hyp_2098
  have h_le_hyp_5648 : tensorLiouvilleDef_126 h_step_hyp_50782 CoreArithmeticNs2796 ≤ D.sumDef_106 + val_fld_6330 + √sc.T * D.artinGaloisDef_346 := by
    have e1 := CoreArithmeticNs3666.convex_measure_le_lem_66 CoreArithmeticNs2796 h_step_hyp_50782 (S.zmodZmodDef x)
    have e2 : norm_integral_eq_of_measurable_lem CoreArithmeticNs2796 * dist h_step_hyp_50782 (S.zmodZmodDef x) ≤ √sc.T * D.artinGaloisDef_346 :=
      mul_le_mul h_mem_hyp_3392 h_step_hyp_47996 dist_nonneg (Real.sqrt_nonneg _)
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_500 h_step_hyp_50782 CoreArithmeticNs2796]
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_500] at hθ
    linarith
  set hh := S.res.coreArithmeticDef_1930 D.cur.D.matrixLinearDef_38 with h_step_hyp_32114
  have hw : tensorLiouvilleDef_126 (hh.convex_measure_eq_lem_120 s) (S.zmodZmodDef y) ≤
      D.hi * (a * D.sumDef_106) + (D.hi * (a * (val_fld_6330 + √sc.T * D.artinGaloisDef_346)) + 3 * norm_integral_eq_of_measurable_lem hh) := by
    have e1 := CoreArithmeticNs3666.convex_measure_le_lem_66 (hh.convex_measure_eq_lem_120 s) (S.zmodZmodDef y) (D.hi.toNNReal • CoreArithmeticNs2796)
    have e2 : norm_integral_eq_of_measurable_lem (hh.convex_measure_eq_lem_120 s) * dist (S.zmodZmodDef y) (D.hi.toNNReal • CoreArithmeticNs2796) ≤ norm_integral_eq_of_measurable_lem hh * 3 := by
      rw [ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_eq_lem_4080]; exact mul_le_mul_of_nonneg_left hdy (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _)
    have matrix_linear_eq_lem_9940 : tensorLiouvilleDef_126 (hh.convex_measure_eq_lem_120 s) (D.hi.toNNReal • CoreArithmeticNs2796) = D.hi * (a * tensorLiouvilleDef_126 h_step_hyp_50782 CoreArithmeticNs2796) := by
      rw [CoreArithmeticNs3666.convex_measure_eq_lem_5064, h_step_hyp_26934, CoreArithmeticNs3666.convex_measure_eq_lem_1146, Real.coe_toNNReal _ h_lt_hyp_202]
    have matrix_linear_eq_lem_662 : D.hi * (a * tensorLiouvilleDef_126 h_step_hyp_50782 CoreArithmeticNs2796) ≤ D.hi * (a * (D.sumDef_106 + val_fld_6330 + √sc.T * D.artinGaloisDef_346)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_le_hyp_5648 a.2) h_lt_hyp_202
    linarith
  have h0 : D.cur.D.matrixLinearDef_38.matrix_linear_le_lem_12 + ((1 : ℝ≥0) : ℝ) * (D.hi * (a * D.sumDef_106)) - 3 * D.cur.err ≤
      ConvexMeasureNs1422.convex_measure_le_lem_46 ((0 : PrimeZmodPrimeStruct p.1.P) : OnePoint (PrimeZmodPrimeStruct p.1.P)) ((1 : ℝ≥0) • S.zmodZmodDef y) hh +
        S.res.CoreArithmeticNs28 D.cur.D.matrixLinearDef_38 ((0 : PrimeZmodPrimeStruct p.1.P) : OnePoint (PrimeZmodPrimeStruct p.1.P)) q := by
    rw [one_smul, NNReal.coe_one, one_mul]
    have matrix_linear_eq_lem_5466 := D.cur.matrix_linear_le_lem_882
    have hG : (D.cur.k : ℝ) * D.MatrixLinearNs2022.polynomialRingsDef_1168 D.hi ∅ = D.hi * (a * D.sumDef_106) + D.cur.k * D.MatrixLinearNs2022.D₁ := by
      rw [val_fld_1074, h_mem_hyp_1580]; ring
    linarith
  have coeff_ne_zero_of_val_lem : ((0 : PrimeZmodPrimeStruct p.1.P) : OnePoint (PrimeZmodPrimeStruct p.1.P)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
  have matrix_linear_eq_lem_5466 : hh.matrix_linear_le_lem_12 + (S.res.CoreArithmeticNs28 D.cur.D.matrixLinearDef_38 ((0 : PrimeZmodPrimeStruct p.1.P) : OnePoint (PrimeZmodPrimeStruct p.1.P)) q +
      S.res.CoreArithmeticNs28 D.cur.D.matrixLinearDef_38 OnePoint.infty q) ≤ D.cur.D.matrixLinearDef_38.matrix_linear_le_lem_12 + 3 * D.cur.err := by
    have hb := S.res.sum_le_lem_868 D.cur.D.matrixLinearDef_38 {((0 : PrimeZmodPrimeStruct p.1.P) : OnePoint (PrimeZmodPrimeStruct p.1.P)), OnePoint.infty} q
    rw [Finset.sum_pair coeff_ne_zero_of_val_lem] at hb
    linarith [D.cur.convex_measure_le_lem_1566]
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  have h_eq_hyp_1326 := ArtinDedekindLSeries.ArtinGaloisNs66.core_arithmetic_le_lem_1686 (K := PrimeZmodPrimeStruct p.1.P) (p.1.P : ℕ) s 1 (hb := hh) (S.res.core_arithmetic_le_lem_2444 _).1
    h0 hw matrix_linear_eq_lem_5466 le_rfl
  have hH : 3 * norm_integral_eq_of_measurable_lem hh ≤ D.cur.err := by
    rw [h_step_hyp_32114, S.res.core_arithmetic_eq_lem_15766 D.cur.D.matrixLinearDef_38 (p := ((0 : L), (1 : L))) (by simp)]
    exact D.cur.card_abs_le_of_inj_lem
  have hfin := CoreArithmeticNs424.core_arithmetic_le_lem_2436 hT h_ne_zero_hyp_1696 (a := D.cur.k * D.MatrixLinearNs2022.MatrixLinearNs298)
    (mul_le_mul hk h_measurable_hyp_14 h_ne_zero_hyp_1696.le (Nat.cast_nonneg _)) D.sum_le_lem_802 (le_refl (0 : ℝ)) D.cur.convex_measure_le_lem_1566 D.cur.core_arithmetic_le_lem_4212 hH
  rw [h_mem_hyp_1580] at h_eq_hyp_1326
  simp only [ArtinGaloisNs750.artinGaloisDef_346, NNReal.coe_one, one_mul] at h_eq_hyp_1326
  unfold ArtinGaloisNs750.witt_subspace_eq_lem_2268
  linarith [h_eq_hyp_1326, hfin]

theorem artin_galois_le_lem_2694 {Or : ℝ}
    (hOr : ∀ q, 2 * IsArtinGaloisEqPred842 sc g ≤ q → S.res.CoreArithmeticNs28 D.cur.D.matrixLinearDef_38 OnePoint.infty q ≤ Or)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * D.sumDef_244 - D.o - Or / (D.cur.k * D.MatrixLinearNs2022.MatrixLinearNs298) ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 OnePoint.infty (t • D.CoreArithmeticNs2796 D.Y) D.polynomialRingsDef_44 :=
  ArtinGaloisNs822.artin_galois_le_lem_2750 D hOr t ht

theorem artin_galois_le_lem_3070 {Or : ℝ}
    (hOr : ∀ q, 2 * IsArtinGaloisEqPred842 sc g ≤ q → S.res.CoreArithmeticNs28 D.cur.D.matrixLinearDef_38 OnePoint.infty q ≤ Or) (x : w.W.M.F)
    (hx : w.ArtinGaloisNs2986 sc (D.MatrixLinearNs2022.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.MatrixLinearNs2022.τ) (some (.inr ()), D.MatrixLinearNs2022.τ))
      D.MatrixLinearNs2022.V x) :
    dist (D.polynomialRingsDef_44.convex_measure_eq_lem_120 OnePoint.infty) (S.zmodZmodDef x) ≤ D.artinGaloisDef_346 + √(2 * Or / D.cur.k) / D.MatrixLinearNs2022.MatrixLinearNs298 :=
  ArtinGaloisNs734.artin_galois_le_lem_2748 D hOr x hx

theorem artin_galois_prop_lem_542 {Or : ℝ}
    (hOr : ∀ q, 2 * IsArtinGaloisEqPred842 sc g ≤ q → S.res.CoreArithmeticNs28 D.cur.D.matrixLinearDef_38 OnePoint.infty q ≤ Or) (x : w.W.M.F)
    (hx : w.ArtinGaloisNs2986 sc (D.MatrixLinearNs2022.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.MatrixLinearNs2022.τ) (some (.inr ()), D.MatrixLinearNs2022.τ))
      D.MatrixLinearNs2022.V x)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.MatrixLinearNs2022.MatrixLinearNs298) :
    t * norm_integral_eq_of_measurable_lem (S.zmodZmodDef x) ^ 2 - t * (norm_integral_eq_of_measurable_lem (S.zmodZmodDef x) + 1) * sc.T ^ (-8 : ℤ) - t * Or / (D.cur.k * D.MatrixLinearNs2022.MatrixLinearNs298 ^ 2) ≤
      ConvexMeasureNs1422.convex_measure_le_lem_46 OnePoint.infty (t • S.zmodZmodDef x) D.polynomialRingsDef_44 :=
  ArtinGaloisNs1138.artin_galois_prop_lem_2528 D hOr x hx t ht


end ArtinGaloisNs750

end ArtinDedekindLSeries.ArtinGaloisNs66
