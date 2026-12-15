module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisNs750
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart23
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart73
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart49
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart47
public import Proofs.CoreArithmetic.PolynomialRingsNs2332CoreArithmeticLePart4
public import Proofs.CoreArithmetic.FieldSumLe868
public import Proofs.MatrixLinear.FieldMatrixLinearLe
public import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureEq
public import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureLt
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart45

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem core_arithmetic_le_lem_2436 {T β a hi val_fld_6330 e H : ℝ} (hT : 100 ≤ T) (hβ : 0 < β) (ha : T ^ 60 * β ≤ a)
    (hhi : hi ≤ β * T ^ 2) (hθ : 0 ≤ val_fld_6330) (he0 : 0 ≤ e) (he : e ≤ β ^ 2 * T ^ 30) (hH : 3 * H ≤ e) :
    6 * e + (hi * a * (val_fld_6330 + √T * (4 * T ^ (-9 : ℤ))) + 3 * H) ≤ a * (β * T ^ 2) * (val_fld_6330 + T ^ (-8 : ℤ)) := by
  have val_fld_2864 : 0 < T := by linarith
  have val_fld_5822 : 1 ≤ T := by linarith
  have ha0 : 0 ≤ a := le_trans (by positivity) ha
  set X : ℝ := T ^ (-9 : ℤ) with h_step_hyp_53260
  have h_step_hyp_61424 : 0 < X := zpow_pos val_fld_2864 _
  have h_le_hyp_1786 : T ^ (-8 : ℤ) = T * X := by
    rw [h_step_hyp_53260, ← zpow_one_add₀ val_fld_2864.ne']; norm_num
  have h_le_hyp_470 : T ^ 9 * X = 1 := by
    rw [h_step_hyp_53260, ← zpow_natCast, ← zpow_add₀ val_fld_2864.ne']; norm_num
  have hs : 10 ≤ √T := by
    rw [show (10 : ℝ) = √100 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hT
  have h_sum_hyp_338 : 8 * √T ≤ T := by
    have := Real.mul_self_sqrt val_fld_2864.le
    nlinarith
  rw [h_le_hyp_1786]
  have h1 : hi * a * val_fld_6330 ≤ a * (β * T ^ 2) * val_fld_6330 := by
    have : hi * a ≤ (β * T ^ 2) * a := mul_le_mul_of_nonneg_right hhi ha0
    nlinarith [mul_le_mul_of_nonneg_right this hθ]
  have h2 : hi * a * (√T * (4 * X)) ≤ a * (β * T ^ 2) * (T * X) / 2 := by
    have hs0 : 0 ≤ √T := Real.sqrt_nonneg _
    have e1 : hi * a * (√T * (4 * X)) ≤ (β * T ^ 2) * a * (√T * (4 * X)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhi ha0) (by positivity)
    have e2 : (β * T ^ 2) * a * (√T * (4 * X)) ≤ a * (β * T ^ 2) * (T * X) / 2 := by
      have hb : 0 ≤ (β * T ^ 2) * a * X := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h_sum_hyp_338 hb]
    linarith
  have h3 : 7 * e ≤ a * (β * T ^ 2) * (T * X) / 2 := by
    have h_le_hyp_11254 : 14 ≤ T ^ 24 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 24)
    have linear_recurrence_eq_lem_486 : T ^ 60 * β * (β * T ^ 2) * (T * X) ≤ a * (β * T ^ 2) * (T * X) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (by positivity)) (by positivity)
    have linear_recurrence_eq_lem_500 : T ^ 60 * β * (β * T ^ 2) * (T * X) = β ^ 2 * T ^ 54 * (T ^ 9 * X) := by ring
    rw [linear_recurrence_eq_lem_500, h_le_hyp_470, mul_one] at linear_recurrence_eq_lem_486
    have linear_recurrence_eq_lem_320 : 14 * (β ^ 2 * T ^ 30) ≤ β ^ 2 * T ^ 54 := by
      have : β ^ 2 * T ^ 54 = (β ^ 2 * T ^ 30) * T ^ 24 := by ring
      rw [this]; nlinarith [show 0 ≤ β ^ 2 * T ^ 30 by positivity]
    linarith
  nlinarith [h1, h2, h3]

namespace ArtinGaloisNs750

variable {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734] {N : ℕ} [NeZero N]
  {AlgebraicNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {C : Type} [Fintype C] [DecidableEq C] {p : CoreArithmeticNs226 L}
  (D : ArtinGaloisNs750 w sc g c σ₀ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers C p)

def witt_subspace_eq_lem_2268 (val_fld_6330 : ℝ) : ℝ := D.cur.k * D.MatrixLinearNs2022.MatrixLinearNs298 * (g.β * sc.T ^ 2) * (val_fld_6330 + sc.T ^ (-8 : ℤ))

theorem artin_galois_le_lem_1566 (w₀ : C) (V₀ : towerBound → 𝓞 L) (h_step_hyp_53970 : Loc V₀)
    (hpr : card_abs_prod_le_lem (fun o => V₀ o ≠ D.MatrixLinearNs2022.V none o + D.ul w₀ * D.MatrixLinearNs2022.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.ArtinGaloisNs2986 sc D.MatrixLinearNs2022.a (fun α => α.elim V₀ fun γ => w.artinGaloisDef_1058 1 (D.MatrixLinearNs2022.U γ)) x) (val_fld_6330 : ℝ) (hθ₀ : 0 ≤ val_fld_6330)
    (hθ : tensorLiouvilleDef_126 (w.primeDef_126 p x) (D.CoreArithmeticNs2796 D.MatrixLinearNs2022.X) ≤ val_fld_6330) (q : ℕ) (hq : 2 * IsArtinGaloisEqPred842 sc g ≤ q) :
    (w.res p).CoreArithmeticNs28 D.cur.D.matrixLinearDef_38 OnePoint.infty q ≤ D.witt_subspace_eq_lem_2268 val_fld_6330 := by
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
  have h_step_hyp_25744 : Loc D.MatrixLinearNs2022.X := h_det_hyp_82.1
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
  have val_fld_2332 : D.MatrixLinearNs2022.D₁ ≤ D.MatrixLinearNs2022.polynomialRingsDef_1168 D.hi ∅ := by
    have hm : 0 ≤ D.hi * ∑ τ', IsPrimeSumIntegralNeZeroPred sc.n (D.MatrixLinearNs2022.b (some (.inr D.MatrixLinearNs2022.j), τ')) := by
      refine mul_nonneg h_lt_hyp_202 (Finset.sum_nonneg fun τ' _ => Finset.sum_nonneg fun m _ => ?_)
      exact MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ =>
        div_nonneg (NNReal.coe_nonneg _) (le_of_lt hμ)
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
    unfold ArtinGaloisNs2146.polynomialRingsDef_1168
    rw [heq]
    simp
    linarith
  have hg0 : (coreArithmeticDef_198 (0 : 𝓞 L)).det = 1 := by simp [coreArithmeticDef_198, Matrix.det_fin_two]
  have h_eq_hyp_8026 : (coreArithmeticDef_198 (0 : 𝓞 L)).map p.1.ι = matrixDef_26 (((0 : PrimeZmodPrimeStruct p.1.P)) : OnePoint (PrimeZmodPrimeStruct p.1.P)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [coreArithmeticDef_198, matrixDef_26]
  have hcon := (w.res p).matrix_linear_le_of_matrix_det_lem_52 D.cur.D.matrixLinearDef_38 hg0 h_eq_hyp_8026 hy hq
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
  have h_step_hyp_26934 : ((w.res p).coreArithmeticDef_1930 D.cur.D.matrixLinearDef_38).convex_measure_eq_lem_120 s = a • D.polynomialRingsDef_44.convex_measure_eq_lem_120 s := by
    rw [ArtinGaloisNs750.polynomialRingsDef_44, (w.res p).core_arithmetic_eq_lem_20716, ← h_step_hyp_7092, smul_inv_smul₀ ha0, (w.res p).core_arithmetic_lt_lem_360]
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
  set CoreArithmeticNs2796 : (w.A.res p.1.P).M.F := D.CoreArithmeticNs2796 D.MatrixLinearNs2022.X with h_step_hyp_11026
  have h_cont_hyp_184 : H D.MatrixLinearNs2022.X ≤ sc.T := by
    rw [h_det_hyp_82.H, w.card_le_lem_32, Nat.cast_pow]
    have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    rw [Real.log_pow]; linarith [D.MatrixLinearNs2022.val_fld_5894.2]
  have h_mem_hyp_3392 : norm_integral_eq_of_measurable_lem CoreArithmeticNs2796 ≤ √sc.T := by
    have h2 : norm_integral_eq_of_measurable_lem CoreArithmeticNs2796 ^ 2 = H D.MatrixLinearNs2022.X := convex_measure_eq_lem_5852 h_step_hyp_25744
    rw [← Real.sqrt_sq (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 CoreArithmeticNs2796)]
    exact Real.sqrt_le_sqrt (by rw [h2]; exact h_cont_hyp_184)
  have h_step_hyp_26672 : D.hi.toNNReal • CoreArithmeticNs2796 = (w.res p).primeDef_126 (D.hi.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.W D.MatrixLinearNs2022.X) := by
    rw [(w.res p).convex_measure_eq_lem_6320]
    have := convex_measure_eq_lem_3152 w.toConvexMeasureReductionNs p h_step_hyp_25744
    simp only [ConvexMeasureReductionNs.primeDef_126] at this
    rw [this]
  have hdy : dist ((w.res p).primeDef_126 y) (D.hi.toNNReal • CoreArithmeticNs2796) ≤ 3 := by
    rw [h_step_hyp_26672]; exact le_trans ((w.res p).core_arithmetic_le_of_prime_lem_46 _ _) h_step_hyp_37684
  set h_step_hyp_50782 := D.polynomialRingsDef_44.convex_measure_eq_lem_120 s with h_mem_hyp_2098
  have h_le_hyp_5648 : tensorLiouvilleDef_126 h_step_hyp_50782 CoreArithmeticNs2796 ≤ val_fld_6330 + √sc.T * D.artinGaloisDef_346 := by
    have e1 := CoreArithmeticNs3666.convex_measure_le_lem_66 CoreArithmeticNs2796 h_step_hyp_50782 (w.primeDef_126 p x)
    have e2 : norm_integral_eq_of_measurable_lem CoreArithmeticNs2796 * dist h_step_hyp_50782 (w.primeDef_126 p x) ≤ √sc.T * D.artinGaloisDef_346 :=
      mul_le_mul h_mem_hyp_3392 h_step_hyp_47996 dist_nonneg (Real.sqrt_nonneg _)
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_500 h_step_hyp_50782 CoreArithmeticNs2796]
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_500] at hθ
    linarith
  set hh := (w.res p).coreArithmeticDef_1930 D.cur.D.matrixLinearDef_38 with h_step_hyp_32114
  have hw : tensorLiouvilleDef_126 (hh.convex_measure_eq_lem_120 s) ((w.res p).primeDef_126 y) ≤
      D.hi * (a * (val_fld_6330 + √sc.T * D.artinGaloisDef_346)) + 3 * norm_integral_eq_of_measurable_lem hh := by
    have e1 := CoreArithmeticNs3666.convex_measure_le_lem_66 (hh.convex_measure_eq_lem_120 s) ((w.res p).primeDef_126 y) (D.hi.toNNReal • CoreArithmeticNs2796)
    have e2 : norm_integral_eq_of_measurable_lem (hh.convex_measure_eq_lem_120 s) * dist ((w.res p).primeDef_126 y) (D.hi.toNNReal • CoreArithmeticNs2796) ≤ norm_integral_eq_of_measurable_lem hh * 3 := by
      rw [ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_eq_lem_4080]; exact mul_le_mul_of_nonneg_left hdy (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _)
    have matrix_linear_eq_lem_9940 : tensorLiouvilleDef_126 (hh.convex_measure_eq_lem_120 s) (D.hi.toNNReal • CoreArithmeticNs2796) = D.hi * (a * tensorLiouvilleDef_126 h_step_hyp_50782 CoreArithmeticNs2796) := by
      rw [CoreArithmeticNs3666.convex_measure_eq_lem_5064, h_step_hyp_26934, CoreArithmeticNs3666.convex_measure_eq_lem_1146, Real.coe_toNNReal _ h_lt_hyp_202]
    have matrix_linear_eq_lem_662 : D.hi * (a * tensorLiouvilleDef_126 h_step_hyp_50782 CoreArithmeticNs2796) ≤ D.hi * (a * (val_fld_6330 + √sc.T * D.artinGaloisDef_346)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_le_hyp_5648 a.2) h_lt_hyp_202
    linarith
  have h0 : D.cur.D.matrixLinearDef_38.matrix_linear_le_lem_12 - 3 * D.cur.err ≤
      ConvexMeasureNs1422.convex_measure_le_lem_46 ((0 : PrimeZmodPrimeStruct p.1.P) : OnePoint (PrimeZmodPrimeStruct p.1.P)) ((1 : ℝ≥0) • (w.res p).primeDef_126 y) hh +
        (w.res p).CoreArithmeticNs28 D.cur.D.matrixLinearDef_38 ((0 : PrimeZmodPrimeStruct p.1.P) : OnePoint (PrimeZmodPrimeStruct p.1.P)) q := by
    rw [one_smul]
    have matrix_linear_eq_lem_5466 := D.cur.matrix_linear_le_lem_882
    have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ D.cur.k := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left val_fld_2332 core_arithmetic_exists_lem_758
    linarith
  have coeff_ne_zero_of_val_lem : ((0 : PrimeZmodPrimeStruct p.1.P) : OnePoint (PrimeZmodPrimeStruct p.1.P)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
  have matrix_linear_eq_lem_5466 : hh.matrix_linear_le_lem_12 + ((w.res p).CoreArithmeticNs28 D.cur.D.matrixLinearDef_38 ((0 : PrimeZmodPrimeStruct p.1.P) : OnePoint (PrimeZmodPrimeStruct p.1.P)) q +
      (w.res p).CoreArithmeticNs28 D.cur.D.matrixLinearDef_38 OnePoint.infty q) ≤ D.cur.D.matrixLinearDef_38.matrix_linear_le_lem_12 + 3 * D.cur.err := by
    have hb := (w.res p).sum_le_lem_868 D.cur.D.matrixLinearDef_38 {((0 : PrimeZmodPrimeStruct p.1.P) : OnePoint (PrimeZmodPrimeStruct p.1.P)), OnePoint.infty} q
    rw [Finset.sum_pair coeff_ne_zero_of_val_lem] at hb
    linarith [D.cur.convex_measure_le_lem_1566]
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  have h_eq_hyp_1326 := AnalyticZeroFree.Field.PolynomialRingsNs2332.core_arithmetic_le_lem_492 (K := PrimeZmodPrimeStruct p.1.P) (p.1.P : ℕ) s 1 (hb := hh) ((w.res p).core_arithmetic_le_lem_2444 _).1
    h0 hw matrix_linear_eq_lem_5466 le_rfl
  have hH : 3 * norm_integral_eq_of_measurable_lem hh ≤ D.cur.err := by
    rw [h_step_hyp_32114, (w.res p).core_arithmetic_eq_lem_15766 D.cur.D.matrixLinearDef_38 (p := ((0 : L), (1 : L))) (by simp)]
    exact D.cur.card_abs_le_of_inj_lem
  have hfin := core_arithmetic_le_lem_2436 hT h_ne_zero_hyp_1696 (a := D.cur.k * D.MatrixLinearNs2022.MatrixLinearNs298) (mul_le_mul hk h_measurable_hyp_14 h_ne_zero_hyp_1696.le (Nat.cast_nonneg _))
    D.sum_le_lem_802 hθ₀ D.cur.convex_measure_le_lem_1566 D.cur.core_arithmetic_le_lem_4212 hH
  rw [h_mem_hyp_1580] at h_eq_hyp_1326
  simp only [ArtinGaloisNs750.artinGaloisDef_346, NNReal.coe_one, one_mul] at h_eq_hyp_1326
  unfold ArtinGaloisNs750.witt_subspace_eq_lem_2268
  linarith [h_eq_hyp_1326, hfin]

theorem artin_galois_le_lem_2694 {witt_subspace_eq_lem_2268 : ℝ}
    (hOr : ∀ q, 2 * IsArtinGaloisEqPred842 sc g ≤ q → (w.res p).CoreArithmeticNs28 D.cur.D.matrixLinearDef_38 OnePoint.infty q ≤ witt_subspace_eq_lem_2268)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * D.sumDef_244 - D.o - witt_subspace_eq_lem_2268 / (D.cur.k * D.MatrixLinearNs2022.MatrixLinearNs298) ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 OnePoint.infty (t • D.CoreArithmeticNs2796 D.Y) D.polynomialRingsDef_44 :=
  AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs822.artin_galois_le_lem_2750 D hOr t ht

theorem artin_galois_le_lem_3070 {witt_subspace_eq_lem_2268 : ℝ}
    (hOr : ∀ q, 2 * IsArtinGaloisEqPred842 sc g ≤ q → (w.res p).CoreArithmeticNs28 D.cur.D.matrixLinearDef_38 OnePoint.infty q ≤ witt_subspace_eq_lem_2268) (x : w.W.M.F)
    (hx : w.ArtinGaloisNs2986 sc (D.MatrixLinearNs2022.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.MatrixLinearNs2022.τ) (some (.inr ()), D.MatrixLinearNs2022.τ))
      D.MatrixLinearNs2022.V x) :
    dist (D.polynomialRingsDef_44.convex_measure_eq_lem_120 OnePoint.infty) (w.primeDef_126 p x) ≤ D.artinGaloisDef_346 + √(2 * witt_subspace_eq_lem_2268 / D.cur.k) / D.MatrixLinearNs2022.MatrixLinearNs298 :=
  AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs734.artin_galois_le_lem_2748 D hOr x hx

theorem artin_galois_prop_lem_542 {witt_subspace_eq_lem_2268 : ℝ}
    (hOr : ∀ q, 2 * IsArtinGaloisEqPred842 sc g ≤ q → (w.res p).CoreArithmeticNs28 D.cur.D.matrixLinearDef_38 OnePoint.infty q ≤ witt_subspace_eq_lem_2268) (x : w.W.M.F)
    (hx : w.ArtinGaloisNs2986 sc (D.MatrixLinearNs2022.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.MatrixLinearNs2022.τ) (some (.inr ()), D.MatrixLinearNs2022.τ))
      D.MatrixLinearNs2022.V x)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.MatrixLinearNs2022.MatrixLinearNs298) :
    t * norm_integral_eq_of_measurable_lem (w.primeDef_126 p x) ^ 2 - t * (norm_integral_eq_of_measurable_lem (w.primeDef_126 p x) + 1) * sc.T ^ (-8 : ℤ) - t * witt_subspace_eq_lem_2268 / (D.cur.k * D.MatrixLinearNs2022.MatrixLinearNs298 ^ 2) ≤
      ConvexMeasureNs1422.convex_measure_le_lem_46 OnePoint.infty (t • w.primeDef_126 p x) D.polynomialRingsDef_44 :=
  AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1138.artin_galois_prop_lem_2528 D hOr x hx t ht

end ArtinGaloisNs750

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
