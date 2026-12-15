module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Data2
public import Proofs.CoreArithmetic.FieldMatrixDetLe
public import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureLt
public import Proofs.CoreArithmetic.FieldCoreArithmeticEqPart12
public import Proofs.CoreArithmetic.FieldCoreArithmetic198
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart47
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs650

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem abs_le_lem_1692 {A : towerBound → Prop} (h : ∀ o, ¬ A o) {r : ℝ} (hr : 0 ≤ r) : card_abs_prod_le_lem A ≤ r := by
  have hA : {o | A o} = ∅ := by ext o; simp [h o]
  simp [card_abs_prod_le_lem, hA, hr]

theorem exp_card_le_of_log_lem_8 {D' : Type} [Fintype D'] [DecidableEq D'] {q : ℕ} [NeZero q] {T : ℝ} (hT : 0 ≤ T)
    (h : (Fintype.card D' : ℝ) * Real.log q ≤ T) : (Fintype.card (convexMeasureDef_696 D' q) : ℝ) ≤ Real.exp (2 * T) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  rw [Fintype.card_fun, ZMod.card]
  push_cast
  rw [← Real.exp_log (pow_pos hq _), Real.log_pow]
  exact Real.exp_le_exp.2 (by linarith)

theorem artin_galois_le_lem_2400 {K A e β T G D1 dg norm_sum_eq_lem_28 ci X M : ℝ} (hβ : 0 < β) (hT : 1 ≤ T) (hK : T ^ 60 ≤ K) (hA : β ≤ A)
    (he : e ≤ β ^ 2 * T ^ 30) (h_eq_hyp_1620 : K * G - 2 * e ≤ ci) (matrix_linear_eq_lem_5466 : dg ≤ K * D1 + e) (hnr : 3 * norm_sum_eq_lem_28 ≤ e)
    (hG : A * M + D1 ≤ G) (hc : (ci - dg - 6 * norm_sum_eq_lem_28) / (K * A) ≤ X) : M - 20 * β * T ^ (-20 : ℤ) ≤ X := by
  have h_ne_zero_hyp_1368 : 0 < A := lt_of_lt_of_le hβ hA
  have h_step_hyp_61836 : 0 < T ^ 60 := by positivity
  have hK0 : 0 < K := lt_of_lt_of_le h_step_hyp_61836 hK
  have hKA : 0 < K * A := mul_pos hK0 h_ne_zero_hyp_1368
  have hnum : K * A * M - 5 * e ≤ ci - dg - 6 * norm_sum_eq_lem_28 := by
    nlinarith [mul_le_mul_of_nonneg_left hG hK0.le]
  have h1 : T ^ (-20 : ℤ) * T ^ 60 = T ^ 40 := by
    rw [← zpow_natCast T 60, ← zpow_add₀ (ne_of_gt (by linarith)), show (-20 : ℤ) + ((60 : ℕ) : ℤ) = ((40 : ℕ) : ℤ) by norm_num,
      zpow_natCast]
  have h2 : T ^ 30 ≤ T ^ 40 := pow_le_pow_right₀ hT (by norm_num)
  have hTm : 0 ≤ T ^ (-20 : ℤ) := zpow_nonneg (by linarith) _
  have h_eq_hyp_6070 : 5 * e ≤ 20 * β * T ^ (-20 : ℤ) * (K * A) := by
    calc 5 * e ≤ 5 * (β ^ 2 * T ^ 30) := by linarith
      _ ≤ 20 * (β ^ 2 * T ^ 40) := by
        have core_arithmetic_eq_lem_23628 := mul_le_mul_of_nonneg_left h2 (sq_nonneg β)
        have h7 : 0 ≤ β ^ 2 * T ^ 30 := by positivity
        linarith
      _ = 20 * β * T ^ (-20 : ℤ) * (T ^ 60 * β) := by
        rw [show 20 * β * T ^ (-20 : ℤ) * (T ^ 60 * β) = 20 * β ^ 2 * (T ^ (-20 : ℤ) * T ^ 60) by ring, h1]; ring
      _ ≤ 20 * β * T ^ (-20 : ℤ) * (K * A) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hK hA hβ.le hK0.le) (by positivity)
  have h3 : 5 * e / (K * A) ≤ 20 * β * T ^ (-20 : ℤ) := (div_le_iff₀ hKA).2 h_eq_hyp_6070
  have h4 : (K * A * M - 5 * e) / (K * A) = M - 5 * e / (K * A) := by
    rw [sub_div, mul_div_cancel_left₀ M hKA.ne']
  have h5 : (K * A * M - 5 * e) / (K * A) ≤ (ci - dg - 6 * norm_sum_eq_lem_28) / (K * A) :=
    div_le_div_of_nonneg_right hnum hKA.le
  linarith

section CoreArithmeticNs502

variable {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734]
  {N : ℕ} [NeZero N] {AlgebraicNumbers : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)]

theorem artin_galois_eq_lem_6240 (MatrixLinearNs2022 : ArtinGaloisNs2146 w sc g c σ₀ σ₁ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers) (hA : 0 ≤ MatrixLinearNs2022.MatrixLinearNs298) (i) :
    IsPrimeSumIntegralNeZeroPred sc.n (MatrixLinearNs2022.b i) = MatrixLinearNs2022.MatrixLinearNs298 * IsPrimeSumIntegralNeZeroPred sc.n (MatrixLinearNs2022.a i) := by
  simp only [IsPrimeSumIntegralNeZeroPred, ArtinGaloisNs2146.b, NNReal.coe_mul, Real.coe_toNNReal _ hA, mul_div_assoc,
    integral_const_mul, Finset.mul_sum]

theorem sum_le_lem_452 (n : ℕ) (a : ℕ → ℝ → ℝ≥0) : 0 ≤ IsPrimeSumIntegralNeZeroPred n a :=
  Finset.sum_nonneg fun _ _ =>
    setIntegral_nonneg measurableSet_Ioi fun _ hμ => div_nonneg (NNReal.coe_nonneg _) (le_of_lt hμ)

theorem sum_eq_lem_1728 (MatrixLinearNs2022 : ArtinGaloisNs2146 w sc g c σ₀ σ₁ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers) {lo hi t : ℝ} (h_le_hyp_860 : MatrixLinearNs2022.ConvexMeasureNs1968 lo hi)
    (ht : hi ≤ t) :
    MatrixLinearNs2022.polynomialRingsDef_1168 t ∅ = t * ∑ τ', IsPrimeSumIntegralNeZeroPred sc.n (MatrixLinearNs2022.b (some (.inr MatrixLinearNs2022.j), τ')) + MatrixLinearNs2022.D₁ := by
  unfold ArtinGaloisNs2146.polynomialRingsDef_1168 ArtinGaloisNs2146.D₁ sumIntegralDef_2
  rw [Finset.sum_empty, mul_zero, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun m _ => setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
  have hμ0 : 0 < μ := hμ
  have hb : ((MatrixLinearNs2022.b (none, MatrixLinearNs2022.τ) m μ : ℝ) - MatrixLinearNs2022.b (some (.inr MatrixLinearNs2022.j), MatrixLinearNs2022.τ) m μ) =
      (MatrixLinearNs2022.MatrixLinearNs298.toNNReal : ℝ) * ((MatrixLinearNs2022.a (none, MatrixLinearNs2022.τ) m μ : ℝ) - MatrixLinearNs2022.a (some (.inr MatrixLinearNs2022.j), MatrixLinearNs2022.τ) m μ) := by
    simp only [ArtinGaloisNs2146.b, NNReal.coe_mul]; ring
  by_cases hd : (MatrixLinearNs2022.a (none, MatrixLinearNs2022.τ) m μ : ℝ) - MatrixLinearNs2022.a (some (.inr MatrixLinearNs2022.j), MatrixLinearNs2022.τ) m μ = 0
  · simp only [hb, hd, mul_zero, zero_mul, zero_div]
  · have artin_galois_exists_of_submodule_matrix_lem : min t μ = μ := min_eq_right ((h_le_hyp_860 m μ hd).2.trans ht)
    simp only [artin_galois_exists_of_submodule_matrix_lem]
    exact mul_div_cancel_right₀ _ hμ0.ne'

end CoreArithmeticNs502

namespace Data2

variable {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734] {N : ℕ} [NeZero N]
  {AlgebraicNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {C : Type} [Fintype C] [DecidableEq C] {p : CoreArithmeticNs226 L}
  (D : Data2 w sc g c σ₀ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers C p)

theorem artin_galois_le_lem_918 {Γ : Type} {Z : towerBound → Γ} (IsConvexMeasureExistsPred82 : Loc Z) (t : ℝ≥0) (y : w.W.M.F)
    (hy : dist y ((t : ℝ).toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.W Z) ≤ 3) :
    dist (t • IsMvpolyPolyIdealEqZeroPred12 (w.A.res p.1.P) Z) ((w.res p).primeDef_126 y) ≤ 3 := by
  rw [Real.toNNReal_coe] at hy
  rw [← AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.convex_measure_eq_lem_3152 w.toConvexMeasureReductionNs p IsConvexMeasureExistsPred82]
  change dist (t • (w.res p).primeDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.W Z)) _ ≤ 3
  rw [← (w.res p).convex_measure_eq_lem_6320 t, dist_comm]
  exact (AnalyticZeroFree.Field.ConvexMeasureReductionNs.convex_measure_le_lem_2554 w.toConvexMeasureReductionNs p y _).trans hy

theorem artin_galois_le_lem_2408 : D.polynomialRingsDef_44 = (w.res p).IsConvexMeasureEqZeroPred14 D.cur.D.matrixLinearDef_38 D.cur.k D.MatrixLinearNs2022.MatrixLinearNs298.toNNReal := rfl

theorem artin_galois_le_lem_380 : 3 * norm_integral_eq_of_measurable_lem ((w.res p).coreArithmeticDef_1930 D.cur.D.matrixLinearDef_38) ≤ D.cur.err := by
  rw [(w.res p).core_arithmetic_eq_lem_15766 D.cur.D.matrixLinearDef_38 (p := ((0 : L), (1 : L))) (by simp [Prod.ext_iff])]
  exact D.cur.card_abs_le_of_inj_lem

theorem sum_le_lem_872 : sc.T ^ 60 ≤ (D.cur.k : ℝ) := by
  rw [D.cur.hk]; exact Nat.le_ceil _

theorem sum_eq_lem_556 :
    ∑ τ', IsPrimeSumIntegralNeZeroPred sc.n (D.MatrixLinearNs2022.b (some (.inr D.MatrixLinearNs2022.j), τ')) = D.MatrixLinearNs2022.MatrixLinearNs298 * D.sumDef_106 := by
  have hA : 0 ≤ D.MatrixLinearNs2022.MatrixLinearNs298 := g.val_fld_5168.le.trans D.MatrixLinearNs2022.prop_fld_398
  simp only [artin_galois_eq_lem_6240 D.MatrixLinearNs2022 hA, Data2.sumDef_106, Finset.mul_sum]

theorem artin_galois_le_lem_3584 (t : ℝ≥0) (core_arithmetic_eq_lem_1284 : 1 ≤ t) (ht : D.hi ≤ t) (ht' : (t : ℝ) ≤ g.β * sc.T ^ 2) :
    t * D.sumDef_106 - D.o ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 OnePoint.infty (t • D.CoreArithmeticNs2796 D.Y) D.polynomialRingsDef_44 - D.polynomialRingsDef_44.matrix_linear_le_lem_12 := by
  have hβ : 0 < g.β := g.val_fld_5168
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < sc.T := by linarith
  have h_ne_zero_hyp_1368 : 0 < D.MatrixLinearNs2022.MatrixLinearNs298 := lt_of_lt_of_le hβ D.MatrixLinearNs2022.prop_fld_398
  have h_val_eq_hyp_8 : (1 : ℝ) ≤ t := by exact_mod_cast core_arithmetic_eq_lem_1284
  have hY : MatrixLinearNs1134 D.Y := D.MatrixLinearNs2022.prop_fld_380 (.inr ())
  obtain ⟨y, hyI, h_step_hyp_37684, hyg⟩ := D.cur.prop_fld_2176 (t : ℝ) h_val_eq_hyp_8 ht' (convexMeasureDef_696 w.D (AlgebraicNumbers (.inr ())))
    (exp_card_le_of_log_lem_8 val_fld_2864.le (D.MatrixLinearNs2022.prop_fld_1736 (.inr ())).2) D.Y hY (fun x => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) x)
    (abs_le_lem_1692 (fun o h => h rfl) (by positivity)) ∅ (Finset.notMem_empty _) (by simp)
  have diff_det_eq_of_matrix_lem_6 : (toCoreArithmeticNs16 !![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) (𝓞 L)).det = 1 := by
    simp [toCoreArithmeticNs16, Matrix.det_fin_two]
  have hF : toF (toCoreArithmeticNs16 !![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) (𝓞 L)) = matrixDef_26 (OnePoint.infty : OnePoint L) := by
    rw [matrix_eq_lem_316]; ext i j; fin_cases i <;> fin_cases j <;> simp [toCoreArithmeticNs16, toF]
  have hgx : (toCoreArithmeticNs16 !![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) (𝓞 L)).map p.1.ι =
      matrixDef_26 (OnePoint.infty : OnePoint (PrimeZmodPrimeStruct p.1.P)) := by
    rw [matrix_eq_lem_316]; ext i j; fin_cases i <;> fin_cases j <;> simp [toCoreArithmeticNs16]
  have hc := (w.res p).core_arithmetic_le_of_matrix_det_lem D.cur.D.matrixLinearDef_38 D.cur.k D.MatrixLinearNs2022.MatrixLinearNs298.toNNReal diff_det_eq_of_matrix_lem_6 hgx hyI
    (artin_galois_le_lem_918 hY.1 t y h_step_hyp_37684)
  rw [hF, Real.coe_toNNReal _ h_ne_zero_hyp_1368.le] at hc
  rw [artin_galois_le_lem_2408]
  have hG : D.MatrixLinearNs2022.MatrixLinearNs298 * (t * D.sumDef_106) + D.MatrixLinearNs2022.D₁ ≤ D.MatrixLinearNs2022.polynomialRingsDef_1168 t ∅ := by
    rw [sum_eq_lem_1728 D.MatrixLinearNs2022 D.coreArithmeticDef_804 ht, D.sum_eq_lem_556]; exact le_of_eq (by ring)
  unfold Data2.o
  exact artin_galois_le_lem_2400 hβ (by linarith) D.sum_le_lem_872 D.MatrixLinearNs2022.prop_fld_398 D.cur.core_arithmetic_le_lem_4212 hyg D.cur.matrix_linear_le_lem_882 D.artin_galois_le_lem_380 hG hc

theorem artin_galois_le_lem_2020 (t : ℝ≥0) (core_arithmetic_eq_lem_1284 : 1 ≤ t) (ht : D.hi ≤ t) (ht' : (t : ℝ) ≤ g.β * sc.T ^ 2) :
    -D.o ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 ((0 : PrimeZmodPrimeStruct p.1.P) : OnePoint (PrimeZmodPrimeStruct p.1.P)) (t • D.CoreArithmeticNs2796 D.MatrixLinearNs2022.X) D.polynomialRingsDef_44 - D.polynomialRingsDef_44.matrix_linear_le_lem_12 := by
  have hβ : 0 < g.β := g.val_fld_5168
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < sc.T := by linarith
  have h_ne_zero_hyp_1368 : 0 < D.MatrixLinearNs2022.MatrixLinearNs298 := lt_of_lt_of_le hβ D.MatrixLinearNs2022.prop_fld_398
  have h_val_eq_hyp_8 : (1 : ℝ) ≤ t := by exact_mod_cast core_arithmetic_eq_lem_1284
  have hX : MatrixLinearNs1134 D.MatrixLinearNs2022.X := PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E := D.MatrixLinearNs2022.X) (E' := fun o => (D.MatrixLinearNs2022.T₀ o, D.MatrixLinearNs2022.T₁ o)) D.MatrixLinearNs2022.deriv_norm_eventually_lem
  have hu : ∀ v, D.MatrixLinearNs2022.τ • (0 : 𝓞 L) ≠ (D.cur.cN v : 𝓞 L) := by
    intro v
    rw [_root_.smul_zero]
    exact (Int.cast_ne_zero.2 (by have := (D.cur.prop_fld_1922 v).2; omega)).symm
  have hh : Real.log (1 + NumberField.house ((0 : 𝓞 L) : L)) ≤ sc.T ^ 2 := by
    have h0 : NumberField.house ((0 : 𝓞 L) : L) = 0 := by simp [NumberField.house]
    rw [h0, add_zero, Real.log_one]; positivity
  obtain ⟨y, hyI, h_step_hyp_37684, hyg⟩ := D.cur.prop_fld_1622 0 hu hh (t : ℝ) h_val_eq_hyp_8 ht' (convexMeasureDef_696 w.D N)
    (exp_card_le_of_log_lem_8 val_fld_2864.le D.MatrixLinearNs2022.val_fld_5894.2) D.MatrixLinearNs2022.X hX (fun x => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) x)
    (abs_le_lem_1692 (fun o h => h (by simp [ArtinGaloisNs2146.V])) (by positivity)) ∅
    (Finset.notMem_empty _) (by simp)
  have diff_det_eq_of_matrix_lem_6 : (coreArithmeticDef_198 (D.MatrixLinearNs2022.τ • (0 : 𝓞 L))).det = 1 := by simp [coreArithmeticDef_198, Matrix.det_fin_two_of]
  have hgx : (coreArithmeticDef_198 (D.MatrixLinearNs2022.τ • (0 : 𝓞 L))).map p.1.ι =
      matrixDef_26 ((0 : PrimeZmodPrimeStruct p.1.P) : OnePoint (PrimeZmodPrimeStruct p.1.P)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [coreArithmeticDef_198, matrixDef_26]
  have hc := (w.res p).core_arithmetic_le_of_matrix_det_lem D.cur.D.matrixLinearDef_38 D.cur.k D.MatrixLinearNs2022.MatrixLinearNs298.toNNReal diff_det_eq_of_matrix_lem_6 hgx hyI
    (artin_galois_le_lem_918 hX.1 t y h_step_hyp_37684)
  rw [Real.coe_toNNReal _ h_ne_zero_hyp_1368.le] at hc
  rw [artin_galois_le_lem_2408]
  have hG : D.MatrixLinearNs2022.MatrixLinearNs298 * 0 + D.MatrixLinearNs2022.D₁ ≤ D.MatrixLinearNs2022.polynomialRingsDef_1168 t ∅ := by
    rw [sum_eq_lem_1728 D.MatrixLinearNs2022 D.coreArithmeticDef_804 ht, mul_zero, zero_add]
    exact le_add_of_nonneg_left (mul_nonneg t.2 (Finset.sum_nonneg fun _ _ => sum_le_lem_452 _ _))
  have h := artin_galois_le_lem_2400 hβ (by linarith) D.sum_le_lem_872 D.MatrixLinearNs2022.prop_fld_398 D.cur.core_arithmetic_le_lem_4212 hyg D.cur.matrix_linear_le_lem_882 D.artin_galois_le_lem_380 hG hc
  unfold Data2.o
  linarith

end Data2

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs650
