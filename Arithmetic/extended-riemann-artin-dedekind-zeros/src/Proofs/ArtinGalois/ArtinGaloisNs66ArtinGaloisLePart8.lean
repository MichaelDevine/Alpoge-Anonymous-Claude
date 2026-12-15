module
public import Proofs.ArtinGalois.ArtinGaloisNs66ArtinGaloisNs750
public import Proofs.ArtinGalois.ConvexMeasureIncNsArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs650AbsLe1692
public import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureEq
public import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureLt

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

theorem artin_galois_le_lem_1496 {Γ : Type} (Z : towerBound → Γ) (t : ℝ≥0) (y : w.W.M.F)
    (hy : dist y ((t : ℝ).toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.W Z) ≤ 3) :
    dist (t • D.CoreArithmeticNs2796 Z) (S.res.primeDef_126 y) ≤ 3 := by
  rw [Real.toNNReal_coe] at hy
  change dist (t • S.res.primeDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.W Z)) _ ≤ 3
  rw [← S.res.convex_measure_eq_lem_6320 t, dist_comm]
  exact (S.res.core_arithmetic_le_of_prime_lem_46 _ _).trans hy

theorem artin_galois_le_lem_216 : D.polynomialRingsDef_44 = S.res.IsConvexMeasureEqZeroPred14 D.cur.D.matrixLinearDef_38 D.cur.k D.MatrixLinearNs2022.MatrixLinearNs298.toNNReal := rfl

theorem artin_galois_le_lem_1032 : 3 * norm_integral_eq_of_measurable_lem (S.res.coreArithmeticDef_1930 D.cur.D.matrixLinearDef_38) ≤ D.cur.err := by
  rw [S.res.core_arithmetic_eq_lem_15766 D.cur.D.matrixLinearDef_38 (p := ((0 : L), (1 : L))) (by simp [Prod.ext_iff])]
  exact D.cur.card_abs_le_of_inj_lem

theorem sum_le_lem_86 : sc.T ^ 60 ≤ (D.cur.k : ℝ) := by
  rw [D.cur.hk]; exact Nat.le_ceil _

theorem sum_eq_lem_1190 :
    ∑ τ', IsPrimeSumIntegralNeZeroPred sc.n (D.MatrixLinearNs2022.b (some (.inr D.MatrixLinearNs2022.j), τ')) = D.MatrixLinearNs2022.MatrixLinearNs298 * D.sumDef_106 := by
  have hA : 0 ≤ D.MatrixLinearNs2022.MatrixLinearNs298 := g.val_fld_5168.le.trans D.MatrixLinearNs2022.prop_fld_398
  simp only [AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs650.artin_galois_eq_lem_6240 D.MatrixLinearNs2022 hA, ArtinGaloisNs750.sumDef_106, Finset.mul_sum]

theorem artin_galois_le_lem_3292 (t : ℝ≥0) (ht : D.hi ≤ t) :
    D.MatrixLinearNs2022.MatrixLinearNs298 * (t * D.sumDef_106) + D.MatrixLinearNs2022.D₁ ≤ D.MatrixLinearNs2022.polynomialRingsDef_1168 t ∅ := by
  rw [AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs650.sum_eq_lem_1728 D.MatrixLinearNs2022 D.coreArithmeticDef_804 ht, D.sum_eq_lem_1190]
  exact le_of_eq (by ring)

variable {D}

theorem artin_galois_le_lem_3584 (t : ℝ≥0) (core_arithmetic_eq_lem_1284 : 1 ≤ t) (ht : D.hi ≤ t) (ht' : (t : ℝ) ≤ g.β * sc.T ^ 2) :
    t * D.sumDef_106 - D.o ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 OnePoint.infty (t • D.CoreArithmeticNs2796 D.Y) D.polynomialRingsDef_44 - D.polynomialRingsDef_44.matrix_linear_le_lem_12 := by
  have hβ : 0 < g.β := g.val_fld_5168
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < sc.T := by linarith
  have h_ne_zero_hyp_1368 : 0 < D.MatrixLinearNs2022.MatrixLinearNs298 := lt_of_lt_of_le hβ D.MatrixLinearNs2022.prop_fld_398
  have h_val_eq_hyp_8 : (1 : ℝ) ≤ t := by exact_mod_cast core_arithmetic_eq_lem_1284
  have hY : MatrixLinearNs1134 D.Y := D.MatrixLinearNs2022.prop_fld_380 (.inr ())
  obtain ⟨y, hyI, h_step_hyp_37684, hyg⟩ := D.cur.prop_fld_2176 (t : ℝ) h_val_eq_hyp_8 ht' (convexMeasureDef_696 w.D (AlgebraicNumbers (.inr ())))
    (AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs650.exp_card_le_of_log_lem_8 val_fld_2864.le (D.MatrixLinearNs2022.prop_fld_1736 (.inr ())).2) D.Y hY
    (fun x => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) x)
    (AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs650.abs_le_lem_1692 (fun o h => h rfl) (by positivity)) ∅
    (Finset.notMem_empty _) (by simp)
  have diff_det_eq_of_matrix_lem_6 : (toCoreArithmeticNs16 !![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) (𝓞 L)).det = 1 := by
    simp [toCoreArithmeticNs16, Matrix.det_fin_two]
  have hF : toF (toCoreArithmeticNs16 !![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) (𝓞 L)) =
      matrixDef_26 (OnePoint.infty : OnePoint L) := by
    rw [matrix_eq_lem_316]; ext i j; fin_cases i <;> fin_cases j <;> simp [toCoreArithmeticNs16, toF]
  have hgx : (toCoreArithmeticNs16 !![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) (𝓞 L)).map p.1.ι =
      matrixDef_26 (OnePoint.infty : OnePoint (PrimeZmodPrimeStruct p.1.P)) := by
    rw [matrix_eq_lem_316]; ext i j; fin_cases i <;> fin_cases j <;> simp [toCoreArithmeticNs16]
  have hc := S.res.core_arithmetic_le_of_matrix_det_lem D.cur.D.matrixLinearDef_38 D.cur.k D.MatrixLinearNs2022.MatrixLinearNs298.toNNReal diff_det_eq_of_matrix_lem_6 hgx hyI
    (D.artin_galois_le_lem_1496 D.Y t y h_step_hyp_37684)
  rw [hF, Real.coe_toNNReal _ h_ne_zero_hyp_1368.le] at hc
  rw [artin_galois_le_lem_216]
  unfold ArtinGaloisNs750.o
  exact AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs650.artin_galois_le_lem_2400 hβ (by linarith) D.sum_le_lem_86 D.MatrixLinearNs2022.prop_fld_398 D.cur.core_arithmetic_le_lem_4212 hyg
    D.cur.matrix_linear_le_lem_882 D.artin_galois_le_lem_1032 (D.artin_galois_le_lem_3292 t ht) hc

theorem artin_galois_le_lem_2020 (t : ℝ≥0) (core_arithmetic_eq_lem_1284 : 1 ≤ t) (ht : D.hi ≤ t) (ht' : (t : ℝ) ≤ g.β * sc.T ^ 2) :
    t * D.sumDef_106 - D.o ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 ((0 : PrimeZmodPrimeStruct p.1.P) : OnePoint (PrimeZmodPrimeStruct p.1.P)) (t • D.CoreArithmeticNs2796 D.MatrixLinearNs2022.X) D.polynomialRingsDef_44 - D.polynomialRingsDef_44.matrix_linear_le_lem_12 := by
  have hβ : 0 < g.β := g.val_fld_5168
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < sc.T := by linarith
  have h_ne_zero_hyp_1368 : 0 < D.MatrixLinearNs2022.MatrixLinearNs298 := lt_of_lt_of_le hβ D.MatrixLinearNs2022.prop_fld_398
  have h_val_eq_hyp_8 : (1 : ℝ) ≤ t := by exact_mod_cast core_arithmetic_eq_lem_1284
  have hX : MatrixLinearNs1134 D.MatrixLinearNs2022.X := PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E := D.MatrixLinearNs2022.X)
    (E' := fun o => (D.MatrixLinearNs2022.T₀ o, D.MatrixLinearNs2022.T₁ o)) D.MatrixLinearNs2022.deriv_norm_eventually_lem
  have hu : ∀ v, D.MatrixLinearNs2022.τ • (0 : 𝓞 L) ≠ (D.cur.cN v : 𝓞 L) := by
    intro v
    rw [_root_.smul_zero]
    exact (Int.cast_ne_zero.2 (by have := (D.cur.prop_fld_1922 v).2; omega)).symm
  have hh : Real.log (1 + NumberField.house ((0 : 𝓞 L) : L)) ≤ sc.T ^ 2 := by
    have h0 : NumberField.house ((0 : 𝓞 L) : L) = 0 := by simp [NumberField.house]
    rw [h0, add_zero, Real.log_one]; positivity
  obtain ⟨y, hyI, h_step_hyp_37684, hyg⟩ := D.cur.prop_fld_1622 0 hu hh (t : ℝ) h_val_eq_hyp_8 ht' (convexMeasureDef_696 w.D N)
    (AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs650.exp_card_le_of_log_lem_8 val_fld_2864.le D.MatrixLinearNs2022.val_fld_5894.2) D.MatrixLinearNs2022.X hX (fun x => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) x)
    (AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs650.abs_le_lem_1692 (fun o h => h (by simp [ArtinGaloisNs2146.V]))
      (by positivity)) ∅ (Finset.notMem_empty _) (by simp)
  have diff_det_eq_of_matrix_lem_6 : (coreArithmeticDef_198 (D.MatrixLinearNs2022.τ • (0 : 𝓞 L))).det = 1 := by simp [coreArithmeticDef_198, Matrix.det_fin_two_of]
  have hgx : (coreArithmeticDef_198 (D.MatrixLinearNs2022.τ • (0 : 𝓞 L))).map p.1.ι =
      matrixDef_26 ((0 : PrimeZmodPrimeStruct p.1.P) : OnePoint (PrimeZmodPrimeStruct p.1.P)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [coreArithmeticDef_198, matrixDef_26]
  have hc := S.res.core_arithmetic_le_of_matrix_det_lem D.cur.D.matrixLinearDef_38 D.cur.k D.MatrixLinearNs2022.MatrixLinearNs298.toNNReal diff_det_eq_of_matrix_lem_6 hgx hyI
    (D.artin_galois_le_lem_1496 D.MatrixLinearNs2022.X t y h_step_hyp_37684)
  rw [Real.coe_toNNReal _ h_ne_zero_hyp_1368.le] at hc
  rw [artin_galois_le_lem_216]
  unfold ArtinGaloisNs750.o
  exact AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs650.artin_galois_le_lem_2400 hβ (by linarith) D.sum_le_lem_86 D.MatrixLinearNs2022.prop_fld_398 D.cur.core_arithmetic_le_lem_4212 hyg
    D.cur.matrix_linear_le_lem_882 D.artin_galois_le_lem_1032 (D.artin_galois_le_lem_3292 t ht) hc

end ArtinGaloisNs750

end ArtinDedekindLSeries.ArtinGaloisNs66
