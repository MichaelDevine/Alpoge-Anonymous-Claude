module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Data2
public import Proofs.CoreArithmetic.FieldCoreArithmeticLe
public import Proofs.MatrixLinear.CombinatoricsGraphNs618MatrixLinearNe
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

namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs650

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_110 {a s ε : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε) (hs : a - ε ≤ s) :
    a ^ 2 - 3 * ε * a - ε ^ 2 / 4 ≤ s ^ 2 - ε * s := by
  by_cases h : a ≤ 3 * ε
  · nlinarith [sq_nonneg (s - ε / 2)]
  · push_neg at h
    have h1 : 0 ≤ s - ε / 2 - (a - 3 * ε / 2) := by linarith
    have h2 : 0 ≤ s - ε / 2 + (a - 3 * ε / 2) := by linarith
    nlinarith [mul_nonneg h1 h2]


theorem artin_galois_le_lem_634 (T : ℝ) (n : ℕ) : T ^ (-(n : ℤ)) = T⁻¹ ^ n := by
  rw [zpow_neg, zpow_natCast, inv_pow]

theorem artin_galois_le_lem_1200 {t a F K A e O T β : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (hT : 100 ≤ T) (hβ : 0 < β)
    (hA : β ≤ A) (hK : T ^ 60 ≤ K) (he : e = β / T ^ 9 + β / T ^ 100) (hO : O = β ^ 2 * T ^ 40)
    (hFa : A * a - e ≤ F / K) :
    t * a ^ 2 - t * (a + 1) * T ^ (-8 : ℤ) ≤ t * (F ^ 2 / K - O - e * F) / (K * A ^ 2) := by
  have h_lt_hyp_1728 : 0 < T := by linarith
  have h_ne_zero_hyp_1938 : 0 < A := hβ.trans_le hA
  have h_ideal_norm_ideal_lt_hyp_12 : 0 < K := (pow_pos h_lt_hyp_1728 60).trans_le hK
  set y := T⁻¹ with hy
  have hy0 : 0 < y := inv_pos.2 h_lt_hyp_1728
  have hy1 : y ≤ 1 / 100 := by rw [hy, one_div]; exact inv_anti₀ (by norm_num) hT
  have deriv_coeff_nat_deg_le_lem_6 : ∀ n : ℕ, T ^ n = (y ^ n)⁻¹ := fun n => by rw [hy, inv_pow, inv_inv]
  set s := F / (K * A) with h_step_hyp_21154
  set ε := e / A with h_step_hyp_42006
  have hε0 : 0 ≤ ε := by rw [h_step_hyp_42006, he]; positivity
  have hs : a - ε ≤ s := by
    have : (A * a - e) / A ≤ F / K / A := div_le_div_of_nonneg_right hFa h_ne_zero_hyp_1938.le
    rw [sub_div, mul_div_cancel_left₀ _ h_ne_zero_hyp_1938.ne', div_div] at this
    exact this
  have matrix_linear_eq_lem_5150 : (F ^ 2 / K - O - e * F) / (K * A ^ 2) = s ^ 2 - ε * s - O / (K * A ^ 2) := by
    rw [h_step_hyp_21154, h_step_hyp_42006]; field_simp; ring
  have hq := artin_galois_le_lem_110 ha hε0 hs
  have h_mvpoly_poly_mem_hyp_4 : β / A ≤ 1 := (div_le_one h_ne_zero_hyp_1938).2 hA
  have hε : ε ≤ 2 * y ^ 9 := by
    have h_le_hyp_11280 : y ^ 100 ≤ y ^ 9 := pow_le_pow_of_le_one hy0.le (hy1.trans (by norm_num)) (by norm_num)
    have : ε = β / A * (y ^ 9 + y ^ 100) := by
      rw [h_step_hyp_42006, he, deriv_coeff_nat_deg_le_lem_6 9, deriv_coeff_nat_deg_le_lem_6 100]; field_simp
    rw [this]
    calc β / A * (y ^ 9 + y ^ 100) ≤ 1 * (y ^ 9 + y ^ 9) := by gcongr
      _ = 2 * y ^ 9 := by ring
  have h_eq_hyp_4800 : O / (K * A ^ 2) ≤ y ^ 20 := by
    rw [hO, div_le_iff₀ (by positivity)]
    have h1 : β ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ hβ.le hA 2
    have h3 : T ^ 40 = y ^ 20 * T ^ 60 := by
      rw [hy]; field_simp
    calc β ^ 2 * T ^ 40 = y ^ 20 * (β ^ 2 * T ^ 60) := by rw [h3]; ring
      _ ≤ y ^ 20 * (A ^ 2 * K) := by gcongr
      _ = y ^ 20 * (K * A ^ 2) := by ring
  have hfin : 3 * ε * a + ε ^ 2 / 4 + O / (K * A ^ 2) ≤ (a + 1) * T ^ (-8 : ℤ) := by
    have h_dvd_hyp_98 : T ^ (-8 : ℤ) = y ^ 8 := by rw [hy]; exact_mod_cast artin_galois_le_lem_634 T 8
    rw [h_dvd_hyp_98]
    have h_step_hyp_40502 : 0 < y ^ 8 := pow_pos hy0 8
    have e1 : 3 * ε * a ≤ 6 * y ^ 9 * a := mul_le_mul_of_nonneg_right (by linarith) ha
    have e2 : 6 * y ^ 9 ≤ y ^ 8 := by
      calc 6 * y ^ 9 = y ^ 8 * (6 * y) := by ring
        _ ≤ y ^ 8 * 1 := mul_le_mul_of_nonneg_left (by linarith) h_step_hyp_40502.le
        _ = y ^ 8 := mul_one _
    have matrix_linear_eq_lem_9940 : ε ^ 2 / 4 ≤ y ^ 18 := by
      have : ε ^ 2 ≤ (2 * y ^ 9) ^ 2 := pow_le_pow_left₀ hε0 hε 2
      have h4 : (2 * y ^ 9) ^ 2 = 4 * y ^ 18 := by ring
      linarith
    have matrix_linear_eq_lem_662 : y ^ 18 ≤ y ^ 8 / 2 := by
      have : y ^ 18 = y ^ 8 * y ^ 10 := by ring
      have h_step_hyp_48100 : y ^ 10 ≤ 1 / 2 := by
        calc y ^ 10 ≤ y ^ 1 := pow_le_pow_of_le_one hy0.le (hy1.trans (by norm_num)) (by norm_num)
          _ ≤ 1 / 2 := by rw [pow_one]; linarith
      have := mul_le_mul_of_nonneg_left h_step_hyp_48100 h_step_hyp_40502.le
      linarith
    have matrix_linear_eq_lem_8308 : y ^ 20 ≤ y ^ 8 / 2 := by
      have : y ^ 20 = y ^ 8 * y ^ 12 := by ring
      have h12 : y ^ 12 ≤ 1 / 2 := by
        calc y ^ 12 ≤ y ^ 1 := pow_le_pow_of_le_one hy0.le (hy1.trans (by norm_num)) (by norm_num)
          _ ≤ 1 / 2 := by rw [pow_one]; linarith
      have := mul_le_mul_of_nonneg_left h12 h_step_hyp_40502.le
      linarith
    have core_arithmetic_eq_lem_18972 : 6 * y ^ 9 * a ≤ y ^ 8 * a := mul_le_mul_of_nonneg_right e2 ha
    linarith
  rw [mul_div_assoc, matrix_linear_eq_lem_5150]
  have : a ^ 2 - (a + 1) * T ^ (-8 : ℤ) ≤ s ^ 2 - ε * s - O / (K * A ^ 2) := by linarith
  calc t * a ^ 2 - t * (a + 1) * T ^ (-8 : ℤ) = t * (a ^ 2 - (a + 1) * T ^ (-8 : ℤ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left this ht

namespace Data2

variable {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734] {N : ℕ} [NeZero N]
  {AlgebraicNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {C : Type} [Fintype C] [DecidableEq C] {p : CoreArithmeticNs226 L}
  (D : Data2 w sc g c σ₀ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers C p)

theorem artin_galois_le_lem_1336 : sc.T ^ 60 ≤ (D.cur.k : ℝ) := by
  rw [D.cur.hk]; exact Nat.le_ceil _

theorem artin_galois_le_lem_962 : 2 ≤ D.cur.k := by
  have hT := sc.artin_galois_le_lem_1846
  have h1 : (2 : ℝ) ≤ sc.T ^ 60 := by
    calc (2 : ℝ) ≤ 100 := by norm_num
      _ ≤ sc.T := hT
      _ = sc.T ^ 1 := (pow_one _).symm
      _ ≤ sc.T ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
  exact_mod_cast h1.trans D.artin_galois_le_lem_1336

theorem artin_galois_eq_lem_6026 (u : 𝓞 L) (v : C) (huv : p.1.ι (D.MatrixLinearNs2022.τ • u) = p.1.ι (D.MatrixLinearNs2022.τ • D.ul v)) :
    (coreArithmeticDef_198 (D.MatrixLinearNs2022.τ • u)).map p.1.ι = matrixDef_26 (D.IsConvexMeasureExistsPred2 v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coreArithmeticDef_198, matrixDef_26, Data2.IsConvexMeasureExistsPred2, huv]

theorem artin_galois_prop_lem_1446 (u : 𝓞 L) :
    matrixMatrixDef_62 (toF (𝔽 := L) (coreArithmeticDef_198 (D.MatrixLinearNs2022.τ • u))) = ((((D.MatrixLinearNs2022.τ • u : 𝓞 L)) : L), 1) := by
  simp [matrixMatrixDef_62, toF, coreArithmeticDef_198]

theorem artin_galois_prop_lem_2318 (u : 𝓞 L) (hu : ∀ v', D.MatrixLinearNs2022.τ • u ≠ (D.cur.cN v' : 𝓞 L)) :
    D.cur.D.MatrixLinearNs2764 (matrixMatrixDef_62 (toF (𝔽 := L) (coreArithmeticDef_198 (D.MatrixLinearNs2022.τ • u)))) := by
  rw [D.artin_galois_prop_lem_1446 u]
  refine ⟨by simp, fun v' => ?_⟩
  simp only [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, D.cur.hg v', toF, coreArithmeticDef_198]
  simp only [Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons, map_one, map_neg, mul_one, one_mul]
  intro h
  apply hu v'
  apply NumberField.RingOfIntegers.ext
  exact sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact h)


theorem artin_galois_prop_of_log_lem_16 (u : 𝓞 L) (hu : ∀ v', D.MatrixLinearNs2022.τ • u ≠ (D.cur.cN v' : 𝓞 L))
    (hh : Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2) (V₀ : towerBound → 𝓞 L) (h_step_hyp_53970 : Loc V₀)
    (hpr : card_abs_prod_le_lem (fun o => V₀ o ≠ D.MatrixLinearNs2022.V none o + u * D.MatrixLinearNs2022.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.ArtinGaloisNs2986 sc D.MatrixLinearNs2022.a (fun α => α.elim V₀ fun γ => w.artinGaloisDef_1058 1 (D.MatrixLinearNs2022.U γ)) x) :
    dist ((w.res p).primeDef_126 (((D.cur.k : ℝ≥0))⁻¹ • D.cur.D.matrixLinearDef_38.convex_measure_eq_lem_120 (matrixMatrixDef_62 (toF (𝔽 := L) (coreArithmeticDef_198 (D.MatrixLinearNs2022.τ • u))))))
      (D.MatrixLinearNs2022.MatrixLinearNs298.toNNReal • w.primeDef_126 p x) ≤ g.β / sc.T ^ 9 + g.β / sc.T ^ 100 := by
  rw [D.artin_galois_prop_lem_1446 u]
  have h_step_hyp_26934 := D.cur.prop_fld_1014 u hu hh V₀ h_step_hyp_53970 hpr x hx
  have h_eq_hyp_8354 := D.cur.mean ((((D.MatrixLinearNs2022.τ • u : 𝓞 L)) : L), 1) (by simp)
  have h_lt_hyp_660 : (0 : ℝ) < D.cur.k := by have := D.artin_galois_le_lem_962; positivity
  have h_step_hyp_26672 : D.MatrixLinearNs2022.MatrixLinearNs298.toNNReal • w.primeDef_126 p x = (w.res p).primeDef_126 (D.MatrixLinearNs2022.MatrixLinearNs298.toNNReal • x) :=
    ((w.res p).convex_measure_eq_lem_6320 _ _).symm
  rw [h_step_hyp_26672]
  refine ((w.res p).core_arithmetic_le_of_prime_lem_46 _ _).trans ?_
  set f := D.cur.D.matrixLinearDef_38.convex_measure_eq_lem_120 ((((D.MatrixLinearNs2022.τ • u : 𝓞 L)) : L), 1)
  have hc : dist (((D.cur.k : ℝ≥0))⁻¹ • f) (((D.cur.k : ℝ≥0))⁻¹ • f.matrix_linear_eq_lem_3254) ≤ g.β / sc.T ^ 100 := by
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, dist_comm, CoreArithmeticNs24.abs_le_lem_2408, NNReal.coe_inv, NNReal.coe_natCast,
      inv_mul_le_iff₀ h_lt_hyp_660]
    rw [mul_div_assoc] at h_eq_hyp_8354
    exact h_eq_hyp_8354
  calc _ ≤ dist (((D.cur.k : ℝ≥0))⁻¹ • f) (((D.cur.k : ℝ≥0))⁻¹ • f.matrix_linear_eq_lem_3254) +
        dist (((D.cur.k : ℝ≥0))⁻¹ • f.matrix_linear_eq_lem_3254) (D.MatrixLinearNs2022.MatrixLinearNs298.toNNReal • x) := dist_triangle _ _ _
    _ ≤ g.β / sc.T ^ 100 + g.β / sc.T ^ 9 := add_le_add hc h_step_hyp_26934
    _ = _ := add_comm _ _

theorem artin_galois_le_lem_770 (v : C) {d : ℝ} (hd : 0 ≤ d)
    (h : d ^ 2 ≤ 2 * (w.res p).CoreArithmeticNs28 D.cur.D.matrixLinearDef_38 (D.IsConvexMeasureExistsPred2 v) (2 * (D.MatrixLinearNs2022.R₀ + 3)) / D.cur.k) : d ≤ g.β / sc.T ^ 9 := by
  have hT := sc.artin_galois_le_lem_1846
  have h_lt_hyp_1728 : 0 < sc.T := by linarith
  have h_lt_hyp_660 : (0 : ℝ) < D.cur.k := by have := D.artin_galois_le_lem_962; positivity
  have hOr := D.ord v (2 * (D.MatrixLinearNs2022.R₀ + 3))
  have hβ := g.val_fld_5168
  apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
  refine h.trans ?_
  rw [div_pow, div_le_div_iff₀ h_lt_hyp_660 (by positivity)]
  have hk := D.artin_galois_le_lem_1336
  have h_le_hyp_13286 : 2 * sc.T ^ 58 ≤ sc.T ^ 60 := by
    have : sc.T ^ 60 = sc.T ^ 58 * sc.T ^ 2 := by ring
    rw [this]
    have : (2 : ℝ) ≤ sc.T ^ 2 := by nlinarith
    nlinarith [pow_pos h_lt_hyp_1728 58]
  have hO : (w.res p).CoreArithmeticNs28 D.cur.D.matrixLinearDef_38 (D.IsConvexMeasureExistsPred2 v) (2 * (D.MatrixLinearNs2022.R₀ + 3)) ≤ g.β ^ 2 * sc.T ^ 40 := hOr
  calc 2 * (w.res p).CoreArithmeticNs28 D.cur.D.matrixLinearDef_38 (D.IsConvexMeasureExistsPred2 v) (2 * (D.MatrixLinearNs2022.R₀ + 3)) * (sc.T ^ 9) ^ 2
      ≤ 2 * (g.β ^ 2 * sc.T ^ 40) * (sc.T ^ 9) ^ 2 := by gcongr
    _ = g.β ^ 2 * (2 * sc.T ^ 58) := by ring
    _ ≤ g.β ^ 2 * sc.T ^ 60 := by gcongr
    _ ≤ g.β ^ 2 * D.cur.k := by gcongr

theorem artin_galois_prop_of_log_lem_6 (u : 𝓞 L) (hu : ∀ v', D.MatrixLinearNs2022.τ • u ≠ (D.cur.cN v' : 𝓞 L))
    (hh : Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2) (v : C)
    (huv : p.1.ι (D.MatrixLinearNs2022.τ • u) = p.1.ι (D.MatrixLinearNs2022.τ • D.ul v)) (V₀ : towerBound → 𝓞 L) (h_step_hyp_53970 : Loc V₀)
    (hpr : card_abs_prod_le_lem (fun o => V₀ o ≠ D.MatrixLinearNs2022.V none o + u * D.MatrixLinearNs2022.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.ArtinGaloisNs2986 sc D.MatrixLinearNs2022.a (fun α => α.elim V₀ fun γ => w.artinGaloisDef_1058 1 (D.MatrixLinearNs2022.U γ)) x) :
    dist (D.polynomialRingsDef_44.convex_measure_eq_lem_120 (D.IsConvexMeasureExistsPred2 v)) (w.primeDef_126 p x) ≤ D.artinGaloisDef_346 := by
  have hT := sc.artin_galois_le_lem_1846
  have h_lt_hyp_1728 : 0 < sc.T := by linarith
  have hβ := g.val_fld_5168
  have h_measurable_hyp_14 : 0 < D.MatrixLinearNs2022.MatrixLinearNs298 := hβ.trans_le D.MatrixLinearNs2022.prop_fld_398
  have hg : (coreArithmeticDef_198 (D.MatrixLinearNs2022.τ • u)).det = 1 := by simp [coreArithmeticDef_198, Matrix.det_fin_two]
  have hsq := (w.res p).matrix_linear_le_of_matrix_det_lem_10 D.cur.D D.artin_galois_le_lem_962 (fun v' => (D.cur.hR v').le) hg
    (D.artin_galois_eq_lem_6026 u v huv) (D.artin_galois_prop_lem_2318 u hu) (le_refl (2 * (D.MatrixLinearNs2022.R₀ + 3)))
  have core_arithmetic_eq_lem_3242 := D.artin_galois_le_lem_770 v dist_nonneg hsq
  have has_deriv_eq_lem_62 := D.artin_galois_prop_of_log_lem_16 u hu hh V₀ h_step_hyp_53970 hpr x hx
  have matrix_linear_exists_lem_288 : ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (D.IsConvexMeasureExistsPred2 v) = matrixMatrixDef_62 (matrixDef_26 (D.IsConvexMeasureExistsPred2 v)) := by simp [Data2.IsConvexMeasureExistsPred2, ConvexMeasureNs2026.IsConvexMeasureExistsPred2, matrixMatrixDef_62, matrixDef_26]
  set A₀ : ℝ≥0 := D.MatrixLinearNs2022.MatrixLinearNs298.toNNReal
  have hA₀ : (A₀ : ℝ) = D.MatrixLinearNs2022.MatrixLinearNs298 := Real.coe_toNNReal _ h_measurable_hyp_14.le
  have h_ne_zero_hyp_224 : A₀ ≠ 0 := by
    intro h; have := congrArg (fun z : ℝ≥0 => (z : ℝ)) h; simp only [hA₀, NNReal.coe_zero] at this; linarith
  set IsAbsExistsPred146 := (w.res p).coreArithmeticDef_1612 D.cur.D.matrixLinearDef_38 (matrixMatrixDef_62 (matrixDef_26 (D.IsConvexMeasureExistsPred2 v)))
  set Af := (w.res p).primeDef_126 (((D.cur.k : ℝ≥0))⁻¹ • D.cur.D.matrixLinearDef_38.convex_measure_eq_lem_120 (matrixMatrixDef_62 (toF (𝔽 := L) (coreArithmeticDef_198 (D.MatrixLinearNs2022.τ • u)))))
  have e1 : D.polynomialRingsDef_44.convex_measure_eq_lem_120 (D.IsConvexMeasureExistsPred2 v) = A₀⁻¹ • (((D.cur.k : ℝ≥0))⁻¹ • IsAbsExistsPred146) := by
    rw [Data2.polynomialRingsDef_44, CoreArithmeticNs2216.core_arithmetic_eq_lem_20716, matrix_linear_exists_lem_288, smul_smul, mul_inv, mul_comm]
  have e2 : w.primeDef_126 p x = A₀⁻¹ • (A₀ • w.primeDef_126 p x) := by
    rw [smul_smul, inv_mul_cancel₀ h_ne_zero_hyp_224, one_smul]
  rw [e1, e2, CoreArithmeticNs3666.convex_measure_eq_zero_lem, NNReal.coe_inv, hA₀]
  have h_eq_hyp_6180 : dist (((D.cur.k : ℝ≥0))⁻¹ • IsAbsExistsPred146) (A₀ • w.primeDef_126 p x) ≤
      g.β / sc.T ^ 9 + (g.β / sc.T ^ 9 + g.β / sc.T ^ 100) := by
    calc _ ≤ dist (((D.cur.k : ℝ≥0))⁻¹ • IsAbsExistsPred146) Af + dist Af (A₀ • w.primeDef_126 p x) := dist_triangle _ _ _
      _ ≤ _ := by rw [dist_comm] at core_arithmetic_eq_lem_3242; linarith
  have h_mvpoly_poly_mem_hyp_4 : g.β / D.MatrixLinearNs2022.MatrixLinearNs298 ≤ 1 := (div_le_one h_measurable_hyp_14).2 D.MatrixLinearNs2022.prop_fld_398
  have h_le_hyp_11280 : 1 / sc.T ^ 100 ≤ 1 / sc.T ^ 9 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
  have h_eq_hyp_32 : (0 : ℝ) ≤ 1 / sc.T ^ 9 := by positivity
  calc D.MatrixLinearNs2022.MatrixLinearNs298⁻¹ * dist (((D.cur.k : ℝ≥0))⁻¹ • IsAbsExistsPred146) (A₀ • w.primeDef_126 p x)
      ≤ D.MatrixLinearNs2022.MatrixLinearNs298⁻¹ * (g.β / sc.T ^ 9 + (g.β / sc.T ^ 9 + g.β / sc.T ^ 100)) :=
        mul_le_mul_of_nonneg_left h_eq_hyp_6180 (inv_nonneg.2 h_measurable_hyp_14.le)
    _ = g.β / D.MatrixLinearNs2022.MatrixLinearNs298 * (2 * (1 / sc.T ^ 9) + 1 / sc.T ^ 100) := by field_simp; ring
    _ ≤ 1 * (2 * (1 / sc.T ^ 9) + 1 / sc.T ^ 9) := by gcongr
    _ ≤ D.artinGaloisDef_346 := by
      rw [Data2.artinGaloisDef_346, show (-9 : ℤ) = -((9 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, ← one_div]
      linarith

theorem artin_galois_prop_of_log_lem_12 (u : 𝓞 L) (hu : ∀ v', D.MatrixLinearNs2022.τ • u ≠ (D.cur.cN v' : 𝓞 L))
    (hh : Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2) (v : C)
    (huv : p.1.ι (D.MatrixLinearNs2022.τ • u) = p.1.ι (D.MatrixLinearNs2022.τ • D.ul v)) (V₀ : towerBound → 𝓞 L) (h_step_hyp_53970 : Loc V₀)
    (hpr : card_abs_prod_le_lem (fun o => V₀ o ≠ D.MatrixLinearNs2022.V none o + u * D.MatrixLinearNs2022.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.ArtinGaloisNs2986 sc D.MatrixLinearNs2022.a (fun α => α.elim V₀ fun γ => w.artinGaloisDef_1058 1 (D.MatrixLinearNs2022.U γ)) x)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.MatrixLinearNs2022.MatrixLinearNs298) :
    t * norm_integral_eq_of_measurable_lem (w.primeDef_126 p x) ^ 2 - t * (norm_integral_eq_of_measurable_lem (w.primeDef_126 p x) + 1) * sc.T ^ (-8 : ℤ) ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 (D.IsConvexMeasureExistsPred2 v) (t • w.primeDef_126 p x) D.polynomialRingsDef_44 := by
  have hT := sc.artin_galois_le_lem_1846
  have hβ := g.val_fld_5168
  have h_measurable_hyp_14 : 0 < D.MatrixLinearNs2022.MatrixLinearNs298 := hβ.trans_le D.MatrixLinearNs2022.prop_fld_398
  have hg : (coreArithmeticDef_198 (D.MatrixLinearNs2022.τ • u)).det = 1 := by simp [coreArithmeticDef_198, Matrix.det_fin_two]
  have hA₀ : ((D.MatrixLinearNs2022.MatrixLinearNs298.toNNReal : ℝ≥0) : ℝ) = D.MatrixLinearNs2022.MatrixLinearNs298 := Real.coe_toNNReal _ h_measurable_hyp_14.le
  have ht' : t ≤ D.MatrixLinearNs2022.MatrixLinearNs298.toNNReal := by
    rw [← NNReal.coe_le_coe, hA₀]; exact ht
  have h_lt_hyp_660 : (0 : ℝ) < D.cur.k := by have := D.artin_galois_le_lem_962; positivity
  have he := D.artin_galois_prop_of_log_lem_16 u hu hh V₀ h_step_hyp_53970 hpr x hx
  have hcon := (w.res p).core_arithmetic_prop_of_matrix_det_lem D.cur.D D.artin_galois_le_lem_962 (fun v' => (D.cur.hR v').le) D.MatrixLinearNs2022.MatrixLinearNs298.toNNReal hg
    (D.artin_galois_eq_lem_6026 u v huv) (D.artin_galois_prop_lem_2318 u hu) (le_refl (2 * (D.MatrixLinearNs2022.R₀ + 3)))
    (D.ord v (2 * (D.MatrixLinearNs2022.R₀ + 3))) he ht'
  refine le_trans ?_ hcon
  set f := D.cur.D.matrixLinearDef_38.convex_measure_eq_lem_120 (matrixMatrixDef_62 (toF (𝔽 := L) (coreArithmeticDef_198 (D.MatrixLinearNs2022.τ • u))))
  have core_arithmetic_eq_zero_lem_46 : matrixMatrixDef_62 (toF (𝔽 := L) (coreArithmeticDef_198 (D.MatrixLinearNs2022.τ • u))) ≠ 0 := by
    rw [D.artin_galois_prop_lem_1446 u]; simp
  have h_eq_hyp_4374 : norm_integral_eq_of_measurable_lem ((w.res p).coreArithmeticDef_1930 D.cur.D.matrixLinearDef_38) = norm_integral_eq_of_measurable_lem f := (w.res p).core_arithmetic_eq_lem_15766 D.cur.D.matrixLinearDef_38 core_arithmetic_eq_zero_lem_46
  rw [h_eq_hyp_4374, hA₀]
  have hFa : D.MatrixLinearNs2022.MatrixLinearNs298 * norm_integral_eq_of_measurable_lem (w.primeDef_126 p x) - (g.β / sc.T ^ 9 + g.β / sc.T ^ 100) ≤ norm_integral_eq_of_measurable_lem f / D.cur.k := by
    have h1 := CoreArithmeticNs24.combinatorics_graph_le_lem_1850 (D.MatrixLinearNs2022.MatrixLinearNs298.toNNReal • w.primeDef_126 p x)
      ((w.res p).primeDef_126 (((D.cur.k : ℝ≥0))⁻¹ • f))
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_6884, hA₀, ((w.res p).convex_measure_eq_lem_1674 _).2, CoreArithmeticNs3666.convex_measure_eq_lem_6884, NNReal.coe_inv, NNReal.coe_natCast,
      dist_comm] at h1
    have h2 : (D.cur.k : ℝ)⁻¹ * norm_integral_eq_of_measurable_lem f = norm_integral_eq_of_measurable_lem f / D.cur.k := by rw [inv_mul_eq_div]
    linarith
  exact artin_galois_le_lem_1200 t.2 (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _) hT hβ D.MatrixLinearNs2022.prop_fld_398 D.artin_galois_le_lem_1336 rfl rfl hFa

end Data2

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs650
