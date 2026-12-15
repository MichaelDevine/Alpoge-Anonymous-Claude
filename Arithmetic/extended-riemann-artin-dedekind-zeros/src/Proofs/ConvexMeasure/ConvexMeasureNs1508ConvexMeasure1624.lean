module
public import Proofs.ConvexMeasure.FilterConvexMeasure206
public import Proofs.ConvexMeasure.ConvexMeasureNs470ConvexMeasure280

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs1508

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter
open ArtinDedekindLSeries.ConvexMeasureNs470

private theorem convex_measure_prop_lem_1624 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {Θ : ℝ} {κ m : ℕ} {Q : Fin (m + 1) → ℕ}
    [∀ i, NeZero (Q i)] {a : ℕ → ℝ → ℝ≥0} (J : ∀ i, w.ConvexMeasureNs1206 sc (Q i) a) (B : towerBound → MatrixLinearNs796 (κ := κ) Q)
    (hB : MatrixLinearNs1134 B) (hΘ : 100 ≤ Θ) (h_le_hyp_1160 : Θ ^ 40 ≤ sc.T) (h_le_hyp_6188 : (m : ℝ) ≤ Θ)
    (hN1 : (1 : ℝ) ≤ ((Fintype.card (MatrixLinearNs1586 κ m) + 1 : ℕ) : ℝ))
    (prop_fld_854 : ((Fintype.card (MatrixLinearNs1586 κ m) + 1 : ℕ) : ℝ) ≤ 3 * Θ ^ 2) (he : sc.e ≤ (sc.T ^ 2)⁻¹)
    (hΛ : sc.G ^ 14 ≤ sc.ω.Λ) :
    w.ConvexMeasureNs14 ((ConvexMeasureNs1988.smul ((5 * m : ℕ) : ℝ≥0)
        (ConvexMeasureNs1988.coreArithmeticDef_34 fun α : MatrixLinearNs1586 κ m => (J α.2).toArtinGaloisNs814.toConvexMeasureNs1988)).Y B) (sc.G ^ 10) (sc.G ^ 10) (100 / sc.T) := by
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_hyp_47444 : sc.T ≤ sc.G := sc.polynomial_rings_le_lem_1844
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < sc.T := by linarith
  have val_fld_2938 : (1 : ℝ) ≤ sc.G := by linarith
  have h_le_hyp_13324 : Θ ≤ sc.G := by
    have : Θ ≤ Θ ^ 40 := le_self_pow₀ h_le_hyp_10286 (by norm_num)
    linarith
  have he₀ : 0 < (sc.T ^ 2)⁻¹ := by positivity
  have h_step_hyp_42998 : ∀ α, MatrixLinearNs1134 (fun o => B o α) := AnalyticZeroFree.convex_measure_prop_of_zmod_lem_206 (X := fun α o => B o α) hB
  obtain ⟨h_step_hyp_15678, hS1, h_le_hyp_1782, h_le_hyp_7142, he1, val_fld_1682⟩ := abelian_heights_le_lem_248 (K := ((1 : ℝ≥0) : ℝ)) hΘ h_le_hyp_1160 h_step_hyp_47444 hN1 prop_fld_854
    (by simp) (by simpa using h_le_hyp_10286)
  have hP := convex_measure_prop_of_card_lem_10 (fun α : MatrixLinearNs1586 κ m => (J α.2).Y fun o => B o α) (fun _ => 1) 1 le_rfl
    (fun _ => le_rfl) sc.ω val_fld_2938 he₀ h_step_hyp_15678 (fun α => (J α.2).mean _ (h_step_hyp_42998 α))
    (fun α => CombinatoricsGraphNs232.ConvexMeasureNs14.mono w ((J α.2).approx _ (h_step_hyp_42998 α)) le_rfl le_rfl he) (h_le_hyp_7142.trans hΛ)
  simp only [one_smul] at hP
  have h_step_hyp_29356 := convex_measure_prop_lem_280 hP ((5 * m : ℕ) : ℝ≥0)
  have h5 : (((5 * m : ℕ) : ℝ≥0) : ℝ) ≤ 5 * Θ := by push_cast; linarith
  have h_le_hyp_7904 : (0 : ℝ) ≤ (((5 * m : ℕ) : ℝ≥0) : ℝ) := by positivity
  have h_eq_hyp_2620 : ∀ j k : ℕ, j ≤ k → sc.G ^ j ≤ sc.G ^ k := fun j k h => pow_le_pow_right₀ val_fld_2938 h
  have hS0 : 0 ≤ 2 * (((Fintype.card (MatrixLinearNs1586 κ m) + 1 : ℕ) : ℝ) * (((1 : ℝ≥0) : ℝ) * sc.G + 2)) := by positivity
  refine CombinatoricsGraphNs232.ConvexMeasureNs14.mono w h_step_hyp_29356 ?_ ?_ ?_
  · calc (((5 * m : ℕ) : ℝ≥0) : ℝ) * (2 * (((Fintype.card (MatrixLinearNs1586 κ m) + 1 : ℕ) : ℝ) * (((1 : ℝ≥0) : ℝ) * sc.G + 2)))
        ≤ (5 * Θ) * (2 * (sc.G ^ 2 / 100)) := by gcongr
      _ ≤ sc.G * sc.G ^ 2 := by nlinarith
      _ = sc.G ^ 3 := by ring
      _ ≤ sc.G ^ 10 := h_eq_hyp_2620 3 10 (by norm_num)
  · have h_ne_zero_hyp_280 : 0 ≤ ((Fintype.card (MatrixLinearNs1586 κ m) + 1 : ℕ) : ℝ) * (((1 : ℝ≥0) : ℝ) * sc.G) +
        2000 * ((Fintype.card (MatrixLinearNs1586 κ m) + 1 : ℕ) : ℝ) *
        (((Fintype.card (MatrixLinearNs1586 κ m) + 1 : ℕ) : ℝ) * (((1 : ℝ≥0) : ℝ) * sc.G + 2)) *
        Real.log (2 * (((Fintype.card (MatrixLinearNs1586 κ m) + 1 : ℕ) : ℝ) * (((1 : ℝ≥0) : ℝ) * sc.G + 2)) /
          (((1 : ℝ≥0) : ℝ) * (sc.T ^ 2)⁻¹)) := by
      positivity
    calc _ ≤ (5 * Θ) * sc.G ^ 8 := mul_le_mul h5 h_le_hyp_1782 h_ne_zero_hyp_280 (by positivity)
      _ ≤ sc.G ^ 2 * sc.G ^ 8 := by
          gcongr
          nlinarith
      _ = sc.G ^ 10 := by ring
  · calc (((5 * m : ℕ) : ℝ≥0) : ℝ) * (20 * ((Fintype.card (MatrixLinearNs1586 κ m) + 1 : ℕ) : ℝ) *
          (((1 : ℝ≥0) : ℝ) * (sc.T ^ 2)⁻¹))
        ≤ (5 * Θ) * (20 * ((Fintype.card (MatrixLinearNs1586 κ m) + 1 : ℕ) : ℝ) * (((1 : ℝ≥0) : ℝ) * (sc.T ^ 2)⁻¹)) := by
          gcongr
      _ = 100 * Θ * ((Fintype.card (MatrixLinearNs1586 κ m) + 1 : ℕ) : ℝ) * (((1 : ℝ≥0) : ℝ) * (sc.T ^ 2)⁻¹) := by ring
      _ ≤ 1 / sc.T := he1
      _ ≤ 100 / sc.T := by gcongr; norm_num

private theorem finrank_abs_le_lem_12 {MatrixLinearNs730 : ℝ} {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {Θ : ℝ} {κ m : ℕ} {ϖ : ℝ≥0} {R : ℕ}
    {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] {a : ℕ → ℝ → ℝ≥0} (J : ∀ i, w.ConvexMeasureNs1206 sc (Q i) a)
    (B : towerBound → MatrixLinearNs796 (κ := κ) Q) (hB : MatrixLinearNs1134 B)
    (hCf : ∀ (hasDerivDef_8 : Fin 3 → w.A.M.F) (R₀ : ℕ) (hz : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (hasDerivDef_8 v) R₀), (∀ v, w.A.ConvexMeasureReductionNs2 (hasDerivDef_8 v)) →
      1 ≤ R₀ →
      w.d.D ((PolynomialRingsNs52.injDef_72 inj_eq_lem_582 hasDerivDef_8 R₀ hz).matrixLinearDef_38.convex_measure_eq_lem_120 ((((1, 0) : ℤ × ℤ).1 : ℚ), (((1, 0) : ℤ × ℤ).2 : ℚ))) ≤
        ∑ v, w.d.D (hasDerivDef_8 v) + MatrixLinearNs730 * (R₀ : ℝ) ^ 2)
    (h_ne_zero_hyp_1842 : 0 ≤ MatrixLinearNs730) (h_le_hyp_13460 : MatrixLinearNs730 ≤ sc.G) (hΘ : 100 ≤ Θ) (h_le_hyp_1160 : Θ ^ 40 ≤ sc.T) (hm : 1 ≤ m)
    (h_le_hyp_6188 : (m : ℝ) ≤ Θ) (hN1 : (1 : ℝ) ≤ ((Fintype.card (MatrixLinearNs1586 κ m) + 1 : ℕ) : ℝ))
    (prop_fld_854 : ((Fintype.card (MatrixLinearNs1586 κ m) + 1 : ℕ) : ℝ) ≤ 3 * Θ ^ 2) (he : sc.e ≤ (sc.T ^ 2)⁻¹)
    (hΛ : sc.G ^ 14 ≤ sc.ω.Λ) (h_le_hyp_1090 : sc.T ≤ ϖ) (h_le_hyp_3638 : (ϖ : ℝ) * sc.G ^ 2 ≤ R) (h_le_hyp_11810 : (R : ℝ) ≤ sc.G ^ 4) :
    w.ConvexMeasureNs14 ((convexMeasureDef_876 ϖ R fun v => convexMeasureDef_134 (κ := κ) J v).Y B) (sc.G ^ 10) (sc.G ^ 10) (100 / sc.T) := by
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_hyp_47444 : sc.T ≤ sc.G := sc.polynomial_rings_le_lem_1844
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < sc.T := by linarith
  have val_fld_2938 : (1 : ℝ) ≤ sc.G := by linarith
  have h_ne_zero_hyp_1506 : 0 < sc.G := by linarith
  have val_fld_4718 : 100 ≤ sc.G ^ 2 := by nlinarith
  have he₀ : 0 < (sc.T ^ 2)⁻¹ := by positivity
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨h_step_hyp_13530, hS2, h_step_hyp_49376, h_step_hyp_6306, matrix_linear_eq_lem_6442, polynomial_rings_mem_of_mvpoly_poly_lem_170⟩ := abelian_heights_le_lem_248 (K := ((m : ℝ≥0) : ℝ)) hΘ h_le_hyp_1160 h_step_hyp_47444 hN1 prop_fld_854
    (by simpa using hm1) (by simpa using h_le_hyp_6188)
  have hK : (1 : ℝ≥0) ≤ (m : ℝ≥0) := by exact_mod_cast hm
  have hfin := convex_measure_prop_of_card_lem_6 (σ := MatrixLinearNs1586 κ m) (q := fun α => Q α.2) (fun α => J α.2)
    (fun α => (m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) (m : ℝ≥0) hK (fun α => tsub_le_self) he₀ he h_step_hyp_13530 (h_step_hyp_6306.trans hΛ)
  have hinf := convex_measure_prop_of_card_lem_6 (σ := MatrixLinearNs1586 κ m) (q := fun α => Q (Fin.rev α.2)) (fun α => J (Fin.rev α.2))
    (fun α => (m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) (m : ℝ≥0) hK (fun α => tsub_le_self) he₀ he h_step_hyp_13530 (h_step_hyp_6306.trans hΛ)
  set N₁ : ℝ := ((Fintype.card (MatrixLinearNs1586 κ m) + 1 : ℕ) : ℝ) with hN₁
  set K₁ : ℝ := ((m : ℝ≥0) : ℝ) with hK₁
  set CoreArithmeticNs3162 : ℝ := 2 * (N₁ * (K₁ * sc.G + 2)) with h_step_hyp_29856
  set PolynomialRingsNs1632 : ℝ := N₁ * (K₁ * sc.G) + 2000 * N₁ * (N₁ * (K₁ * sc.G + 2)) *
    Real.log (2 * (N₁ * (K₁ * sc.G + 2)) / (K₁ * (sc.T ^ 2)⁻¹)) with h_step_hyp_15138
  set op : ℝ := 20 * N₁ * (K₁ * (sc.T ^ 2)⁻¹) with complex_analytic_eq_lem_858
  have h_eq_hyp_4374 : ∀ v : Node2, PolynomialRingsNs52.WittSubspaceNs42 (convexMeasureDef_134 (κ := κ) J v) CoreArithmeticNs3162 PolynomialRingsNs1632 op := by
    intro v
    cases v with
    | none => exact PolynomialRingsNs52.convex_measure_prop_lem_496 (matrix_linear_eq_of_bij_lem bij_zmod_eq_lem_4) hinf
    | some b => exact PolynomialRingsNs52.convex_measure_prop_lem_496 (matrix_linear_eq_of_bij_lem (bij_prop_lem_62 b)) hfin
  have hK0 : 0 ≤ K₁ := by positivity
  have h_le_hyp_11154 : 0 ≤ CoreArithmeticNs3162 := by positivity
  have h_le_hyp_12130 : 0 ≤ PolynomialRingsNs1632 := by positivity
  have h_le_hyp_6662 : 0 ≤ op := by positivity
  have hz : ∀ i : Fin 3, PolynomialRingsNs52.WittSubspaceNs42 (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 (injAbsDef_2 i)) (convexMeasureDef_134 (κ := κ) J (injAbsDef_2 i)))
      (4 * CoreArithmeticNs3162) (4 * PolynomialRingsNs1632) (4 * op) := by
    intro i X hX
    have h := convex_measure_prop_lem_280 (h_eq_hyp_4374 (injAbsDef_2 i) X hX) (mvpolyPolyDef_574 (injAbsDef_2 i))
    have h_step_hyp_22396 : ((mvpolyPolyDef_574 (injAbsDef_2 i) : ℝ≥0) : ℝ) ≤ 4 := by
      fin_cases i <;> simp [mvpolyPolyDef_574, injAbsDef_2] <;> norm_num
    exact CombinatoricsGraphNs232.ConvexMeasureNs14.mono w h (by gcongr) (by gcongr) (by gcongr)
  have h_le_hyp_8192 : (1 : ℝ) ≤ ϖ := by linarith
  have h_step_hyp_49914 : (1 : ℝ≥0) ≤ ϖ := by exact_mod_cast h_le_hyp_8192
  have h_ne_zero_hyp_1776 : (0 : ℝ) < ϖ := by linarith
  have h_step_hyp_55864 : 4 * op ≤ 1 / sc.T := by
    have hx : 0 ≤ N₁ * (K₁ * (sc.T ^ 2)⁻¹) := by positivity
    have e1 : 4 * op = 80 * (N₁ * (K₁ * (sc.T ^ 2)⁻¹)) := by rw [complex_analytic_eq_lem_858]; ring
    have e2 : 100 * Θ * N₁ * (K₁ * (sc.T ^ 2)⁻¹) = (100 * Θ) * (N₁ * (K₁ * (sc.T ^ 2)⁻¹)) := by ring
    have h3 : 80 * (N₁ * (K₁ * (sc.T ^ 2)⁻¹)) ≤ (100 * Θ) * (N₁ * (K₁ * (sc.T ^ 2)⁻¹)) :=
      mul_le_mul_of_nonneg_right (by linarith) hx
    linarith
  have val_fld_5822 : 1 / sc.T ≤ 1 := by rw [div_le_one val_fld_2864]; linarith
  have h_le_hyp_14220 : (ϖ : ℝ) * (4 * CoreArithmeticNs3162 + 4 * op) + 4 ≤ R := by
    have h1 : 4 * CoreArithmeticNs3162 + 4 * op + 4 ≤ sc.G ^ 2 := by
      have : 4 * CoreArithmeticNs3162 = 8 * (N₁ * (K₁ * sc.G + 2)) := by rw [h_step_hyp_29856]; ring
      linarith
    have h2 : (ϖ : ℝ) * (4 * CoreArithmeticNs3162 + 4 * op + 4) ≤ ϖ * sc.G ^ 2 := mul_le_mul_of_nonneg_left h1 h_ne_zero_hyp_1776.le
    have e : (ϖ : ℝ) * (4 * CoreArithmeticNs3162 + 4 * op + 4) = ϖ * (4 * CoreArithmeticNs3162 + 4 * op) + 4 * ϖ := by ring
    linarith
  obtain ⟨hasDerivDef_8, hzI, h_step_hyp_51068, h_step_hyp_24056, -, h_mem_hyp_2010⟩ := PolynomialRingsNs52.convex_measure_prop_of_inj_lem_6 (k := 3) (by norm_num) inj_eq_lem_582 h_step_hyp_49914
    (R₀ := R) (z := fun i => ConvexMeasureNs1988.smul (mvpolyPolyDef_574 (injAbsDef_2 i)) (convexMeasureDef_134 (κ := κ) J (injAbsDef_2 i))) hz h_le_hyp_14220 B hB
  have matrix_linear_exists_lem_288 : PolynomialRingsNs52.IsInjNeZeroPred (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by norm_num, fun v => by simp⟩
  have hA := h_mem_hyp_2010 (1, 0) matrix_linear_exists_lem_288 B hB
  have val_fld_2980 := convex_measure_prop_lem_280 hA 3
  have hR1 : 1 ≤ R := by
    have : (1 : ℝ) ≤ R := le_trans (one_le_mul_of_one_le_of_one_le h_le_hyp_8192 (by linarith)) h_le_hyp_3638
    exact_mod_cast this
  have h_step_hyp_26934 := hCf hasDerivDef_8 R hzI h_step_hyp_51068 hR1
  have h_step_hyp_19020 : ((3 : ℝ≥0) : ℝ) = 3 := by norm_num
  refine CombinatoricsGraphNs232.ConvexMeasureNs14.mono w val_fld_2980 ?_ ?_ ?_
  · have h1 : (R : ℝ) / ϖ ≤ R := div_le_self (by positivity) h_le_hyp_8192
    have h2 : (5 : ℝ) / ϖ ≤ 5 := div_le_self (by norm_num) h_le_hyp_8192
    have h4 : 100 * sc.G ^ 4 ≤ sc.G * sc.G ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h5 : sc.G ^ 5 ≤ sc.G ^ 10 := pow_le_pow_right₀ val_fld_2938 (by norm_num)
    have matrix_linear_eq_lem_8308 : sc.G ^ 5 = sc.G * sc.G ^ 4 := by ring
    have core_arithmetic_eq_lem_23628 : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ val_fld_2938
    rw [h_step_hyp_19020]
    linarith
  · have hsum : ∑ v, w.d.D (hasDerivDef_8 v) ≤ 3 * (ϖ * (4 * PolynomialRingsNs1632)) := by
      rw [Fin.sum_univ_three]
      linarith [h_step_hyp_24056 0, h_step_hyp_24056 1, h_step_hyp_24056 2]
    have h_step_hyp_14068 : (0 : ℝ) ≤ R := by positivity
    have h_le_hyp_668 : MatrixLinearNs730 * (R : ℝ) ^ 2 ≤ sc.G ^ 9 := by
      have h_eq_hyp_1778 : (R : ℝ) ^ 2 ≤ sc.G ^ 8 := by
        calc (R : ℝ) ^ 2 ≤ (sc.G ^ 4) ^ 2 := pow_le_pow_left₀ h_step_hyp_14068 h_le_hyp_11810 2
          _ = sc.G ^ 8 := by ring
      calc MatrixLinearNs730 * (R : ℝ) ^ 2 ≤ sc.G * sc.G ^ 8 := mul_le_mul h_le_hyp_13460 h_eq_hyp_1778 (by positivity) h_ne_zero_hyp_1506.le
        _ = sc.G ^ 9 := by ring
    have e : ((3 : ℝ≥0) : ℝ) * (w.d.D ((PolynomialRingsNs52.injDef_72 inj_eq_lem_582 hasDerivDef_8 R hzI).matrixLinearDef_38.convex_measure_eq_lem_120
        ((((1, 0) : ℤ × ℤ).1 : ℚ), (((1, 0) : ℤ × ℤ).2 : ℚ))) / (((3 : ℕ) : ℝ) * ϖ)) =
        w.d.D ((PolynomialRingsNs52.injDef_72 inj_eq_lem_582 hasDerivDef_8 R hzI).matrixLinearDef_38.convex_measure_eq_lem_120
        ((((1, 0) : ℤ × ℤ).1 : ℚ), (((1, 0) : ℤ × ℤ).2 : ℚ))) / ϖ := by
      rw [h_step_hyp_19020]
      push_cast
      field_simp
    rw [e, div_le_iff₀ h_ne_zero_hyp_1776]
    have a1 : (ϖ : ℝ) * (4 * PolynomialRingsNs1632) ≤ ϖ * (4 * sc.G ^ 8) := mul_le_mul_of_nonneg_left (by linarith) h_ne_zero_hyp_1776.le
    have a2 : sc.G ^ 9 ≤ ϖ * sc.G ^ 9 := le_mul_of_one_le_left (by positivity) h_le_hyp_8192
    have a3 : 12 * sc.G ^ 8 + sc.G ^ 9 ≤ sc.G ^ 10 := by
      have mvpoly_poly_eq_lem_1986 : 100 * sc.G ^ 8 ≤ sc.G * sc.G ^ 8 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have polynomial_rings_eq_lem_4406 : 100 * sc.G ^ 9 ≤ sc.G * sc.G ^ 9 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have core_arithmetic_eq_lem_2660 : sc.G ^ 9 = sc.G * sc.G ^ 8 := by ring
      have artin_galois_ne_zero_lem_828 : sc.G ^ 10 = sc.G * sc.G ^ 9 := by ring
      have polynomial_rings_eq_lem_3516 : 0 ≤ sc.G ^ 8 := by positivity
      linarith
    have polynomial_rings_le_lem_1128 : (ϖ : ℝ) * (12 * sc.G ^ 8 + sc.G ^ 9) ≤ ϖ * sc.G ^ 10 := mul_le_mul_of_nonneg_left a3 h_ne_zero_hyp_1776.le
    have e2 : 3 * ((ϖ : ℝ) * (4 * sc.G ^ 8)) + ϖ * sc.G ^ 9 = ϖ * (12 * sc.G ^ 8 + sc.G ^ 9) := by ring
    have matrix_linear_eq_lem_9940 : sc.G ^ 10 * (ϖ : ℝ) = ϖ * sc.G ^ 10 := by ring
    linarith
  · have h1 : (10 : ℝ) / ϖ ≤ 10 / sc.T := div_le_div_of_nonneg_left (by norm_num) val_fld_2864 h_le_hyp_1090
    have h2 : 3 * (1 / sc.T + 10 / sc.T) = 33 / sc.T := by ring
    have h3 : 33 / sc.T ≤ 100 / sc.T := div_le_div_of_nonneg_right (by norm_num) val_fld_2864.le
    rw [h_step_hyp_19020]
    linarith

theorem log_le_lem_1194 : ∃ c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs1330 c sc g →
    ∀ Θ : ℝ, 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ κ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (ϖ : ℝ≥0) (R : ℕ), sc.T ≤ ϖ → (ϖ : ℝ) ≤ g.β * sc.T → (ϖ : ℝ) * sc.G ^ 2 ≤ R →
      (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], ConvexMeasureNs1216 ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (J : ∀ i, w.ConvexMeasureNs1206 sc (Q i) a) (B : towerBound → MatrixLinearNs796 (κ := κ) Q), MatrixLinearNs1134 B →
      w.ConvexMeasureNs14 ((convexMeasureDef_876 ϖ R fun v => convexMeasureDef_134 (κ := κ) J v).Y B) (sc.G ^ 10) (sc.G ^ 10) (100 / sc.T) ∧
      w.ConvexMeasureNs14 ((ConvexMeasureNs1988.smul ((5 * m : ℕ) : ℝ≥0)
        (ConvexMeasureNs1988.coreArithmeticDef_34 fun α : MatrixLinearNs1586 κ m => (J α.2).toArtinGaloisNs814.toConvexMeasureNs1988)).Y B) (sc.G ^ 10) (sc.G ^ 10) (100 / sc.T) := by
  obtain ⟨MatrixLinearNs730, h_ne_zero_hyp_1842, hCf⟩ := sum_le_lem_432
  refine ⟨40 + ⌈MatrixLinearNs730⌉₊, ?_⟩
  intro w sc g h_le_hyp_8786 Θ hΘ prop_fld_1586 κ m hm h_le_hyp_6188 h_le_hyp_4042 ϖ R h_le_hyp_1090 h_le_hyp_4038 h_le_hyp_3638 h_le_hyp_11810 Q _ hQ h_log_le_hyp_894 a J B hB
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_hyp_1160 : Θ ^ 40 ≤ sc.T := (pow_le_pow_right₀ h_le_hyp_10286 (by omega)).trans prop_fld_1586
  have h_step_hyp_47444 : sc.T ≤ sc.G := sc.polynomial_rings_le_lem_1844
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < sc.T := by linarith
  have val_fld_2938 : (1 : ℝ) ≤ sc.G := by linarith
  have h_ne_zero_hyp_1506 : 0 < sc.G := by linarith
  have h_le_hyp_13324 : Θ ≤ sc.G := by
    have : Θ ≤ Θ ^ 40 := le_self_pow₀ h_le_hyp_10286 (by norm_num)
    linarith
  have h_le_hyp_13460 : MatrixLinearNs730 ≤ sc.G := by
    have h1 : MatrixLinearNs730 ≤ ((40 + ⌈MatrixLinearNs730⌉₊ : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil MatrixLinearNs730]
    have h2 : ((40 + ⌈MatrixLinearNs730⌉₊ : ℕ) : ℝ) ≤ (100 : ℝ) ^ (40 + ⌈MatrixLinearNs730⌉₊) := by
      exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 100) : 40 + ⌈MatrixLinearNs730⌉₊ < 100 ^ (40 + ⌈MatrixLinearNs730⌉₊)).le
    have h3 : (100 : ℝ) ^ (40 + ⌈MatrixLinearNs730⌉₊) ≤ Θ ^ (40 + ⌈MatrixLinearNs730⌉₊) := pow_le_pow_left₀ (by norm_num) hΘ _
    linarith
  have he : sc.e ≤ (sc.T ^ 2)⁻¹ := by
    have h1 := h_le_hyp_8786.exp_eventually_lem_18.1.1
    have h2 : sc.T ^ 2 ≤ sc.T ^ (40 + ⌈MatrixLinearNs730⌉₊) := pow_le_pow_right₀ (by linarith) (by omega)
    exact h1.trans (inv_anti₀ (by positivity) h2)
  have he₀ : 0 < (sc.T ^ 2)⁻¹ := by positivity
  have hΛ : sc.G ^ 14 ≤ sc.ω.Λ := (pow_le_pow_right₀ val_fld_2938 (by omega)).trans h_le_hyp_8786.prop_fld_1558
  have hcard : ((Fintype.card (MatrixLinearNs1586 κ m) + 1 : ℕ) : ℝ) = κ * (m + 1) + 1 := by
    simp [MatrixLinearNs1586, Fintype.card_prod, Fintype.card_fin]
  have hN1 : (1 : ℝ) ≤ ((Fintype.card (MatrixLinearNs1586 κ m) + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_add_left 1 _
  have prop_fld_854 : ((Fintype.card (MatrixLinearNs1586 κ m) + 1 : ℕ) : ℝ) ≤ 3 * Θ ^ 2 := by
    rw [hcard]
    have h_le_hyp_5262 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
    nlinarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h_step_hyp_42998 : ∀ α, MatrixLinearNs1134 (fun o => B o α) := AnalyticZeroFree.convex_measure_prop_of_zmod_lem_206 (X := fun α o => B o α) hB
  exact ⟨finrank_abs_le_lem_12 J B hB (hCf w) h_ne_zero_hyp_1842 h_le_hyp_13460 hΘ h_le_hyp_1160 hm h_le_hyp_6188 hN1 prop_fld_854 he hΛ h_le_hyp_1090 h_le_hyp_3638 h_le_hyp_11810,
    convex_measure_prop_lem_1624 J B hB hΘ h_le_hyp_1160 h_le_hyp_6188 hN1 prop_fld_854 he hΛ⟩

end ArtinDedekindLSeries.Filter.ConvexMeasureNs1508
