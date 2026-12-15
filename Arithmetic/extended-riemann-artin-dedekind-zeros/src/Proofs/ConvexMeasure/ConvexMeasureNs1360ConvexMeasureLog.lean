module

public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330
public import Proofs.ConvexMeasure.ConvexMeasureNs1132ConvexMeasureEq
public import Proofs.ConvexMeasure.ArtinGaloisNs2342LogCardLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasure1572
public import Proofs.ConvexMeasure.MatrixLinearNs370OrderConvexMeasureLePart2
public import Proofs.ConvexMeasure.ConvexMeasureNs1308DerivNormLePart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs1360

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

theorem convex_measure_prop_of_log_lem_10 : ∃ C c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs1330 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl val_fld_1420 : ℕ),
      ConvexMeasureNs2232 C c sc g ε Θ r κ m N ϖ i₀ kl val_fld_1420 →
    ∀ 𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ), ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)],
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : MatrixLinearNs1586 κ m, w.ConvexMeasureNs1206 sc (Q α.2) (IsSumZmodLePred g i₀ kl val_fld_1420 α),
    ∀ X : towerBound → MatrixLinearNs2330 𝓔 N, MatrixLinearNs1134 X →
      norm_integral_eq_of_measurable_lem ((IsPolynomialRingsLtPred96 (N := N) 𝓔 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y X) ≤ sc.T ^ (1 / 1000 : ℝ) := by
  refine ⟨0, 5000, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl val_fld_1420 hS 𝓔 Q _ hQ J X hX
  classical
  have hΘ : (100 : ℝ) ≤ Θ := hS.core_arithmetic_le_lem_686
  have h_exp_le_hyp_2 : Θ ^ 5000 ≤ sc.T := hS.prop_fld_538
  have val_fld_2864 : 0 ≤ sc.T := le_trans (pow_nonneg (by linarith) _) h_exp_le_hyp_2
  have matrix_linear_exists_lem_1318 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg val_fld_2864 _
  have matrix_linear_prop_lem_1010 : 4 * Θ ^ 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (4 * Θ ^ 4) ^ 1000 ≤ Θ ^ 5000 := by
      have e1 : (4 * Θ ^ 4) ^ 1000 = 4 ^ 1000 * Θ ^ 4000 := by ring
      have e2 : Θ ^ 5000 = Θ ^ 1000 * Θ ^ 4000 := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by linarith) 1000) (by positivity)
    have h2 : (0 : ℝ) ≤ 4 * Θ ^ 4 := by positivity
    have h3 : ((4 * Θ ^ 4) ^ (1000 : ℕ)) ^ ((1000 : ℕ) : ℝ)⁻¹ = 4 * Θ ^ 4 :=
      Real.pow_rpow_inv_natCast h2 (by norm_num)
    calc 4 * Θ ^ 4 = ((4 * Θ ^ 4) ^ (1000 : ℕ)) ^ ((1000 : ℕ) : ℝ)⁻¹ := h3.symm
      _ ≤ sc.T ^ ((1000 : ℕ) : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) (h1.trans h_exp_le_hyp_2) (by positivity)
      _ = sc.T ^ (1 / 1000 : ℝ) := by norm_num
  have hcard : (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) ≤ Θ ^ 4 := by
    have hm : (m : ℝ) ≤ r := by exact_mod_cast hS.prop_fld_800
    have h1 : (κ : ℝ) * ((m : ℝ) + 1) ≤ Θ * (2 * Θ) :=
      mul_le_mul hS.val_fld_5624 (by linarith [hS.r_le]) (by positivity) (by linarith)
    have h2 : Θ ^ 2 * 2 ≤ Θ ^ 2 * Θ ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg Θ)
    simp only [MatrixLinearNs1586, Fintype.card_prod, Fintype.card_fin]
    push_cast
    nlinarith
  have diff_on_diff_exists_lem_8 : Real.log (Fintype.card (MatrixLinearNs796 (κ := κ) Q)) ≤
      Fintype.card (MatrixLinearNs1586 κ m) * (sc.T ^ (1 / 1000 : ℝ) / 2) := by
    simp only [MatrixLinearNs796, Fintype.card_pi, ZMod.card]
    push_cast
    rw [Real.log_prod (fun α _ => Nat.cast_ne_zero.mpr (NeZero.ne (Q α.2)))]
    calc ∑ α : MatrixLinearNs1586 κ m, Real.log (Q α.2 : ℝ) ≤ ∑ _α : MatrixLinearNs1586 κ m, sc.T ^ (1 / 1000 : ℝ) / 2 :=
          Finset.sum_le_sum fun α _ => hQ α.2
      _ = Fintype.card (MatrixLinearNs1586 κ m) * (sc.T ^ (1 / 1000 : ℝ) / 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  by_cases hC : ∃ C : towerBound → MatrixLinearNs796 (κ := κ) Q, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 C X)
  · obtain ⟨C, hCX⟩ := hC
    have e := ConvexMeasureNs1988.convex_measure_eq_lem_4878 (PolynomialRingsNs52.convex_measure_prop_lem_130 1 Prod.fst
      (PolynomialRingsNs52.tensorLiouvilleDef_10 (fun p : MatrixLinearNs796 (κ := κ) Q × MatrixLinearNs2330 𝓔 N => convexMeasureDef_326 1 p.1 p.2) convex_measure_prop_lem_1638
        (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988))) C X hCX
    unfold IsPolynomialRingsLtPred96
    rw [e]
    have hB : MatrixLinearNs1134 fun o => convexMeasureDef_326 (𝓔 := 𝓔) (N := N) 1 (C o) (X o) :=
      PolynomialRingsNs52.convex_measure_eq_lem_5558 convex_measure_prop_lem_1638 (mvpoly_poly_eq_lem_28 C X) hCX
    have hpi := ConvexMeasureNs1132.convex_measure_prop_lem_132 hE.polynomial_rings_exists_lem_300 hS J _ hB
    have h_eq_hyp_7768 : MatrixLinearNs1134 C := (convex_measure_iff_lem_102.1 hCX).1
    have hF := ArtinGaloisNs2342.log_card_le_lem w.A.toConvexMeasureNs210 h_eq_hyp_7768 (Z := C) (fun _ _ h => h)
    have val_fld_2760 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 C) ≤ sc.T ^ (1 / 1000 : ℝ) / 2 := by
      have h1 : Real.log (Fintype.card (MatrixLinearNs796 (κ := κ) Q)) ≤ (sc.T ^ (1 / 1000 : ℝ) / 2) ^ 2 := by
        have := mul_le_mul_of_nonneg_right (hcard.trans (by linarith : Θ ^ 4 ≤ sc.T ^ (1 / 1000 : ℝ) / 2))
          (by positivity : (0 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) / 2)
        nlinarith
      nlinarith [convex_measure_eq_zero_lem_728 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 C)]
    have h_step_hyp_38574 : ∀ u : w.A.M.F, norm_integral_eq_of_measurable_lem (absDef_484 X u) ≤ norm_integral_eq_of_measurable_lem u := by
      intro u
      have h := ConvexMeasureNs1908.convex_measure_le_lem_992 (W := w.A.toConvexMeasureNs210) X u 0
      rw [ConvexMeasureNs1308.convex_measure_eq_lem_4636 (PolynomialRingsNs52.convex_measure_eq_lem_4236 X)] at h
      unfold norm_integral_eq_of_measurable_lem
      exact h
    refine (h_step_hyp_38574 _).trans ((ConvexMeasureNs1482.ConvexMeasureNs1524.convex_measure_le_lem_1508 _ _).trans ?_)
    rw [convex_measure_eq_lem_6884, NNReal.coe_one, one_mul]
    have h_step_hyp_50034 : norm_integral_eq_of_measurable_lem ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y fun o => convexMeasureDef_326 (𝓔 := 𝓔) (N := N) 1 (C o) (X o)) ≤
        Θ ^ 4 := hpi
    show norm_integral_eq_of_measurable_lem ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y fun o => convexMeasureDef_326 (𝓔 := 𝓔) (N := N) 1 (C o) (X o)) +
      norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 C) ≤ _
    linarith
  · unfold IsPolynomialRingsLtPred96
    show norm_integral_eq_of_measurable_lem (ConvexMeasureNs1988.IsConvexMeasureExistsPred106 _ X) ≤ _
    rw [ConvexMeasureNs1988.IsConvexMeasureExistsPred106, dif_neg hC]
    simpa using matrix_linear_exists_lem_1318

end ArtinDedekindLSeries.Filter.ConvexMeasureNs1360

end
