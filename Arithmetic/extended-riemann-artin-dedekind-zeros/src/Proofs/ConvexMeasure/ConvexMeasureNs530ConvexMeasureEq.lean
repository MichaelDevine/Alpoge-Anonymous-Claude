module

public import Proofs.ConvexMeasure.PolynomialRingsNs50ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1888ConvexMeasureLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs50.ConvexMeasureNs530

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666 CoreArithmeticNs176

variable (A : MatrixLinearNs110) {Γ Δ Θ witt_fld : Type}

private theorem convex_measure_eq_zero_lem_374 {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Indep Z Z') (hZ' : Loc Z') {y : A.M.F}
    (hy : y.integrable_integral_eq_of_tendsto_lem = 0) (hfix : ConvexMeasureConeNs2 Z y) : tensorLiouvilleDef_126 y (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 Z') = 0 := by
  have val_fld_4070 : ConvexMeasureConeNs14 (0 : A.M.F) := fun p _ => by simp
  have h' := (convex_measure_eq_lem_7626 h (convex_measure_eq_lem_3976 hy) val_fld_4070 (by rw [convex_measure_eq_lem_2852]; exact convex_measure_eq_lem_3976 hy) hfix (closed_abs_eq_lem_2 Z).1.zero
    (closed_abs_eq_lem_2 Z').1.zero (convex_measure_eq_lem_6708 (W := A.toConvexMeasureNs210) hZ')).2.1
  rw [convex_measure_eq_lem_2852, convex_measure_eq_lem_2438, convex_measure_eq_zero_lem_128, convex_measure_eq_zero_lem_578, add_zero] at h'
  exact h'

theorem convex_measure_prop_lem_906 {X₀ : towerBound → Γ} {D : towerBound → Δ} {B' : towerBound → Θ} {B'' : towerBound → witt_fld}
    (h_step_hyp_40824 : Loc X₀) (hD : Loc D) (hB' : Loc B') (h_le_hyp_15102 : Loc B'')
    (hi₁ : Indep (mvpoly_poly_eq_lem_28 X₀ D) B') (hi₂ : Indep X₀ (mvpoly_poly_eq_lem_28 B'' D))
    (hf₁ : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 B'' X₀) (mvpoly_poly_eq_lem_28 B' X₀)) (hf₂ : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 B' X₀) (mvpoly_poly_eq_lem_28 B'' X₀))
    {H₀ : ℝ} (h_step_hyp_334 : H X₀ ≤ H₀) (hH₁ : H B' ≤ H₀) (hH₂ : H B'' ≤ H₀)
    {x f : A.M.F} (hx₀ : x.integrable_integral_eq_of_tendsto_lem = 0) (h_step_hyp_16150 : ConvexMeasureConeNs14 x) (hx : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 X₀ D) x)
    (hf₀ : f.integrable_integral_eq_of_tendsto_lem = 0) (hf : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B'' D) f)
    {e₁ e' Λ : ℝ} (he₁ : 0 ≤ e₁) (matrix_linear_eq_zero_lem_1192 : 0 ≤ e') (hΛ : 1 ≤ Λ)
    (hd : dist (x ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') (f ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') ≤ e₁)
    (hfB : tensorLiouvilleDef_126 f (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B'') ≤ e') :
    ∀ u : A.M.F, u.integrable_integral_eq_of_tendsto_lem = 0 → ConvexMeasureConeNs2 X₀ u →
      tensorLiouvilleDef_126 x u ≤ (e₁ + Real.sqrt (2 * (2 * Λ * e' + H₀ / (2 * Λ) + e₁ * (1 + Λ) * Real.sqrt H₀) +
        2 * e₁ * Real.sqrt H₀)) * norm_integral_eq_of_measurable_lem u := by
  intro u h_ne_zero_hyp_810 hu
  have h_le_hyp_5242 : 0 ≤ H₀ := le_trans (log_le_lem_1278 X₀) h_step_hyp_334
  have h_le_hyp_7788 : 0 ≤ Real.sqrt H₀ := Real.sqrt_nonneg _
  have hXD : Loc (mvpoly_poly_eq_lem_28 X₀ D) := ConvexMeasureNs72.convex_measure_eq_lem_6678 h_step_hyp_40824 hD Prod.mk
  have h_step_hyp_35276 : Indep X₀ B' := Indep.mono hi₁ (convex_measure_eq_lem_7102 X₀ D) (core_arithmetic_eq_lem_17244 B')
  have h_step_hyp_2200 : Indep B'' X₀ := Indep.mono (Indep.symm hi₂) (convex_measure_eq_lem_7102 B'' D) (core_arithmetic_eq_lem_17244 X₀)
  have hB'X : Indep B' X₀ := Indep.symm h_step_hyp_35276
  have h_step_hyp_61878 : Indep (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 X₀ D) X₀) B' :=
    Indep.mono hi₁ (fun ω ω' h => by simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h ⊢; tauto) (core_arithmetic_eq_lem_17244 B')
  have val_fld_4070 : ConvexMeasureConeNs14 (0 : A.M.F) := fun p _ => by simp
  have hPN : ConvexMeasureConeNs14 (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 X₀) := convex_measure_eq_lem_3042 h_step_hyp_40824
  have h_step_hyp_21504 : ConvexMeasureConeNs14 (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B'') := convex_measure_eq_lem_3042 h_le_hyp_15102
  have h_step_hyp_420 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 X₀ D) (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 X₀) := ConvexMeasureConeNs2.mono (convex_measure_eq_lem_6708 h_step_hyp_40824) (convex_measure_eq_lem_7102 X₀ D)
  have h_step_hyp_13368 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B'' D) (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B'') := ConvexMeasureConeNs2.mono (convex_measure_eq_lem_6708 h_le_hyp_15102) (convex_measure_eq_lem_7102 B'' D)
  have hfN : ConvexMeasureConeNs14 f := convex_measure_eq_lem_3976 hf₀
  have h_step_hyp_8352 : ConvexMeasureConeNs14 (f ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B'') := convex_measure_eq_lem_3976 (by rw [FilteredRingGrading.convex_measure_eq_lem_1062, hf₀, h_step_hyp_21504.integrable_integral_eq_of_tendsto_lem, add_zero])
  have h_step_hyp_56200 : ConvexMeasureConeNs14 (x ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 X₀) := convex_measure_eq_lem_3976 (by rw [FilteredRingGrading.convex_measure_eq_lem_1062, h_step_hyp_16150.integrable_integral_eq_of_tendsto_lem, hPN.integrable_integral_eq_of_tendsto_lem, add_zero])
  have hfP : tensorLiouvilleDef_126 f (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 X₀) = 0 := convex_measure_eq_zero_lem_374 A (Indep.symm hi₂) h_step_hyp_40824 hf₀ hf
  have h_norm_lt_hyp_86 : IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B' X₀) = IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B'' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 X₀ := by
    rw [convex_measure_eq_lem_5488 (W := A.toConvexMeasureNs210) hf₂ hf₁]; exact (convex_measure_eq_zero_lem_1022 h_step_hyp_2200).1
  have hswap : IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 X₀ B') = IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B' X₀) :=
    convex_measure_eq_lem_5488 (fun ω ω' h => by simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h ⊢; tauto)
      (fun ω ω' h => by simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h ⊢; tauto)
  have h_eq_hyp_6928 := convex_measure_eq_lem_7626 (Indep.symm hi₂) hfN h_step_hyp_21504 h_step_hyp_8352 hf h_step_hyp_13368 (closed_abs_eq_lem_2 X₀).1.zero
    (convex_measure_eq_lem_6708 (W := A.toConvexMeasureNs210) h_step_hyp_40824)
  have h_step_hyp_18170 : tensorLiouvilleDef_126 f (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 X₀ B')) ≤ e' := by
    rw [hswap, h_norm_lt_hyp_86]
    have h := h_eq_hyp_6928.2.1
    rw [convex_measure_eq_lem_2852, convex_measure_eq_zero_lem_578, add_zero] at h
    rw [h]; exact hfB
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : 0 ≤ tensorLiouvilleDef_126 f (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 X₀) + e' := by rw [hfP]; linarith
  have h_step_hyp_47926 := convex_measure_le_lem_3420 A.toConvexMeasureNs210 h_step_hyp_40824 hB' hXD h_step_hyp_35276 h_step_hyp_61878 hf₀ h_step_hyp_16150 hx hΛ matrix_linear_eq_zero_lem_1192 h_step_hyp_334 hH₁
    ((dist_comm _ _).trans_le hd) h_step_hyp_18170 polynomial_rings_le_of_mvpoly_poly_lem_152
  have h_eq_hyp_9402 := convex_measure_eq_lem_7626 hi₁ h_step_hyp_16150 hPN h_step_hyp_56200 hx h_step_hyp_420 (convex_measure_eq_lem_6708 (W := A.toConvexMeasureNs210) hB') (closed_abs_eq_lem_2 B').1.zero
  have h_step_hyp_56252 : tensorLiouvilleDef_126 (x ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 X₀) = tensorLiouvilleDef_126 x (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 X₀) := by
    have h := h_eq_hyp_9402.2.1
    rw [convex_measure_eq_lem_2852, convex_measure_eq_zero_lem_128, add_zero] at h
    exact h
  have h_le_hyp_10786 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 X₀) ≤ Real.sqrt H₀ :=
    le_trans (le_abs_self _) (Real.abs_le_sqrt (by rw [convex_measure_eq_lem_5852 h_step_hyp_40824]; exact h_step_hyp_334))
  have h_step_hyp_13988 : tensorLiouvilleDef_126 (f ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 X₀) ≤ (2 * Λ * e' + H₀ / (2 * Λ) + e₁ * (1 + Λ) * Real.sqrt H₀) + e₁ * Real.sqrt H₀ := by
    have h1 := convex_measure_le_lem_66 (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 X₀) (f ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') (x ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B')
    have h2 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 X₀) * dist (f ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') (x ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') ≤ Real.sqrt H₀ * e₁ :=
      mul_le_mul h_le_hyp_10786 ((dist_comm _ _).trans_le hd) dist_nonneg h_le_hyp_7788
    have c1 := convex_measure_eq_lem_500 (f ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 X₀)
    have c2 := convex_measure_eq_lem_500 (x ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 X₀)
    linarith
  have h_eq_hyp_7968 : f ⊞₂ (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B'' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 X₀) = (f ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B'') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 X₀ := by
    have h := h_eq_hyp_6928.2.2
    rw [convex_measure_eq_lem_2852, convex_measure_eq_lem_2438] at h
    exact h
  have h_norm_abs_le_hyp := ConvexMeasureNs1888.convex_measure_le_lem_420 A hB'X f
  rw [h_norm_lt_hyp_86, h_eq_hyp_7968, hfP] at h_norm_abs_le_hyp
  have h_le_hyp_7908 : dist ((f ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 X₀) ((f ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B'') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 X₀) ^ 2 ≤ 2 * (2 * Λ * e' + H₀ / (2 * Λ) + e₁ * (1 + Λ) * Real.sqrt H₀) + 2 * e₁ * Real.sqrt H₀ := by
    linarith
  have hdist : dist ((f ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 X₀) ((f ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B'') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 X₀) ≤ Real.sqrt (2 * (2 * Λ * e' + H₀ / (2 * Λ) + e₁ * (1 + Λ) * Real.sqrt H₀) + 2 * e₁ * Real.sqrt H₀) :=
    le_trans (le_abs_self _) (Real.abs_le_sqrt h_le_hyp_7908)
  have h_prod_hyp_22 := convex_measure_eq_lem_7626 (Indep.symm hi₂) h_step_hyp_8352 val_fld_4070 (by rw [convex_measure_eq_lem_2852]; exact h_step_hyp_8352)
    ((closed_abs_eq_lem_2 (mvpoly_poly_eq_lem_28 B'' D)).1.box _ hf _ h_step_hyp_13368) (closed_abs_eq_lem_2 (mvpoly_poly_eq_lem_28 B'' D)).1.zero
    (convex_measure_eq_lem_6708 (W := A.toConvexMeasureNs210) h_step_hyp_40824) hu
  have hfu : tensorLiouvilleDef_126 ((f ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B'') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 X₀) u = tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 X₀) u := by
    have h := h_prod_hyp_22.2.1
    rw [convex_measure_eq_lem_2438, convex_measure_eq_zero_lem_128, zero_add] at h
    exact h
  have h_det_hyp_70 : tensorLiouvilleDef_126 u (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') = 0 := convex_measure_eq_zero_lem_374 A h_step_hyp_35276 hB' h_ne_zero_hyp_810 hu
  have c1 := convex_measure_le_lem_3684 u x (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B')
  have c2 := convex_measure_le_lem_3684 u (x ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 X₀)
  have matrix_linear_eq_lem_12938 := convex_measure_le_lem_66 u ((x ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 X₀) ((f ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 X₀)
  have h_eq_hyp_6766 : dist ((x ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 X₀) ((f ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 X₀) ≤ e₁ := by
    have h := convex_measure_eq_lem_7224 (x ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 X₀) (f ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 X₀)
    rw [dist_self, add_zero] at h
    linarith
  have combinatoricsGraphDef_634 := convex_measure_le_lem_66 u ((f ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 X₀) ((f ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B'') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 X₀)
  have h_eq_hyp_2426 := convex_measure_eq_zero_lem_728 u
  have combinatoricsGraphDef_290 := mul_le_mul_of_nonneg_left h_eq_hyp_6766 h_eq_hyp_2426
  have polynomial_rings_prop_lem_1164 := mul_le_mul_of_nonneg_left hdist h_eq_hyp_2426
  have matrix_linear_prop_lem_1382 := convex_measure_eq_lem_500 x u
  have matrix_linear_prop_lem_1058 := convex_measure_eq_lem_500 ((f ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B'') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 X₀) u
  have matrix_linear_eq_lem_12148 := convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 X₀) u
  rw [add_mul]
  linarith

end ArtinDedekindLSeries.PolynomialRingsNs50.ConvexMeasureNs530
