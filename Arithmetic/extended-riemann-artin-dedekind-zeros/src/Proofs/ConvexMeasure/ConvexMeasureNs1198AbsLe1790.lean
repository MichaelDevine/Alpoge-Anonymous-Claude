module
public import Proofs.ConvexMeasure.ConvexMeasureNs1006ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1198ConvexMeasureEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2226.ConvexMeasureNs1198

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.CutOutInWeight

theorem abs_le_lem_1790 (v : Fin 3) : ∀ u : ℤ, (some (primeDef_168 v) : Node2) = some u → |u| ≤ 2 := by
  intro u hu
  obtain rfl := Option.some.inj hu
  fin_cases v <;> simp [primeDef_168]

theorem convex_measure_le_lem_466 {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : CombinatoricsGraphNs h η β r k₀) : 1 ≤ convexMeasureDef_68 β r := by
  unfold convexMeasureDef_68
  refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
  rw [Nat.ceil_eq_zero] at h0
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast hN.prop_fld_2116
  have : 0 < 60 * (r : ℝ) / β := div_pos (by linarith) hN.val_fld_5168
  linarith

theorem exp_le_lem_32 {Φ : Type} [Fintype Φ] [Nonempty Φ] {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : CombinatoricsGraphNs h η β r k₀) :
    (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ Fintype.card (ArtinGaloisNs1314 Φ β r) ∧
      (convexMeasureDef_68 β r : ℝ) + ((2 * r : ℝ≥0) : ℝ) ≤ Fintype.card (ArtinGaloisNs1314 Φ β r) := by
  have h1 := convex_measure_le_lem_466 hN
  have hΦ : 1 ≤ Fintype.card Φ := Fintype.card_pos
  have hc : Fintype.card (ArtinGaloisNs1314 Φ β r) = Fintype.card Φ * (r + 1) * (convexMeasureDef_68 β r + 1) := by
    simp [ArtinGaloisNs1314, Fintype.card_prod, Fintype.card_fin]
  have hc' : Fintype.card (Φ × Fin (r + 1)) = Fintype.card Φ * (r + 1) := by
    simp [Fintype.card_prod, Fintype.card_fin]
  constructor
  · rw [hc, hc']
    exact_mod_cast Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  · have hn : convexMeasureDef_68 β r + 2 * r ≤ Fintype.card (ArtinGaloisNs1314 Φ β r) := by
      rw [hc]
      have : (r + 1) * (convexMeasureDef_68 β r + 1) ≤ Fintype.card Φ * (r + 1) * (convexMeasureDef_68 β r + 1) := by
        rw [mul_assoc]
        exact Nat.le_mul_of_pos_left _ hΦ
      nlinarith
    have : ((2 * r : ℝ≥0) : ℝ) = ((2 * r : ℕ) : ℝ) := by push_cast; rfl
    rw [this]
    exact_mod_cast hn

set_option maxHeartbeats 800000 in
theorem convex_measure_prop_of_card_lem_2 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    [Nonempty Φ] {k₀ : ℤ} {MatrixLinearNs900 Q : ℕ} [NeZero MatrixLinearNs900] [NeZero Q] (hN : CombinatoricsGraphNs h η β r k₀) (mvpoly_poly_supp_mem_lem_114 : ConvexMeasureNs1482.IsTendstoEqPred20 sc)
    (hM : (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (J : ∀ x : ArtinGaloisNs1314 Φ β r, w.ConvexMeasureNs1206 sc MatrixLinearNs900 ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η))
    (val_fld_1388 : ∀ x : ArtinGaloisNs1314 Φ β r, w.ConvexMeasureNs1206 sc MatrixLinearNs900 ((ConvexMeasureNs1006.IsConvexMeasureLePred34 h η β r k₀ x).convex_measure_eq_lem_2594 h η)) {δ : ℝ}
    (h_step_hyp_47996 : MatrixLinearExpansionNs (ConvexMeasureNs1988.smul (convexMeasureDef_276 β r : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988)) (CoreArithmeticNs32.IsZmodPropPred18 (2 * r : ℝ≥0) val_fld_1388) δ)
    (hQ : 4 ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * sc.T ^ 10 * Q ≤ MatrixLinearNs900) (hQ' : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q)
    (diff_on_diff_exists_lem_8 : Real.log MatrixLinearNs900 ≤ sc.T ^ (1 / 1000 : ℝ)) (v : Fin 3) (X : towerBound → CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => Q)
    (hX : MatrixLinearNs1134 X) :
    Real.sqrt (∑ x : ArtinGaloisNs1314 Φ β r, sumIntegralDef sc.n ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η) ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η)) -
        ConvexMeasureNs1482.tendstoDef sc 5 / (convexMeasureDef_276 β r : ℝ) - δ / (convexMeasureDef_276 β r : ℝ) ≤
      norm_integral_eq_of_measurable_lem ((convex_measure_eq_lem_6218 (some (primeDef_168 v)) Q (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988)).Y X) := by
  obtain ⟨hnm, hρ⟩ := exp_le_lem_32 (Φ := Φ) hN
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by
    have h_step_hyp_48100 : (1 : ℝ) ≤ 10 ^ 5000 := one_le_pow₀ (by norm_num)
    exact h_step_hyp_48100.trans mvpoly_poly_supp_mem_lem_114.1
  have h_le_hyp_13352 : 3 ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * (Q : ℝ) * sc.T ^ 10 ≤ MatrixLinearNs900 := by
    refine le_trans ?_ hQ
    have complex_analytic_lt_lem_12 : (3 : ℝ) ^ convexMeasureDef_68 β r ≤ 4 ^ convexMeasureDef_68 β r := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hp : 0 ≤ ((convexMeasureDef_68 β r : ℝ) + 1) * (Q : ℝ) * sc.T ^ 10 := by positivity
    nlinarith [complex_analytic_lt_lem_12, hp]
  have hl := convex_measure_prop_of_log_card_lem_40 (w := w) (Φ := Φ × Fin (r + 1)) (m := convexMeasureDef_68 β r) (Q := MatrixLinearNs900) (Q' := Q) mvpoly_poly_supp_mem_lem_114
    (some (primeDef_168 v)) (abs_le_lem_1790 v) (2 * r : ℝ≥0) (hρ.trans hM) val_fld_1388 h_le_hyp_13352 hQ' diff_on_diff_exists_lem_8 hM X hX
  have hsum : (∑ α : ArtinGaloisNs1314 Φ β r, ((((convexMeasureDef_68 β r - (α.2 : ℕ) : ℕ) : ℝ≥0) + (2 * r : ℝ≥0) : ℝ≥0) : ℝ) ^ 2 *
      sumIntegralDef sc.n ((ConvexMeasureNs1006.IsConvexMeasureLePred34 h η β r k₀ α).convex_measure_eq_lem_2594 h η) ((ConvexMeasureNs1006.IsConvexMeasureLePred34 h η β r k₀ α).convex_measure_eq_lem_2594 h η)) =
      (convexMeasureDef_276 β r : ℝ) ^ 2 * ∑ x : ArtinGaloisNs1314 Φ β r, sumIntegralDef sc.n ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η)
        ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← convex_measure_eq_lem_1816, ← ConvexMeasureNs1006.sqrt_zmod_le_lem, ConvexMeasureNs1006.convex_measure_eq_lem_5156 hN x, ConvexMeasureNs1006.sqrt_zmod_le_lem, convex_measure_eq_lem_1816]
    simp
  rw [hsum] at hl
  have h_lt_hyp_894 : (0 : ℝ) < convexMeasureDef_276 β r := by
    have := convex_measure_le_lem_466 hN
    unfold convexMeasureDef_276
    exact_mod_cast (by omega : 0 < convexMeasureDef_68 β r + 2 * r)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h_lt_hyp_894.le] at hl
  have hE := CoreArithmeticNs32.convex_measure_prop_of_zmod_lem_28 (q' := fun _ : ArtinGaloisNs1314 Φ β r => Q) (some (primeDef_168 v)) (2 * r : ℝ≥0) h_step_hyp_47996 X hX
  have h_eq_hyp_6180 := dist_triangle ((CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : ArtinGaloisNs1314 Φ β r => Q) (some (primeDef_168 v)) (2 * r : ℝ≥0)
      (CoreArithmeticNs32.IsZmodPropPred18 (2 * r : ℝ≥0) val_fld_1388)).Y X)
    ((CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : ArtinGaloisNs1314 Φ β r => Q) (some (primeDef_168 v)) (2 * r : ℝ≥0)
      (ConvexMeasureNs1988.smul (convexMeasureDef_276 β r : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988))).Y X) 0
  rw [dist_comm] at hE
  have h_step_hyp_4362 : norm_integral_eq_of_measurable_lem ((convex_measure_eq_lem_6218 (some (primeDef_168 v)) Q (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988)).Y X) =
      (convexMeasureDef_276 β r : ℝ)⁻¹ * norm_integral_eq_of_measurable_lem ((CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : ArtinGaloisNs1314 Φ β r => Q) (some (primeDef_168 v)) (2 * r : ℝ≥0)
        (ConvexMeasureNs1988.smul (convexMeasureDef_276 β r : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988))).Y X) := by
    change norm_integral_eq_of_measurable_lem (((convexMeasureDef_276 β r : ℝ≥0))⁻¹ • _) = _
    rw [convex_measure_eq_lem_6884]
    simp
  rw [h_step_hyp_4362]
  unfold norm_integral_eq_of_measurable_lem at hl ⊢
  rw [div_eq_inv_mul, div_eq_inv_mul]
  have hinv : 0 < (convexMeasureDef_276 β r : ℝ)⁻¹ := inv_pos.2 h_lt_hyp_894
  have key : (convexMeasureDef_276 β r : ℝ) * Real.sqrt (∑ x : ArtinGaloisNs1314 Φ β r, sumIntegralDef sc.n ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η)
      ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η)) - ConvexMeasureNs1482.tendstoDef sc 5 - δ ≤
      dist ((CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : ArtinGaloisNs1314 Φ β r => Q) (some (primeDef_168 v)) (2 * r : ℝ≥0)
        (ConvexMeasureNs1988.smul (convexMeasureDef_276 β r : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988))).Y X) 0 := by linarith
  have := mul_le_mul_of_nonneg_left key hinv.le
  rw [mul_sub, mul_sub, ← mul_assoc, inv_mul_cancel₀ h_lt_hyp_894.ne', one_mul] at this
  linarith

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2226.ConvexMeasureNs1198
