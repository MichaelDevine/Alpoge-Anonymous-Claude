module

public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330
import Proofs.ConvexMeasure.BelowConvexMeasureLe
import Proofs.ConvexMeasure.ConvexMeasureNs840LogLeInj
import Proofs.ConvexMeasure.ConvexMeasureNs966ConvexMeasureEq
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart37
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart64
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart49
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart42

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs1690

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

private theorem matrix_linear_eq_lem_2092 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
    (hu : ConvexMeasureExactNs u (R / t)) : (t • u).convex_measure_le_lem_8 (R : ℝ≥0) = t • u := by
  have matrix_linear_exists_lem_1318 : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨h1, h2⟩ := hu
  apply FilteredRingGrading.ext
  funext a
  rw [FilteredRingGrading.convex_measure_le_lem_2954, FilteredRingGrading.convex_measure_eq_lem_7182 (ne_of_gt ht)]
  split_ifs with c1 c2
  · symm
    apply top_unique
    rw [← h1]
    apply u.anti
    push_cast at c1
    rw [div_le_iff₀ matrix_linear_exists_lem_1318, neg_mul, div_mul_cancel₀ _ matrix_linear_exists_lem_1318.ne']
    linarith
  · rfl
  · symm
    apply h2
    push_cast at c2
    exact div_lt_div_of_pos_right (by linarith) matrix_linear_exists_lem_1318

private theorem matrix_linear_le_lem_1604 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {x u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ}
    (hu : ConvexMeasureExactNs u (R / t)) (hud : dist u x ≤ o) :
    dist (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • x)) (t • x) ≤ 2 * (t * o) + 1 := by
  have hm : mass_2 (w.A.M.Sub Unit) = 1 := convex_measure_eq_lem_2252 w.A
  have hxu : dist (t • x) (t • u) ≤ t * o := by
    rw [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem, dist_comm]
    exact mul_le_mul_of_nonneg_left hud t.2
  have coreArithmeticDef_1016 : dist ((t • x).convex_measure_le_lem_8 (R : ℝ≥0)) (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • x)) ≤ 1 := by
    have h1 := FilteredRingGrading.convex_measure_le_lem_3330 (δ := 1) (θ := 0) one_pos ((t • x).convex_measure_le_lem_8 (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c1 : dist ((t • x).convex_measure_le_lem_8 (R : ℝ≥0)) (t • u) ≤ t * o := by
    have h := (FilteredRingGrading.abs_integral_eq_lem_10 (R : ℝ≥0)).dist_le_mul (t • x) (t • u)
    rw [matrix_linear_eq_lem_2092 ht hu] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hxu
  have h3 := dist_triangle4 (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • x)) ((t • x).convex_measure_le_lem_8 (R : ℝ≥0)) (t • u) (t • x)
  linarith [dist_comm (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • x)) ((t • x).convex_measure_le_lem_8 (R : ℝ≥0)), dist_comm (t • u) (t • x)]

private theorem inj_prop_lem_232 {κ m N : ℕ} [NeZero N] (𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)) :
    Function.Injective (convexMeasureDef_790 𝓔 N) := by
  intro x y hxy
  have h : ∀ α, (N : ℤ) * x.1.1 α + ((x.2 α).val : ℤ) = (N : ℤ) * y.1.1 α + ((y.2 α).val : ℤ) :=
    fun α => congrFun hxy α
  have hξ : ∀ α, x.2 α = y.2 α := by
    intro α
    have h' := congrArg (fun z : ℤ => (z : ZMod N)) (h α)
    simpa using h'
  have he : ∀ α, x.1.1 α = y.1.1 α := by
    intro α
    have h' := h α
    rw [hξ α] at h'
    have hN : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
    exact mul_left_cancel₀ hN (by linarith)
  exact Prod.ext (Subtype.ext (funext he)) (funext hξ)

private theorem abs_le_lem_44 {κ m N : ℕ} [NeZero N] {E : Finset (Fin κ → Fin (m + 1) → ℤ)} {b : ℝ}
    (supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ y ∈ E, ∀ k l, |((y k l : ℤ) : ℝ)| ≤ b) (x : MatrixLinearNs2330 (convexMeasureDef_156 E) N) (α : MatrixLinearNs1586 κ m) :
    |((convexMeasureDef_790 (convexMeasureDef_156 E) N x α : ℤ) : ℝ)| ≤ N * (b + 1) := by
  have hz : |((x.1.1 α : ℤ) : ℝ)| ≤ b := by
    have hx := x.1.2
    simp only [convexMeasureDef_156, Finset.mem_map] at hx
    obtain ⟨a, ha, hxa⟩ := hx
    rw [← hxa]
    exact supp_coeff_le_of_mvpoly_poly_lem_80 a ha α.1 α.2
  have abs_sum_le_lem_246 : (0 : ℝ) ≤ ((x.2 α).val : ℝ) := Nat.cast_nonneg _
  have core_arithmetic_eq_lem_15176 : ((x.2 α).val : ℝ) ≤ N := by exact_mod_cast (ZMod.val_lt (x.2 α)).le
  have val_fld_4070 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  unfold convexMeasureDef_790
  push_cast
  calc |(N : ℝ) * ((x.1.1 α : ℤ) : ℝ) + ((x.2 α).val : ℝ)|
      ≤ |(N : ℝ) * ((x.1.1 α : ℤ) : ℝ)| + |((x.2 α).val : ℝ)| := abs_add_le _ _
    _ = N * |((x.1.1 α : ℤ) : ℝ)| + (x.2 α).val := by rw [abs_mul, abs_of_nonneg val_fld_4070, abs_of_nonneg abs_sum_le_lem_246]
    _ ≤ N * b + N := add_le_add (mul_le_mul_of_nonneg_left hz val_fld_4070) core_arithmetic_eq_lem_15176
    _ = N * (b + 1) := by ring

private theorem core_arithmetic_eventually_lem_2 {Θ m c ϖ R : ℝ} (hΘ : 100 ≤ Θ) (hm0 : 0 ≤ m) (h_le_hyp_6188 : m ≤ Θ) (hc : c ≤ 4)
    (hϖ : 0 < ϖ) (hR : ϖ * Θ ^ 10 ≤ R) :
    c * (m * (20 * (2 * Θ ^ 2) * (1 + Real.log ((2 * Θ ^ 2) / (1 / (32 * Θ ^ 2)))))) ≤ R / ϖ := by
  have h_le_hyp_6660 : (0 : ℝ) < Θ := by linarith
  have artin_galois_eq_lem_3870 : (2 * Θ ^ 2) / (1 / (32 * Θ ^ 2)) = 64 * Θ ^ 4 := by field_simp; ring
  rw [artin_galois_eq_lem_3870]
  have h_le_hyp_118 : (1 : ℝ) ≤ 64 * Θ ^ 4 := by
    have : (1 : ℝ) ≤ Θ ^ 4 := one_le_pow₀ (by linarith)
    linarith
  have diff_on_diff_exists_lem_8 : 1 + Real.log (64 * Θ ^ 4) ≤ 64 * Θ ^ 4 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 64 * Θ ^ 4 by positivity)
    linarith
  have h_ne_zero_hyp_1368 : 0 ≤ 1 + Real.log (64 * Θ ^ 4) := by
    have := Real.log_nonneg h_le_hyp_118
    linarith
  have linear_recurrence_eq_lem_486 : 20 * (2 * Θ ^ 2) * (1 + Real.log (64 * Θ ^ 4)) ≤ 20 * (2 * Θ ^ 2) * (64 * Θ ^ 4) :=
    mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (by positivity)
  have linear_recurrence_eq_lem_500 : m * (20 * (2 * Θ ^ 2) * (1 + Real.log (64 * Θ ^ 4))) ≤ Θ * (20 * (2 * Θ ^ 2) * (64 * Θ ^ 4)) :=
    mul_le_mul h_le_hyp_6188 linear_recurrence_eq_lem_486 (by positivity) (by positivity)
  have linear_recurrence_eq_lem_320 : c * (m * (20 * (2 * Θ ^ 2) * (1 + Real.log (64 * Θ ^ 4)))) ≤
      4 * (Θ * (20 * (2 * Θ ^ 2) * (64 * Θ ^ 4))) :=
    mul_le_mul hc linear_recurrence_eq_lem_500 (by positivity) (by norm_num)
  have linear_recurrence_eq_lem_844 : 4 * (Θ * (20 * (2 * Θ ^ 2) * (64 * Θ ^ 4))) = 10240 * Θ ^ 7 := by ring
  have h3 : (10240 : ℝ) ≤ Θ ^ 3 := by
    have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ 100 by norm_num) hΘ 3
    norm_num at h
    linarith
  have linear_recurrence_eq_lem_372 : 10240 * Θ ^ 7 ≤ Θ ^ 10 := by
    have h7 : (0 : ℝ) ≤ Θ ^ 7 := by positivity
    calc 10240 * Θ ^ 7 ≤ Θ ^ 3 * Θ ^ 7 := mul_le_mul_of_nonneg_right h3 h7
      _ = Θ ^ 10 := by ring
  have core_arithmetic_le_of_matrix_zmod_lem : Θ ^ 10 ≤ R / ϖ := by
    rw [le_div_iff₀ hϖ, mul_comm]
    exact hR
  linarith

private theorem sum_le_lem_1490 {Θ m ϖ n d : ℝ} (hΘ : 100 ≤ Θ) (hm : 1 ≤ m) (hϖ : 40 * Θ ^ 2 ≤ ϖ)
    (hn : n ≤ 2 * Θ ^ 2) (core_arithmetic_exists_lem_828 : 0 ≤ d) (hd : d ≤ ϖ * m / (4 * Θ ^ 2) + 1) : n * d ≤ ϖ * m := by
  have h_le_hyp_6660 : (0 : ℝ) < Θ := by linarith
  have s1 : n * d ≤ 2 * Θ ^ 2 * (ϖ * m / (4 * Θ ^ 2) + 1) := mul_le_mul hn hd core_arithmetic_exists_lem_828 (by positivity)
  have s2 : 2 * Θ ^ 2 * (ϖ * m / (4 * Θ ^ 2) + 1) = ϖ * m / 2 + 2 * Θ ^ 2 := by field_simp; ring
  have witt_subspace_eq_lem_2272 : 2 * Θ ^ 2 ≤ ϖ * m / 2 := by
    have : ϖ ≤ ϖ * m := le_mul_of_one_le_right (by nlinarith [sq_nonneg Θ]) hm
    nlinarith [sq_nonneg Θ]
  linarith

set_option maxHeartbeats 800000 in
theorem convex_measure_prop_of_exp_abs_lem_2 : ∃ C c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs1330 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl val_fld_1420 : ℕ),
      ConvexMeasureNs2232 C c sc g ε Θ r κ m N ϖ i₀ kl val_fld_1420 →
    ∀ E : Finset (Fin κ → Fin (m + 1) → ℤ),
    (∀ y ∈ E, ∀ k l, |((y k l : ℤ) : ℝ)| ≤ Real.exp (Θ ^ 2)) →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ X : towerBound → MatrixLinearNs2330 (convexMeasureDef_156 E) N, MatrixLinearNs1134 X → ∀ B : WittSubspaceNs122, B.Is X → ∀ i : Fin 3,
      (ϖ : ℝ) * tensorLiouvilleDef_126 ((ConvexMeasureNs1988.smul (mvpolyPolyDef_574 (injAbsDef_2 i)) (convexMeasureDef_10 (w := w) m (injAbsDef_2 i) (convexMeasureDef_790 (convexMeasureDef_156 E) N))).Y X)
          (WittSubspaceNs122.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210 B) - ϖ * (m + ConvexMeasureNs1482.tendstoDef sc 5 / 3) ≤
        tensorLiouvilleDef_126 (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (ϖ • (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 (injAbsDef_2 i)) (convexMeasureDef_10 (w := w) m (injAbsDef_2 i)
          (convexMeasureDef_790 (convexMeasureDef_156 E) N))).Y X)) (WittSubspaceNs122.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210 B) := by
  refine ⟨10, 3, ?_⟩
  intro w sc g h_le_hyp_8786 ε Θ r κ m N _ ϖ i₀ kl val_fld_1420 hS E hE R hR₁ _ X hX B hB i
  set v : Node2 := injAbsDef_2 i with core_arithmetic_eq_lem_15176
  set Y : w.A.M.F := (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 v) (convexMeasureDef_10 (w := w) m v (convexMeasureDef_790 (convexMeasureDef_156 E) N))).Y X with h_step_hyp_54166
  set matrix_linear_le_lem_1332 : w.A.M.F := WittSubspaceNs122.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210 B with hnB
  have hΘ : (100 : ℝ) ≤ Θ := hS.core_arithmetic_le_lem_686
  have h_le_hyp_6660 : (0 : ℝ) < Θ := by linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hS.prop_fld_1336
  have h_le_hyp_6188 : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.prop_fld_800) hS.r_le
  have h_le_hyp_4042 : (κ : ℝ) ≤ Θ := hS.val_fld_5624
  have h_le_hyp_5262 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have h_log_le_hyp_632 : Real.log N ≤ Θ := hS.log_le_fld_50
  set IsMatrixLinearNePred4 : ℝ := N * (Real.exp (Θ ^ 2) + 1) with h_step_hyp_37970
  have h_not_hyp_54 : (1 : ℝ) ≤ Real.exp (Θ ^ 2) := Real.one_le_exp (by positivity)
  have h1 : 1 ≤ IsMatrixLinearNePred4 := by rw [h_step_hyp_37970]; nlinarith
  have h_abs_hyp_42 : ∀ x α, |(convexMeasureDef_790 (convexMeasureDef_156 E) N x α : ℝ)| ≤ IsMatrixLinearNePred4 := fun x α => abs_le_lem_44 hE x α
  have hinj : Function.Injective (convexMeasureDef_790 (convexMeasureDef_156 E) N) := inj_prop_lem_232 _
  have h_log_le_hyp_540 : Real.log (3 * IsMatrixLinearNePred4) ≤ Θ ^ 2 + Θ + 3 := by
    have hpos : (0 : ℝ) < Real.exp (Θ ^ 2) + 1 := by positivity
    rw [h_step_hyp_37970, ← mul_assoc, Real.log_mul (by positivity) hpos.ne',
      Real.log_mul (by norm_num) (by linarith)]
    have matrix_linear_eq_lem_9940 : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have complexAnalyticDef_42 : Real.exp (Θ ^ 2) + 1 ≤ Real.exp (Θ ^ 2 + 1) := by
      rw [Real.exp_add]
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      nlinarith
    have matrix_linear_eq_lem_662 : Real.log (Real.exp (Θ ^ 2) + 1) ≤ Θ ^ 2 + 1 := by
      calc Real.log (Real.exp (Θ ^ 2) + 1) ≤ Real.log (Real.exp (Θ ^ 2 + 1)) := Real.log_le_log hpos complexAnalyticDef_42
        _ = Θ ^ 2 + 1 := Real.log_exp _
    linarith
  set σ : ℝ := 2 * Θ ^ 2 with h_step_hyp_62168
  have hσ : 1 ≤ σ := by nlinarith
  have h_lt_hyp_2044 : (κ : ℝ) * (m + 1) * Real.log (3 * IsMatrixLinearNePred4) ≤ σ ^ 2 := by
    have h_ne_zero_hyp_608 : 0 ≤ Real.log (3 * IsMatrixLinearNePred4) := Real.log_nonneg (by linarith)
    have e1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul h_le_hyp_4042 (by linarith) (by positivity) (by positivity)
    have e2 : (κ : ℝ) * (m + 1) * Real.log (3 * IsMatrixLinearNePred4) ≤ Θ * (Θ + 1) * (Θ ^ 2 + Θ + 3) :=
      mul_le_mul e1 h_log_le_hyp_540 h_ne_zero_hyp_608 (by positivity)
    have f1 : Θ * (Θ + 1) ≤ 2 * Θ ^ 2 := by nlinarith
    have f2 : Θ ^ 2 + Θ + 3 ≤ 2 * Θ ^ 2 := by nlinarith
    have matrix_linear_eq_lem_9940 : Θ * (Θ + 1) * (Θ ^ 2 + Θ + 3) ≤ (2 * Θ ^ 2) * (2 * Θ ^ 2) :=
      mul_le_mul f1 f2 (by positivity) (by positivity)
    have matrix_linear_eq_lem_662 : (2 * Θ ^ 2) * (2 * Θ ^ 2) = σ ^ 2 := by rw [h_step_hyp_62168]; ring
    linarith
  have h_cont_hyp_184 : H X ≤ σ ^ 2 := (ArtinDedekindLSeries.Filter.ConvexMeasureNs840.log_le_of_inj_abs_lem hinj h1 h_abs_hyp_42 X hX).trans h_lt_hyp_2044
  have h_step_hyp_16176 : norm_integral_eq_of_measurable_lem matrix_linear_le_lem_1332 = norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X) := by
    have hB' : Setoid.ker X = B.polynomialRingsDef_42 := hB
    rw [hnB, ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs966.convex_measure_eq_zero_lem_150]
    simp only [WittSubspaceNs122.top, IsMvpolyPolyIdealEqZeroPred12, hB']
  have core_arithmetic_le_lem_1142 : 0 ≤ norm_integral_eq_of_measurable_lem matrix_linear_le_lem_1332 := convex_measure_eq_zero_lem_728 _
  have hn : norm_integral_eq_of_measurable_lem matrix_linear_le_lem_1332 ≤ σ := by
    have hsq : norm_integral_eq_of_measurable_lem matrix_linear_le_lem_1332 ^ 2 ≤ σ ^ 2 := by rw [h_step_hyp_16176, convex_measure_eq_lem_5852 hX.1]; exact h_cont_hyp_184
    nlinarith
  have val_fld_5644 : Θ ^ 3 ≤ sc.T := hS.prop_fld_538
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by linarith)) val_fld_5644
  have h_mem_hyp_3552 : sc.T ^ 3 ≤ g.β := h_le_hyp_8786.exp_eventually_lem_18.2.2.2.1
  have h_step_hyp_26376 : sc.T ≤ sc.T ^ 3 := le_self_pow₀ val_fld_5822 (by norm_num)
  have matrix_linear_eq_lem_5150 : (1 : ℝ) ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.val_fld_6058.le; positivity)
  have h_le_hyp_4038 : 2 / 5 * g.β ≤ (ϖ : ℝ) := by
    rw [hS.val_fld_4342]
    have := g.val_fld_5168
    nlinarith
  have h_le_hyp_2042 : 100 * Θ ^ 2 ≤ Θ ^ 3 := by
    have : (0 : ℝ) ≤ Θ ^ 2 := by positivity
    calc 100 * Θ ^ 2 ≤ Θ * Θ ^ 2 := mul_le_mul_of_nonneg_right hΘ this
      _ = Θ ^ 3 := by ring
  have h_le_hyp_12232 : 20 * σ ≤ (ϖ : ℝ) := by rw [h_step_hyp_62168]; linarith
  have h_lt_hyp_78 : (0 : ℝ) < ϖ := by nlinarith
  have h_ne_zero_hyp_1776 : 0 < ϖ := by exact_mod_cast h_lt_hyp_78
  set δ : ℝ := 1 / (32 * Θ ^ 2) with h_step_hyp_59250
  have hδ : 0 < δ := by positivity
  have hδ₁ : δ ≤ 1 := by
    rw [h_step_hyp_59250, div_le_one (by positivity)]; nlinarith
  have h_step_hyp_22396 : ((mvpolyPolyDef_574 v : ℝ≥0) : ℝ) ≤ 4 := by cases v <;> norm_num [mvpolyPolyDef_574]
  have h_le_hyp_15326 : (0 : ℝ) ≤ ((mvpolyPolyDef_574 v : ℝ≥0) : ℝ) := (mvpolyPolyDef_574 v).2
  have core_arithmetic_prop_lem_2620 := ArtinDedekindLSeries.Below.convex_measure_prop_of_log_inj_lem_6 (w := w) hinj h1 h_abs_hyp_42 v (mvpolyPolyDef_574 v) hσ h_lt_hyp_2044 hδ hδ₁ X hX
  obtain ⟨u, hu, hud⟩ := core_arithmetic_prop_lem_2620
  have hrange : ((mvpolyPolyDef_574 v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤ (R : ℝ) / ϖ :=
    core_arithmetic_eventually_lem_2 hΘ (by positivity) h_le_hyp_6188 h_step_hyp_22396 h_lt_hyp_78 (by exact_mod_cast hR₁)
  have hu' : ConvexMeasureExactNs u ((R : ℝ) / ϖ) := ConvexMeasureExactNs.mono hu hrange
  have hdist := matrix_linear_le_lem_1604 h_ne_zero_hyp_1776 hu' hud
  have h_le_hyp_4548 : ((mvpolyPolyDef_574 v : ℝ≥0) : ℝ) * (m * δ) ≤ m / (8 * Θ ^ 2) := by
    have : (m : ℝ) * δ = m / (32 * Θ ^ 2) := by rw [h_step_hyp_59250]; ring
    rw [this]
    have e : (m : ℝ) / (8 * Θ ^ 2) = 4 * (m / (32 * Θ ^ 2)) := by field_simp; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right h_step_hyp_22396 (by positivity)
  have hD : dist (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (ϖ • Y)) (ϖ • Y) ≤ ϖ * m / (4 * Θ ^ 2) + 1 := by
    have : 2 * ((ϖ : ℝ) * (((mvpolyPolyDef_574 v : ℝ≥0) : ℝ) * (m * δ))) ≤ 2 * (ϖ * (m / (8 * Θ ^ 2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_le_hyp_4548 h_lt_hyp_78.le) (by norm_num)
    have e : 2 * ((ϖ : ℝ) * (m / (8 * Θ ^ 2))) = ϖ * m / (4 * Θ ^ 2) := by field_simp; ring
    linarith
  have hD0 : 0 ≤ dist (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (ϖ • Y)) (ϖ • Y) := dist_nonneg
  have h_tendsto_hyp_12 : norm_integral_eq_of_measurable_lem matrix_linear_le_lem_1332 * dist (ϖ • Y) (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (ϖ • Y)) ≤ ϖ * m := by
    rw [dist_comm]
    exact sum_le_lem_1490 hΘ hm1 (by rw [h_step_hyp_62168] at h_le_hyp_12232; linarith) hn hD0 hD
  have key := convex_measure_le_lem_66 matrix_linear_le_lem_1332 (ϖ • Y) (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (ϖ • Y))
  rw [convex_measure_eq_lem_5064, convex_measure_eq_lem_500 matrix_linear_le_lem_1332 Y, convex_measure_eq_lem_500 matrix_linear_le_lem_1332] at key
  have h_sum_hyp_8 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 5 := by unfold ConvexMeasureNs1482.tendstoDef; positivity
  nlinarith

end ArtinDedekindLSeries.Filter.ConvexMeasureNs1690
