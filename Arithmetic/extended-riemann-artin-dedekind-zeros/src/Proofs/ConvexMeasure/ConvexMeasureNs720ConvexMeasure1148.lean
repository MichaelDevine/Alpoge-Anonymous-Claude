module
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326
public import Proofs.ConvexMeasure.CoreArithmeticNs32ConvexMeasureLog
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneSqrtLe62

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs720

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.CutOutInWeight
open PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104

theorem convex_measure_prop_lem_1148 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ : Type} [Fintype Γ] {y : ConvexMeasureNs1988 w Γ} {R o o' : ℝ}
    (h : WittSubspaceNs982 y R o) (ho : o ≤ o') : WittSubspaceNs982 y R o' := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, hu, hd.trans ho⟩

private theorem convex_measure_le_lem_3754 {sc : CoreArithmeticNs3364} (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) : (2 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) := by
  have h_step_hyp_50432 : (2 : ℝ) ^ (2000 : ℕ) ≤ sc.T := by
    have h1 : (2 : ℝ) ^ (2000 : ℕ) ≤ 10 ^ (2000 : ℕ) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have h2 : (10 : ℝ) ^ (2000 : ℕ) ≤ 10 ^ (5000 : ℕ) := pow_le_pow_right₀ (by norm_num) (by norm_num)
    exact h1.trans (h2.trans hT.1)
  have h3 := Real.rpow_le_rpow (by positivity) h_step_hyp_50432 (by norm_num : (0 : ℝ) ≤ 1 / 2000)
  have h4 : ((2 : ℝ) ^ (2000 : ℕ)) ^ (1 / 2000 : ℝ) = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  linarith

theorem convex_measure_le_lem_2328 {sc : CoreArithmeticNs3364} (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) {a b : ℝ} (hab : a ≤ b)
    (hb : b ≤ sc.T ^ (1 / 2000 : ℝ)) : a + b ≤ sc.T ^ (1 / 100 : ℝ) := by
  have val_fld_2864 : (0 : ℝ) ≤ sc.T := le_trans (by positivity) hT.1
  have h_le_hyp_3280 : sc.T ^ (1 / 100 : ℝ) = (sc.T ^ (1 / 2000 : ℝ)) ^ (20 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864]; norm_num
  have hx2 := convex_measure_le_lem_3754 hT
  have hx0 : (0 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) := Real.rpow_nonneg val_fld_2864 _
  have h_eq_hyp_1574 : (2 : ℝ) ≤ (sc.T ^ (1 / 2000 : ℝ)) ^ (19 : ℕ) :=
    le_trans hx2 (le_self_pow₀ (by linarith) (by norm_num))
  have h_le_hyp_11598 : 2 * sc.T ^ (1 / 2000 : ℝ) ≤ (sc.T ^ (1 / 2000 : ℝ)) ^ (20 : ℕ) := by
    have := mul_le_mul_of_nonneg_right h_eq_hyp_1574 hx0
    calc 2 * sc.T ^ (1 / 2000 : ℝ) ≤ (sc.T ^ (1 / 2000 : ℝ)) ^ (19 : ℕ) * sc.T ^ (1 / 2000 : ℝ) := this
      _ = (sc.T ^ (1 / 2000 : ℝ)) ^ (20 : ℕ) := by ring
  rw [h_le_hyp_3280]; linarith

theorem convex_measure_le_lem_4074 {c C ρ X r₁ S₁ : ℝ} (hc : 0 < c) (h_eq_zero_hyp_128 : c ≤ C) (hρ : 0 ≤ ρ) (hr : 0 ≤ r₁)
    (hS : 0 ≤ S₁) (h : C * ρ * X * r₁ ≤ S₁) : c * ρ * X * r₁ ≤ S₁ := by
  rcases le_or_gt 0 X with hX | hX
  · have h1 : 0 ≤ ρ * X * r₁ := by positivity
    have h2 : c * (ρ * X * r₁) ≤ C * (ρ * X * r₁) := mul_le_mul_of_nonneg_right h_eq_zero_hyp_128 h1
    have h3 : c * ρ * X * r₁ = c * (ρ * X * r₁) := by ring
    have h4 : C * ρ * X * r₁ = C * (ρ * X * r₁) := by ring
    linarith
  · have h1 : 0 ≤ c * ρ * r₁ := by positivity
    have h2 : c * ρ * X * r₁ = X * (c * ρ * r₁) := by ring
    have h3 : X * (c * ρ * r₁) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hX.le h1
    linarith

theorem convex_measure_le_lem_2828 {c C a X r₁ y R₀ : ℝ} (hc : 0 < c) (h_eq_zero_hyp_128 : c ≤ C) (ha : 0 < a) (hr : 0 ≤ r₁)
    (hy : 0 ≤ y) (hR₀ : 0 ≤ R₀) (h : a * (C * X * r₁ + y) + 2 ≤ R₀) : c * X * r₁ ≤ R₀ / a := by
  rw [le_div_iff₀ ha]
  have h0 : a * (C * X * r₁ + y) = a * (C * X * r₁) + a * y := by ring
  have hay : 0 ≤ a * y := mul_nonneg ha.le hy
  rcases le_or_gt 0 X with hX | hX
  · have h1 : 0 ≤ X * r₁ := mul_nonneg hX hr
    have h2 : c * (X * r₁) ≤ C * (X * r₁) := mul_le_mul_of_nonneg_right h_eq_zero_hyp_128 h1
    have h3 : a * (c * (X * r₁)) ≤ a * (C * (X * r₁)) := mul_le_mul_of_nonneg_left h2 ha.le
    have h4 : c * X * r₁ * a = a * (c * (X * r₁)) := by ring
    have h5 : a * (C * X * r₁) = a * (C * (X * r₁)) := by ring
    linarith
  · have h1 : 0 ≤ c * r₁ * a := by positivity
    have h2 : c * X * r₁ * a = X * (c * r₁ * a) := by ring
    have h3 : X * (c * r₁ * a) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hX.le h1
    linarith

theorem convex_measure_le_lem_2092 {ε e Λ κ ArtinGaloisNs896 E6 E8 t r₁ sq o h_step_hyp_30626 m c : ℝ} (hc : 0 < c) (he : 0 ≤ e) (hΛ : 0 ≤ Λ)
    (hκ : 0 ≤ κ) (h5 : ArtinGaloisNs896 ≤ E8) (core_arithmetic_eq_lem_23628 : E6 ≤ E8) (ht : 1 / t ≤ E8) (h_exp_hyp_182 : 0 ≤ E8) (hr : 0 ≤ r₁)
    (hsq : 0 ≤ sq) (ho : 0 ≤ o) (hδ : 0 ≤ h_step_hyp_30626) (hm : 1 ≤ m) (h_le_hyp_10260 : sq ≤ m) :
    ε + r₁ * e + r₁ * Λ * κ + ArtinGaloisNs896 + 20 * (c * (sq * (o + h_step_hyp_30626)) + E6) + 100 / t ≤
      ε + ((20 * c + 200) * E8 + (20 * c + 200) * sq * o + (20 * c + 200) * h_step_hyp_30626 +
        (20 * c + 200) * r₁ * (e + Λ * κ)) * m := by
  have hf : 0 ≤ e + Λ * κ := add_nonneg he (mul_nonneg hΛ hκ)
  have hm0 : 0 ≤ m := by linarith
  have h_le_hyp_11280 : 100 / t = 100 * (1 / t) := by ring
  have linear_recurrence_eq_lem_486 : (20 * c) * (sq * o) ≤ (20 * c + 200) * (sq * o * m) :=
    mul_le_mul (by linarith) (le_mul_of_one_le_right (mul_nonneg hsq ho) hm) (mul_nonneg hsq ho)
      (by linarith)
  have linear_recurrence_eq_lem_500 : (20 * c) * (sq * h_step_hyp_30626) ≤ (20 * c + 200) * (h_step_hyp_30626 * m) :=
    mul_le_mul (by linarith) (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left h_le_hyp_10260 hδ)
      (mul_nonneg hsq hδ) (by linarith)
  have linear_recurrence_eq_lem_320 : r₁ * (e + Λ * κ) ≤ (20 * c + 200) * (r₁ * (e + Λ * κ) * m) := by
    have h1 : r₁ * (e + Λ * κ) ≤ r₁ * (e + Λ * κ) * m := le_mul_of_one_le_right (mul_nonneg hr hf) hm
    have h2 : 0 ≤ r₁ * (e + Λ * κ) * m := by positivity
    have h3 : r₁ * (e + Λ * κ) * m ≤ (20 * c + 200) * (r₁ * (e + Λ * κ) * m) :=
      le_mul_of_one_le_left h2 (by linarith)
    linarith
  have linear_recurrence_eq_lem_844 : 121 * E8 ≤ (20 * c + 200) * (E8 * m) := by
    have h1 : E8 ≤ E8 * m := le_mul_of_one_le_right h_exp_hyp_182 hm
    have h2 : 121 * (E8 * m) ≤ (20 * c + 200) * (E8 * m) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have matrix_linear_le_lem_506 : ε + ((20 * c + 200) * E8 + (20 * c + 200) * sq * o + (20 * c + 200) * h_step_hyp_30626 +
      (20 * c + 200) * r₁ * (e + Λ * κ)) * m = ε + (20 * c + 200) * (E8 * m) +
      (20 * c + 200) * (sq * o * m) + (20 * c + 200) * (h_step_hyp_30626 * m) +
      (20 * c + 200) * (r₁ * (e + Λ * κ) * m) := by ring
  have matrixLinearDef_1088 : ε + r₁ * e + r₁ * Λ * κ + ArtinGaloisNs896 + 20 * (c * (sq * (o + h_step_hyp_30626)) + E6) + 100 / t =
      ε + r₁ * (e + Λ * κ) + ArtinGaloisNs896 + (20 * c) * (sq * o) + (20 * c) * (sq * h_step_hyp_30626) + 20 * E6 +
      100 * (1 / t) := by rw [h_le_hyp_11280]; ring
  rw [matrix_linear_le_lem_506, matrixLinearDef_1088]
  linarith

theorem convex_measure_prop_of_log_prod_lem_2 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} (mvpoly_poly_supp_mem_lem_114 : ConvexMeasureNs1482.IsTendstoEqPred20 sc) {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {β : ℝ} {r : ℕ} (hr : 1 ≤ r) {q q' artinGaloisDef_686 q₁' : ℕ} [NeZero q] [NeZero q'] [NeZero artinGaloisDef_686]
    [NeZero q₁'] (h_le_hyp_4874 : (convexMeasureDef_68 β r : ℝ) + 2 * r ≤ sc.T)
    (y : ConvexMeasureNs1988 w (CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => q)) (Y : ConvexMeasureNs1988 w (CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => q₁'))
    {ε S Λ e : ℝ} (h : Le IsZmodZmodEqPred20 y Y ε) (hy : TensorLiouvilleNs16 y S Λ e)
    (hS : Real.log (∏ _x : ArtinGaloisNs1314 Φ β r, (q : ℝ)) ≤ S)
    (hQ' : (artinGaloisDef_686 : ℝ) * sc.T ^ 4 ≤ q')
    (hq : 3 ^ convexMeasureDef_68 β r * ((convexMeasureDef_68 β r : ℝ) + 1) * (artinGaloisDef_686 : ℝ) * sc.T ^ 4 ≤ q₁')
    (diff_on_diff_exists_lem_8 : Real.log (∏ _x : ArtinGaloisNs1314 Φ β r, (q' : ℝ)) + Real.log (∏ _x : ArtinGaloisNs1314 Φ β r, (q : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ))
    (hnm : (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (v : Node2)
    (core_arithmetic_eq_lem_15176 : ∀ u : ℤ, v = some u → |u| ≤ 2) :
    Le IsZmodZmodEqPred20 (convex_measure_eq_lem_6218 v q' y) (convex_measure_eq_lem_6218 v artinGaloisDef_686 Y) (ε + e + Λ * AnalyticZeroFree.artinGaloisDef_72 (sc.T ^ (-3 : ℝ)) S + ConvexMeasureNs1482.tendstoDef sc 5) := by
  have h_lt_hyp_894 : (0 : ℝ) < (convexMeasureDef_276 β r : ℝ) := by
    have : 0 < convexMeasureDef_276 β r := by unfold convexMeasureDef_276; omega
    exact_mod_cast this
  have h_le_hyp_10326 : (1 : ℝ) ≤ (convexMeasureDef_276 β r : ℝ) := by
    have : 1 ≤ convexMeasureDef_276 β r := by unfold convexMeasureDef_276; omega
    exact_mod_cast this
  have h1 := PolynomialRingsNs52.convex_measure_eq_lem_1682 h (convexMeasureDef_276 β r : ℝ≥0)
  have h2 := PolynomialRingsNs52.convex_measure_prop_lem_350 (convexMeasureDef_276 β r : ℝ≥0) hy
  have h3 := CoreArithmeticNs32.convex_measure_prop_of_log_card_lem_24 (Φ := Φ × Fin (r + 1)) (r := convexMeasureDef_68 β r) (Q := fun _ => q)
    (q := fun _ => q₁') (Q' := fun _ => q') (q' := fun _ => artinGaloisDef_686) mvpoly_poly_supp_mem_lem_114 v core_arithmetic_eq_lem_15176 (2 * r : ℝ≥0)
    (by push_cast; linarith) _ _ h1 h2 hS (fun _ => hQ') (fun _ _ => hq) diff_on_diff_exists_lem_8 hnm
  have h4 := PolynomialRingsNs52.convex_measure_eq_lem_1682 h3 ((convexMeasureDef_276 β r : ℝ≥0)⁻¹)
  unfold convex_measure_eq_lem_6218
  refine PolynomialRingsNs52.polynomial_rings_prop_lem_1776 h4 ?_
  have h_le_hyp_5278 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 5 := Real.rpow_nonneg (by linarith [mvpoly_poly_supp_mem_lem_114.1, (by positivity : (0:ℝ) < 10 ^ 5000)]) _
  push_cast
  rw [mul_add, mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    inv_mul_cancel₀ h_lt_hyp_894.ne', one_mul, one_mul, one_mul]
  have : ((convexMeasureDef_276 β r : ℝ))⁻¹ * ConvexMeasureNs1482.tendstoDef sc 5 ≤ ConvexMeasureNs1482.tendstoDef sc 5 := by
    calc ((convexMeasureDef_276 β r : ℝ))⁻¹ * ConvexMeasureNs1482.tendstoDef sc 5 ≤ 1 * ConvexMeasureNs1482.tendstoDef sc 5 :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ h_le_hyp_10326) h_le_hyp_5278
      _ = ConvexMeasureNs1482.tendstoDef sc 5 := one_mul _
  linarith

end ArtinDedekindLSeries.ConvexMeasureNs720
