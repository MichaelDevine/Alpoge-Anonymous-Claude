module

public import Proofs.CoreArithmetic.ArtinGaloisNs748Drop

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs748.CoreArithmeticNs2400

open PlacedTensorLiouville PlacedTensorLiouville.CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 ArtinDedekindLSeries.ArtinGaloisNs748
open scoped NNReal

variable {𝔏 : Type*} [CoreArithmeticExtendNs4 𝔏] {X : Type*} [MetricSpace X]

theorem core_arithmetic_eq_lem_4822 {p q : FilteredRingGrading 𝔏} (hp : IsCardLePred12 p) (hq : IsCardLePred12 q) : IsCardLePred12 (p ⊞₂ q) := by
  have h1 := CoreArithmeticNs3666.convex_measure_le_lem_3684 (FilteredRingGrading.const (1 : ℝ) : FilteredRingGrading 𝔏) p q
  have h2 := CoreArithmeticNs3666.convex_measure_le_lem_3684 (FilteredRingGrading.const (-1 : ℝ) : FilteredRingGrading 𝔏) p q
  simp only [FilteredRingGrading.convex_measure_eq_lem_1096] at h1 h2
  unfold IsCardLePred12 at hp hq ⊢
  exact le_antisymm (by linarith) (by linarith)

theorem convex_measure_le_lem_1508 (x y : FilteredRingGrading 𝔏) : norm_integral_eq_of_measurable_lem (x ⊞₂ y) ≤ norm_integral_eq_of_measurable_lem x + norm_integral_eq_of_measurable_lem y := by
  have h1 : dist (x ⊞₂ y) x = norm_integral_eq_of_measurable_lem y := by
    rw [dist_comm]
    exact CoreArithmeticNs3666.convex_measure_le_lem_3588 x y
  have h2 := dist_triangle (x ⊞₂ y) x 0
  change dist (x ⊞₂ y) 0 ≤ dist x 0 + norm_integral_eq_of_measurable_lem y
  linarith

theorem abs_le_lem_1784 (S : CoreArithmeticNs3676 𝔏 X) {Λ : X} (hΛ : Λ ∈ S.ComplexAnalyticNs18) {y y' x : FilteredRingGrading 𝔏} (hy : IsCardLePred12 y)
    (hy' : IsCardLePred12 y') (hx : IsCardLePred12 x) :
    |S.wittSubspaceDef_534 Λ y (S.R Λ x) - S.wittSubspaceDef_534 Λ y' (S.R Λ x)| ≤ dist y y' * norm_integral_eq_of_measurable_lem x := by
  have hm := S.prop_fld_256 Λ hΛ x hx
  have h := S.core_arithmetic_le_lem_1526 _ hm _ (S.val_fld_1920 hΛ) y y' hy hy'
  rw [S.prop_fld_974 Λ hΛ x hx] at h
  have e : S.wittSubspaceDef_534 Λ y (S.R Λ x) - S.wittSubspaceDef_534 Λ y' (S.R Λ x) =
      (S.b y (S.R Λ x) - S.b y' (S.R Λ x)) - (S.b y Λ - S.b y' Λ) := by
    unfold CoreArithmeticNs3676.wittSubspaceDef_534
    ring
  rw [e]
  exact h

theorem abs_le_lem_2402 (S : CoreArithmeticNs3676 𝔏 X) {Λ : X} (hΛ : Λ ∈ S.ComplexAnalyticNs18) {y x x' : FilteredRingGrading 𝔏} (hy : IsCardLePred12 y)
    (hx : IsCardLePred12 x) (hx' : IsCardLePred12 x') :
    |S.wittSubspaceDef_534 Λ y (S.R Λ x) - S.wittSubspaceDef_534 Λ y (S.R Λ x')| ≤ norm_integral_eq_of_measurable_lem y * dist x x' := by
  have hm := S.prop_fld_256 Λ hΛ x hx
  have hm' := S.prop_fld_256 Λ hΛ x' hx'
  have h := S.core_arithmetic_le_lem_1526 _ hm _ hm' y 0 hy FilteredRingGrading.convex_measure_eq_zero_lem_854
  rw [S.mvpoly_poly_eq_lem_1076 _ hm, S.mvpoly_poly_eq_lem_1076 _ hm', sub_zero, sub_zero] at h
  have hd := S.prop_fld_1100 Λ hΛ x x' hx hx'
  have e : S.wittSubspaceDef_534 Λ y (S.R Λ x) - S.wittSubspaceDef_534 Λ y (S.R Λ x') = S.b y (S.R Λ x) - S.b y (S.R Λ x') := by
    unfold CoreArithmeticNs3676.wittSubspaceDef_534
    ring
  rw [e]
  calc _ ≤ dist y 0 * dist (S.R Λ x) (S.R Λ x') := h
    _ ≤ dist y 0 * dist x x' := mul_le_mul_of_nonneg_left hd dist_nonneg

theorem core_arithmetic_prop_lem_506 (S : CoreArithmeticNs3676 𝔏 X) {ConvexMeasureNs1540 : Set (FilteredRingGrading 𝔏)} {Y : Finset (FilteredRingGrading 𝔏)}
    {P : Finset (FilteredRingGrading 𝔏 × FilteredRingGrading 𝔏)} {e ε κ r r' : ℝ} {Λ : X} (hΛ : Λ ∈ S.ComplexAnalyticNs18)
    (hst : S.CoreArithmeticNs50 ConvexMeasureNs1540 Y P e ε Λ) (hL : IsComputableExistsPred12 Y P r) (combinatoricsGraphDef_90 : IsAbsLePred120 Y r' κ ConvexMeasureNs1540) {A : ℝ≥0}
    {ρ θ : ℝ} {u₀ u₁ z₁ w₁ z₂ w₂ : FilteredRingGrading 𝔏} (h_not_hyp_8 : A • u₀ ∈ Y) (h_ne_zero_hyp_810 : IsCardLePred12 u₀) (hu₁ : IsCardLePred12 u₁)
    (hz₁ : IsCardLePred12 z₁) (hw₁ : IsCardLePred12 w₁) (hz₂ : z₂ ∈ ConvexMeasureNs1540) (hw₂ : IsCardLePred12 w₂) (h_mem_hyp_52 : A • w₂ ∈ ConvexMeasureNs1540)
    (hdu : dist u₁ u₀ ≤ θ) (h_norm_lt_hyp_44 : dist z₁ z₂ ≤ θ) (h_deg_hyp_22 : dist w₁ w₂ ≤ θ) (h_eq_hyp_2426 : norm_integral_eq_of_measurable_lem u₀ ≤ ρ)
    (hnz : norm_integral_eq_of_measurable_lem z₁ ≤ ρ) (h_step_hyp_41738 : norm_integral_eq_of_measurable_lem w₁ ≤ ρ) (he : e + 2 * κ ≤ 1) (hκ : 0 ≤ κ) :
    |S.wittSubspaceDef_534 Λ z₁ (S.R Λ (A • (u₁ ⊞₂ w₁))) - S.wittSubspaceDef_534 Λ z₁ (S.R Λ (A • w₁))| ≤
      2 * (r' + 1) * √(e + 2 * κ) + κ + r' * √(2 * (e + κ)) + A * θ * (6 * ρ + 4 * θ) := by
  have hθ : 0 ≤ θ := dist_nonneg.trans hdu
  have hρ : 0 ≤ ρ := (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _).trans h_eq_hyp_2426
  have hA : (0 : ℝ) ≤ A := A.2
  have h_step_hyp_55028 : IsCardLePred12 z₂ := (combinatoricsGraphDef_90 z₂ hz₂).1
  have ha₁ : IsCardLePred12 (A • (u₁ ⊞₂ w₁)) := CoreArithmeticNs3676.core_arithmetic_le_lem_5044 (core_arithmetic_eq_lem_4822 hu₁ hw₁) A
  have hb₁ : IsCardLePred12 (A • (u₀ ⊞₂ w₂)) := CoreArithmeticNs3676.core_arithmetic_le_lem_5044 (core_arithmetic_eq_lem_4822 h_ne_zero_hyp_810 hw₂) A
  have hc₁ : IsCardLePred12 (A • w₁) := CoreArithmeticNs3676.core_arithmetic_le_lem_5044 hw₁ A
  have hc₂ : IsCardLePred12 (A • w₂) := CoreArithmeticNs3676.core_arithmetic_le_lem_5044 hw₂ A
  have h_le_hyp_9048 : norm_integral_eq_of_measurable_lem u₁ ≤ ρ + θ := by
    have := dist_triangle u₁ u₀ 0
    change dist u₀ 0 ≤ ρ at h_eq_hyp_2426
    change dist u₁ 0 ≤ ρ + θ
    linarith
  have h_le_hyp_13178 : norm_integral_eq_of_measurable_lem z₂ ≤ ρ + θ := by
    have := dist_triangle z₂ z₁ 0
    rw [dist_comm] at h_norm_lt_hyp_44
    change dist z₁ 0 ≤ ρ at hnz
    change dist z₂ 0 ≤ ρ + θ
    linarith
  have h_step_hyp_26074 : norm_integral_eq_of_measurable_lem (A • (u₁ ⊞₂ w₁)) ≤ A * (2 * ρ + θ) := by
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_6884]
    exact mul_le_mul_of_nonneg_left (by linarith [convex_measure_le_lem_1508 u₁ w₁]) hA
  have h_step_hyp_59926 : dist (A • (u₁ ⊞₂ w₁)) (A • (u₀ ⊞₂ w₂)) ≤ A * (2 * θ) := by
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    exact mul_le_mul_of_nonneg_left ((CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _).trans (by linarith)) hA
  have hnc : norm_integral_eq_of_measurable_lem (A • w₁) ≤ A * ρ := by
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_6884]
    exact mul_le_mul_of_nonneg_left h_step_hyp_41738 hA
  have hdc : dist (A • w₁) (A • w₂) ≤ A * θ := by
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    exact mul_le_mul_of_nonneg_left h_deg_hyp_22 hA
  have PolynomialRingsNs1186 : dist z₁ z₂ * norm_integral_eq_of_measurable_lem (A • (u₁ ⊞₂ w₁)) ≤ θ * (A * (2 * ρ + θ)) :=
    mul_le_mul h_norm_lt_hyp_44 h_step_hyp_26074 (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _) hθ
  have MatrixLinearNs1124 : norm_integral_eq_of_measurable_lem z₂ * dist (A • (u₁ ⊞₂ w₁)) (A • (u₀ ⊞₂ w₂)) ≤ (ρ + θ) * (A * (2 * θ)) :=
    mul_le_mul h_le_hyp_13178 h_step_hyp_59926 dist_nonneg (by linarith)
  have PolynomialRingsNs2176 : dist z₁ z₂ * norm_integral_eq_of_measurable_lem (A • w₁) ≤ θ * (A * ρ) := mul_le_mul h_norm_lt_hyp_44 hnc (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _) hθ
  have MatrixLinearNs1284 : norm_integral_eq_of_measurable_lem z₂ * dist (A • w₁) (A • w₂) ≤ (ρ + θ) * (A * θ) :=
    mul_le_mul h_le_hyp_13178 hdc dist_nonneg (by linarith)
  have hsum : θ * (A * (2 * ρ + θ)) + (ρ + θ) * (A * (2 * θ)) + θ * (A * ρ) + (ρ + θ) * (A * θ) =
      A * θ * (6 * ρ + 4 * θ) := by ring
  have CoreArithmeticNs3744 := abs_le_lem_1784 S hΛ hz₁ h_step_hyp_55028 ha₁
  have E2 := abs_le_lem_2402 S hΛ h_step_hyp_55028 ha₁ hb₁
  have PolynomialRingsNs606 := abs_le_lem_1784 S hΛ hz₁ h_step_hyp_55028 hc₁
  have CoreArithmeticNs2568 := abs_le_lem_2402 S hΛ h_step_hyp_55028 hc₁ hc₂
  have h_step_hyp_35236 := CoreArithmeticNs3676.CoreArithmeticNs50.drop S hΛ hst hL combinatoricsGraphDef_90 h_not_hyp_8 h_ne_zero_hyp_810 hz₂ hw₂ h_mem_hyp_52 he hκ
  rw [abs_le] at CoreArithmeticNs3744 E2 PolynomialRingsNs606 CoreArithmeticNs2568 h_step_hyp_35236 ⊢
  constructor <;> linarith [CoreArithmeticNs3744.1, CoreArithmeticNs3744.2, E2.1, E2.2, PolynomialRingsNs606.1, PolynomialRingsNs606.2, CoreArithmeticNs2568.1, CoreArithmeticNs2568.2, h_step_hyp_35236.1, h_step_hyp_35236.2]

end ArtinDedekindLSeries.ArtinGaloisNs748.CoreArithmeticNs2400
