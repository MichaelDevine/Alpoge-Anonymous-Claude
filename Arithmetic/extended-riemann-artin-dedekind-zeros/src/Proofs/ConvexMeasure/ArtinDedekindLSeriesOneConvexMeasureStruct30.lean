module
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
import Proofs.ConvexMeasure.AnalyticZeroFreeLogExists12
import Proofs.ConvexMeasure.AnalyticZeroFreeLogExists22
import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart15
import Proofs.CoreArithmetic.AnalyticZeroFreeCardLe90
import Proofs.CoreArithmetic.CoreArithmeticNs24ConeCoreArithmeticEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureIffPart4
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
import Proofs.ConvexMeasure.ConvexMeasureNs436SumLe1180
import Proofs.ConvexMeasure.ConvexMeasureNs508ZmodEq38

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

namespace PolynomialRingsNs52

structure ConvexMeasureStruct30 (S S₁ δ : ℝ) : Prop where
  prop_fld_1016 : 100 ≤ S
  prop_fld_2148 : 10 ^ 9 ≤ S₁
  prop_fld_396 : S₁ ≤ S
  prop_fld_560 : S₁ ^ 8 ≤ S
  prop_fld_1112 : 1 / S₁ ≤ δ
  prop_fld_2226 : δ ≤ 1
  coeff_nat_deg_sum_iff_lem : ∃ ω : ConvexMeasureNs10, S ^ 140 ≤ ω.Λ

section One

variable {Γ Γ' Φ Θ : Type} [Fintype Γ] [Fintype Γ'] [Fintype Φ] [Fintype Θ]

theorem witt_subspace_prop_lem_1006 {y : ConvexMeasureNs1988 w Γ} {R R' D D' o o' : ℝ} (h : WittSubspaceNs42 y R D o) (hR : R ≤ R') (hD : D ≤ D')
    (ho : o ≤ o') : WittSubspaceNs42 y R' D' o' := by
  exact fun X hX => CombinatoricsGraphNs232.ConvexMeasureNs14.mono _ (h X hX) hR hD ho

theorem convex_measure_prop_lem_496 {f : Γ' → Γ} (hf : CoreArithmeticNs118 f) {y : ConvexMeasureNs1988 w Γ} {R D o : ℝ} (h : WittSubspaceNs42 y R D o) :
    WittSubspaceNs42 (tensorLiouvilleDef_10 f hf y) R D o := by
  exact fun X hX => h _ (convex_measure_eq_lem_5558 hf X hX)

theorem convex_measure_prop_of_zmod_lem_308 {S S₁ δ : ℝ} (hr : ConvexMeasureStruct30 S S₁ δ) (c : ℝ≥0) (hc : (c : ℝ) ≤ S₁) {y : ConvexMeasureNs1988 w Γ}
    {R D o : ℝ} (hR : R ≤ S₁) (hD : D ≤ S / 10 ^ 9) (h : WittSubspaceNs42 y R D o) :
    WittSubspaceNs42 (y.smul c) (c * R + δ) (c * D + S₁ ^ 6 * Real.log S) (c * o + δ) := by
  intro X hX
  obtain ⟨r, hr', hd⟩ := h X hX
  have prop_fld_1244 : 0 < δ := lt_of_lt_of_le (by have := hr.prop_fld_2148; positivity) hr.prop_fld_1112
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log S := Real.log_nonneg (by linarith [hr.prop_fld_1016])
  have core_arithmetic_eq_lem_23628 : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (pow_nonneg (by linarith [hr.prop_fld_2148]) 6) diff_on_diff_exists_lem_8
  refine ⟨c • r, (IsRat.smul w.witt_subspace_eq_of_mvpoly_poly_lem_350 hr' c).mono (by linarith) (by linarith), ?_⟩
  show dist (c • r) (c • y.Y X) ≤ c * o + δ
  rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
  have := mul_le_mul_of_nonneg_left hd (NNReal.coe_nonneg c)
  linarith

theorem log_prop_lem_42 {S S₁ δ : ℝ} (hr : ConvexMeasureStruct30 S S₁ δ) (ρ : ℝ≥0) (hρ : (ρ : ℝ) ≤ S₁) (φ : Γ → Θ) {σ : ℝ}
    (hσ : 1 ≤ σ) (h_step_hyp_15786 : σ ≤ S₁) (hH : ∀ X : towerBound → Γ, MatrixLinearNs1134 X → H (fun o => φ (X o)) ≤ σ ^ 2) {y : ConvexMeasureNs1988 w Γ}
    {R D o : ℝ} (hR : R ≤ S₁) (hD : D ≤ S / 10 ^ 9) (h : WittSubspaceNs42 y R D o) :
    WittSubspaceNs42 (convex_measure_prop_lem_130 ρ φ y) (R + 20 * ρ * σ * (1 + Real.log (σ / δ)) + 1) (D + S₁ ^ 6 * Real.log S)
      (o + (2 * ρ + 1) * δ) := by
  intro X hX
  obtain ⟨r, hr', hd⟩ := h X hX
  obtain ⟨ω, hΛ⟩ := hr.coeff_nat_deg_sum_iff_lem
  have hS := hr.prop_fld_1016
  have hS₁ := hr.prop_fld_2148
  have h_eq_hyp_6340 := hr.prop_fld_396
  have prop_fld_1244 : 0 < δ := lt_of_lt_of_le (by positivity) hr.prop_fld_1112
  have hδ1 := hr.prop_fld_2226
  have diff_on_diff_exists_lem_8 : 0 < Real.log S := Real.log_pos (by linarith)
  have IsConvexMeasureExistsPred82 : Loc fun o => φ (X o) := hX.1.comp φ
  obtain ⟨s, hs, artin_galois_eq_lem_3870, -⟩ := prime_le_of_log_lem w.witt_subspace_eq_of_mvpoly_poly_lem_350 IsConvexMeasureExistsPred82 hσ prop_fld_1244 hδ1 (hH X hX)
  have h_lt_hyp_894 : (0 : ℝ) ≤ ρ := NNReal.coe_nonneg ρ
  have h_le_hyp_11230 : σ / δ ≤ S₁ ^ 2 := by
    rw [div_le_iff₀ prop_fld_1244]
    have : 1 ≤ S₁ * δ := by
      have h_le_hyp_9148 := hr.prop_fld_1112
      rw [div_le_iff₀ (by linarith)] at h_le_hyp_9148
      linarith
    nlinarith
  have hln : Real.log (σ / δ) ≤ S₁ ^ 2 :=
    (Real.log_le_sub_one_of_pos (div_pos (by linarith) prop_fld_1244)).trans (by linarith)
  have h_log_le_hyp_190 : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ prop_fld_1244]; linarith)
  set PolynomialRingsNs1156 := 20 * σ * (1 + Real.log (σ / δ)) with hRs
  have h_lt_hyp_906 : 0 ≤ PolynomialRingsNs1156 := by positivity
  have h_le_hyp_13858 : ρ * PolynomialRingsNs1156 ≤ 40 * S₁ ^ 4 := by
    have h1 : PolynomialRingsNs1156 ≤ 20 * S₁ * (1 + S₁ ^ 2) := by
      rw [hRs]; apply mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    calc ρ * PolynomialRingsNs1156 ≤ S₁ * (20 * S₁ * (1 + S₁ ^ 2)) := mul_le_mul hρ h1 h_lt_hyp_906 (by linarith)
      _ ≤ 40 * S₁ ^ 4 := by nlinarith
  have h_eq_hyp_7468 : ρ * (2000 * (σ + 1)) ≤ 4000 * S₁ ^ 2 := by
    calc ρ * (2000 * (σ + 1)) ≤ S₁ * (2000 * (S₁ + 1)) := mul_le_mul hρ (by linarith) (by positivity) (by linarith)
      _ ≤ 4000 * S₁ ^ 2 := by nlinarith
  have val_fld_2704 : 100 ≤ S ^ 5 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hS 5]
  have val_fld_1558 : S₁ ^ 4 ≤ S ^ 4 := pow_le_pow_left₀ (by linarith) h_eq_hyp_6340 4
  have h_le_hyp_14890 : 100 * S ^ 4 ≤ S ^ 5 := by nlinarith [pow_nonneg (show (0 : ℝ) ≤ S by linarith) 4]
  have h_le_hyp_13786 : S ≤ S ^ 5 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (show (1 : ℝ) ≤ S by linarith) 4]
  have hinv : 1 / S ^ 5 ≤ δ := by
    refine le_trans ?_ hr.prop_fld_1112
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have h_eq_hyp_8132 : (S ^ 5) ^ 10 ≤ ω.Λ := by
    rw [← pow_mul]
    exact le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hΛ
  have h_prod_le_hyp_10 : D ≤ S ^ 5 := by linarith
  obtain ⟨u, hu, hud, -⟩ := log_exists_lem_22 w.witt_subspace_eq_of_mvpoly_poly_lem_350 ω val_fld_2704 hinv hδ1 (by linarith) (by nlinarith) h_prod_le_hyp_10
    (by nlinarith) h_eq_hyp_8132 hr' (IsRat.smul w.witt_subspace_eq_of_mvpoly_poly_lem_350 hs ρ)
  have h_log_le_hyp_570 : Real.log (S ^ 5) = 5 * Real.log S := by rw [Real.log_pow]; norm_num
  rw [h_log_le_hyp_570] at hu
  refine ⟨u, hu.mono ?_ ?_, ?_⟩
  · have : (ρ : ℝ) * PolynomialRingsNs1156 = 20 * ρ * σ * (1 + Real.log (σ / δ)) := by rw [hRs]; ring
    linarith
  · have h3 : (1 : ℝ) ≤ S₁ ^ 3 := one_le_pow₀ (by linarith)
    have h4 : S₁ ≤ S₁ ^ 4 := by
      calc S₁ = S₁ * 1 := by ring
        _ ≤ S₁ * S₁ ^ 3 := mul_le_mul_of_nonneg_left h3 (by linarith)
        _ = S₁ ^ 4 := by ring
    have hR1 : R + ρ * PolynomialRingsNs1156 + 1 ≤ 42 * S₁ ^ 4 := by linarith
    have val_fld_1682 : 1 ≤ Real.log S := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have h_le_hyp_4022 : 0 ≤ Real.log S := by linarith
    have hA : ρ * (2000 * (σ + 1)) ≤ 4000 * S₁ ^ 2 * Real.log S :=
      h_eq_hyp_7468.trans (le_mul_of_one_le_right (by positivity) val_fld_1682)
    have hB : 10 ^ 4 * (R + ρ * PolynomialRingsNs1156 + 1) * (5 * Real.log S) ≤ 10 ^ 4 * (42 * S₁ ^ 4) * (5 * Real.log S) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR1 (by norm_num)) (by linarith)
    have h2 : (10 : ℝ) ^ 18 ≤ S₁ ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num) hS₁ 2
      norm_num at this ⊢
      linarith
    have h_le_hyp_12202 : S₁ ^ 2 ≤ S₁ ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have core_arithmetic_eq_lem_23628 : (10 : ℝ) ^ 18 * S₁ ^ 4 ≤ S₁ ^ 6 := by
      have := mul_le_mul_of_nonneg_right h2 (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 4)
      calc (10 : ℝ) ^ 18 * S₁ ^ 4 ≤ S₁ ^ 2 * S₁ ^ 4 := this
        _ = S₁ ^ 6 := by ring
    have hC : 4000 * S₁ ^ 2 + 10 ^ 4 * (42 * S₁ ^ 4) * 5 ≤ S₁ ^ 6 := by linarith
    have val_fld_4704 := mul_le_mul_of_nonneg_right hC h_le_hyp_4022
    have hfin : ρ * (2000 * (σ + 1)) + 10 ^ 4 * (R + ρ * PolynomialRingsNs1156 + 1) * (5 * Real.log S) ≤ S₁ ^ 6 * Real.log S := by
      nlinarith
    linarith
  · show dist u (y.Y X ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => φ (X o)) ≤ o + (2 * ρ + 1) * δ
    have h1 := CoreArithmeticNs3666.convex_measure_eq_lem_7224 r (ρ • s) (y.Y X) (ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => φ (X o))
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem] at h1
    have h2 := mul_le_mul_of_nonneg_left artin_galois_eq_lem_3870 h_lt_hyp_894
    have h3 := dist_triangle u (r ⊞₂ ρ • s) (y.Y X ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => φ (X o))
    nlinarith

theorem log_prop_lem_2 [Nonempty Φ] {S S₁ δ : ℝ} (hr : ConvexMeasureStruct30 S S₁ δ) {y : ConvexMeasureNs1988 w (Γ × Φ)} {R D o : ℝ} (hR : R ≤ S₁)
    (hD : D ≤ S / 10 ^ 9) (h : WittSubspaceNs42 y R D o) : WittSubspaceNs42 (push y) (R + δ) (D + S₁ ^ 6 * Real.log S) (o + 2 * δ) := by
  intro X hX
  obtain ⟨U, hU, hind⟩ := sum_eq_zero_of_submodule_card_lem Φ hX.1
  have h_le_hyp_10292 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X U) := convex_measure_iff_lem_102.2 ⟨hX, hU, hind.symm⟩
  rw [matrix_linear_eq_lem_12342 y X U h_le_hyp_10292]
  obtain ⟨r, hr', hd⟩ := h _ h_le_hyp_10292
  obtain ⟨ω, hΛ⟩ := hr.coeff_nat_deg_sum_iff_lem
  have hS := hr.prop_fld_1016
  have hS₁ := hr.prop_fld_2148
  have h_eq_hyp_6340 := hr.prop_fld_396
  have deriv_coeff_nat_deg_le_lem_6 : S₁ ^ 5 ≤ S := le_trans (pow_le_pow_right₀ (by linarith [hr.prop_fld_2148]) (by norm_num)) hr.prop_fld_560
  have prop_fld_1244 : 0 < δ := lt_of_lt_of_le (by positivity) hr.prop_fld_1112
  have hδ1 := hr.prop_fld_2226
  have h_le_hyp_11772 : 1 ≤ S₁ * δ := by
    have h_le_hyp_9148 := hr.prop_fld_1112
    rw [div_le_iff₀ (by linarith)] at h_le_hyp_9148
    linarith
  set a : ℝ := 2 * S₁ / δ with ha
  have ha0 : 0 ≤ a := by positivity
  have h_step_hyp_16342 : a * δ = 2 * S₁ := by rw [ha]; field_simp
  have haS : a ≤ 2 * S₁ ^ 2 := by
    rw [ha, div_le_iff₀ prop_fld_1244]
    nlinarith
  set N : ℕ := ⌈a ^ 2⌉₊ + 1 with hN
  have val_fld_4070 : 0 < N := Nat.succ_pos _
  have h_step_hyp_62530 : a ^ 2 ≤ (N : ℝ) := by
    rw [hN]
    push_cast
    linarith [Nat.le_ceil (a ^ 2)]
  have h_abs_le_hyp_192 : (N : ℝ) ≤ 4 * S₁ ^ 4 + 2 := by
    rw [hN]
    push_cast
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ a ^ 2 by positivity)
    have h2 : a ^ 2 ≤ (2 * S₁ ^ 2) ^ 2 := pow_le_pow_left₀ ha0 haS 2
    nlinarith
  have h4 : (2 : ℝ) ≤ S₁ ^ 4 := by nlinarith [one_le_pow₀ (n := 3) (show (1 : ℝ) ≤ S₁ by linarith)]
  have h5 : 5 * S₁ ^ 4 ≤ S₁ ^ 5 := by
    have := mul_le_mul_of_nonneg_right (show (5 : ℝ) ≤ S₁ by linarith) (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 4)
    calc 5 * S₁ ^ 4 ≤ S₁ * S₁ ^ 4 := this
      _ = S₁ ^ 5 := by ring
  have h_le_hyp_12420 : (N : ℝ) ≤ S := by linarith
  have hinv : 1 / S ≤ δ := le_trans (one_div_le_one_div_of_le (by linarith) h_eq_hyp_6340) hr.prop_fld_1112
  obtain ⟨u, hu, hud, -⟩ := log_sqrt_exists_lem w.witt_subspace_eq_of_mvpoly_poly_lem_350 ω hS hinv hδ1 (by linarith) (by linarith) hX.1 hr' val_fld_4070 h_le_hyp_12420
    one_pos le_rfl hΛ
  have hsq : a ≤ Real.sqrt N := by
    calc a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha0).symm
      _ ≤ Real.sqrt N := Real.sqrt_le_sqrt h_step_hyp_62530
  have h_le_hyp_7788 : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast val_fld_4070)
  have h_step_hyp_27034 : 2 * R / Real.sqrt N ≤ δ := by
    rw [div_le_iff₀ h_le_hyp_7788]
    nlinarith
  refine ⟨u, hu.mono le_rfl ?_, ?_⟩
  · have val_fld_1682 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
    have h_le_hyp_11796 : (N : ℝ) * (R + 1) ≤ (4 * S₁ ^ 4 + 2) * (S₁ + 1) := by
      rcases le_or_gt 0 (R + 1) with h0 | h0
      · exact mul_le_mul h_abs_le_hyp_192 (by linarith) h0 (by positivity)
      · have : (N : ℝ) * (R + 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h0.le
        have : 0 ≤ (4 * S₁ ^ 4 + 2) * (S₁ + 1) := by positivity
        linarith
    have core_arithmetic_eq_lem_23628 : 4 * 10 ^ 5 * ((4 * S₁ ^ 4 + 2) * (S₁ + 1)) ≤ S₁ ^ 6 := by
      have e1 : (4 * S₁ ^ 4 + 2) * (S₁ + 1) ≤ 10 * S₁ ^ 5 := by nlinarith
      have e2 : 4 * 10 ^ 6 * S₁ ^ 5 ≤ S₁ ^ 6 := by
        have := mul_le_mul_of_nonneg_right (show (4 * 10 ^ 6 : ℝ) ≤ S₁ by linarith)
          (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 5)
        calc 4 * 10 ^ 6 * S₁ ^ 5 ≤ S₁ * S₁ ^ 5 := this
          _ = S₁ ^ 6 := by ring
      linarith
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_le_hyp_11796 (by norm_num : (0 : ℝ) ≤ 4 * 10 ^ 5)) val_fld_1682
    have := mul_le_mul_of_nonneg_right core_arithmetic_eq_lem_23628 val_fld_1682
    nlinarith
  · have h1 := CoreArithmeticNs24.core_arithmetic_le_lem_4532 X r (y.Y (mvpoly_poly_eq_lem_28 X U))
    have h2 := dist_triangle u (absDef_484 X r) (absDef_484 X (y.Y (mvpoly_poly_eq_lem_28 X U)))
    linarith

theorem log_prop_of_card_lem_4 {S S₁ δ : ℝ} (hr : ConvexMeasureStruct30 S S₁ δ) (θ : ℝ≥0) (hθ : (θ : ℝ) ≤ S₁) {σ : ℝ} (hσ : 1 ≤ σ)
    (h_step_hyp_15786 : σ ≤ S₁) (hH : Real.log (Fintype.card Γ) ≤ σ ^ 2) {y : ConvexMeasureNs1988 w Γ} {R D o : ℝ} (hR : R ≤ S₁)
    (hR' : R + 20 * θ * σ * (1 + Real.log (σ / δ)) + 1 ≤ S₁) (hD : D ≤ S / 10 ^ 9) (h : WittSubspaceNs42 y R D o) :
    WittSubspaceNs42 (card_prop_lem_8 θ y) (R + 20 * θ * σ * (1 + Real.log (σ / δ)) + 1) (D + S₁ ^ 6 * Real.log S)
      (o + (2 * θ + 3) * δ) := by
  have hro : ConvexMeasureNs508.ConvexMeasureNs326 S S₁ δ := ⟨hr.prop_fld_2148, hr.prop_fld_560,
    le_trans (one_div_le_one_div_of_le (by linarith [hr.prop_fld_2148]) (by linarith [hr.prop_fld_2148])) hr.prop_fld_1112, hr.prop_fld_2226, hr.coeff_nat_deg_sum_iff_lem⟩
  intro X hX
  have prop_fld_1244 : 0 < δ := lt_of_lt_of_le (by have := hr.prop_fld_2148; positivity) hr.prop_fld_1112
  have hS : 0 ≤ S := by linarith [hr.prop_fld_1016]
  have hη : 1 / (8 * S₁) ≤ δ / 2 := by
    have h := hr.prop_fld_1112
    rw [div_le_iff₀ (by linarith [hr.prop_fld_2148])] at h
    rw [div_le_div_iff₀ (by linarith [hr.prop_fld_2148]) (by norm_num)]
    linarith
  have hA := ConvexMeasureNs508.log_prop_of_card_lem hro hη (by linarith [hr.prop_fld_2226]) hX (y.fix X hX) θ hθ hσ h_step_hyp_15786 hH (h X hX)
    (by linarith [hr.prop_fld_2226]) (by linarith)
  have h_step_hyp_50992 : 0 ≤ (θ : ℝ) * δ := mul_nonneg (NNReal.coe_nonneg θ) prop_fld_1244.le
  exact CombinatoricsGraphNs232.ConvexMeasureNs14.mono _ hA (by linarith [hr.prop_fld_2226]) le_rfl (by linarith)

theorem log_eq_lem_190 {S S₁ δ : ℝ} (hr : ConvexMeasureStruct30 S S₁ δ) {N : ℕ} (hN : 1 ≤ N) {y : ConvexMeasureNs1988 w Γ} {R D o : ℝ}
    (hR : N * (R + 1) ≤ S₁) (hD : N * D + N * S₁ ^ 6 * Real.log S ≤ S) (h : WittSubspaceNs42 y R D o) :
    WittSubspaceNs42 (ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : Fin N => y) (N * (R + δ)) (N * D + N * S₁ ^ 6 * Real.log S) (N * (o + δ)) := by
  obtain ⟨ω, hΛ⟩ := hr.coeff_nat_deg_sum_iff_lem
  exact ConvexMeasureNs436.log_eq_lem_98 hr.prop_fld_1016 hr.prop_fld_2148 hr.prop_fld_396 hr.prop_fld_1112 hr.prop_fld_2226 ω hΛ hN hR hD h

end One

section MatrixLinearNs726

variable {σ' : Type} [Fintype σ'] [DecidableEq σ'] {q : σ' → ℕ} [∀ α, NeZero (q α)]

theorem log_prop_of_prod_lem_2 {S S₁ δ : ℝ} (hr : ConvexMeasureStruct30 S S₁ δ) (ρ : ℝ≥0) (hρ : (ρ : ℝ) ≤ S₁) (q' : σ' → ℕ)
    [∀ α, NeZero (q' α)] {σ : ℝ} (hσ : 1 ≤ σ) (h_step_hyp_15786 : σ ≤ S₁) (hH : Real.log (∏ α, (q α : ℝ)) ≤ σ ^ 2)
    {y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))} {R D o : ℝ} (hR : R ≤ S₁)
    (hR' : R + 20 * ρ * σ * (1 + Real.log (σ / δ)) + 2 ≤ S₁) (hD : D ≤ S / 10 ^ 9) (h : WittSubspaceNs42 y R D o) :
    WittSubspaceNs42 (core_arithmetic_prop_of_inj_lem ρ q' y) (R + 20 * ρ * σ * (1 + Real.log (σ / δ)) + 2) (D + 2 * S₁ ^ 6 * Real.log S)
      (o + (2 * ρ + 3) * δ) := by
  have hro : ConvexMeasureNs508.ConvexMeasureNs326 S S₁ δ := ⟨hr.prop_fld_2148, hr.prop_fld_560,
    le_trans (one_div_le_one_div_of_le (by linarith [hr.prop_fld_2148]) (by linarith [hr.prop_fld_2148])) hr.prop_fld_1112, hr.prop_fld_2226, hr.coeff_nat_deg_sum_iff_lem⟩
  exact ConvexMeasureNs508.log_prop_of_prod_lem_8 hro hr.prop_fld_1112 ρ hρ q' hσ h_step_hyp_15786 hH hR hR' hD h

theorem log_prop_of_prod_lem_6 {S S₁ δ : ℝ} (hr : ConvexMeasureStruct30 S S₁ δ) (θ : ℝ≥0) (hθ : (θ : ℝ) ≤ S₁) (q' : σ' → ℕ)
    [∀ α, NeZero (q' α)] {σ : ℝ} (hσ : 1 ≤ σ) (h_step_hyp_15786 : σ ≤ S₁)
    (hH : Real.log ((∏ α, (q α : ℝ)) * ∏ α, (q' α : ℝ)) ≤ σ ^ 2) {y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))}
    {R D o : ℝ} (hR : R ≤ S₁) (hR' : R + 100 * (θ + 2) * σ * (1 + Real.log (σ / δ)) + 10 ≤ S₁)
    (hD : D ≤ S / 10 ^ 9) (h : WittSubspaceNs42 y R D o) :
    WittSubspaceNs42 (IsZmodZmodPropPred38 θ q' y) (R + 100 * (θ + 2) * σ * (1 + Real.log (σ / δ)) + 10)
      (D + 10 * S₁ ^ 6 * Real.log S) (o + (10 + 2 * θ) * δ) := by
  have hro : ConvexMeasureNs508.ConvexMeasureNs326 S S₁ δ := ⟨hr.prop_fld_2148, hr.prop_fld_560,
    le_trans (one_div_le_one_div_of_le (by linarith [hr.prop_fld_2148]) (by linarith [hr.prop_fld_2148])) hr.prop_fld_1112, hr.prop_fld_2226, hr.coeff_nat_deg_sum_iff_lem⟩
  exact ConvexMeasureNs508.log_prop_of_prod_lem hro hr.prop_fld_1112 θ hθ q' hσ h_step_hyp_15786 hH hR hR' hD h

end MatrixLinearNs726

end PolynomialRingsNs52

end ArtinDedekindLSeries
