module

public import Proofs.ConvexMeasure.MatrixLinearNs370MatrixLinearLe
public import Proofs.ConvexMeasure.MatrixLinearNs370SumNeZero
import Proofs.ConvexMeasure.ConvexMeasureNs1908ConvexMeasureLePart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 ConvexMeasureNs1908

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {Γ : Type} [W.IsDense]
theorem log_card_le_lem_190 [Fintype Γ] [AddCommGroup Γ] {δ τ : ℝ} {x : (towerBound → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
    (h : IsConvexMeasureLePred118 δ x fun E => ϱ • IsMvpolyPolyIdealEqZeroPred12 W E) {E E' : towerBound → Γ} (hE : MatrixLinearNs1134 E) (h_exp_le_hyp_114 : MatrixLinearNs1134 E')
    (hτ : card_abs_prod_le_lem (fun ω => E ω ≠ E' ω) ≤ τ) (h2 : τ ≤ 1 / 2) :
    dist (x E) (x E') ≤ 2 * δ + 4 * ϱ * √(Real.binEntropy τ + τ * Real.log (Fintype.card Γ)) :=
  log_card_le_lem_302 hx h hE h_exp_le_hyp_114 hτ h2

private theorem convex_measure_le_lem_1160 (c : ℝ) (b : ℕ) : ∀ᶠ s : Sc in val_eq_lem_8, ∀ x : ℝ,
    x ≤ c * s.t * s.coreArithmeticDef_1504 (2 * b + 1 + 1) * s.lam ^ 2 → √x ≤ s.coreArithmeticDef_1504 b * s.lam := by
  filter_upwards [convex_measure_eventually_lem_116 c 1 (2 * b), convex_measure_lt_lem_288, convex_measure_eventually_lem_46 0] with s h ⟨pos, _⟩ hl x hx
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (pos b).le hl, hx.trans ?_⟩
  rw [mul_pow, show s.coreArithmeticDef_1504 b ^ 2 = s.coreArithmeticDef_1504 (2 * b) from (pow_mul' _ 2 b).symm]
  exact mul_le_mul_of_nonneg_right (by simpa only [pow_one] using h) (sq_nonneg _)

theorem convex_measure_le_lem_4100 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a' : ℕ) : ∃ a : ℕ, ∀ᶠ s : Sc in val_eq_lem_8, ∀ (p : PolynomialRingsNs922 C₀ s.J)
    (W : primeZmodDef_40 p.1) [W.IsDense] (T : TowerConstants W n s.lam s.IsConvexMeasureLePred) (j : ℕ), j < n →
    ∀ B : Box (s.matrix_linear_le_lem_4 n C₀ (ex n j + 1)) (s.matrix_linear_le_lem_4 n C₀ (ex n j)), ∃ z : W.M.F, ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B.X B.Y) z ∧
      (∀ E, ConvexMeasureNs1482 s E (core_arithmetic_iff_lem_206 B.Y) → dist z (s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 W B.X ⊞₂ s.idealNormIdealDiscrDef_2 • T.G j E) ≤ 1) ∧
      (norm_integral_eq_of_measurable_lem (absDef_564 (IsZmodLePred10 (convexMeasureDef_858 s.IsConvexMeasureLePred s.lam) B z)) ≤ s.coreArithmeticDef_1504 a * s.lam →
        PolynomialRingsNs1658 T j (s.coreArithmeticDef_1504 a' * s.lam) (IsConvexMeasureIffPred24 B.MatrixLinearNs2568 (absDef_484 B.MatrixLinearNs2568 (IsZmodLePred10 (convexMeasureDef_858 s.IsConvexMeasureLePred s.lam) B z)))) := by
  refine ⟨2 * (a' + 1) + 1 + 1, ?_⟩
  filter_upwards [convex_measure_eventually_lem_170 h₀, convex_measure_prop_lem_884 n C₀, convex_measure_le_lem_858 n h₀, convex_measure_le_lem_2518, convex_measure_le_lem_1160 40 (a' + 1), convex_measure_eventually_lem_116 3 0 a',
    convex_measure_eventually_lem_138 (a' + 1), convex_measure_eventually_lem_138 (2 * (a' + 1) + 1 + 1)] with s hp ok sz ⟨ht, core_arithmetic_prop_lem_1342, _⟩ root last one one' p W _ T j hj B
  have hl : 0 < s.lam := by linarith
  have sumDef_256 : s.lam * (20 * s.lam)⁻¹ = 1 / 20 := by field_simp
  obtain ⟨z, abelianHeightsDef_16, sum_ne_zero_of_abs_lem, main⟩ := convex_measure_le_lem_3626 (T := T) (ok p) (hp p) hj B (sz p _ _ (by unfold ex; omega) (lt_add_one _))
  rw [sumDef_256] at sum_ne_zero_of_abs_lem main
  refine ⟨z, abelianHeightsDef_16, fun E hE => (sum_ne_zero_of_abs_lem E hE).trans (by norm_num), fun hπ => (main _ hπ).mono ?_⟩
  have := root (20 * s.lam * s.t * (s.coreArithmeticDef_1504 (2 * (a' + 1) + 1 + 1) * s.lam + 6 * (1 / 20)))
    (by nlinarith [mul_pos hl (by linarith : 0 < s.t)])
  have := mul_le_mul_of_nonneg_right last hl.le
  simp only [pow_zero, mul_one, add_zero] at this
  linarith
theorem convex_measure_le_lem_3466 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a' : ℕ) : ∃ a : ℕ, ∀ᶠ s : Sc in val_eq_lem_8, ∀ (p : PolynomialRingsNs922 C₀ s.J)
    (W : primeZmodDef_40 p.1) [W.IsDense] (T : TowerConstants W n s.lam s.IsConvexMeasureLePred) (j : ℕ), j < n →
    ∀ (B : Box (s.matrix_linear_le_lem_4 n C₀ (ex n (j + 1) + 1)) (s.matrix_linear_le_lem_4 n C₀ 1)) (δ : ℝ) (yh), CoreArithmeticNs2922 T j δ yh →
    ∃ z : W.M.F, ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B.X B.Y) z ∧
      (∀ E₁ E₂, ConvexMeasureNs1482 s E₁ (core_arithmetic_iff_lem_206 B.X) → ConvexMeasureNs1482 s E₂ (core_arithmetic_iff_lem_206 B.Y) → dist z (yh E₁ ⊞₂ s.idealNormIdealDiscrDef_2 • T.G j E₂) ≤ 4 * δ + 1) ∧
      (δ ≤ s.coreArithmeticDef_1504 a * s.lam → norm_integral_eq_of_measurable_lem (absDef_564 (IsZmodLePred10 (convexMeasureDef_858 s.IsConvexMeasureLePred s.lam) B z)) ≤ s.coreArithmeticDef_1504 a * s.lam →
        norm_integral_eq_of_measurable_lem (absDef_564 (absDef_484 B.MatrixLinearNs2568 (IsZmodLePred10 (convexMeasureDef_858 s.IsConvexMeasureLePred s.lam) B z))) ≤ s.coreArithmeticDef_1504 a * s.lam →
        ∀ E, ConvexMeasureNs1482 s E (core_arithmetic_iff_lem_206 B.MatrixLinearNs2568) → dist (absDef_484 B.MatrixLinearNs2568 (IsZmodLePred10 (convexMeasureDef_858 s.IsConvexMeasureLePred s.lam) B z)) (T.q j E) ≤ s.coreArithmeticDef_1504 a' * s.lam) := by
  set c := a' + 1
  set b := 2 * c + 1 + 1
  refine ⟨2 * b + 1 + 1, ?_⟩
  filter_upwards [convex_measure_eventually_lem_170 h₀, convex_measure_prop_lem_884 n C₀, convex_measure_le_lem_858 n h₀, convex_measure_le_lem_2518, convex_measure_le_lem_1160 320 b, convex_measure_le_lem_1160 572 c, convex_measure_eventually_lem_116 17 0 a',
    convex_measure_eventually_lem_138 (2 * b + 1 + 1), convex_measure_lt_lem_288, convex_measure_eventually_lem_10 (2 * √(n + 1))] with
    s hp ok sz ⟨ht, core_arithmetic_prop_lem_1342, _⟩ root artin_galois_eq_zero_lem_728 last one ⟨_, anti, _⟩ hn p W _ T j hj B δ yh mid
  have hl : 0 < s.lam := by linarith
  have sumDef_256 : s.lam * (20 * s.lam)⁻¹ = 1 / 20 := by field_simp
  obtain ⟨z, abelianHeightsDef_16, sum_ne_zero_of_abs_lem, main⟩ := convex_measure_le_lem_1906 (ok p) (hp p) hj B (sz p _ _ le_rfl (by unfold ex; omega)) mid
  simp only [mul_assoc 2 s.lam, sumDef_256] at sum_ne_zero_of_abs_lem main
  refine ⟨z, abelianHeightsDef_16, fun E₁ E₂ h₁ h₂ => (sum_ne_zero_of_abs_lem E₁ E₂ h₁ h₂).trans (by norm_num), fun hδ hπ hπ' E hE => ?_⟩
  set x := s.coreArithmeticDef_1504 (2 * b + 1 + 1) * s.lam with hx
  have idealDef_14 : x ≤ s.coreArithmeticDef_1504 b * s.lam := mul_le_mul_of_nonneg_right (anti (by omega)) hl.le
  have absDef_186 : s.coreArithmeticDef_1504 b * s.lam ≤ s.coreArithmeticDef_1504 c * s.lam := mul_le_mul_of_nonneg_right (anti (by omega)) hl.le
  have convex_measure_eq_lem_4552 : s.coreArithmeticDef_1504 b * s.lam ≤ s.lam * s.t := by
    have : s.coreArithmeticDef_1504 b ≤ 1 := anti (Nat.zero_le b) |>.trans_eq (pow_zero _)
    nlinarith
  have r₁ := root (20 * s.lam * s.t * (x + 3 * (5 * x))) (le_of_eq (by rw [hx]; ring))
  have r₂ := artin_galois_eq_zero_lem_728 (22 * (s.coreArithmeticDef_1504 b * s.lam) * (4 * (s.lam * s.t) + 22 * (s.coreArithmeticDef_1504 b * s.lam))) (by nlinarith)
  have := main x (5 * x) (22 * (s.coreArithmeticDef_1504 b * s.lam)) (s.lam * s.t) (by linarith) hπ hπ' (by linarith) (by nlinarith) E hE
  have h_eq_hyp_6424 := mul_le_mul_of_nonneg_right last hl.le
  simp only [pow_zero, mul_one, add_zero] at h_eq_hyp_6424
  linarith

end PlacedTensorLiouville.MatrixLinearNs370
