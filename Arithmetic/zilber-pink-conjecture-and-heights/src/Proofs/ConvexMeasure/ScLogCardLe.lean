module

public import Proofs.ConvexMeasure.MatrixLinearNs370MatrixLinearLePart4
public import Proofs.ConvexMeasure.ConvexMeasureNs1908SumNeZero
import Proofs.ConvexMeasure.ConvexMeasureNs1908ConvexMeasureLePart6

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Sc
export _root_.PlacedTensorLiouville.MatrixLinearNs370.Sc (coreArithmeticDef_1504)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Sc
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (convex_measure_eventually_lem_116 convex_measure_lt_lem_288 convex_measure_eventually_lem_138 convex_measure_le_lem_2518)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 ConvexMeasureNs1908

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {Γ : Type} [W.IsDense]
theorem log_card_le_lem_190 [Fintype Γ] [AddCommGroup Γ] {δ τ : ℝ} {x : (towerBound → Γ) → W.M.F} (hx : Eqv x)
    {ϱ : ℝ≥0} (h : IsConvexMeasureLePred118 δ x fun E => ϱ • IsMvpolyPolyIdealEqZeroPred12 W E) {E E' : towerBound → Γ} (hE : MatrixLinearNs1134 E) (h_exp_le_hyp_114 : MatrixLinearNs1134 E')
    (hτ : card_abs_prod_le_lem (fun ω => E ω ≠ E' ω) ≤ τ) (h2 : τ ≤ 1 / 2) :
    dist (x E) (x E') ≤ 2 * δ + 4 * ϱ * √(Real.binEntropy τ + τ * Real.log (Fintype.card Γ)) :=
  log_card_le_lem_302 hx h hE h_exp_le_hyp_114 hτ h2

private theorem convex_measure_le_lem_1160 (c : ℝ) (b : ℕ) : ∀ᶠ s : Sc in val_eq_lem_8, ∀ x : ℝ,
    x ≤ c * s.t * s.coreArithmeticDef_1504 (2 * b + 1 + 1) * s.lam ^ 2 → √x ≤ s.coreArithmeticDef_1504 b * s.lam := by
  filter_upwards [convex_measure_eventually_lem_116 c 1 (2 * b), convex_measure_le_lem_2518] with s h ⟨ht, hl, _⟩ x hx
  rw [pow_one] at h
  have sq : s.coreArithmeticDef_1504 b ^ 2 = s.coreArithmeticDef_1504 (2 * b) := by rw [Sc.coreArithmeticDef_1504, Sc.coreArithmeticDef_1504, ← pow_mul, mul_comm]
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (by unfold Sc.coreArithmeticDef_1504; positivity) (by linarith), ?_⟩
  rw [mul_pow, sq]; exact hx.trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))

theorem convex_measure_le_lem_4100 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a' : ℕ) : ∃ a : ℕ, ∀ᶠ s : Sc in val_eq_lem_8,
    ∀ (p : PolynomialRingsNs922 C₀ s.J) (W : primeZmodDef_40 p.1) [W.IsDense] (T : TowerConstants W n s.lam s.IsConvexMeasureLePred) (j : ℕ), j < n →
    ∀ B : Box (s.matrix_linear_le_lem_4 n C₀ (ex n j + 1)) (s.matrix_linear_le_lem_4 n C₀ (ex n j)), ∃ z : W.M.F, ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B.X B.Y) z ∧
      (∀ E, ConvexMeasureNs1482 s E (core_arithmetic_iff_lem_206 B.Y) → dist z (s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 W B.X ⊞₂ s.idealNormIdealDiscrDef_2 • T.G j E) ≤ 1) ∧
      (norm_integral_eq_of_measurable_lem (absDef_564 (IsZmodLePred10 (convexMeasureDef_858 s.IsConvexMeasureLePred s.lam) B z)) ≤ s.coreArithmeticDef_1504 a * s.lam →
        PolynomialRingsNs1658 T j (s.coreArithmeticDef_1504 a' * s.lam) (IsConvexMeasureIffPred24 B.MatrixLinearNs2568 (absDef_484 B.MatrixLinearNs2568 (IsZmodLePred10 (convexMeasureDef_858 s.IsConvexMeasureLePred s.lam) B z)))) := by
  refine ⟨2 * a' + 1 + 1, ?_⟩
  filter_upwards [convex_measure_prop_lem_884 n C₀, convex_measure_le_lem_858 n h₀, convex_measure_eventually_lem_170 h₀, convex_measure_le_lem_2518, convex_measure_le_lem_1160 6656 a', convex_measure_eventually_lem_138 a',
    convex_measure_eventually_lem_138 (2 * a' + 1 + 1)] with s ok sz hp ⟨ht, hl, _⟩ hs h1 h2 p W _ T j hj B
  have convexMeasureDef_642 : 0 < s.lam := by linarith
  have t0 : 0 ≤ s.t := by linarith
  have linear_recurrence_eq_lem_486 : s.lam * (20 * s.lam)⁻¹ = 1 / 20 := by field_simp
  obtain ⟨z, abelianHeightsDef_16, sum_ne_zero_of_abs_lem, sh⟩ :=
    convex_measure_le_lem_3626 (T := T) (ok p) (hp p) hj B (sz p _ _ (by unfold ex; omega) (by omega))
  simp only [linear_recurrence_eq_lem_486] at sum_ne_zero_of_abs_lem sh
  refine ⟨z, abelianHeightsDef_16, fun E hE => (sum_ne_zero_of_abs_lem E hE).trans (by norm_num), fun hπ => (sh _ hπ).mono ?_⟩
  have r := hs (256 * (20 * s.lam * s.t * (s.coreArithmeticDef_1504 (2 * a' + 1 + 1) * s.lam + 6 * (1 / 20))))
    (by nlinarith [mul_nonneg (mul_nonneg convexMeasureDef_642.le t0) (sub_nonneg.2 h2)])
  rw [Real.sqrt_mul (by norm_num), show (256 : ℝ) = 16 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)] at r
  linarith

theorem convex_measure_le_lem_3466 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a' : ℕ) : ∃ a : ℕ, ∀ᶠ s : Sc in val_eq_lem_8,
    ∀ (p : PolynomialRingsNs922 C₀ s.J) (W : primeZmodDef_40 p.1) [W.IsDense] (T : TowerConstants W n s.lam s.IsConvexMeasureLePred) (j : ℕ), j < n →
    ∀ (B : Box (s.matrix_linear_le_lem_4 n C₀ (ex n (j + 1) + 1)) (s.matrix_linear_le_lem_4 n C₀ 1)) (δ : ℝ) (yh), CoreArithmeticNs2922 T j δ yh →
    ∃ z : W.M.F, ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B.X B.Y) z ∧
      (∀ E₁ E₂, ConvexMeasureNs1482 s E₁ (core_arithmetic_iff_lem_206 B.X) → ConvexMeasureNs1482 s E₂ (core_arithmetic_iff_lem_206 B.Y) →
        dist z (yh E₁ ⊞₂ s.idealNormIdealDiscrDef_2 • T.G j E₂) ≤ 4 * δ + 1) ∧
      (δ ≤ s.coreArithmeticDef_1504 a * s.lam → norm_integral_eq_of_measurable_lem (absDef_564 (IsZmodLePred10 (convexMeasureDef_858 s.IsConvexMeasureLePred s.lam) B z)) ≤ s.coreArithmeticDef_1504 a * s.lam →
        norm_integral_eq_of_measurable_lem (absDef_564 (absDef_484 B.MatrixLinearNs2568 (IsZmodLePred10 (convexMeasureDef_858 s.IsConvexMeasureLePred s.lam) B z))) ≤ s.coreArithmeticDef_1504 a * s.lam →
        ∀ E, ConvexMeasureNs1482 s E (core_arithmetic_iff_lem_206 B.MatrixLinearNs2568) →
          dist (absDef_484 B.MatrixLinearNs2568 (IsZmodLePred10 (convexMeasureDef_858 s.IsConvexMeasureLePred s.lam) B z)) (T.q j E) ≤ s.coreArithmeticDef_1504 a' * s.lam) := by
  obtain ⟨b, hb⟩ : ∃ b, b = 2 * (a' + 1) + 1 + 1 := ⟨_, rfl⟩
  refine ⟨2 * b + 1 + 1, ?_⟩
  filter_upwards [convex_measure_prop_lem_884 n C₀, convex_measure_le_lem_858 n h₀, convex_measure_eventually_lem_170 h₀, convex_measure_le_lem_2518, convex_measure_lt_lem_288, convex_measure_eventually_lem_116 32 0 a',
    convex_measure_eventually_lem_138 (a' + 1), convex_measure_eventually_lem_138 (2 * b + 1 + 1), convex_measure_le_lem_1160 320 b,
    convex_measure_le_lem_1160 (22 * (8 * √(n + 1) + 22)) (a' + 1)]
    with s ok sz hp ⟨ht, hl, _⟩ ⟨pos, anti, _⟩ h32 h1 hA hr hq p W _ T j hj B δ yh mid
  have convexMeasureDef_642 : 0 < s.lam := by linarith
  have t0 : 0 ≤ s.t := by linarith
  have k : s.lam * (20 * s.lam)⁻¹ = 1 / 20 ∧ 2 * s.lam * (20 * s.lam)⁻¹ = 1 / 10 :=
    ⟨by field_simp, by field_simp; norm_num⟩
  obtain ⟨z, abelianHeightsDef_16, sum_ne_zero_of_abs_lem, last⟩ :=
    convex_measure_le_lem_1906 (ok p) (hp p) hj B (sz p 1 _ le_rfl (by unfold ex; omega)) mid
  simp only [k, pow_zero, mul_one, add_zero] at sum_ne_zero_of_abs_lem last h32
  refine ⟨z, abelianHeightsDef_16, fun E₁ E₂ h₁ h₂ => (sum_ne_zero_of_abs_lem E₁ E₂ h₁ h₂).trans (by linarith),
    fun hδ hπ hπ' E hE => ?_⟩
  have eA := mul_le_mul_of_nonneg_right (anti (by omega : b ≤ 2 * b + 1 + 1)) convexMeasureDef_642.le
  have eB := mul_le_mul_of_nonneg_right (anti (by omega : a' + 1 ≤ b)) convexMeasureDef_642.le
  have h_eq_hyp_8534 := mul_le_mul_of_nonneg_right h32 convexMeasureDef_642.le
  have MatrixLinearNs1222 := mul_nonneg (pos b).le convexMeasureDef_642.le
  have IsPrimeAbsMemPred : s.coreArithmeticDef_1504 b * s.lam ≤ s.t * s.lam :=
    mul_le_mul_of_nonneg_right ((anti b.zero_le).trans (by simp [Sc.coreArithmeticDef_1504]; linarith)) convexMeasureDef_642.le
  rw [← hb] at hq
  set h_eq_hyp_3742 := s.coreArithmeticDef_1504 (2 * b + 1 + 1)
  set e := 4 * (h_eq_hyp_3742 * s.lam) + 4 * (1 / 20 : ℝ) with he
  have w := mul_le_mul_of_nonneg_left (show h_eq_hyp_3742 * s.lam + 3 * e ≤ 16 * (h_eq_hyp_3742 * s.lam) by linarith)
    (mul_nonneg convexMeasureDef_642.le t0)
  have r := hr (20 * s.lam * s.t * (h_eq_hyp_3742 * s.lam + 3 * e)) (by nlinarith)
  have key := last _ e (22 * (s.coreArithmeticDef_1504 b * s.lam)) (2 * s.lam * √(n + 1)) (by linarith) hπ hπ'
    (by linarith) le_rfl E hE
  have S0 : 0 ≤ s.lam * √(n + 1) := mul_nonneg convexMeasureDef_642.le (Real.sqrt_nonneg _)
  have q := hq (22 * (s.coreArithmeticDef_1504 b * s.lam) * (4 * (2 * s.lam * √(n + 1)) + 22 * (s.coreArithmeticDef_1504 b * s.lam)))
    (by nlinarith [mul_nonneg (mul_nonneg MatrixLinearNs1222 S0) (show 0 ≤ s.t - 1 by linarith),
      mul_nonneg MatrixLinearNs1222 (sub_nonneg.2 IsPrimeAbsMemPred)])
  linarith

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
