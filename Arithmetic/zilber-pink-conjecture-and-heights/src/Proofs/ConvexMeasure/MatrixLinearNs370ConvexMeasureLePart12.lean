module
public import Proofs.ConvexMeasure.MatrixLinearNs370MatrixLinearLePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370SumNeZeroPart2
import Proofs.ConvexMeasure.ConvexMeasureNs1908ConvexMeasureLePart5
public import Proofs.ConvexMeasure.ConvexMeasureBoxNsSitesConvexMeasureSites
public import Proofs.ConvexMeasure.ConvexMeasureNs1908ConvexMeasureLe
public import Proofs.ConvexMeasure.MatrixLinearNs370LogCardLePart2

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
variable [Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs]
open CoreArithmeticNs3666 ConvexMeasureNs1908
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {Γ : Type} [W.IsDense]
private theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1160 (c : ℝ) (b : ℕ)
    (hT : c ≤ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs.T) : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ x : ℝ,
    x ≤ c * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) * (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) (2 * b + 1 + 1) * s.lam ^ 2 → √x ≤ (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) b * s.lam := by
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_116 c 1 (2 * b) hT,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_lt_lem_288,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_46 0 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num))] with s h ⟨pos, _⟩ hl x hx
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (pos b).le hl, hx.trans ?_⟩
  rw [mul_pow, show (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) b ^ 2 = (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) (2 * b) from (pow_mul' _ 2 b).symm]
  exact mul_le_mul_of_nonneg_right (by simpa only [pow_one] using h) (sq_nonneg _)
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_4100 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a' : ℕ)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C₀ : ℝ)] (h_le_hyp_2918 : 2 * a' + 5 ≤ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs.al) : ∃ a : ℕ, a = 2 * a' + 4 ∧ (∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ (p : PolynomialRingsNs922 C₀ s.J)
    (W : primeZmodDef_40 p.1) [W.IsDense] (T : TowerConstants W n s.lam (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s)) (j : ℕ), j < n →
    ∀ B : Box (s.matrix_linear_le_lem_4 n C₀ (ex n j + 1)) (s.matrix_linear_le_lem_4 n C₀ (ex n j)), ∃ z : W.M.F, ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B.X B.Y) z ∧
      (∀ E, ConvexMeasureNs1482 s E (core_arithmetic_iff_lem_206 B.Y) → dist z (s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 W B.X ⊞₂ s.idealNormIdealDiscrDef_2 • T.G j E) ≤ 1) ∧
      (norm_integral_eq_of_measurable_lem (absDef_564 (IsZmodLePred10 (convexMeasureDef_858 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam) B z)) ≤ (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) a * s.lam →
        PolynomialRingsNs1658 T j ((Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) a' * s.lam) (IsConvexMeasureIffPred24 B.MatrixLinearNs2568 (absDef_484 B.MatrixLinearNs2568 (IsZmodLePred10 (convexMeasureDef_858 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam) B z))))) := by
  refine ⟨2 * (a' + 1) + 1 + 1, by omega, ?_⟩
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_170 h₀,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_prop_lem_884 n C₀,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_892 n h₀,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2518,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1160 40 (a' + 1) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_116 3 0 a' (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_138 (a' + 1) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_138 (2 * (a' + 1) + 1 + 1) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))] with s hp ok sz ⟨ht, core_arithmetic_prop_lem_1342, _⟩ root last one one' p W _ T j hj B
  clear h_le_hyp_2918
  have hl : 0 < s.lam := by linarith
  have sumDef_256 : s.lam * (20 * s.lam)⁻¹ = 1 / 20 := by field_simp
  obtain ⟨z, abelianHeightsDef_16, sum_ne_zero_of_abs_lem, main⟩ := Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3626 (T := T) (ok p) (hp p) hj B (sz p _ _ (by unfold ex; omega) (lt_add_one _))
  rw [sumDef_256] at sum_ne_zero_of_abs_lem main
  refine ⟨z, abelianHeightsDef_16, fun E hE => (sum_ne_zero_of_abs_lem E hE).trans (by norm_num), fun hπ => (main _ hπ).mono ?_⟩
  have := root (20 * s.lam * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) * ((Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) (2 * (a' + 1) + 1 + 1) * s.lam + 6 * (1 / 20)))
    (by nlinarith [mul_pos hl (by linarith : 0 < (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s))])
  have := mul_le_mul_of_nonneg_right last hl.le
  simp only [pow_zero, mul_one, add_zero] at this
  linarith
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3466 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a' : ℕ)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C₀ : ℝ)] (h_le_hyp_2918 : 4 * a' + 11 ≤ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs.al) : ∃ a : ℕ, a = 4 * a' + 10 ∧ (∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ (p : PolynomialRingsNs922 C₀ s.J)
    (W : primeZmodDef_40 p.1) [W.IsDense] (T : TowerConstants W n s.lam (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s)) (j : ℕ), j < n →
    ∀ (B : Box (s.matrix_linear_le_lem_4 n C₀ (ex n (j + 1) + 1)) (s.matrix_linear_le_lem_4 n C₀ 1)) (δ : ℝ) (yh), CoreArithmeticNs2922 T j δ yh →
    ∃ z : W.M.F, ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B.X B.Y) z ∧
      (∀ E₁ E₂, ConvexMeasureNs1482 s E₁ (core_arithmetic_iff_lem_206 B.X) → ConvexMeasureNs1482 s E₂ (core_arithmetic_iff_lem_206 B.Y) → dist z (yh E₁ ⊞₂ s.idealNormIdealDiscrDef_2 • T.G j E₂) ≤ 4 * δ + 1) ∧
      (δ ≤ (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) a * s.lam → norm_integral_eq_of_measurable_lem (absDef_564 (IsZmodLePred10 (convexMeasureDef_858 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam) B z)) ≤ (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) a * s.lam →
        norm_integral_eq_of_measurable_lem (absDef_564 (absDef_484 B.MatrixLinearNs2568 (IsZmodLePred10 (convexMeasureDef_858 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam) B z))) ≤ (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) a * s.lam →
        ∀ E, ConvexMeasureNs1482 s E (core_arithmetic_iff_lem_206 B.MatrixLinearNs2568) → dist (absDef_484 B.MatrixLinearNs2568 (IsZmodLePred10 (convexMeasureDef_858 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam) B z)) (T.q j E) ≤ (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) a' * s.lam)) := by
  set c := a' + 1
  set b := 2 * c + 1 + 1
  refine ⟨2 * b + 1 + 1, by omega, ?_⟩
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_170 h₀,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_prop_lem_884 n C₀,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_892 n h₀,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2518,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1160 320 b (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1160 572 c (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_116 17 0 a' (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_138 (2 * b + 1 + 1) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_lt_lem_288,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_10 (2 * √(n + 1)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3392 n)] with
    s hp ok sz ⟨ht, core_arithmetic_prop_lem_1342, _⟩ root artin_galois_eq_zero_lem_728 last one ⟨_, anti, _⟩ hn p W _ T j hj B δ yh mid
  clear h_le_hyp_2918
  have hl : 0 < s.lam := by linarith
  have sumDef_256 : s.lam * (20 * s.lam)⁻¹ = 1 / 20 := by field_simp
  obtain ⟨z, abelianHeightsDef_16, sum_ne_zero_of_abs_lem, main⟩ := Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1906 (ok p) (hp p) hj B (sz p _ _ le_rfl (by unfold ex; omega)) mid
  simp only [mul_assoc 2 s.lam, sumDef_256] at sum_ne_zero_of_abs_lem main
  refine ⟨z, abelianHeightsDef_16, fun E₁ E₂ h₁ h₂ => (sum_ne_zero_of_abs_lem E₁ E₂ h₁ h₂).trans (by norm_num), fun hδ hπ hπ' E hE => ?_⟩
  set x := (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) (2 * b + 1 + 1) * s.lam with hx
  have idealDef_14 : x ≤ (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) b * s.lam := mul_le_mul_of_nonneg_right (anti (by omega)) hl.le
  have absDef_186 : (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) b * s.lam ≤ (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) c * s.lam := mul_le_mul_of_nonneg_right (anti (by omega)) hl.le
  have convex_measure_eq_lem_4552 : (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) b * s.lam ≤ s.lam * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) := by
    have : (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) b ≤ 1 := anti (Nat.zero_le b) |>.trans_eq (pow_zero _)
    nlinarith
  have r₁ := root (20 * s.lam * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) * (x + 3 * (5 * x))) (le_of_eq (by rw [hx]; ring))
  have r₂ := artin_galois_eq_zero_lem_728 (22 * ((Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) b * s.lam) * (4 * (s.lam * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)) + 22 * ((Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) b * s.lam))) (by nlinarith)
  have := main x (5 * x) (22 * ((Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) b * s.lam)) (s.lam * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)) (by linarith) hπ hπ' (by linarith) (by nlinarith) E hE
  have h_eq_hyp_6424 := mul_le_mul_of_nonneg_right last hl.le
  simp only [pow_zero, mul_one, add_zero] at h_eq_hyp_6424
  linarith
end PlacedTensorLiouville.MatrixLinearNs370
