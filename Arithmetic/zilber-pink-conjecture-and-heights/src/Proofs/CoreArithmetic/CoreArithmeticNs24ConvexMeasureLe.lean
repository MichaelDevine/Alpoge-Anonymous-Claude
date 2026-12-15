module
public import Proofs.ConvexMeasure.MatrixLinearNs370MatrixLinearLePart2
public import Proofs.ConvexMeasure.ConvexMeasureBoxNsSitesConvexMeasureSites
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart18
public import Proofs.CoreArithmetic.CoreArithmeticNs24ConvexMeasureEqPart2

@[expose] public section
open Filter
open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs24
variable [Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs]
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2288 {s : Sc} (h : 0 ≤ s.lam) (ht : 1 ≤ (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)) : (convexMeasureDef_912 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam : ℝ) ≤ 2 * s.lam := by
  have η₁ : (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) ≤ 1 := pow_le_one₀ (inv_nonneg.2 (zero_le_one.trans ht)) (inv_le_one_of_one_le₀ ht)
  rw [convexMeasureDef_912, Real.coe_toNNReal', max_le_iff, polynomial_rings_prop_lem_12]
  exact ⟨by nlinarith, by positivity⟩
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.core_arithmetic_le_of_log_lem_34 {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C₀ : ℝ)] : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ r : ℕ, (r : ℝ) * s.mvpolyPolyDef_720 16 ≤ s.lam ^ 4 →
    (r : ℝ) ≤ s.lam ^ 20 ∧ Real.log (2 * (s.convexMeasureDef_254 C₀ + 1) * (2 * r)) ≤ s.lam ∧ 80 * (r : ℝ) ^ 3 ≤ s.convexMeasureDef_254 C₀ + 1 ∧
      ∀ p : PolynomialRingsNs922 C₀ s.J, 16 * s.lam ^ 52 ≤ (p.1 : ℕ) ∧ 4 * (p.1 : ℕ) ≤ s.convexMeasureDef_254 C₀ + 1 := by
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.log_eventually_lem_28,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_46 1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3066 80 60 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3066 16 52 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3066 8 20 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_42 8 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3816 (3 * C₀ + 1) 1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1498 (C₀ : ℝ)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))]
    with s h_log_le_hyp_1168 hl h₁ h₂ h₃ matrix_eq_zero_lem_168 diff_on_diff_exists_lem_8 r hr
  have pos : 0 < s.lam := one_pos.trans_le hl
  have J₁ : 1 ≤ s.J := by linarith
  have count : (r : ℝ) ≤ s.lam ^ 20 := by
    have := mul_le_mul_of_nonneg_right hr (pow_nonneg pos.le 16)
    rwa [convex_measure_eq_lem_2516 pos.le, mul_assoc, core_arithmetic_le_lem_4428 pos 0 16, Sc.convexMeasureDef_126, pow_zero, mul_one, ← pow_add] at this
  have low : s.J ^ (3 * C₀) ≤ s.convexMeasureDef_254 C₀ + 1 := (Nat.lt_floor_add_one _).le
  have high : (s.convexMeasureDef_254 C₀ : ℝ) ≤ s.J ^ (3 * C₀) := Nat.floor_le (by positivity)
  have one : 1 ≤ s.J ^ (3 * C₀) := one_le_pow₀ J₁
  have self : ∀ k, k ≠ 0 → s.J ≤ s.J ^ k := fun k hk => le_self_pow₀ J₁ hk
  refine ⟨count, ?_, ?_, fun p => ⟨h₂.trans ((self C₀ (by omega)).trans p.2.1), ?_⟩⟩
  · have le : 2 * ((s.convexMeasureDef_254 C₀ : ℝ) + 1) * (2 * r) ≤ s.J ^ (3 * C₀ + 1) :=
      calc 2 * ((s.convexMeasureDef_254 C₀ : ℝ) + 1) * (2 * r) ≤ 2 * (2 * s.J ^ (3 * C₀)) * (2 * s.lam ^ 20) := by gcongr; linarith
        _ = s.J ^ (3 * C₀) * (8 * s.lam ^ 20) := by ring
        _ ≤ s.J ^ (3 * C₀) * s.J := by gcongr
        _ = s.J ^ (3 * C₀ + 1) := (pow_succ _ _).symm
    rcases r.eq_zero_or_pos with rfl | hr₀
    · simpa using pos.le
    refine (Real.log_le_log (by positivity) le).trans ?_
    rw [Real.log_pow]
    exact (mul_le_mul_of_nonneg_left h_log_le_hyp_1168 (by positivity)).trans (by simpa using diff_on_diff_exists_lem_8)
  · calc 80 * (r : ℝ) ^ 3 ≤ 80 * (s.lam ^ 20) ^ 3 := by gcongr
      _ = 80 * s.lam ^ 60 := by ring
      _ ≤ s.convexMeasureDef_254 C₀ + 1 := h₁.trans ((self _ (by omega)).trans low)
  · have : 4 * ((p.1 : ℕ) : ℝ) ≤ s.convexMeasureDef_254 C₀ + 1 :=
      calc 4 * ((p.1 : ℕ) : ℝ) ≤ 8 * s.J ^ C₀ := by linarith [p.2.2]
        _ ≤ s.J ^ (2 * C₀) * s.J ^ C₀ := by gcongr; exact matrix_eq_zero_lem_168.trans (self _ (by omega))
        _ = s.J ^ (3 * C₀) := by ring
        _ ≤ s.convexMeasureDef_254 C₀ + 1 := low
    exact_mod_cast this
end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs24
