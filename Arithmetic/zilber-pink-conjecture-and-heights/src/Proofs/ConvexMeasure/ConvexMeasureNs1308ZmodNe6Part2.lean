module
public import Proofs.ConvexMeasure.ConvexMeasureNs1308CoreArithmeticEqPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs1308CoreArithmeticLePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370IncConvexMeasureNs1988Part3
import Proofs.ConvexMeasure.MatrixLinearNs370SumLe470Part2
public import Proofs.ConvexMeasure.ConvexMeasureBoxNsSitesConvexMeasureSites
public import Proofs.ConvexMeasure.ConvexMeasureNs1308ConvexMeasureLePart5
public import Proofs.ConvexMeasure.ConvexMeasureNs1308ConvexMeasureLePart4
public import Proofs.ConvexMeasure.MatrixLinearNs370IncConvexMeasureNs1988
public import Proofs.ConvexMeasure.ConvexMeasureNs1308ZmodEq496Part2

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1308
variable [Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs]
open CoreArithmeticNs3666
section ConvexMeasureNs1482
variable {q q' m : ℕ} [NeZero q] [NeZero q'] [NeZero m]
end ConvexMeasureNs1482
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.zmod_ne_lem_6 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ (p : PolynomialRingsNs922 C₀ s.J) (k : ℕ), k ≠ 0 →
    ∀ B : Box (s.matrix_linear_le_lem_4 n C₀ (k + 1)) (s.matrix_linear_le_lem_4 n C₀ k), ∃ E : towerBound → ZMod ((p.1 : ℕ) ^ n), ConvexMeasureNs1482 s E (core_arithmetic_iff_lem_206 B.Y) ∧
      Indep B.X (mvpoly_poly_eq_lem_28 B.Y E) ∧ (∀ v, convex_measure_eq_lem_1760 (B.g v) E = E) ∧ ∀ v ≤ s.convexMeasureDef_254 C₀ + 1,
      card_abs_prod_le_lem (fun ω => tensor_liouville_le_lem_2 p.1 n (B.X ω) + ((v : ℤ) : ZMod _) * E ω ≠ tensor_liouville_le_lem_2 p.1 n (mvpolyPolyDef_12 B.X (fun ω => v * core_arithmetic_iff_lem_206 B.Y ω) ω)) ≤
        s.J⁻¹ ^ 3 := by
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.zmod_le_lem_88 n (C₀ := C₀) (by omega),
    Arithmetic2.ConvexMeasureBoxNs.zmod_prop_lem_54,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2012 n h₀,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_42 2 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num))] with s submoduleDef_50 hat wrap matrix_eq_zero_lem_168 p k hk B
  obtain ⟨hX, hY, hi⟩ := convex_measure_iff_lem_102.1 (B.deriv_norm_eventually_lem (s.convex_measure_le_lem_1610 _ _ _) (s.convex_measure_le_lem_1610 _ _ _))
  obtain ⟨E₀, h_step_hyp_40588⟩ := hat (submoduleDef_50 _ B.Y ((Nat.le_self_pow hk _).trans (Nat.le_add_right _ _)) hY) p
  obtain ⟨E, hE, h_step_hyp_43428, mvpolyPolyDef_420⟩ := zmod_eq_lem_496 B h_step_hyp_40588
  refine ⟨E, hE, h_step_hyp_43428, mvpolyPolyDef_420, fun v core_arithmetic_eq_lem_15176 => (zmod_ne_lem_46 hX hi v).trans ?_⟩
  calc _ ≤ s.J⁻¹ ^ 4 + ((s.convexMeasureDef_254 C₀ + 1 : ℕ) * (s.matrix_linear_le_lem_4 n C₀ k : ℝ)) / s.matrix_linear_le_lem_4 n C₀ (k + 1) := by gcongr; exact hE.2
    _ ≤ s.J⁻¹ ^ 3 * (2 * s.J⁻¹) := by linarith [wrap k]
    _ ≤ s.J⁻¹ ^ 3 := mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one]        <;> linarith)
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_ne_lem_86 (n C₀ : ℕ)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C₀ : ℝ)] : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ (p : PolynomialRingsNs922 C₀ s.J) (W : primeZmodDef_40 p.1) [W.IsDense]
    (T : TowerConstants W n s.lam (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s)), ∀ j < n, ∀ L L', MatrixLinearNs1134 L → MatrixLinearNs1134 L' → card_abs_prod_le_lem (fun ω => L ω ≠ L' ω) ≤ s.J⁻¹ ^ 3 →
    dist (T.q j L) (T.q j L') ≤ 1 := by
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1010 2 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.log_le_lem_566 n C₀,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_580,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_46 8 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_42 2 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num))] with s coreArithmeticDef_620 log ⟨_, hi⟩ hl matrix_eq_zero_lem_168 p W _
    T j hj L L' hL hL' h
  have det_eq_lem_278 : s.J⁻¹ ^ 3 ≤ 1 / 2 :=
    calc s.J⁻¹ ^ 3 ≤ 2⁻¹ ^ 3 := by gcongr
      _ ≤ 1 / 2 := by norm_num
  have sum_ne_zero_of_abs_lem := log_card_le_lem_190 (T.prop_fld_360 j hj).eqv (val_iff_lem.1 (T.core_arithmetic_eq_lem_5852 j hj)) hL hL' h det_eq_lem_278
  have sumDef_256 := coreArithmeticDef_620 _ _ (by positivity) le_rfl (log p)
  have small : s.convexMeasureDef_126 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  rw [ZMod.card, mul_zero, zero_add] at sum_ne_zero_of_abs_lem
  refine sum_ne_zero_of_abs_lem.trans (le_trans ?_ (sumDef_256.trans small))
  gcongr
  nlinarith
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3312 (n C₀ : ℕ)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ (p : PolynomialRingsNs922 C₀ s.J) (W : primeZmodDef_40 p.1) [W.IsDense]
    (T : TowerConstants W n s.lam (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s)), ∀ j < n, ∀ a : ℝ≥0, s.lam * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ≤ a → a ≤ s.lam ^ 17 → ∀ E₁ E₂ c, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂) →
    dist (MatrixLinearNs1182 T j E₁ E₂ c) ((MatrixLinearNs1182 T j E₁ E₂ c).convex_measure_le_lem_8 a) ≤ s.convexMeasureDef_126 17 := by
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_368 17 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_580,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2518,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_10 (1600 * (n + 1)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1998 n)] with s clip ⟨hw, hi⟩ ⟨h2, hl, _⟩ ht p W _
    T j hj a ha ha' E₁ E₂ c hE
  have hL := convex_measure_eq_lem_7176 hE c
  obtain ⟨h₁, h₂, -⟩ := convex_measure_iff_lem_102.1 hL
  have hG : norm_integral_eq_of_measurable_lem (T.G j E₂) ≤ √(n + 1) := Real.le_sqrt_of_sq_le <| by
    have : (j : ℝ) ≤ n := by exact_mod_cast hj.le
    rw [(T.prop_fld_1926 j hj.le E₂ h₂).1]
    nlinarith [j.cast_nonneg (α := ℝ)]
  have hΦ : norm_integral_eq_of_measurable_lem (MatrixLinearNs1182 T j E₁ E₂ c) ≤ 4 * s.lam * √(n + 1) := by
    have := mul_le_mul hi hG (convex_measure_eq_zero_lem_728 _) (by linarith)
    linarith [convex_measure_le_lem_1508 (T.q j (mvpolyPolyDef_42 E₁ E₂ c)) (convexMeasureDef_912 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam • T.G j E₂), convex_measure_eq_lem_6884 (convexMeasureDef_912 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam) (T.G j E₂),
      T.prop_fld_494 j hj _ h₁]
  have root : 40 * √(n + 1) ≤ √(Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) := Real.le_sqrt_of_sq_le (by rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith)
  refine clip _ a (T.prop_fld_890 j hj _ _ hL) ha' (le_trans ?_ ha)
  calc _ ≤ 10 * √(Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) * (4 * s.lam * √(n + 1)) := by gcongr
    _ = s.lam * (√(Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) * (40 * √(n + 1))) := by ring
    _ ≤ s.lam * (√(Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) * √(Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)) := by gcongr; linarith
    _ = s.lam * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) := by rw [Real.mul_self_sqrt (by linarith)]
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3898 : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ {L : Type} [CoreArithmeticExtendNs4 L] (x : FilteredRingGrading L) (a : ℝ≥0), ConvexMeasureExactNs2 x → (a : ℝ) ≤ s.lam ^ 2 →
    100 * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) * norm_integral_eq_of_measurable_lem x ^ 2 ≤ a ^ 2 → convexMeasureDef_912 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam * dist x (x.convex_measure_le_lem_8 a) ≤ s.convexMeasureDef_126 17 := by
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_368 19 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_106 2 1 17 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_580,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2518] with s clip convexMeasureDef_126 ⟨_, hi⟩ ⟨h2, hl, _⟩ L _ x a hx ha h
  have sum_ne_zero_of_abs_lem := clip x a hx (ha.trans (pow_le_pow_right₀ (by linarith) (by norm_num))) <|
    (abs_le_of_sq_le_sq' (by rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; linarith) a.coe_nonneg).2
  exact (mul_le_mul hi sum_ne_zero_of_abs_lem dist_nonneg (by linarith)).trans (by simpa using convexMeasureDef_126)
end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1308
