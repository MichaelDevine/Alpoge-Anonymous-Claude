module
public import Proofs.ConvexMeasure.LiftDataInj48Part2
public import Proofs.ConvexMeasure.ConvexMeasureBoxNsSitesConvexMeasureSites
public import Proofs.ConvexMeasure.LiftDataConvexMeasureEventually
public import Proofs.ConvexMeasure.LiftShadowLogEq14Part2

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.Lift
variable [Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs]
open CoreArithmeticNs3666
section Shadow
variable {q q' : ℕ} (B : Box q q') (h : 2 ≤ q) (h' : 2 ≤ q')
include h h'
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense]
end Shadow
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2680 {s : Sc} (h : 0 ≤ s.lam) : (convexMeasureDef_858 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam : ℝ) ≤ 2 * s.lam := by
  have : 0 ≤ (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) := sq_nonneg _
  rw [convexMeasureDef_858, Real.coe_toNNReal']
  exact max_le (by nlinarith) (by positivity)
variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} {C₀ : ℕ}
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_prop_of_sum_lem_22 (hA : IsLogLePred30 d C) (h₀ : 10 ≤ C₀) (c : ℕ)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C : ℝ)] (h_le_hyp_4588 : 6 * c + 27 ≤ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs.be) : ∃ C' : ℕ, C' = 6 * c + 27 ∧ (∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8,
    ∀ (y : Fin 3 → A.M.F) (R D : ℝ) (I : Finset CombinatoricsGraphNs16) (θ : ℝ≥0), (∀ v, IsRat d (y v) R D) → R ≤ s.lam ^ c →
    D ≤ s.J → H (IsPrimeLePred116 I) ≤ (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ 2 → θ ≤ 2 * s.lam →
    ∃ w, IsRat d w (3 * R + 2 * s.lam * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ 2 + 16) (3 * D + s.lam ^ C') ∧
      norm_integral_eq_of_measurable_lem w ≤ ∑ v, norm_integral_eq_of_measurable_lem (y v) + 2 * s.lam * √(H (IsPrimeLePred116 I)) + 8 ∧
      ConvexMeasureNs2124 (s.convexMeasureDef_126 c) fun p : PolynomialRingsNs922 C₀ s.J => ∀ yb : Fin 3 → (A.res p.1).M.F,
        dist (A.primeDef_126 p.1 w) (IsConvexMeasureExistsPred82 (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (convexMeasureDef_106 v : ℤ)) yb 6 ⊞₂
          θ • convexMeasureDef_424 (A.res p.1) I) ≤ ∑ v, dist (A.primeDef_126 p.1 (y v)) (yb v) + 15) := by
  obtain ⟨C₁, h_step_hyp_24334, complex_analytic_ne_zero_lem_6⟩ := Arithmetic2.ConvexMeasureBoxNs.sum_eventually_lem_10 hA h₀ (c + 3) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))
  obtain ⟨C₂, h_step_hyp_6592, neg⟩ := Arithmetic2.ConvexMeasureBoxNs.convex_measure_exists_lem_290 hA (c + 3) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))
  obtain ⟨C₃, h_step_hyp_3382, box⟩ := Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2242 hA h₀ (c + 3) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))
  set m := C₁ + C₂ + C₃ + 1
  refine ⟨m + 1, by omega, ?_⟩
  filter_upwards [complex_analytic_ne_zero_lem_6,
    neg,
    box,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_46 18 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3816 1 2 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3066 2 m (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_42 2 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_106 2 1 (c + 1) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_106 2 0 c (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_lt_lem_288] with s complex_analytic_ne_zero_lem_6 neg box hl IsMatrixLinearExistsPred212 hm matrix_eq_zero_lem_168 h_lt_hyp_2144 h_lt_hyp_194 ⟨_, _, pos, anti⟩ y R D I θ hy hR hD hI hθ
  clear h_le_hyp_4588 h_step_hyp_24334 h_step_hyp_6592 h_step_hyp_3382
  have h1 : 1 ≤ s.lam := by linarith
  have tensorPower : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h1
  have h_le_hyp_8912 : ∀ a, s.convexMeasureDef_126 a ≤ 1 := fun a => by simpa [Sc.convexMeasureDef_126] using anti (Nat.zero_le a)
  have step : ∀ a, 18 * s.lam ^ a ≤ s.lam ^ (a + 1) := fun a => by
    rw [pow_succ, mul_comm]
    gcongr
  have CombinatoricsGraphNs80 : 4 * s.J ≤ s.J ^ 3 := by nlinarith [mul_le_mul matrix_eq_zero_lem_168 matrix_eq_zero_lem_168 (by norm_num) (by linarith)]
  obtain ⟨h, rat, h_step_hyp_32030, h_step_hyp_48484⟩ := complex_analytic_ne_zero_lem_6 y R D hy (hR.trans (tensorPower (by omega))) hD
  obtain ⟨n₀, h_step_hyp_19486, convex_measure_le_lem_3234⟩ := neg I hI
  have h_step_hyp_41358 : IsRat d (θ • n₀) (2 * s.lam * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ 2) (2 * s.lam ^ m) := by
    refine (h_step_hyp_19486.smul hA θ).mono (by gcongr) ?_
    calc θ * s.lam ^ C₂ ≤ 2 * s.lam * s.lam ^ C₂ := by gcongr
      _ = 2 * s.lam ^ (C₂ + 1) := by ring
      _ ≤ 2 * s.lam ^ m := by gcongr; omega
  have h_step_hyp_35136 : dist (θ • n₀) (θ • convexMeasureDef_424 A.toConvexMeasureNs210 I) ≤ 1 := by
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    rw [pow_one] at h_lt_hyp_2144
    exact le_trans (by gcongr) (h_lt_hyp_2144.trans (h_le_hyp_8912 _))
  have pm : s.lam ^ C₁ ≤ s.lam ^ m ∧ s.lam ^ C₃ ≤ s.lam ^ m ∧ 0 ≤ s.lam ^ m :=
    ⟨tensorPower (by omega), tensorPower (by omega), by positivity⟩
  obtain ⟨w, h_step_hyp_57076, h_step_hyp_36892, h_step_hyp_51234⟩ := box h (θ • n₀) _ _ _ _ rat h_step_hyp_41358
    (by linarith [step c, tensorPower (show c + 1 ≤ c + 3 by omega), one_le_pow₀ (n := c) h1])
    (by nlinarith [step 2, tensorPower (show 2 + 1 ≤ c + 3 by omega)]) (by linarith) (by linarith)
  refine ⟨w, h_step_hyp_57076.mono (by linarith) (by linarith [step m]), ?_, (h_step_hyp_48484.core_arithmetic_eq_lem_264 h_step_hyp_51234).mono ?_ fun p ⟨h₁, h₂⟩ yb => ?_⟩
  · have matrix_linear_le_lem_288 : norm_integral_eq_of_measurable_lem (convexMeasureDef_424 A.toConvexMeasureNs210 I) = √(H (IsPrimeLePred116 I)) := by
      rw [← (convex_measure_eq_lem_1878 (W := A.toConvexMeasureNs210) I).2, Real.sqrt_sq (convex_measure_eq_zero_lem_728 _)]
    have h_step_hyp_33116 : norm_integral_eq_of_measurable_lem (θ • convexMeasureDef_424 A.toConvexMeasureNs210 I) ≤ 2 * s.lam * √(H (IsPrimeLePred116 I)) := by
      rw [convex_measure_eq_lem_6884, matrix_linear_le_lem_288]
      gcongr
    have := convex_measure_eq_lem_7224 h (θ • n₀) 0 0
    rw [convex_measure_eq_lem_2852] at this
    unfold norm_integral_eq_of_measurable_lem at h_step_hyp_32030 h_step_hyp_33116 ⊢
    linarith [dist_triangle w (h ⊞₂ θ • n₀) 0, dist_triangle (θ • n₀) (θ • convexMeasureDef_424 A.toConvexMeasureNs210 I) 0, h_le_hyp_8912 (c + 3)]
  · rw [pow_zero, mul_one] at h_lt_hyp_194
    linarith [anti (show c + 0 + 1 ≤ c + 3 by omega)]
  · have h₃ := (convex_measure_le_lem_2554 p.1 _ _).trans h_step_hyp_35136
    rw [MatrixLinearNs110.convex_measure_eq_lem_6320 p.1 θ (convexMeasureDef_424 _ I), convex_measure_exists_lem_168] at h₃
    refine (dist_triangle _ _ _).trans ((add_le_add h₂ ((convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add (h₁ yb) h₃))).trans ?_)
    linarith [h_le_hyp_8912 (c + 3)]
end PlacedTensorLiouville.MatrixLinearNs370.Lift
