module

public import Proofs.ConvexMeasure.LiftDataInj48

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.Lift
open CoreArithmeticNs3666

section Shadow
variable {q q' : ℕ} (B : Box q q') (h : 2 ≤ q) (h' : 2 ≤ q')
include h h'
theorem log_eq_lem_14 : H (IsPrimeLePred116 B.I) = Real.log q + Real.log q' := by
  have : NeZero q := ⟨by omega⟩
  have : NeZero q' := ⟨by omega⟩
  have deriv_norm_eventually_lem := B.deriv_norm_eventually_lem h h'
  rw [← le_antisymm (log_card_sum_le_lem_82 (discr_measurable_eq_lem _).1 (B.combinatorics_graph_eq_lem_6060 h h').1) (log_card_sum_le_lem_82 deriv_norm_eventually_lem.1 (B.combinatorics_graph_eq_lem_6060 h h').2), deriv_norm_eventually_lem.H,
    Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul, Real.log_mul (NeZero.ne _) (NeZero.ne _)]

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense]
theorem convex_measure_eq_lem_5104 (hp : 7 ≤ p) (θ : ℝ≥0) {z : W.M.F} (hz : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B.X B.Y) z) : IsZmodLePred10 θ B z =
    absDef_484 (IsPrimeLePred116 B.I) (IsConvexMeasureExistsPred82 p (fun v => (convexMeasureDef_106 v : ℤ)) (fun v => B.g (convexMeasureDef_106 v) • z) 6 ⊞₂ θ • convexMeasureDef_424 W B.I) := by
  have label : ∀ v, ConvexMeasureConeNs2 (IsPrimeLePred116 B.I) (B.g v • z) := fun v =>
    ((hz.mono (B.combinatorics_graph_eq_lem_6060 h h').1).smul (B.g v)).mono fun ω ω' e => (B.core_arithmetic_eq_lem_22754 v).core_arithmetic_eq_lem_90.2 ω ω' e
  have fix : ConvexMeasureConeNs2 (IsPrimeLePred116 B.I) (IsConvexMeasureExistsPred82 p (fun v => (convexMeasureDef_106 v : ℤ)) (fun v => B.g (convexMeasureDef_106 v) • z) 6) := fun g hg => by
    rw [convex_measure_eq_of_inj_zmod_lem_10 (inj_zmod_mem_lem hp)]
    exact congrArg (IsConvexMeasureExistsPred82 p _ · 6) (funext fun v => label _ g hg)
  rw [IsZmodLePred10, abs_le_lem_1736 (B := WittSubspaceNs122.core_arithmetic_le_lem_6 B.I) (T := IsPrimeLePred116 B.I) rfl fix, WittSubspaceNs122.mvpoly_poly_eq_lem_14, WittSubspaceNs122.core_arithmetic_le_lem_6, one_smul]
end Shadow

theorem convex_measure_le_lem_3418 {K : Type} [Field K] {W : ConvexMeasureNs210 K} {Γ : Type} (Z : towerBound → Γ) (u : W.M.F) :
    norm_integral_eq_of_measurable_lem (absDef_484 Z u) ≤ norm_integral_eq_of_measurable_lem u := by
  have cc := (closed_abs_eq_lem_2 (X := W.M.F) Z).1.convex_measure_eq_of_closed_lem (closed_abs_eq_lem_2 Z).2
  have := (CoreArithmeticNs176.convex_measure_exists_lem_332 cc).dist_le_mul u 0
  rwa [CoreArithmeticNs176.convex_measure_mem_lem_500 cc (closed_abs_eq_lem_2 Z).1.zero, NNReal.coe_one, one_mul] at this

theorem convex_measure_le_lem_2680 {s : Sc} (h : 0 ≤ s.lam) : (convexMeasureDef_858 s.IsConvexMeasureLePred s.lam : ℝ) ≤ 2 * s.lam := by
  have : 0 ≤ s.IsConvexMeasureLePred := sq_nonneg _
  rw [convexMeasureDef_858, Real.coe_toNNReal']
  exact max_le (by nlinarith) (by positivity)

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} {C₀ : ℕ}

theorem convex_measure_prop_of_sum_lem_22 (hA : IsLogLePred30 d C) (h₀ : 10 ≤ C₀) (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in val_eq_lem_8,
    ∀ (y : Fin 3 → A.M.F) (R D : ℝ) (I : Finset CombinatoricsGraphNs16) (θ : ℝ≥0), (∀ v, IsRat d (y v) R D) → R ≤ s.lam ^ c →
    D ≤ s.J → H (IsPrimeLePred116 I) ≤ s.t ^ 2 → θ ≤ 2 * s.lam →
    ∃ w, IsRat d w (3 * R + 2 * s.lam * s.t ^ 2 + 16) (3 * D + s.lam ^ C') ∧
      norm_integral_eq_of_measurable_lem w ≤ ∑ v, norm_integral_eq_of_measurable_lem (y v) + 2 * s.lam * √(H (IsPrimeLePred116 I)) + 8 ∧
      ConvexMeasureNs2124 (s.convexMeasureDef_126 c) fun p : PolynomialRingsNs922 C₀ s.J => ∀ yb : Fin 3 → (A.res p.1).M.F,
        dist (A.primeDef_126 p.1 w) (IsConvexMeasureExistsPred82 (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (convexMeasureDef_106 v : ℤ)) yb 6 ⊞₂
          θ • convexMeasureDef_424 (A.res p.1) I) ≤ ∑ v, dist (A.primeDef_126 p.1 (y v)) (yb v) + 15 := by
  obtain ⟨C₁, complex_analytic_ne_zero_lem_6⟩ := sum_eventually_lem_10 hA h₀ (c + 3)
  obtain ⟨C₂, neg⟩ := convex_measure_exists_lem_290 hA (c + 3)
  obtain ⟨C₃, box⟩ := convex_measure_le_lem_2242 hA h₀ (c + 3)
  set m := C₁ + C₂ + C₃ + 1
  refine ⟨m + 1, ?_⟩
  filter_upwards [complex_analytic_ne_zero_lem_6, neg, box, convex_measure_eventually_lem_46 18, convex_measure_le_lem_3816 1 2, convex_measure_le_lem_3066 2 m, convex_measure_eventually_lem_42 2, convex_measure_eventually_lem_106 2 1 (c + 1), convex_measure_eventually_lem_106 2 0 c,
    convex_measure_lt_lem_288] with s complex_analytic_ne_zero_lem_6 neg box hl IsMatrixLinearExistsPred212 hm matrix_eq_zero_lem_168 h_lt_hyp_2144 h_lt_hyp_194 ⟨_, _, pos, anti⟩ y R D I θ hy hR hD hI hθ
  have h1 : 1 ≤ s.lam := by linarith
  have tensorPower : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h1
  have h_le_hyp_8912 : ∀ a, s.convexMeasureDef_126 a ≤ 1 := fun a => by simpa [Sc.convexMeasureDef_126] using anti (Nat.zero_le a)
  have step : ∀ a, 18 * s.lam ^ a ≤ s.lam ^ (a + 1) := fun a => by
    rw [pow_succ, mul_comm]
    gcongr
  have CombinatoricsGraphNs80 : 4 * s.J ≤ s.J ^ 3 := by nlinarith [mul_le_mul matrix_eq_zero_lem_168 matrix_eq_zero_lem_168 (by norm_num) (by linarith)]
  obtain ⟨h, rat, h_step_hyp_32030, h_step_hyp_48484⟩ := complex_analytic_ne_zero_lem_6 y R D hy (hR.trans (tensorPower (by omega))) hD
  obtain ⟨n₀, h_step_hyp_19486, convex_measure_le_lem_3234⟩ := neg I hI
  have h_step_hyp_41358 : IsRat d (θ • n₀) (2 * s.lam * s.t ^ 2) (2 * s.lam ^ m) := by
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
