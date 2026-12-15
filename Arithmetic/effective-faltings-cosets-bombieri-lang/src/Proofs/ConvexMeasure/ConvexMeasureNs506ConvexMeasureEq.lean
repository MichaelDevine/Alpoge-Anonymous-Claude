module

public import Proofs.ConvexMeasure.ConvexMeasureNs506High

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs506
open CoreArithmeticNs3666

theorem convex_measure_eq_lem_6944 {K : Type} [Field K] {W : ConvexMeasureNs210 K} {Γ : Type} [Fintype Γ] {x : (towerBound → Γ) → W.M.F} (hx : Eqv x)
    {E E' : towerBound → Γ} (hE : MatrixLinearNs1134 E) (h_exp_le_hyp_114 : MatrixLinearNs1134 E') : absDef_564 (x E) = absDef_564 (x E') := by
  obtain ⟨g, rfl⟩ := conj' hE.1 h_exp_le_hyp_114.1 (core_arithmetic_eq_lem_17486 hE h_exp_le_hyp_114)
  rw [← hx g E hE, (convex_measure_eq_lem_3160 g _).1]

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {s : Sc} {n C₀ : ℕ} (h : CombinatoricsGraphNs s n C₀ p)
  {T : TowerConstants W n s.lam s.IsConvexMeasureLePred} {j : ℕ} (hj : j < n)
include h

omit [W.IsDense] in
theorem card_zmod_le_lem_2 {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) : norm_integral_eq_of_measurable_lem (s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 W E) ≤ s.lam * s.t := by
  rw [convex_measure_eq_lem_6884, h.convex_measure_le_lem_82]
  refine mul_le_mul_of_nonneg_left (abs_le_of_sq_le_sq' ?_ (by linarith [h.prop_fld_270])).2 h.tendsto_eventually_lem_46.le
  rw [convex_measure_eq_lem_5852 hE.1, hE.H, ZMod.card]
  exact h.log_le_fld_20

include hj
omit [W.IsDense] in
theorem convex_measure_le_of_zmod_lem_48 {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) : norm_integral_eq_of_measurable_lem (convexMeasureDef_912 s.IsConvexMeasureLePred s.lam • T.G j E) ≤ 2 * s.lam * s.t := by
  rw [convex_measure_eq_lem_6884]
  refine mul_le_mul h.convex_measure_le_lem_3926.2 (abs_le_of_sq_le_sq' ?_ (by linarith [h.prop_fld_270])).2 (convex_measure_eq_zero_lem_728 _)
    (by linarith [h.tendsto_eventually_lem_46])
  have hjn : (j : ℝ) ≤ n := by exact_mod_cast hj.le
  rw [(T.prop_fld_1926 j hj.le E hE).1]
  nlinarith [mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) j) h.core_arithmetic_le_lem_3084, h.inj_le_lem_42, h.prop_fld_270]

omit [W.IsDense] in
theorem log_sqrt_le_of_zmod_lem {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) : norm_integral_eq_of_measurable_lem (T.q j E) ≤ 2 * s.lam * s.t := by
  refine (T.prop_fld_494 j hj E hE).trans (mul_le_mul_of_nonneg_left ?_ (by linarith [h.tendsto_eventually_lem_46]))
  exact Real.sqrt_le_iff.2 ⟨by linarith [h.prop_fld_270], by nlinarith [h.inj_le_lem_42, h.prop_fld_270]⟩

theorem primeCardDef {q q' : ℕ} [NeZero q] [NeZero q'] (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J)
    (h_eq_hyp_1520 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hq' : 2 * (p : ℝ) ^ (n + 1) ≤ q') {δ ε : ℝ} {ρ : ℝ≥0} (hρ : 1 ≤ ρ)
    (hδ : 1 ≤ δ) (e₁ : 10 * (ρ * δ) ≤ ε) (e₂ : √(2 * (3 * ρ * s.lam * s.t) * (5 * (ρ * δ))) ≤ ε)
    (e₃ : √(s.lam ^ 2 / ρ) ≤ ε) {yo : (towerBound → ZMod q) → W.M.F} {X : towerBound → ZMod q} {X' : towerBound → ZMod q'}
    (hS : PolynomialRingsNs1658 T j δ yo) (hP : ConvexMeasureNs742 T j δ (2 * q') yo) (hu : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X X')) {E₀ : towerBound → ZMod (p ^ n)}
    (h_step_hyp_30172 : MatrixLinearNs1134 E₀) (h_step_hyp_17668 : card_abs_prod_le_lem (fun ω => E₀ ω ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 X') ω) ≤ 2 * s.J⁻¹ ^ 5)
    (core_arithmetic_eq_lem_15176 : norm_integral_eq_of_measurable_lem (absDef_564 (absDef_484 X' (ρ • yo X ⊞₂ s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 W (mvpolyPolyDef_12 X (core_arithmetic_iff_lem_206 X'))))) ≤ δ) :
    ∃ yh, CoreArithmeticNs2922 T j (5 * ε) yh ∧
      ∀ E, ConvexMeasureNs1482 s E (core_arithmetic_iff_lem_206 X') → dist (absDef_484 X' (ρ • yo X ⊞₂ s.idealNormIdealDiscrDef_2 • IsMvpolyPolyIdealEqZeroPred12 W (mvpolyPolyDef_12 X (core_arithmetic_iff_lem_206 X')))) (yh E) ≤ 5 * ε := by
  obtain ⟨h_step_hyp_17554, -, iX⟩ := convex_measure_iff_lem_102.1 hu
  obtain ⟨witt_subspace_le_lem_560, witt_subspace_eq_lem_3180⟩ := h.tendstoCardNcardDef 4
  obtain ⟨h_step_hyp_8314, witt_subspace_eq_lem_2272⟩ := h.tendstoCardNcardDef 3
  have h_le_hyp_10960 : (1 : ℝ) ≤ ρ := hρ
  have h_le_hyp_186 : δ ≤ ρ * δ := le_mul_of_one_le_left (by linarith) h_le_hyp_10960
  have h_le_hyp_10326 : (ρ : ℝ) ≤ ρ * δ := le_mul_of_one_le_right ρ.coe_nonneg hδ
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
  have hP0 : (0 : ℝ) ≤ (p : ℝ) ^ n := by positivity
  have hlt : 0 ≤ s.lam * s.t := mul_nonneg h.tendsto_eventually_lem_46.le (by linarith [h.prop_fld_270])
  have hlt' : s.lam * s.t ≤ ρ * (s.lam * s.t) := le_mul_of_one_le_left hlt h_le_hyp_10960
  have eqv : Eqv (IsZmodZmodExistsPred8 s.idealNormIdealDiscrDef_2 ρ yo : (towerBound → ZMod (p ^ n)) → W.M.F) := zmod_eq_lem_716 s.idealNormIdealDiscrDef_2 ρ hS.eqv
  have up := zmod_eq_lem_84 hj hS.eqv hP (by linarith) s.idealNormIdealDiscrDef_2 ρ
  obtain ⟨E₁, h_step_hyp_59038, h_step_hyp_4482, h_step_hyp_22370⟩ := convex_measure_ne_lem_66 (V := matrixLinearDef_666 (p ^ n) (core_arithmetic_iff_lem_206 X')) iX.symm (by tac_step_22) h_step_hyp_30172
  replace h_step_hyp_22370 := h_step_hyp_22370.trans h_step_hyp_17668
  have d₁ := convex_measure_le_of_log_card_lem_8 hj h hS (ρ := ρ) hq hP (by linarith [h.convex_measure_le_lem_4378]) (by linarith) h_step_hyp_17554 h_step_hyp_59038 h_step_hyp_4482.symm
    (h_step_hyp_22370.trans (by linarith))
  have hν : ∀ E : towerBound → ZMod (p ^ n), MatrixLinearNs1134 E → norm_integral_eq_of_measurable_lem (absDef_564 (IsZmodZmodExistsPred8 s.idealNormIdealDiscrDef_2 ρ yo E)) ≤ 5 * (ρ * δ) := fun E hE => by
    rw [convex_measure_eq_lem_6944 eqv hE h_step_hyp_59038]
    refine (convex_measure_le_lem_900 _ _).trans ((add_le_add core_arithmetic_eq_lem_15176 ((dist_comm _ _).trans_le d₁)).trans ?_)
    linarith
  have low := low hj h hS h_eq_hyp_1520 hρ (D := 3 * ρ * s.lam * s.t) (fun E E' hE h_exp_le_hyp_114 => by
    refine (convex_measure_le_lem_1508 _ _).trans ?_
    rw [convex_measure_eq_lem_6884]
    linarith [card_zmod_le_lem_2 (W := W) h h_exp_le_hyp_114, mul_le_mul_of_nonneg_left (log_sqrt_le_of_zmod_lem (T := T) h hj hE) ρ.coe_nonneg]) hν
  have high := high hj (T := T) eqv (c := ρ * convexMeasureDef_912 s.IsConvexMeasureLePred s.lam)
    (h.convex_measure_le_lem_3926.1.trans (by push_cast; exact le_mul_of_one_le_left (NNReal.coe_nonneg _) h_le_hyp_10960)) up
    (fun E E' hE => by simpa only [mul_smul] using convex_measure_le_of_zmod_lem_130 hj hS.eqv hP (by linarith) s.idealNormIdealDiscrDef_2 ρ hE)
    (D := 3 * ρ * s.lam * s.t) (fun E E' hE h_exp_le_hyp_114 => by
      refine (convex_measure_le_lem_1508 _ _).trans ?_
      rw [mul_smul, convex_measure_eq_lem_6884 ρ]
      linarith [show norm_integral_eq_of_measurable_lem (s.lam.toNNReal • IsMvpolyPolyIdealEqZeroPred12 W E) ≤ _ from card_zmod_le_lem_2 h hE,
        mul_le_mul_of_nonneg_left (convex_measure_le_of_zmod_lem_48 (T := T) h hj h_exp_le_hyp_114) ρ.coe_nonneg]) hν
  refine ⟨IsZmodZmodExistsPred8 s.idealNormIdealDiscrDef_2 ρ yo, ⟨eqv, fun E E' hE => (up E E' hE).trans (by linarith),
    fun E E' hE => (low E E' hE).trans (by linarith), fun E E' hE => (high E E' hE).trans (by linarith)⟩,
    fun E hE => ?_⟩
  have d₂ := sum_ne_zero_of_abs_lem h.convex_measure_le_lem_854 h.log_card_zmod_le_lem_14 eqv up h_step_hyp_59038 hE.1
    ((convex_measure_le_lem_1206 h_step_hyp_22370 hE.2 fun ω h₁ h₂ => not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)).trans (by linarith))
  have := h.convex_measure_le_lem_1106 (ϱ := s.idealNormIdealDiscrDef_2) (by rw [h.convex_measure_le_lem_82]; linarith [h.tendsto_eventually_lem_46])
  exact (dist_triangle _ _ _).trans ((add_le_add d₁ d₂).trans (by linarith))

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs506
