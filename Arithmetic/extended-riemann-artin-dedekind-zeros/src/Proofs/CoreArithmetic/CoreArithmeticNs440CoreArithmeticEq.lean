module

public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasureNs848
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureEqPart2
public import Proofs.ConvexMeasure.CombinatoricsGraphPairNsActionConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1308ConvexMeasureLePart10

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs440

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200

variable {σ Pl h_step_hyp_49496 : Type}

theorem core_arithmetic_eq_of_inj_lem_40 (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) {q' : σ → ℕ} :
    Function.Injective fun B : Box q' => (e.convexMeasureDef_64 B, e.polynomialRingsDef_204 B) := by
  intro B B' h
  funext α
  have h1 := congrFun (congrArg Prod.fst h) α
  have h2 := congrFun (congrArg Prod.snd h) α
  simp only [CombinatoricsGraphPairNs.convexMeasureDef_64, CombinatoricsGraphPairNs.polynomialRingsDef_204] at h1 h2
  by_cases hα : e.IsCoreArithmeticExistsPred238 α
  · simpa [hα] using h2
  · simpa [hα] using h1

theorem core_arithmetic_eq_lem_7164 [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) {q' : σ → ℕ}
    [∀ α, NeZero (q' α)]
    (X : towerBound → Box q') (hX : MatrixLinearNs1134 X) :
    Indep (fun o => e.convexMeasureDef_64 (X o)) (fun o => e.polynomialRingsDef_204 (X o)) := by
  classical
  let f := Equiv.piEquivPiSubtypeProd (fun α => ¬ e.IsCoreArithmeticExistsPred238 α) (fun α => ZMod (q' α))
  have hU : MatrixLinearNs1134 fun o => f (X o) := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hX f
  have hI : Indep (fun o => (f (X o)).1) (fun o => (f (X o)).2) := (convex_measure_iff_lem_102.mp hU).2.2
  refine hI.mono ?_ ?_
  · intro o o' h
    funext α
    simp only [CombinatoricsGraphPairNs.convexMeasureDef_64]
    split_ifs with hα
    · rfl
    · exact congrFun h ⟨α, hα⟩
  · intro o o' h
    funext α
    simp only [CombinatoricsGraphPairNs.polynomialRingsDef_204]
    split_ifs with hα
    · exact congrFun h ⟨α, not_not.mpr hα⟩
    · rfl



theorem core_arithmetic_prop_of_log_inj_lem_2 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] {e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ}
    [∀ α, NeZero (e.matrix_linear_prop_lem_860 a q α)] (ha : e.MatrixLinearNs364 a q) (matrix_linear_eq_lem_2406 : a ≤ 2) {wi : ℤ} {Hn J ϖ : ℝ} (hw : 0 ≤ wi)
    (hwH : (wi : ℝ) ≤ Hn) (h_le_hyp_1782 : 1 ≤ Hn) (matrix_eq_zero_lem_168 : 4 ≤ J) (val_fld_2332 : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π))
    (hϖ : ϖ ^ 2 = 10 * Real.log J / J) (h_ne_zero_hyp_1776 : 0 ≤ ϖ) {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    (t : ℝ≥0) (R : ℕ) (y : ConvexMeasureNs1988 w (Box q)) (X : towerBound → Box (e.matrix_linear_prop_lem_860 a q)) (hX : MatrixLinearNs1134 X) :
    norm_integral_eq_of_measurable_lem ((e.injDef_16 hν wi t R ha y).Y X) ≤
      norm_integral_eq_of_measurable_lem ((polynomial_rings_mem_of_has_deriv_deriv_lem hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v => e.IsLogNeZeroPred (ν v) y).Y fun o => e.ex a wi (X o)) +
        Real.sqrt (2 * Fintype.card Pl) * ϖ := by
  have h1 := convex_measure_le_of_inj_lem (w := w) 1 e.convexMeasureDef_64 e.polynomialRingsDef_204 (core_arithmetic_eq_of_inj_lem_40 e)
    (convex_measure_prop_lem_130 1 (e.convexMeasureDef_816 a wi) (tensorLiouvilleDef_10 (e.ex a wi) (e.convex_measure_prop_lem_310 ha wi)
      (polynomial_rings_mem_of_has_deriv_deriv_lem hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v => e.IsLogNeZeroPred (ν v) y))) X hX
    (core_arithmetic_eq_lem_7164 e X hX)
  have hF : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => e.convexMeasureDef_816 a wi (X o)) ≤
      Real.sqrt (2 * Fintype.card Pl) * ϖ := by
    have hL : Loc (fun o => e.convexMeasureDef_816 a wi (X o)) := hX.1.comp (e.convexMeasureDef_816 a wi)
    have hsq := convex_measure_eq_lem_5852 (W := w.A.toConvexMeasureNs210) hL
    have hH := e.log_card_le_lem_94 ha matrix_linear_eq_lem_2406 hw hwH h_le_hyp_1782 matrix_eq_zero_lem_168 X hX val_fld_2332
    rw [← hϖ] at hH
    have h0 : 0 ≤ norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => e.convexMeasureDef_816 a wi (X o)) := convex_measure_eq_zero_lem_728 _
    have hP : (0 : ℝ) ≤ Fintype.card Pl := Nat.cast_nonneg _
    rw [← Real.sqrt_sq h0, ← Real.sqrt_sq h_ne_zero_hyp_1776, ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    nlinarith [sq_nonneg ϖ]
  refine h1.trans ?_
  change norm_integral_eq_of_measurable_lem ((polynomial_rings_mem_of_has_deriv_deriv_lem hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v => e.IsLogNeZeroPred (ν v) y).Y
      (fun o => e.ex a wi (X o)) ⊞₂ (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => e.convexMeasureDef_816 a wi (X o)) ≤ _
  refine (ConvexMeasureNs1308.convex_measure_le_lem_1508 _ _).trans ?_
  rw [convex_measure_eq_lem_6884]
  simp only [NNReal.coe_one, one_mul]
  linarith

end ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs440
