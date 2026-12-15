module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482ZmodZmodPred24
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureEqPart2
public import Proofs.ConvexMeasure.ArtinGaloisNs720ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1096CombinatoricsGraphEq
public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmetic2Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs4016

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem core_arithmetic_le_lem_6364 (x x' : w.A.M.F) : norm_integral_eq_of_measurable_lem x ≤ dist x x' + norm_integral_eq_of_measurable_lem x' := by
  rw [← ConvexMeasureNs1482.ArtinGaloisNs720.convex_measure_eq_lem_2770 x, ← ConvexMeasureNs1482.ArtinGaloisNs720.convex_measure_eq_lem_2770 x']
  exact dist_triangle _ _ _

theorem core_arithmetic_le_lem_4410 {Γ : Type} [Fintype Γ] (X : towerBound → Γ) (hX : MatrixLinearNs1134 X) :
    norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 (1 / 2) ((1 / 2 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X)) ≤ 0 := by
  have key := MatrixLinearNs28.ConvexMeasureNs1096.convex_measure_prop_lem_286 (w := w) (1 / 2) (1 / 2) (by norm_num) le_rfl
    (mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w Γ) X hX
  have e1 : (card_prop_lem_8 (1 / 2) (convex_measure_prop_lem_130 (1 / 2) id (mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w Γ))).Y X =
      core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 (1 / 2) ((1 / 2 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X) := by
    show core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 (1 / 2) ((0 : w.A.M.F) ⊞₂ (1 / 2 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => id (X o)) = _
    rw [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_2438]
    rfl
  have e2 : norm_integral_eq_of_measurable_lem ((convex_measure_prop_lem_130 (1 / 2 - 1 / 2) id (mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w Γ)).Y X) ≤ 0 := by
    show norm_integral_eq_of_measurable_lem ((0 : w.A.M.F) ⊞₂ (1 / 2 - 1 / 2 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => id (X o)) ≤ 0
    rw [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_2438, tsub_self, convex_measure_eq_lem_6884]
    simp
  rw [e1] at key
  have h3 := core_arithmetic_le_lem_6364 (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 (1 / 2) ((1 / 2 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X))
    ((convex_measure_prop_lem_130 (1 / 2 - 1 / 2) id (mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w Γ)).Y X)
  linarith

theorem zmod_le_lem_124 (V : towerBound → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (hV : MatrixLinearNs1134 V) :
    norm_integral_eq_of_measurable_lem ((ConvexMeasureNs1482.IsZmodZmodPropPred24 (1 / 2) q' (mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w (∀ α, ZMod (q α)))).Y V) ≤ 0 := by
  have hP : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => (V o).1) (fun o => (V o).2)) := hV
  obtain ⟨IsConvexMeasureExistsPred82, hX', hI⟩ := convex_measure_iff_lem_102.1 hP
  set u : w.A.M.F := (1 / 2 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (V o).2) with hu
  have hfix : ConvexMeasureConeNs2 (fun o => (V o).2) u := by
    have h := convex_measure_eq_lem_3496 (1 / 2) id (mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w (∀ α, ZMod (q' α))) (fun o => (V o).2) hX'
    simpa only [mvpoly_poly_eq_lem_20, PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_2438, id] using h
  have h_eq_hyp_8354 : u.integrable_integral_eq_of_tendsto_lem = 0 := by
    have h := convex_measure_eq_zero_lem_760 (1 / 2) id (mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w (∀ α, ZMod (q' α))) (fun o => (V o).2) hX'
    simpa only [mvpoly_poly_eq_lem_20, PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_2438, id] using h
  have hinj : Function.Injective fun a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => (a.1, a.2) :=
    fun a b h => Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  have h_step_hyp_15028 : (ideal_exists_lem 2 Prod.fst Prod.snd (IsZmodZmodPropPred26 (1 / 2) q' (mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w (∀ α, ZMod (q α))))).Y V =
      (0 : w.A.M.F) ⊞₂ u :=
    convex_measure_eq_of_inj_lem_46 2 hinj _ V hV hI (ConvexMeasureNs1482.ConvexMeasureNs1524.zmod_eventually_lem_12 _) hfix convex_measure_eq_zero_lem_180 h_eq_hyp_8354 rfl
  have h_eq_hyp_4572 : (ConvexMeasureNs1482.IsZmodZmodPropPred24 (1 / 2) q' (mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w (∀ α, ZMod (q α)))).Y V =
      core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 (1 / 2) ((1 / 2 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (V o).1) ⊞₂ u) := by
    show core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 (1 / 2) ((ideal_exists_lem 2 Prod.fst Prod.snd
      (IsZmodZmodPropPred26 (1 / 2) q' (mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w (∀ α, ZMod (q α))))).Y V ⊞₂
        (1 / 2 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => (V o).1) = _
    rw [h_step_hyp_15028, PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_2438, PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_5090]
  rw [h_eq_hyp_4572, convex_measure_eq_lem_570 IsConvexMeasureExistsPred82 hI hfix le_rfl, tsub_self]
  refine (ConvexMeasureNs1482.ConvexMeasureNs1524.convex_measure_le_lem_1508 _ _).trans ?_
  rw [convex_measure_eq_lem_6884]
  have := core_arithmetic_le_lem_4410 (w := w) (fun o => (V o).2) hX'
  simp only [NNReal.coe_zero, zero_mul, zero_add]
  exact this

theorem zmod_exists_lem_54 (y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))) : coreArithmeticDef_414 (ConvexMeasureNs1482.IsZmodZmodPropPred24 (1 / 2) q' y) ≤ coreArithmeticDef_414 y := by
  by_cases hex : ∃ V : towerBound → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)), MatrixLinearNs1134 V
  · obtain ⟨V, hV⟩ := hex
    have hN : MatrixLinearExpansionNs y (mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w (∀ α, ZMod (q α))) (coreArithmeticDef_414 y) := by
      intro X hX
      change dist (y.Y X) 0 ≤ coreArithmeticDef_414 y
      rw [ConvexMeasureNs1482.ArtinGaloisNs720.convex_measure_eq_lem_2770, matrix_linear_exists_lem_1344 y X hX]
    have hS := ConvexMeasureNs1482.MatrixLinearExpansionNs.IsZmodZmodPropPred24 (1 / 2) (q' := q') hN V hV
    rw [matrix_linear_exists_lem_1344 _ V hV]
    have h1 := core_arithmetic_le_lem_6364 ((ConvexMeasureNs1482.IsZmodZmodPropPred24 (1 / 2) q' y).Y V)
      ((ConvexMeasureNs1482.IsZmodZmodPropPred24 (1 / 2) q' (mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w (∀ α, ZMod (q α)))).Y V)
    have h2 := zmod_le_lem_124 (w := w) (q := q) (q' := q') V hV
    linarith
  · have h0 : coreArithmeticDef_414 (ConvexMeasureNs1482.IsZmodZmodPropPred24 (1 / 2) q' y) = 0 := by
      unfold coreArithmeticDef_414
      rw [dif_neg hex]
    have h1 : 0 ≤ coreArithmeticDef_414 y := by
      unfold coreArithmeticDef_414
      split_ifs
      · exact convex_measure_eq_zero_lem_728 _
      · exact le_rfl
    rw [h0]
    exact h1

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs4016
