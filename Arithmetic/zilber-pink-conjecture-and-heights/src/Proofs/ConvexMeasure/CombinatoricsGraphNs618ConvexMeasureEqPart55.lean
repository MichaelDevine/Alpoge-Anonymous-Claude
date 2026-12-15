module

public import Proofs.ConvexMeasure.ConvexMeasureConeNs2ConvexMeasureEq

import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLt

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370

open CoreArithmeticNs3666 CoreArithmeticNs176

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ} {D : ConvexMeasureNs90 W} {η l : ℝ} {G : ConvexMeasureNs1340 W j}
  [W.IsDense]

theorem ConvexMeasureNs1798.convex_measure_eq_lem_3408 (O : ConvexMeasureNs1798 D η l G) (h : ConvexMeasureNs1122 p η l) (hG : CoreArithmeticNs3170 D η l j G)
    {q : ConvexMeasureNs1340 W (j + 1)} (hq : O.Lift (PolynomialRingsNs1156 η l) (IsSuppAbsLePred η l) q) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    O.Lift l.toNNReal ((fun _ => l.toNNReal) ⊓ ρ • IsSuppAbsLePred η l)
      (exp_le_of_measurable_lem W l.toNNReal fun E => ρ • q E) := by
  have hl : (0 : ℝ) < l := by linarith [h.sum_le_lem_8]
  have hR : l ≤ (PolynomialRingsNs1156 η l : ℝ) := by
    rw [PolynomialRingsNs1156, Real.coe_toNNReal _ (by unfold polynomial_rings_prop_lem_12; nlinarith [h.val_fld_3528, h.sum_le_lem_8])]; unfold polynomial_rings_prop_lem_12
    nlinarith [h.val_fld_3528, h.sum_le_lem_8]
  refine ConvexMeasureNs344.convex_measure_eq_lem_2144 h hG (hq.smul h hG ρ) (by simpa using hl) ?_ (fun μ => ?_)
    (fun μ hμ => ?_)
  · rw [← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ hl.le]
    nlinarith [(PolynomialRingsNs1156 η l).2, (show (1 : ℝ) ≤ ρ from hρ)]
  · rw [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left
      (by rw [← NNReal.coe_le_coe]; nlinarith [(h.convex_measure_le_lem_36 μ).1, h.val_fld_1200, h.val_fld_3528]) bot_le
  · rw [Pi.smul_apply, nonpos_iff_eq_zero.1 (not_lt.1 fun e => hμ ((h.convex_measure_le_lem_36 μ).2.1 e)),
      smul_eq_mul, mul_zero]

theorem ConvexMeasureNs1798.convex_measure_le_lem_590 (O : ConvexMeasureNs1798 D η l G) (h : ConvexMeasureNs1122 p η l) (hG : CoreArithmeticNs3170 D η l j G)
    {q : ConvexMeasureNs1340 W (j + 1)} (hq : O.Lift (PolynomialRingsNs1156 η l) (IsSuppAbsLePred η l) q) :
    ∃ G', O.Lift 1 (convexMeasureDef_566 η l) G' ∧ ∀ ρ : ℝ≥0, 1 ≤ ρ → ∀ L, MatrixLinearNs1134 L →
      dist (exp_le_of_measurable_lem W l.toNNReal (fun E => ρ • q E) L) (l.toNNReal • G' L) ^ 2 ≤ l ^ 2 / ρ := by
  have hl : (0 : ℝ) < l := by linarith [h.sum_le_lem_8]
  set φ : ℕ → ℝ → ℝ≥0 := fun n => (fun _ => l.toNNReal) ⊓ ((n : ℝ≥0) + 1) • IsSuppAbsLePred η l
  have lim : ∀ n : ℕ, O.Lift 1 (l.toNNReal⁻¹ • φ n)
      fun E => l.toNNReal⁻¹ • exp_le_of_measurable_lem W l.toNNReal (fun E => ((n : ℝ≥0) + 1) • q E) E := fun n => by
    have := (O.convex_measure_eq_lem_3408 h hG hq (ρ := (n : ℝ≥0) + 1) (by simp)).smul h hG l.toNNReal⁻¹
    rwa [inv_mul_cancel₀ (by simpa using hl)] at this
  have e : Tendsto (fun n : ℕ => ∫ μ, (((l.toNNReal⁻¹ • φ n) μ : ℝ) - convexMeasureDef_566 η l μ) ^ 2 ∂zmodDef_38 p)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun n => integral_nonneg fun μ => sq_nonneg _) (fun n => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    have eq : ∀ μ, (((l.toNNReal⁻¹ • φ n) μ : ℝ) - convexMeasureDef_566 η l μ) ^ 2 =
        l⁻¹ ^ 2 * ((φ n μ : ℝ) - (l.toNNReal • convexMeasureDef_566 η l) μ) ^ 2 := fun μ => by
      simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_inv,
        Real.coe_toNNReal _ hl.le]; field_simp
    simp only [eq, integral_const_mul]
    calc _ ≤ l⁻¹ ^ 2 * (l ^ 2 / (((n : ℝ≥0) + 1 : ℝ≥0) : ℝ)) :=
          mul_le_mul_of_nonneg_left (ConvexMeasureNs344.integral_le_lem_72 h (by simp)) (by positivity)
      _ = 1 / ((n : ℝ) + 1) := by push_cast; field_simp
  obtain ⟨G', hG'⟩ := convex_measure_exists_of_tendsto_integral_lem h hG lim (convex_measure_eq_lem_6614 η l) e
  exact ⟨G', hG', fun ρ hρ L hL => (ConvexMeasureNs344.integral_eq_lem_60 h hG (O.convex_measure_eq_lem_3408 h hG hq hρ)
    (x' := fun E => l.toNNReal • G' E) (by simpa using hG'.smul h hG l.toNNReal) hL).le.trans
    (ConvexMeasureNs344.integral_le_lem_72 h hρ)⟩

theorem ConvexMeasureNs1798.Lift.IsMatrixLinearPropPred {O : ConvexMeasureNs1798 D η l G} (h : ConvexMeasureNs1122 p η l) (hG : CoreArithmeticNs3170 D η l j G)
    {G' : ConvexMeasureNs1340 W (j + 1)} (hG' : O.Lift 1 (convexMeasureDef_566 η l) G') : CoreArithmeticNs3170 D η l (j + 1) G' := by
  refine ⟨hG'.convex_measure_eq_lem_1910, fun β E hE => hG'.tensor_liouville_prop_lem_2 h hG β hE, hG'.mono h hG hG' le_rfl fun _ _ => le_rfl,
    fun E hE => ?_, fun E hE => ?_, ?_⟩
  · have e : matrix_linear_le_lem_12 D η l j 1 (convexMeasureDef_566 η l) E = convexMeasureDef_670 D η l (j + 1) E := by
      refine convex_measure_eq_lem_5068 fun i hi => congrArg (D.zmod_eq_of_measurable_lem_2 · _) ?_
      have := Finset.mem_range.1 hi
      funext μ
      rw [ConvexMeasureNs344.convex_measure_lt_lem_406 (γ := convexMeasureDef_566 η l) (fun μ hμ => Set.indicator_of_notMem hμ _)]
      split_ifs <;> first | omega | rfl | simp
    exact e ▸ hG'.sum_ne_zero_of_abs_lem E hE
  · rw [hG'.mass_2 h hG hE, h.integral_eq_lem_82.1]; push_cast; ring
  · exact hG.convex_measure_prop_lem_898 h hG'.convex_measure_eq_lem_1910 (by simpa using hG'.le)
      (by simpa using (matrix_linear_le_lem_282 h hG O 1).mono h hG hG' le_rfl fun _ _ => bot_le)
      (hG'.mono h hG (convex_measure_prop_lem_18 O h hG) le_rfl fun μ _ => Set.indicator_le (fun _ _ => le_rfl) μ)

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
