module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart17
import Proofs.ConvexMeasure.ConvexMeasureNs344ConvexMeasureLt

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ} {D : ConvexMeasureNs90 W} {η l : ℝ} {G : ConvexMeasureNs1340 W j} [W.IsDense]

theorem ConvexMeasureNs1798.convex_measure_eq_lem_3408 (O : ConvexMeasureNs1798 D η l G) (h : ConvexMeasureNs1122 p η l) (hG : CoreArithmeticNs3170 D η l j G) {q : ConvexMeasureNs1340 W (j + 1)}
    (hq : O.Lift (PolynomialRingsNs1156 η l) (IsSuppAbsLePred η l) q) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    O.Lift l.toNNReal ((fun _ => l.toNNReal) ⊓ ρ • IsSuppAbsLePred η l) (exp_le_of_measurable_lem W l.toNNReal fun E => ρ • q E) := by
  have hl : 0 < l := by linarith [h.sqrtNormIntegralDef]
  have le : l ≤ polynomial_rings_prop_lem_12 η l := by rw [polynomial_rings_prop_lem_12]; nlinarith [h.val_fld_3528]
  refine ConvexMeasureNs344.convex_measure_eq_lem_2144 h hG (hq.smul h hG ρ) (Real.toNNReal_pos.2 hl).ne'
    ((Real.toNNReal_le_toNNReal le).trans (le_mul_of_one_le_left' hρ)) (fun μ => mul_le_mul_right ?_ ρ) fun μ hμ => ?_
  · exact (Real.le_toNNReal_iff_coe_le (hl.le.trans le)).2 (by nlinarith [(h.convex_measure_le_lem_36 μ).1, h.val_fld_1200])
  · rw [Pi.smul_apply, nonpos_iff_eq_zero.1 (not_lt.1 fun e => hμ ((h.convex_measure_le_lem_36 μ).2.1 e)), smul_eq_mul, mul_zero]
theorem ConvexMeasureNs1798.convex_measure_le_lem_590 (O : ConvexMeasureNs1798 D η l G) (h : ConvexMeasureNs1122 p η l) (hG : CoreArithmeticNs3170 D η l j G) {q : ConvexMeasureNs1340 W (j + 1)}
    (hq : O.Lift (PolynomialRingsNs1156 η l) (IsSuppAbsLePred η l) q) : ∃ G', O.Lift 1 (convexMeasureDef_566 η l) G' ∧ ∀ ρ : ℝ≥0, 1 ≤ ρ → ∀ L, MatrixLinearNs1134 L →
      dist (exp_le_of_measurable_lem W l.toNNReal (fun E => ρ • q E) L) (l.toNNReal • G' L) ^ 2 ≤ l ^ 2 / ρ := by
  have hl : l.toNNReal ≠ 0 := (Real.toNNReal_pos.2 (by linarith [h.sqrtNormIntegralDef])).ne'
  have one_le : ∀ n : ℕ, (1 : ℝ≥0) ≤ n + 1 := fun n => le_add_self
  obtain ⟨q', hq'⟩ := ConvexMeasureNs1798.convex_measure_exists_of_tendsto_integral_lem h hG (fun n => O.convex_measure_eq_lem_3408 h hG hq (one_le n)) ((convex_measure_eq_lem_6614 η l).smul l.toNNReal)
    (squeeze_zero (fun n => integral_nonneg fun μ => sq_nonneg _) (fun n => ConvexMeasureNs344.integral_le_lem_72 h (one_le n))
      (by simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (l ^ 2)))
  have lift := hq'.smul h hG l.toNNReal⁻¹
  rw [inv_mul_cancel₀ hl, inv_smul_smul₀ hl] at lift
  refine ⟨_, lift, fun ρ hρ L hL => ?_⟩
  rw [smul_smul, mul_inv_cancel₀ hl, one_smul, ConvexMeasureNs344.integral_eq_lem_60 h hG (O.convex_measure_eq_lem_3408 h hG hq hρ) hq' hL]
  exact ConvexMeasureNs344.integral_le_lem_72 h hρ
theorem ConvexMeasureNs1798.Lift.IsMatrixLinearPropPred {O : ConvexMeasureNs1798 D η l G} (h : ConvexMeasureNs1122 p η l) (hG : CoreArithmeticNs3170 D η l j G) {G' : ConvexMeasureNs1340 W (j + 1)}
    (hG' : O.Lift 1 (convexMeasureDef_566 η l) G') : CoreArithmeticNs3170 D η l (j + 1) G' := by
  refine ⟨hG'.convex_measure_eq_lem_1910, fun β E hE => hG'.tensor_liouville_prop_lem_2 h hG β hE, hG'.mono h hG hG' le_rfl fun _ _ => le_rfl, fun E hE => ?_,
    fun E hE => ?_, hG.convex_measure_prop_lem_898 h hG'.convex_measure_eq_lem_1910 (by simpa using hG'.le)
      ((O.convex_measure_prop_lem_1486 h hG).mono h hG hG' le_rfl fun _ _ => zero_le)
      (hG'.mono h hG (O.convex_measure_prop_lem_18 h hG) le_rfl fun μ _ => Set.indicator_le_self' (fun _ _ => zero_le_one) μ)⟩
  · convert hG'.sum_ne_zero_of_abs_lem E hE using 1
    refine ConvexMeasureNs344.convex_measure_eq_lem_5068 fun i hi => congrArg (D.zmod_eq_of_measurable_lem_2 · _) (funext fun μ => ?_)
    rw [ConvexMeasureNs344.convex_measure_lt_lem_406 (γ := convexMeasureDef_566 η l) fun μ hμ => Set.indicator_of_notMem hμ _, one_mul]
    split_ifs with h₁ h₂
    exacts [rfl, rfl, absurd (Finset.mem_range.1 hi) (by omega)]
  · rw [hG'.mass_2 h hG hE, h.integral_eq_lem_82.1]
    push_cast
    ring

end PlacedTensorLiouville.MatrixLinearNs370
