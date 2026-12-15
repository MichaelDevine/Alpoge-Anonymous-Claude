module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumLeZmod
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureNs2250
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Zmod332
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumMem1540
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMem
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMeasurablePart11
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMeasurablePart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart27
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MeasurableEq68
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart55
public import Proofs.ConvexMeasure.ConvexMeasureNs878PrimeZmodLePart3
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableMeasurableAbs

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.ConvexMeasureNs1962
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 AnalyticZeroFree.Cone

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : towerBound → ZMod (p ^ n)}

variable {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {Δ : Type} {Z : towerBound → Δ} {y₀ : W.M.F} {v : OnePoint (ZMod p)}
  {L L' : towerBound → ZMod (p ^ n)}

section h_step_hyp_18146

variable {ι : Type} [Fintype ι] {U : ι → Set ℝ}

omit [Fact p.Prime] in
theorem convex_measure_eq_zero_lem_426 (hUI : ∀ i, U i ⊆ matrix_linear_eq_lem_80 p) (γ : ℕ → ι → ℝ≥0) (m : ℕ) {μ : ℝ} (hμ : μ ∉ matrix_linear_eq_lem_80 p) :
    sumDef_426 U γ m μ = 0 := by
  simp [sumDef_426, integrable_prime_eq_zero_lem (hUI _) hμ]

theorem integrable_sum_eq_of_measurable_lem (hW : IsConvexMeasureIffPred8) (h_step_hyp_16730 : ∀ i, MeasurableSet (U i)) (hUI : ∀ i, U i ⊆ matrix_linear_eq_lem_80 p) (γ : ℕ → ι → ℝ≥0)
    (m : ℕ) :
    Integrable (fun μ => (sumDef_426 U γ m μ : ℝ)) (zmodDef_38 p) ∧
      primeIntegralPrimeDef_2 p (sumDef_426 U γ m) = ∑ i, (γ m i : ℝ) * primeIntegralPrimeDef_2 p (artinGaloisDef_1432 (U i)) := by
  have he : (fun μ => (sumDef_426 U γ m μ : ℝ)) = fun μ => ∑ i, (γ m i : ℝ) * (artinGaloisDef_1432 (U i) μ : ℝ) := by
    funext μ; simp [sumDef_426]
  refine ⟨?_, ?_⟩
  · rw [he]
    exact integrable_finsetSum _ fun i _ => (integrable_eq_of_measurable_lem_26 hW (h_step_hyp_16730 i) (hUI i)).const_mul _
  · unfold primeIntegralPrimeDef_2
    rw [he, integral_finsetSum _ fun i _ => (integrable_eq_of_measurable_lem_26 hW (h_step_hyp_16730 i) (hUI i)).const_mul _]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

theorem sum_lt_lem_12 (n : ℕ) (X : ℕ → ℝ) :
    ∑ j ∈ Finset.range n, ∑ m ∈ (Finset.range n).filter (j < ·), X m = ∑ m ∈ Finset.range n, (m : ℝ) * X m := by
  rw [Finset.sum_comm' (t' := Finset.range n) (s' := fun m => Finset.range m)]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · intro j m
    simp only [Finset.mem_range, Finset.mem_filter]
    constructor
    · rintro ⟨hj, hm, hjm⟩; exact ⟨hjm, hm⟩
    · rintro ⟨hjm, hm⟩; exact ⟨by omega, hm, hjm⟩

theorem sum_mem_of_measurable_lem_8 (hW : IsConvexMeasureIffPred8) (h_step_hyp_16730 : ∀ i, MeasurableSet (U i)) (hUI : ∀ i, U i ⊆ matrix_linear_eq_lem_80 p) (γ : ℕ → ι → ℝ≥0)
    {φ : ℕ → ℝ → ℝ≥0} (hφ : ConvexMeasureNs1910 n φ) (e : ℝ≥0) {C : ℕ → ℝ → ℝ≥0}
    (hC : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, IsMeasurableCardSumEqZeroPred n U γ φ m μ + e * sumDef_426 U γ m μ = C m μ) :
    mass_2 p n C = mass_2 p n φ + ∑ m ∈ Finset.range n, ((m : ℝ) + e) * primeIntegralPrimeDef_2 p (sumDef_426 U γ m) := by
  obtain ⟨h_measurable_hyp_72, ⟨B, hB⟩, -, -⟩ := hφ
  have hj : ∀ j, primeIntegralPrimeDef_2 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (C j)) = primeIntegralPrimeDef_2 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (φ j)) +
      ∑ m ∈ (Finset.range n).filter (j < ·), primeIntegralPrimeDef_2 p (sumDef_426 U γ m) + e * primeIntegralPrimeDef_2 p (sumDef_426 U γ j) := by
    intro j
    have hf : (fun μ => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (C j) μ : ℝ)) = fun μ => ((AnalyticZeroFree.core_arithmetic_prop_lem_2 p (φ j) μ : ℝ) +
        ∑ m ∈ (Finset.range n).filter (j < ·), (sumDef_426 U γ m μ : ℝ)) + e * (sumDef_426 U γ j μ : ℝ) := by
      funext μ
      by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
      · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ]
        rw [← hC j μ hμ]
        simp [IsMeasurableCardSumEqZeroPred]
      · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ, convex_measure_eq_zero_lem_426 hUI γ _ hμ]
    have hi1 := integrable_eq_of_measurable_lem_12 (p := p) (h_measurable_hyp_72 j) (C := B) fun μ _ => hB j μ
    have norm_le_lem_352 : Integrable (fun μ => ∑ m ∈ (Finset.range n).filter (j < ·), (sumDef_426 U γ m μ : ℝ)) (zmodDef_38 p) :=
      integrable_finsetSum _ fun m _ => (integrable_sum_eq_of_measurable_lem hW h_step_hyp_16730 hUI γ m).1
    have h3 := (integrable_sum_eq_of_measurable_lem hW h_step_hyp_16730 hUI γ j).1.const_mul (e : ℝ)
    unfold primeIntegralPrimeDef_2
    rw [hf]
    calc ∫ μ, ((AnalyticZeroFree.core_arithmetic_prop_lem_2 p (φ j) μ : ℝ) + ∑ m ∈ (Finset.range n).filter (j < ·), (sumDef_426 U γ m μ : ℝ) +
            e * (sumDef_426 U γ j μ : ℝ)) ∂zmodDef_38 p
        = ∫ μ, ((AnalyticZeroFree.core_arithmetic_prop_lem_2 p (φ j) μ : ℝ) + ∑ m ∈ (Finset.range n).filter (j < ·), (sumDef_426 U γ m μ : ℝ)) ∂zmodDef_38 p +
            ∫ μ, e * (sumDef_426 U γ j μ : ℝ) ∂zmodDef_38 p := integral_add (hi1.add norm_le_lem_352) h3
      _ = _ := by
        rw [integral_add hi1 norm_le_lem_352, integral_finsetSum _ fun m _ => (integrable_sum_eq_of_measurable_lem hW h_step_hyp_16730 hUI γ m).1,
          integral_const_mul]
  unfold AnalyticZeroFree.Cone.mass_2
  simp only [hj, Finset.sum_add_distrib, sum_lt_lem_12, ← Finset.mul_sum]
  simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem convex_measure_eq_lem_942 (hUI : ∀ i, U i ⊆ matrix_linear_eq_lem_80 p) (γ : ℕ → ι → ℝ≥0)
    (m : ℕ) (c : ℝ≥0) {g : ℝ → ℝ≥0} (hg : ∀ μ ∈ matrix_linear_eq_lem_80 p, c * sumDef_426 U γ m μ = g μ) :
    primeIntegralPrimeDef_2 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p g) = c * primeIntegralPrimeDef_2 p (sumDef_426 U γ m) := by
  have hf : (fun μ => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p g μ : ℝ)) = fun μ => (c : ℝ) * (sumDef_426 U γ m μ : ℝ) := by
    funext μ
    by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
    · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ, ← hg μ hμ, NNReal.coe_mul]
    · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ, convex_measure_eq_zero_lem_426 hUI γ _ hμ]
  unfold primeIntegralPrimeDef_2
  rw [hf, integral_const_mul]

theorem sum_le_of_measurable_lem_2 (hW : IsConvexMeasureIffPred8) (h_step_hyp_16730 : ∀ i, MeasurableSet (U i)) (hUI : ∀ i, U i ⊆ matrix_linear_eq_lem_80 p) (γ : ℕ → ι → ℝ≥0)
    (m : ℕ) (c : ℝ≥0) {g : ℝ → ℝ≥0} (hg : ∀ μ ∈ matrix_linear_eq_lem_80 p, c * sumDef_426 U γ m μ = g μ) (t : ℝ≥0) {hi : ι → ℝ}
    (h_le_hyp_5316 : ∀ i, ∀ μ ∈ U i, μ ≤ hi i) :
    primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p g) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p fun μ => min t μ.toNNReal) ≤
      c * ∑ i, (γ m i : ℝ) * ((min t (hi i).toNNReal : ℝ≥0) : ℝ) * primeIntegralPrimeDef_2 p (artinGaloisDef_1432 (U i)) := by
  set w : ℝ → ℝ := fun μ => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (fun μ : ℝ => min t μ.toNNReal) μ : ℝ) with hw
  have h_lt_hyp_1256 : Measurable w :=
    measurable_coe_nnreal_real.comp ((measurable_const.min measurable_real_toNNReal).indicator measurable_eq_lem_68)
  have hwb : ∀ μ, 0 ≤ w μ ∧ w μ ≤ t := fun μ => by
    refine ⟨NNReal.coe_nonneg _, ?_⟩
    by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
    · simp only [hw, AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ, NNReal.coe_min]; exact min_le_left _ _
    · simp [hw, AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ]
  have hf : (fun μ => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p g μ : ℝ) * (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (fun μ : ℝ => min t μ.toNNReal) μ : ℝ)) =
      fun μ => (c : ℝ) * ∑ i, (γ m i : ℝ) * ((artinGaloisDef_1432 (U i) μ : ℝ) * w μ) := by
    funext μ
    by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
    · simp only [hw]
      rw [show (AnalyticZeroFree.core_arithmetic_prop_lem_2 p g μ : ℝ) = g μ by simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ], ← hg μ hμ]
      simp only [sumDef_426, NNReal.coe_mul, NNReal.coe_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    · simp [hw, AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ, integrable_prime_eq_zero_lem (hUI _) hμ]
  have hint : ∀ i, Integrable (fun μ => (artinGaloisDef_1432 (U i) μ : ℝ) * w μ) (zmodDef_38 p) := fun i =>
    integrable_prop_of_measurable_abs_lem_20 (p := p) ((measurable_coe_nnreal_real.comp (measurable_prime_le_lem_2 (h_step_hyp_16730 i))).mul h_lt_hyp_1256) (p * t) fun μ => by
      rw [abs_mul, NNReal.abs_eq, abs_of_nonneg (hwb μ).1]
      exact mul_le_mul (artin_galois_le_of_val_lem hW (hUI i) μ) (hwb μ).2 (hwb μ).1 (Nat.cast_nonneg p)
  unfold primeIntegralPrimeDef
  rw [hf, integral_const_mul, integral_finsetSum _ fun i _ => (hint i).const_mul _]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) c.2
  rw [integral_const_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (γ m i).2
  unfold primeIntegralPrimeDef_2
  rw [← integral_const_mul]
  refine integral_mono (hint i) ((integrable_eq_of_measurable_lem_26 hW (h_step_hyp_16730 i) (hUI i)).const_mul _) fun μ => ?_
  by_cases hμ : μ ∈ U i
  · have h_step_hyp_37714 := hUI i hμ
    have hμ0 : 0 ≤ μ := by linarith [h_step_hyp_37714.1]
    simp only [hw, AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem h_step_hyp_37714, artinGaloisDef_1432, Set.indicator_of_mem hμ, NNReal.coe_min,
      Real.coe_toNNReal _ hμ0]
    have h1 : min (t : ℝ) μ ≤ min (t : ℝ) ((hi i).toNNReal : ℝ) :=
      min_le_min_left _ ((h_le_hyp_5316 i μ hμ).trans (Real.le_coe_toNNReal _))
    nlinarith
  · simp [artinGaloisDef_1432, Set.indicator_of_notMem hμ]

end h_step_hyp_18146

end AnalyticZeroFree.ConvexMeasureNs1962
