module

public import Proofs.ConvexMeasure.ConvexMeasureNs398ConvexMeasure648
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326
public import Proofs.ConvexMeasure.ConvexMeasureNs1488AbsVariant4
public import Proofs.ConvexMeasure.ConvexMeasureNs576LogExpLe

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs398.CoreArithmeticNs1632

open AnalyticZeroFree PlacedTensorLiouville ArtinDedekindLSeries.CutOutInWeight

theorem card_le_lem_272 : ∃ c : ℕ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_step_hyp_43606 US zc : ℝ},
    CombinatoricsGraphNs h η β r k₀ → ConvexMeasureNs326 c Θ w sc h η β r Φ k₀ z lo U h_step_hyp_43606 US zc 0 0 0 0 0 →
    ∀ P ∈ sc.ω.S,
      2 ≤ h * Real.exp (k₀ * η) ∧ 3 * convexMeasureDef_756 h ≤ ((P : ℕ) : ℝ) * (h * Real.exp (k₀ * η)) ∧
        (∀ μ ∈ IsExpAbsLePred6 h η k₀, μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 (P : ℕ)) ∧ convexMeasureDef_68 β r < (P : ℕ) ∧
        (((((3 : ℕ) : ℝ≥0) * convexMeasureDef_648 h β r)⁻¹ : ℝ≥0) : ℝ) * (2 * √(ConvexMeasureNs1488.core_arithmetic_le_lem_5138 (P : ℕ) (convexMeasureDef_68 β r) sc.n)) ≤
          ConvexMeasureNs1482.tendstoDef sc 1 := by
  obtain ⟨c, hc⟩ := ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs576.log_exp_le_lem_18
  refine ⟨c, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_hyp_43606 US zc hN hR P hP
  obtain ⟨hr, ha, h2, h_step_hyp_47430, IsTensorLiouvillePropPred10, -, h_sum_hyp_8⟩ := hc hN hR P hP
  have hh : 0 < h := hN.h_pos
  have h_lt_hyp_200 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) := Nat.cast_nonneg _
  have h_le_hyp_12874 : 0 < convexMeasureDef_276 β r := by
    have := hN.prop_fld_2116
    unfold convexMeasureDef_276
    omega
  have hρ : (0 : ℝ) < (convexMeasureDef_276 β r : ℝ) := by exact_mod_cast h_le_hyp_12874
  have h_step_hyp_27878 : 0 < convexMeasureDef_756 h := by
    unfold convexMeasureDef_756
    positivity
  refine ⟨h2, ?_, ?_, hr, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left h2 h_lt_hyp_200]
  · intro μ hμ
    exact h_step_hyp_47430 μ hμ.1 (by linarith [hμ.2, mul_le_mul_of_nonneg_left IsTensorLiouvillePropPred10 hh.le])
  · have ht : ((convexMeasureDef_648 h β r : ℝ≥0) : ℝ) = convexMeasureDef_756 h * convexMeasureDef_276 β r := by
      unfold convexMeasureDef_648
      exact Real.coe_toNNReal _ (by positivity)
    have hcoe : (((((3 : ℕ) : ℝ≥0) * convexMeasureDef_648 h β r)⁻¹ : ℝ≥0) : ℝ) = (3 * (convexMeasureDef_756 h * convexMeasureDef_276 β r))⁻¹ := by
      rw [NNReal.coe_inv, NNReal.coe_mul, ht]
      push_cast
      ring
    rw [hcoe]
    have hs : 0 ≤ √(ConvexMeasureNs1488.core_arithmetic_le_lem_5138 (P : ℕ) (convexMeasureDef_68 β r) sc.n) := Real.sqrt_nonneg _
    have hcard : (0 : ℝ) ≤ (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) := Nat.cast_nonneg _
    have hpos : 0 < 3 * (convexMeasureDef_756 h * convexMeasureDef_276 β r) := by positivity
    rw [inv_mul_le_iff₀ hpos]
    nlinarith [mul_nonneg hcard hs]

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs398.CoreArithmeticNs1632
