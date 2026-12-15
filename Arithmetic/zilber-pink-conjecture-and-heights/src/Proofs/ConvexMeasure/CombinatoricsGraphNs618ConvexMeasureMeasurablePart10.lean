module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureDvd
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumLeZmod
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Zmod332
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMeasurablePart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMeasurablePart11
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMem
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMemPart3
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Zmod194
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMeasurablePart7
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MeasurableIntegralLePart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMeasurable

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : towerBound → ZMod (p ^ n)}

variable {A C : ℕ → ℝ → ℝ≥0} {J : Type} [Fintype J]

theorem convex_measure_prop_of_measurable_card_lem_24 (hW : IsConvexMeasureIffPred8) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : ConvexMeasureNs1910 n A)
    (hC : ConvexMeasureNs1910 n C) (hAC : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
    {δ : ℝ} (hδ : 0 < δ) (core_arithmetic_eq_lem_8390 linearRecurrenceDef_38 ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, ConvexMeasureNs1910 n (core_arithmetic_eq_lem_8390 j)) (h_step_hyp_17692 : ∀ j, ConvexMeasureNs1910 n (linearRecurrenceDef_38 j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ matrix_linear_eq_lem_80 p, (ρ j m μ : ℝ) ≤ μ)
    (h_mem_hyp_3336 : ∀ j m, ∀ μ ∈ matrix_linear_eq_lem_80 p, C m μ < A m μ → linearRecurrenceDef_38 j m μ + ρ j m μ ≤ core_arithmetic_eq_lem_8390 j m μ)
    (h_mem_hyp_3848 : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, ρ j m μ ≤ t ∧ t ≤ core_arithmetic_eq_lem_8390 j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, linearRecurrenceDef_38 j m μ ≤ core_arithmetic_eq_lem_8390 j m μ ∧ core_arithmetic_eq_lem_8390 j (m + 1) μ ≤ linearRecurrenceDef_38 j m μ) :
    ∃ η : CurveReduction p W.M, η.ConvexMeasureNs310 ∧
      (∀ s : OnePoint (AlgClosureLoc6 p), ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 E₁ E₂) (η.convex_measure_eq_lem_120 s)) ∧
      (∀ s : OnePoint (ZMod p), dist (η.convex_measure_eq_lem_120 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s)) (zmodDef_164 S n A C E₁ E₂ s) ≤
        (N'.card : ℝ)⁻¹ * √(2 * matrixMatrixDef_4 p n (A - C) (A - C)) + δ) ∧
      (∀ (a c : ℕ → ℝ → ℝ≥0), ConvexMeasureNs1910 n a → ConvexMeasureNs1910 n c → ∀ (v : OnePoint (ZMod p)) (L L' : towerBound → ZMod (p ^ n)),
        ConvexMeasureNs2250 E₁ E₂ v L L' →
        matrixMatrixDef_4 p n (a + c) C + ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m ⊓ c m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (A m - C m)) -
            δ * (√(matrixMatrixDef_4 p n a a) + √(matrixMatrixDef_4 p n c c)) ≤
          tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (primeZmodDef_20 S n a L ⊞₂ primeZmodDef_20 S n c L')) η) ∧
      (∀ u : W.M.F, ConvexMeasureNs956 u → 0 ≤ tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ u) η) ∧
      (∀ B : WittSubspaceNs122, -mass_2 p n A - mass_2 p n C - δ ≤ tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (B.mvpoly_poly_eq_lem_14 W)) η) ∧
      η.matrix_linear_le_lem_12 ≤ ∑ m ∈ Finset.range n, ∫ μ in matrix_linear_eq_lem_80 p, ((A m μ : ℝ) - C m μ) * μ ∂zmodDef_38 p ∧
      ∀ (N : Finset (OnePoint (ZMod p))), Disjoint N N' → ∀ (artinGaloisDef_1574 : OnePoint (ZMod p) → J)
        (L L' : OnePoint (ZMod p) → towerBound → ZMod (p ^ n)), (∀ v ∈ N, ConvexMeasureNs2250 E₁ E₂ v (L v) (L' v)) →
        ∑ v ∈ N, (matrixMatrixDef_4 p n (core_arithmetic_eq_lem_8390 (artinGaloisDef_1574 v) + linearRecurrenceDef_38 (artinGaloisDef_1574 v)) C +
            ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (linearRecurrenceDef_38 (artinGaloisDef_1574 v) m + ρ (artinGaloisDef_1574 v) m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (A m - C m)) -
            4 * n * (N'.card : ℝ)⁻¹ *
              ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (ρ (artinGaloisDef_1574 v) m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (A m - C m))) -
          ∑ m ∈ Finset.range n, ∫ μ in matrix_linear_eq_lem_80 p, ((A m μ : ℝ) - C m μ) * μ ∂zmodDef_38 p - N.card * δ ≤
        ConvexMeasureNs1422.PolynomialRingsLemmasNs (N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p))
          (fun v => primeZmodDef_20 S n (core_arithmetic_eq_lem_8390 (artinGaloisDef_1574 (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v))) (L (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) ⊞₂
            primeZmodDef_20 S n (linearRecurrenceDef_38 (artinGaloisDef_1574 (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v))) (L' (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v))) η := by
  classical
  obtain ⟨δ₁, hδ₁, H₁⟩ := ConvexMeasureNs794.convex_measure_prop_of_measurable_card_lem_42 S hW hN' hA hC hAC hE core_arithmetic_eq_lem_8390 linearRecurrenceDef_38 ρ haJ h_step_hyp_17692 hρ h_mem_hyp_3336 h_mem_hyp_3848 hδ
  obtain ⟨δ₂, hδ₂, H₂⟩ := ConvexMeasureNs794.convex_measure_prop_of_measurable_card_lem_14 S hW hN' hA hC hAC hE core_arithmetic_eq_lem_8390 linearRecurrenceDef_38 ρ haJ h_step_hyp_17692 hρ h_mem_hyp_3336 h_mem_hyp_3848 hδ
  obtain ⟨δ₃, h_le_hyp_10154, H₃⟩ := ConvexMeasureNs794.convex_measure_prop_of_measurable_card_lem_38 S hW hN' hA hC hAC hE core_arithmetic_eq_lem_8390 linearRecurrenceDef_38 ρ haJ h_step_hyp_17692 hρ h_mem_hyp_3336 h_mem_hyp_3848 hδ
  obtain ⟨h_step_hyp_3456, h_step_hyp_51316, H₄⟩ := ConvexMeasureNs794.convex_measure_prop_of_measurable_card_lem_6 S hW hN' hA hC hAC hE core_arithmetic_eq_lem_8390 linearRecurrenceDef_38 ρ haJ h_step_hyp_17692 hρ h_mem_hyp_3336 h_mem_hyp_3848 hδ
  have prop_fld_1140 : 0 < min (min δ₁ δ₂) (min δ₃ h_step_hyp_3456) := lt_min (lt_min hδ₁ hδ₂) (lt_min h_le_hyp_10154 h_step_hyp_51316)
  obtain ⟨ι, hι, U, hU⟩ := ConvexMeasureNs794.MeasurableAbsStruct2 (p := p) hW prop_fld_1140 (ConvexMeasureNs794.zmodDef_194 p n A C ρ) (ConvexMeasureNs794.abs_le_of_measurable_lem_6 hW hA hC ρ hρ)
  have h1 : min (min δ₁ δ₂) (min δ₃ h_step_hyp_3456) ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : min (min δ₁ δ₂) (min δ₃ h_step_hyp_3456) ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : min (min δ₁ δ₂) (min δ₃ h_step_hyp_3456) ≤ δ₃ := (min_le_right _ _).trans (min_le_left _ _)
  have h4 : min (min δ₁ δ₂) (min δ₃ h_step_hyp_3456) ≤ h_step_hyp_3456 := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨ConvexMeasureNs794.zmodDef_358 S n N' U A C E₁ E₂,
    ConvexMeasureNs794.convex_measure_prop_of_measurable_card_lem_16 S hW hN' hA hC hAC hE core_arithmetic_eq_lem_8390 linearRecurrenceDef_38 ρ haJ h_step_hyp_17692 hρ h_mem_hyp_3336 h_mem_hyp_3848 hU,
    ConvexMeasureNs794.convex_measure_prop_of_measurable_card_lem_18 S hW hN' hA hC hAC hE core_arithmetic_eq_lem_8390 linearRecurrenceDef_38 ρ haJ h_step_hyp_17692 hρ h_mem_hyp_3336 h_mem_hyp_3848 hU,
    H₁ _ prop_fld_1140 h1 ι U hU, H₂ _ prop_fld_1140 h2 ι U hU,
    ConvexMeasureNs794.convex_measure_prop_of_measurable_card_lem_26 S hW hN' hA hC hAC hE core_arithmetic_eq_lem_8390 linearRecurrenceDef_38 ρ haJ h_step_hyp_17692 hρ h_mem_hyp_3336 h_mem_hyp_3848 hU,
    H₃ _ prop_fld_1140 h3 ι U hU,
    ConvexMeasureNs794.convex_measure_prop_of_measurable_card_lem_12 S hW hN' hA hC hAC hE core_arithmetic_eq_lem_8390 linearRecurrenceDef_38 ρ haJ h_step_hyp_17692 hρ h_mem_hyp_3336 h_mem_hyp_3848 hU,
    H₄ _ prop_fld_1140 h4 ι U hU⟩

end AnalyticZeroFree.Cone
