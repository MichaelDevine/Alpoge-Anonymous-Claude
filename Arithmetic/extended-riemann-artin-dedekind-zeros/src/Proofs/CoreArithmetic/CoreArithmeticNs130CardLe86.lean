module

public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.ArtinGalois.ArtinDedekindLSeriesConvexMeasureNs30
public import Proofs.CoreArithmetic.ConvexMeasureNs1532LogStruct46
public import Proofs.ArtinGalois.ArtinDedekindLSeriesGaloisEq4
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs678CombinatoricsGraph672
public import Proofs.CoreArithmetic.CombinatoricsGraphNs678CoreArithmeticEq
public import Proofs.CoreArithmetic.CombinatoricsGraphNs678CombinatoricsGraphEq
public import Proofs.CoreArithmetic.CoreArithmeticNs1030ConvexMeasureEqPart2
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs678ConvexMeasureEq
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs678CombinatoricsGraph1336
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168

open Classical

theorem card_le_lem_86 (hH : IsExpGaloisExistsPred) : ∃ (h_step_hyp_17068 : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ c : ℕ,
    ∀ (Θ B x : ℝ) (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η : ℝ) (σ : Type) [Fintype σ] [DecidableEq σ]
      (q q₁ q₁' q₂ q₃ : ℕ) [NeZero q] [NeZero q₁] [NeZero q₁'] [NeZero q₂] [NeZero q₃] (a b : σ → AbelianHeightsNs136)
      (m r : ℕ) (k₀ : ℤ) (D R o ν e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em : ℝ),
    ConvexMeasureNs1532.LogStruct46 ce c B x sc h → LogStruct c Θ sc h η (Fintype.card σ) → (m : ℝ) ≤ sc.n → (r : ℝ) ≤ sc.n →
    (∀ α, (a α).ConvexMeasureSitesNs2 m 0 (logDef_38 η)) → (∀ α, (b α).ConvexMeasureSitesNs2 r k₀ ⌈Real.log 2 / η⌉) → k₀ ≤ 0 →
    Real.exp (-(k₀ * η)) ≤ Θ → (q₁ : ℝ) * sc.T ^ 10 ≤ q → (q₂ : ℝ) * sc.T ^ 10 ≤ q →
    (q₁' : ℝ) * sc.T ^ 10 ≤ q₁ → (q₁' : ℝ) * sc.T ^ 10 ≤ q₂ → (q₃ : ℝ) * sc.T ^ 10 ≤ q₁' → sc.Y ^ sc.n * (h * sc.T) ^ c ≤ q₃ →
    Real.log q ≤ Θ → 1 ≤ R → R ≤ Θ → Nonempty σ → 0 ≤ D → D ≤ h * sc.T → CoreArithmeticNs3798 = sc.T ^ (1 / 1000 : ℝ) → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 → 0 ≤ δ₁ → 0 ≤ em → 0 ≤ h_step_hyp_51048 → 0 ≤ e → e ≤ 1 → h_step_hyp_51048 ≤ sc.T ^ (1 / 100 : ℝ) →
    CoreArithmeticStruct356 w sc h η σ q q₁ a b (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em →
    Nonempty (CoreArithmeticStruct398 w sc h η σ q q₂ q₃ a b (1 / 2) (1 / 2) (D + sc.T ^ c) (R + Θ ^ C)
      (o + sc.T ^ (-(9 / 10 : ℝ))) (C * Real.sqrt ((m + 1) * Fintype.card σ)) (e + ConvexMeasureNs1482.tendstoDef sc 9) (3 * sc.n * Real.log sc.Y) (U - c * Real.log sc.T) (δ + ConvexMeasureNs1482.tendstoDef sc 9)
      (C * δ₁ + C * em + ConvexMeasureNs1482.tendstoDef sc 9) CoreArithmeticNs3798 (h_step_hyp_51048 + 20) em) := by
  obtain ⟨h_step_hyp_53090, C₁, h₁⟩ := CombinatoricsGraphNs678.combinatorics_graph_prop_lem_672 hH
  obtain ⟨h_step_hyp_60790, C₂, h₂⟩ := CombinatoricsGraphNs678.core_arithmetic_eq_lem_19824 hH
  obtain ⟨h_step_hyp_46334, h₃⟩ := CombinatoricsGraphNs678.combinatorics_graph_eq_lem_778 hH
  obtain ⟨h_step_hyp_42884, h₄⟩ := CombinatoricsGraphNs678.core_arithmetic_eq_lem_11916 hH
  obtain ⟨h_step_hyp_4566, C₅, h₅⟩ := CombinatoricsGraphNs678.core_arithmetic_eq_lem_10226 hH
  obtain ⟨h_step_hyp_13800, h₆⟩ := CombinatoricsGraphNs678.combinatorics_graph_prop_lem_1336 hH
  refine ⟨h_step_hyp_53090 + h_step_hyp_60790 + h_step_hyp_46334 + h_step_hyp_42884 + h_step_hyp_4566 + h_step_hyp_13800, max (max C₁ C₅) (max C₂ 1), (le_max_right C₂ 1).trans (le_max_right _ _), fun ce hce => ?_⟩
  obtain ⟨c₁, k₁⟩ := h₁ ce (by omega)
  obtain ⟨c₂, k₂⟩ := h₂ ce (by omega)
  obtain ⟨c₃, k₃⟩ := h₃ ce (by omega)
  obtain ⟨c₄, k₄⟩ := h₄ ce (by omega)
  obtain ⟨h_step_hyp_20200, h_le_hyp_6352⟩ := h₅ ce (by omega)
  obtain ⟨c₆, h_step_hyp_1334⟩ := h₆ ce (by omega)
  refine ⟨c₁ + c₂ + c₃ + c₄ + h_step_hyp_20200 + c₆, ?_⟩
  intro Θ B x w sc h η σ _ _ q q₁ q₁' q₂ q₃ _ _ _ _ _ a b m r k₀ D R o ν e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em
    x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916 core_arithmetic_le_lem_306 core_arithmetic_le_lem_2382 core_arithmetic_le_lem_2118 core_arithmetic_le_lem_1870 core_arithmetic_le_lem_5120 core_arithmetic_le_lem_310 core_arithmetic_le_lem_4272 core_arithmetic_le_lem_728 core_arithmetic_le_lem_3762 core_arithmetic_le_lem_4026 core_arithmetic_le_lem_2336 core_arithmetic_le_lem_2308 core_arithmetic_le_lem_4278 core_arithmetic_le_lem_4502 core_arithmetic_le_lem_3508 core_arithmetic_le_lem_5934 core_arithmetic_le_lem_1500 core_arithmetic_le_lem_2868 core_arithmetic_le_lem_4816 core_arithmetic_le_lem_3286 core_arithmetic_le_lem_2686 core_arithmetic_le_lem_648 core_arithmetic_le_lem_2076 core_arithmetic_le_lem_638 core_arithmetic_le_lem_6374 h_step_hyp_1616 h_step_hyp_12690 h_le_hyp_3156 h_step_hyp_54920 Y
  have H : CombinatoricsGraphNs678.MatrixLinearNs104 ce (c₁ + c₂ + c₃ + c₄ + h_step_hyp_20200 + c₆) Θ B x sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o e U δ δ₁
      CoreArithmeticNs3798 h_step_hyp_51048 em :=
    ⟨x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916, core_arithmetic_le_lem_306, core_arithmetic_le_lem_2382, core_arithmetic_le_lem_2118, core_arithmetic_le_lem_1870, core_arithmetic_le_lem_5120, core_arithmetic_le_lem_310, core_arithmetic_le_lem_4272, core_arithmetic_le_lem_728, core_arithmetic_le_lem_3762, core_arithmetic_le_lem_4026, core_arithmetic_le_lem_2336, core_arithmetic_le_lem_2308, core_arithmetic_le_lem_4278, core_arithmetic_le_lem_4502, core_arithmetic_le_lem_3508, core_arithmetic_le_lem_5934, core_arithmetic_le_lem_1500, core_arithmetic_le_lem_2868, core_arithmetic_le_lem_4816, core_arithmetic_le_lem_3286, core_arithmetic_le_lem_2686, core_arithmetic_le_lem_648, core_arithmetic_le_lem_2076, core_arithmetic_le_lem_638, core_arithmetic_le_lem_6374, h_step_hyp_1616, h_step_hyp_12690, h_le_hyp_3156, h_step_hyp_54920⟩
  have hΘ : (1 : ℝ) ≤ Θ := le_trans (by norm_num) core_arithmetic_le_lem_5742.ge
  obtain ⟨h_step_hyp_55514, h_step_hyp_50368, h_step_hyp_7920, h_step_hyp_28466, h_step_hyp_47996⟩ := k₃ _ (by omega) Θ B x w sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o ν e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em H Y
  exact ⟨{
    y := ConvexMeasureNs1482.IsZmodZmodPropPred24 (1 / 2) (fun _ : σ => q₂) Y.y
    rat := PolynomialRingsNs52.witt_subspace_prop_lem_1006 (k₁ _ (by omega) Θ B x w sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o ν e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em H Y)
      (by have := Real.rpow_le_rpow_of_exponent_le hΘ ((le_max_left C₁ C₅).trans (le_max_left _ (max C₂ 1))); linarith) le_rfl le_rfl
    abs_le_lem_2132 := (k₂ _ (by omega) Θ B x w sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o ν e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em H Y).trans
      (mul_le_mul_of_nonneg_right ((le_max_left C₂ 1).trans (le_max_right _ _)) (Real.sqrt_nonneg _))
    sum_ne_zero_of_abs_lem := ⟨h_step_hyp_55514, h_step_hyp_50368, h_step_hyp_7920, h_step_hyp_28466, h_step_hyp_47996⟩
    abv := k₄ _ (by omega) Θ B x w sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o ν e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em H Y
    upper := fun ζ hζ => PolynomialRingsNs52.polynomial_rings_prop_lem_1776 (h_le_hyp_6352 _ (by omega) Θ B x w sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o ν e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em H Y ζ hζ) (by
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      have h₁' := mul_le_mul_of_nonneg_right ((le_max_right C₁ C₅).trans (le_max_left _ (max C₂ 1))) core_arithmetic_le_lem_638
      have h₂' := mul_le_mul_of_nonneg_right ((le_max_right C₁ C₅).trans (le_max_left _ (max C₂ 1))) core_arithmetic_le_lem_6374
      linarith)
    mod := h_step_hyp_1334 _ (by omega) Θ B x w sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o ν e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em H Y }⟩

end ArtinDedekindLSeries.CoreArithmeticNs130
