module

public import Proofs.CoreArithmetic.BaseCoreArithmetic2856
public import Proofs.CoreArithmetic.BaseLogIff2
public import Proofs.CoreArithmetic.BaseCoreArithmetic3920
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneSqrtLe62
public import Proofs.CoreArithmetic.PolynomialRingsNs52CoreArithmetic1292
public import Proofs.ConvexMeasure.ConvexMeasureNs1482PolynomialRingsExists
public import Proofs.ConvexMeasure.ConvexMeasureNs1482LogCardZmod
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ZmodZmodPred36
public import Proofs.ConvexMeasure.ConvexMeasureNs562ZmodEq1066
public import Proofs.CombinatoricsGraph.CoreArithmeticNs3710CombinatoricsGraphLePart2
public import Proofs.CombinatoricsGraph.CoreArithmeticNs3710CombinatoricsGraphLe
public import Proofs.CoreArithmetic.CoreArithmeticNs1030CoreArithmeticEqPart2
public import Proofs.CoreArithmetic.CoreArithmeticNs3710CoreArithmeticEq

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Base

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs1482 ArtinDedekindLSeries.CoreArithmeticNs130 ArtinDedekindLSeries.Filter

def IsZmodZmodPropPred34 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    (W : ℕ) [NeZero W] (y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))) : ConvexMeasureNs1988 w (∀ α, ZMod (q α)) :=
  ConvexMeasureNs1988.smul 5 (IsZmodZmodPropPred38 (1 / 5) (fun _ => W) y)

theorem exp_le_of_measurable_lem (hH : AnalyticZeroFree.IsExpGaloisExistsPred) : ∃ h_step_hyp_17068 : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ C c : ℕ,
    ∀ (B x : ℝ) (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η ε Θ : ℝ) (m κ kl val_fld_1420 N R : ℕ) [NeZero N],
    CoreArithmeticNs1966 ce C c B x sc h η ε Θ m κ kl val_fld_1420 N R →
    ∀ (W : ℕ) [NeZero W], (W : ℝ) * sc.T ^ 10 ≤ N → (16 / ε) ^ m * sc.T ^ c ≤ W →
    ∀ (y : ConvexMeasureNs1988 w (CoreArithmeticNs2200.Box fun _ : MatrixLinearNs1586 κ m => N)) (R' D o U δ e₁ S Λ e : ℝ),
      1 ≤ R' → R' ≤ sc.T ^ (1 / 2 : ℝ) → 0 ≤ D → D ≤ h * sc.T → 0 ≤ o → 0 ≤ δ → 0 ≤ e₁ → 0 ≤ e →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → S ≤ sc.T ^ (1 / 1000 : ℝ) →
      sc.T ^ (1 / 1000 : ℝ) / 20 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      WittSubspaceNs42 y R' D o → TensorLiouvilleNs16 y S Λ e →
      ArtinGaloisMemNs2 sc (fun α : MatrixLinearNs1586 κ m => (coreArithmeticDef_780 η m α.2).convex_measure_eq_lem_2594 h η) y (3 * sc.n * Real.log sc.Y) U δ →
      (∀ ζ : ∀ α : MatrixLinearNs1586 κ m, ZmodLogZmodStruct w sc W ((IsCoreArithmeticLePred66 kl val_fld_1420 m α.2).convex_measure_eq_lem_2594 h η), (∀ α, AbsZmodStruct2 (ζ α)) →
        Le IsZmodZmodEqPred20 y (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988) e₁) →
      WittSubspaceNs42 (IsZmodZmodPropPred34 W y) (5 * R' + Θ ^ C) (5 * D + sc.T ^ c) (5 * o + sc.T ^ (-(49 / 50 : ℝ))) ∧
      TensorLiouvilleNs16 (IsZmodZmodPropPred34 W y) (sc.T ^ (1 / 1000 : ℝ)) (5 * Λ + 100) (5 * e) ∧
      ArtinGaloisMemNs2 sc (fun α : MatrixLinearNs1586 κ m => (coreArithmeticDef_2620 η m α.2).convex_measure_eq_lem_2594 h η) (IsZmodZmodPropPred34 W y) (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T)
        (5 * δ + tendstoDef sc 9) ∧
      ∀ ζ : ∀ α : MatrixLinearNs1586 κ m, ZmodLogZmodStruct w sc W ((primePrimeDef_36 m η (-(kl : ℤ)) α.2).convex_measure_eq_lem_2594 h η), (∀ α, AbsZmodStruct2 (ζ α)) →
        Le IsZmodZmodEqPred20 (IsZmodZmodPropPred34 W y) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988) (5 * e₁ + 5 * e + tendstoDef sc 9) := by
  obtain ⟨a1, linear_recurrence_eq_lem_486⟩ := CoreArithmeticNs3710.combinatorics_graph_le_lem_774 hH
  obtain ⟨a2, linear_recurrence_eq_lem_500⟩ := CoreArithmeticNs3710.combinatorics_graph_le_lem_2384 hH
  obtain ⟨a3, linear_recurrence_eq_lem_320⟩ := CoreArithmeticNs3710.core_arithmetic_le_lem_6630 hH
  obtain ⟨polynomial_rings_le_lem_1128, linear_recurrence_eq_lem_844⟩ := CoreArithmeticNs3710.core_arithmetic_eq_lem_1588 hH
  refine ⟨max (max a1 a2) (max a3 polynomial_rings_le_lem_1128), fun ce hce => ?_⟩
  obtain ⟨C1, c1, t1⟩ := linear_recurrence_eq_lem_486 ce (le_trans ((le_max_left _ _).trans (le_max_left _ _)) hce)
  obtain ⟨ArtinGaloisNs674, c2, t2⟩ := linear_recurrence_eq_lem_500 ce (le_trans ((le_max_right _ _).trans (le_max_left _ _)) hce)
  obtain ⟨MatrixLinearNs1582, matrix_linear_eq_lem_12938, matrix_linear_le_lem_2088⟩ := linear_recurrence_eq_lem_320 ce (le_trans ((le_max_left _ _).trans (le_max_right _ _)) hce)
  obtain ⟨PolynomialRingsNs1868, combinatoricsGraphDef_634, matrix_linear_lt_lem_352⟩ := linear_recurrence_eq_lem_844 ce (le_trans ((le_max_right _ _).trans (le_max_right _ _)) hce)
  refine ⟨max (max C1 ArtinGaloisNs674) (max MatrixLinearNs1582 PolynomialRingsNs1868), max (max c1 c2) (max matrix_linear_eq_lem_12938 combinatoricsGraphDef_634), ?_⟩
  intro B x w sc h η ε Θ m κ kl val_fld_1420 N R _ H W _ h_le_hyp_8788 hW y R' D o U δ e₁ S Λ e h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃
    h_step_hyp_56674 hMod h_step_hyp_52972 h_step_hyp_41426
  exact ⟨t1 _ _ ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_left _ _).trans (le_max_left _ _)) B x w sc h η ε Θ m κ kl val_fld_1420 N R H W h_le_hyp_8788 hW y R' D o U δ e₁ S Λ e h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h_step_hyp_56674 hMod h_step_hyp_52972 h_step_hyp_41426,
    t2 _ _ ((le_max_right _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _)) B x w sc h η ε Θ m κ kl val_fld_1420 N R H W h_le_hyp_8788 hW y R' D o U δ e₁ S Λ e h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h_step_hyp_56674 hMod h_step_hyp_52972 h_step_hyp_41426,
    matrix_linear_le_lem_2088 _ _ ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_left _ _).trans (le_max_right _ _)) B x w sc h η ε Θ m κ kl val_fld_1420 N R H W h_le_hyp_8788 hW y R' D o U δ e₁ S Λ e h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h_step_hyp_56674 hMod h_step_hyp_52972 h_step_hyp_41426,
    matrix_linear_lt_lem_352 _ _ ((le_max_right _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _)) B x w sc h η ε Θ m κ kl val_fld_1420 N R H W h_le_hyp_8788 hW y R' D o U δ e₁ S Λ e h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h_step_hyp_56674 hMod h_step_hyp_52972 h_step_hyp_41426⟩

end ArtinDedekindLSeries.Base
