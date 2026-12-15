module

public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.ArtinGalois.ArtinDedekindLSeriesConvexMeasureNs30
public import Proofs.CoreArithmetic.ConvexMeasureNs1532LogStruct46
public import Proofs.ArtinGalois.ArtinDedekindLSeriesGaloisEq4
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38
public import Proofs.CoreArithmetic.CoreArithmeticNs2038MatrixLinearNs104
public import Proofs.CoreArithmetic.CoreArithmeticNs2038AbsLe340
public import Proofs.CombinatoricsGraph.CoreArithmeticNs2038CombinatoricsGraph672
public import Proofs.CoreArithmetic.CoreArithmeticNs2038CoreArithmeticExp
public import Proofs.CombinatoricsGraph.CoreArithmeticNs2038CombinatoricsGraph1522
public import Proofs.CoreArithmetic.CoreArithmeticNs1030ConvexMeasureEq
public import Proofs.CoreArithmetic.CoreArithmeticNs2038CoreArithmeticEq
public import Proofs.CombinatoricsGraph.CoreArithmeticNs2038CombinatoricsGraph1336
public import Proofs.ConvexMeasure.CoreArithmeticNs2200Mono
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168

open Classical

theorem card_le_lem_742 (hH : IsExpGaloisExistsPred) : ∃ (h_step_hyp_17068 : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ c : ℕ,
    ∀ (Θ B x : ℝ) (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q₁ : ℕ) [NeZero q] [NeZero q₁] (k₀ : ℤ) (D R o ν e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em : ℝ),
    ConvexMeasureNs1532.LogStruct46 ce c B x sc h → LogStruct c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 0 < β → β ≤ 1 / 500 →
    0 < η → η ≤ 1 / 10000 → 1 ≤ r → IsExpNeZeroPred η m g → (∀ α k, IsExpLtPred6 η β k → r ≤ g α k) → k₀ ≤ 0 → (m : ℝ) ≤ sc.n →
    Real.exp (-(k₀ * η)) ≤ Θ → (q₁ : ℝ) * sc.T ^ 10 ≤ q → sc.Y ^ sc.n * (h * sc.T) ^ c ≤ q₁ → Real.log q ≤ Θ →
    1 ≤ R → R ≤ Θ → Nonempty σ₀ → (r : ℝ) ≤ sc.n → CoreArithmeticNs3798 = sc.T ^ (1 / 1000 : ℝ) → 0 ≤ D → D ≤ h * sc.T → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 → 0 ≤ δ₁ → 0 ≤ em → 0 ≤ h_step_hyp_51048 → 0 ≤ e → e ≤ 1 → h_step_hyp_51048 ≤ sc.T ^ (1 / 100 : ℝ) →
    CoreArithmeticStruct356 w sc h η (σ₀ × Fin (r + 1)) q q₁ (fun α => coreArithmeticDef_1882 (IsCoreArithmeticLtPred40 r (g α.1) α.2) (1 / 2))
      (fun α => IsLogLePred52 r η k₀ α.2) 0 (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em →
    ∃ S : CoreArithmeticNs3078 w sc h η β r σ₀ q q₁ (fun α => IsCoreArithmeticLtPred46 r (g α.1) α.2) k₀ (10 * (D + sc.T ^ c))
        (10 * R + Θ ^ C) (10 * o + sc.T ^ (-(9 / 10 : ℝ))) (C * Real.sqrt ((r + 1) * Fintype.card (σ₀ × Fin (r + 1)))) (3 * sc.n * Real.log sc.Y) (U - C * r - c * Real.log sc.T)
        (10 * δ + ConvexMeasureNs1482.tendstoDef sc 9) (C * δ₁ + C * em + ConvexMeasureNs1482.tendstoDef sc 9) CoreArithmeticNs3798 (10 * h_step_hyp_51048 + 300) (10 * em),
      ∃ ζ : ∀ α : σ₀ × Fin (r + 1), ZmodLogZmodStruct w sc q ((IsCoreArithmeticLtPred46 r (g α.1) α.2).convex_measure_eq_lem_2594 h η),
        (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ α)) ∧
        MatrixLinearExpansionNs S.y (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988)
          ((10 * e + ConvexMeasureNs1482.tendstoDef sc 9) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) := by
  obtain ⟨h_step_hyp_53090, C₁, h₁⟩ := CoreArithmeticNs2038.combinatorics_graph_prop_lem_672 hH
  obtain ⟨h_step_hyp_60790, C₂, h₂⟩ := CoreArithmeticNs2038.core_arithmetic_eq_lem_19824 hH
  obtain ⟨h_step_hyp_46334, h₃⟩ := CoreArithmeticNs2038.combinatorics_graph_eq_lem_778 hH
  obtain ⟨h_step_hyp_42884, C₄, h₄⟩ := CoreArithmeticNs2038.core_arithmetic_eq_lem_11916 hH
  obtain ⟨h_step_hyp_4566, C₅, h₅⟩ := CoreArithmeticNs2038.core_arithmetic_eq_lem_10226 hH
  obtain ⟨h_step_hyp_13800, h₆⟩ := CoreArithmeticNs2038.combinatorics_graph_prop_lem_1336 hH
  refine ⟨h_step_hyp_53090 + h_step_hyp_60790 + h_step_hyp_46334 + h_step_hyp_42884 + h_step_hyp_4566 + h_step_hyp_13800, max (max C₁ C₂) (max (max C₄ C₅) 1), le_trans (le_max_right _ _) (le_max_right _ _), fun ce hce => ?_⟩
  obtain ⟨c₁, k₁⟩ := h₁ ce (by omega)
  obtain ⟨c₂, k₂⟩ := h₂ ce (by omega)
  obtain ⟨c₃, k₃⟩ := h₃ ce (by omega)
  obtain ⟨c₄, k₄⟩ := h₄ ce (by omega)
  obtain ⟨h_step_hyp_20200, h_le_hyp_6352⟩ := h₅ ce (by omega)
  obtain ⟨c₆, h_step_hyp_1334⟩ := h₆ ce (by omega)
  refine ⟨c₁ + c₂ + c₃ + c₄ + h_step_hyp_20200 + c₆, ?_⟩
  intro Θ B x w sc h η β m r σ₀ _ _ g q q₁ _ _ k₀ D R o ν e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em hS hSt hβ hβ' hη val_fld_128 hr h_lin_indep_not_hyp h_le_hyp_860 hk
    hm matrix_linear_eq_lem_5150 hq₁ h_step_hyp_39588 hlq hR₁ hR coeff_ne_zero_of_val_lem hrn h_step_hyp_57186 h_eq_hyp_3386 hD h_step_hyp_55278 ho hδ hU₁ hU₂ hδ₁ hem h_le_hyp_13046 he₀ he₁ hΛ Y
  have H : CoreArithmeticNs2038.MatrixLinearNs104 ce (c₁ + c₂ + c₃ + c₄ + h_step_hyp_20200 + c₆) Θ B x sc h η β m r σ₀ g q q₁ k₀ D R o e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em :=
    ⟨hS, hSt, hβ, hβ', hη, val_fld_128, hr, h_lin_indep_not_hyp, h_le_hyp_860, hk, hm, matrix_linear_eq_lem_5150, hq₁, h_step_hyp_39588, hlq, hR₁, hR, coeff_ne_zero_of_val_lem, hrn, h_step_hyp_57186, h_eq_hyp_3386, hD, h_step_hyp_55278,
      ho, hδ, hU₁, hU₂, hδ₁, hem, h_le_hyp_13046, he₀, he₁, hΛ⟩
  have hΘ : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hSt.ge
  have hC₁ : C₁ ≤ max (max C₁ C₂) (max (max C₄ C₅) 1) := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC₂ : C₂ ≤ max (max C₁ C₂) (max (max C₄ C₅) 1) := le_trans (le_max_right _ _) (le_max_left _ _)
  have h_le_hyp_8496 : C₄ ≤ max (max C₁ C₂) (max (max C₄ C₅) 1) :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have h_le_hyp_6276 : C₅ ≤ max (max C₁ C₂) (max (max C₄ C₅) 1) :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  obtain ⟨ζ, hζ, h_step_hyp_47996⟩ := k₃ _ (by omega) Θ B x w sc h η β m r σ₀ g q q₁ k₀ D R o ν e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em H Y
  refine ⟨{
    prop_fld_1368 := fun α j k => CoreArithmeticNs2038.core_arithmetic_le_lem_4706 r hr (g α.1) α.2 j k
    prop_fld_376 := fun α j k => CoreArithmeticNs2038.core_arithmetic_le_of_exp_lem_34 r hη k₀ (g α.1) (fun k hk => h_lin_indep_not_hyp.2 α.1 k hk) α.2 j k
    prop_fld_1660 := fun α j k hk => CoreArithmeticNs2038.core_arithmetic_eq_zero_of_exp_lem_2 r (g α.1) (fun k hk => h_lin_indep_not_hyp.2 α.1 k hk) α.2 j k hk
    prop_fld_1416 := fun α j k hk => CoreArithmeticNs2038.core_arithmetic_eq_lem_24552 r hr (g α.1) α.2 j k (h_le_hyp_860 α.1 k hk)
    y := CoreArithmeticNs2038.coreArithmeticDef_994 q₁ Y.y
    rat := PolynomialRingsNs52.witt_subspace_prop_lem_1006 (k₁ _ (by omega) Θ B x w sc h η β m r σ₀ g q q₁ k₀ D R o ν e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em H Y)
      (by have := Real.rpow_le_rpow_of_exponent_le hΘ hC₁; linarith) le_rfl le_rfl
    abs_le_lem_2132 := le_trans (k₂ _ (by omega) Θ B x w sc h η β m r σ₀ g q q₁ k₀ D R o ν e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em H Y)
      (mul_le_mul_of_nonneg_right hC₂ (Real.sqrt_nonneg _))
    abv := ArtinDedekindLSeries.CoreArithmeticNs2200.convex_measure_prop_lem_32 (by
        have := mul_le_mul_of_nonneg_right h_le_hyp_8496 (Nat.cast_nonneg (α := ℝ) r)
        linarith) le_rfl
      (k₄ _ (by omega) Θ B x w sc h η β m r σ₀ g q q₁ k₀ D R o ν e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em H Y)
    upper := fun ζ₁ hζ₁ => PolynomialRingsNs52.polynomial_rings_prop_lem_1776
      (h_le_hyp_6352 _ (by omega) Θ B x w sc h η β m r σ₀ g q q₁ k₀ D R o ν e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em H Y ζ₁ hζ₁) (by
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        have h₁' := mul_le_mul_of_nonneg_right h_le_hyp_6276 hδ₁
        have h₂' := mul_le_mul_of_nonneg_right h_le_hyp_6276 hem
        linarith)
    mod := h_step_hyp_1334 _ (by omega) Θ B x w sc h η β m r σ₀ g q q₁ k₀ D R o ν e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em H Y
    val_fld_4388 := hq₁ }, ζ, hζ, h_step_hyp_47996⟩

end ArtinDedekindLSeries.CoreArithmeticNs130
