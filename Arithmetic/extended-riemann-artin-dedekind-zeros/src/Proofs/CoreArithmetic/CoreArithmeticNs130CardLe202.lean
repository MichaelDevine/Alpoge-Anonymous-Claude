module

public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.ArtinGalois.ArtinDedekindLSeriesConvexMeasureNs30
public import Proofs.CoreArithmetic.ConvexMeasureNs1532LogStruct46
public import Proofs.ArtinGalois.ArtinDedekindLSeriesGaloisEq4
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38
public import Proofs.ConvexMeasure.MatrixLinearNs28LogExistsPred12
public import Proofs.CoreArithmetic.CoreArithmeticNs3816CardLe1080
public import Proofs.CoreArithmetic.CoreArithmeticNs3816ConvexMeasureLe

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168

open Classical

theorem card_le_lem_202 (hH : IsExpGaloisExistsPred) (hT : ArtinDedekindLSeries.MatrixLinearNs28.IsLogExistsPred12) : ∃ h_step_hyp_17068 : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ C : ℝ, 1 ≤ C ∧
    ∀ A : ℝ, ∃ c : ℕ,
    ∀ (Θ B x : ℝ) (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) [NeZero q] [NeZero q'] (CoreArithmeticNs286 : ℕ) (D R o ε U δ : ℝ),
    ConvexMeasureNs1532.LogStruct46 ce c B x sc h → LogStruct c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → IsExpNeZeroPred η m g → 0 < η → η ≤ 1 / 10000 → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q' →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) * Real.log sc.T) * (2 / 5 * h) ≤ CoreArithmeticNs286 →
    (CoreArithmeticNs286 : ℝ) ≤ 2 / 5 * h * Θ ^ C →
    0 ≤ ε → ε ≤ 1 → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R → Nonempty σ₀ → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ S : CoreArithmeticStruct474 w sc h η σ₀ g q D R o ε (3 * sc.n * Real.log sc.Y) U δ,
      (∃ ζ : ∀ α : σ₀ × Fin (r + 1), ZmodLogZmodStruct w sc q' ((IsCoreArithmeticLtPred40 r (g α.1) α.2).convex_measure_eq_lem_2594 h η),
        (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ α)) ∧
        MatrixLinearExpansionNs (coreArithmeticDef_2248 r S.st.y q' (Real.toNNReal (2 / 5 * h)) CoreArithmeticNs286) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988)
          ((C * ε + C * r ^ 2 * o + Θ ^ (-A)) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))))) ∧
      ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (fun α : σ₀ × Fin (r + 1) => (IsCoreArithmeticLtPred40 r (g α.1) α.2).convex_measure_eq_lem_2594 h η)
        (coreArithmeticDef_2248 r S.st.y q' (Real.toNNReal (2 / 5 * h)) CoreArithmeticNs286) (3 * sc.n * Real.log sc.Y) (U - C * sc.n - c * Real.log sc.T)
        (C * δ + C * r ^ 2 * o + Θ ^ (-A)) := by
  obtain ⟨h_step_hyp_27076, hN⟩ := CoreArithmeticNs3816.card_le_lem_1080 hH hT
  obtain ⟨h_step_hyp_7820, hA⟩ := CoreArithmeticNs3816.card_le_lem_390 hH hT
  refine ⟨max h_step_hyp_27076 h_step_hyp_7820, fun ce hce => ?_⟩
  obtain ⟨MatrixLinearNs826, hN⟩ := hN ce (le_of_max_le_left hce)
  obtain ⟨CA, hA⟩ := hA ce (le_of_max_le_right hce)
  refine ⟨max (max MatrixLinearNs826 CA) 1, le_max_right _ _, fun A => ?_⟩
  obtain ⟨cN, hN⟩ := hN (max (max MatrixLinearNs826 CA) 1) ((le_max_left MatrixLinearNs826 CA).trans (le_max_left _ _)) A
  obtain ⟨coreArithmeticDef_2748, hA⟩ := hA (max (max MatrixLinearNs826 CA) 1) ((le_max_right MatrixLinearNs826 CA).trans (le_max_left _ _)) A
  refine ⟨max cN coreArithmeticDef_2748, ?_⟩
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ CoreArithmeticNs286 D R o ε U δ h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628 h7 h_dvd_hyp_98 h_eq_hyp_32 h_step_hyp_48100 h_step_hyp_13094 h12 h13 h_step_hyp_27294 h_norm_lt_hyp_10 h_norm_lt_hyp_22 h_le_hyp_4630 h_step_hyp_41014 h_eq_hyp_1574 h_le_hyp_11598 h21 h_step_hyp_13280 h23 h_le_hyp_12202 S
  exact ⟨hN (max cN coreArithmeticDef_2748) (le_max_left _ _) Θ B x w sc h η m r σ₀ g q q' CoreArithmeticNs286 D R o ε U δ h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628 h7 h_dvd_hyp_98 h_eq_hyp_32 h_step_hyp_48100 h_step_hyp_13094 h12 h13 h_step_hyp_27294 h_norm_lt_hyp_10 h_norm_lt_hyp_22 h_le_hyp_4630 h_step_hyp_41014 h_eq_hyp_1574 h_le_hyp_11598 h21 h_step_hyp_13280 h23 h_le_hyp_12202 S,
    hA (max cN coreArithmeticDef_2748) (le_max_right _ _) Θ B x w sc h η m r σ₀ g q q' CoreArithmeticNs286 D R o ε U δ h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628 h7 h_dvd_hyp_98 h_eq_hyp_32 h_step_hyp_48100 h_step_hyp_13094 h12 h13 h_step_hyp_27294 h_norm_lt_hyp_10 h_norm_lt_hyp_22 h_le_hyp_4630 h_step_hyp_41014 h_eq_hyp_1574 h_le_hyp_11598 h21 h_step_hyp_13280 h23 h_le_hyp_12202 S⟩

end ArtinDedekindLSeries.CoreArithmeticNs130
