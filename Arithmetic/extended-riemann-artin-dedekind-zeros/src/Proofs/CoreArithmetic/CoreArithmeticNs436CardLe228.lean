module

public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.CoreArithmetic.CoreArithmeticNs436Card42
public import Proofs.ArtinGalois.ArtinDedekindLSeriesConvexMeasureNs30
public import Proofs.CoreArithmetic.ConvexMeasureNs1532LogStruct46
public import Proofs.ArtinGalois.ArtinDedekindLSeriesGaloisEq4
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs436

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168 ArtinDedekindLSeries.CoreArithmeticNs130

open Classical

theorem card_le_lem_228 (hH : IsExpGaloisExistsPred) : ∃ (h_step_hyp_17068 : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ c : ℕ,
    ∀ (Θ B x : ℝ) (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η : ℝ) (n m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (N' eq eq₂ : ℕ) (q₃ : ℕ) [NeZero q₃] (k₀ : ℤ) (a b : σ₀ × Fin (r + 1) → AbelianHeightsNs136)
      (D R o ν e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em : ℝ),
    ConvexMeasureNs1532.LogStruct46 ce c B x sc h → sc.n = n → LogStruct c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) →
    Θ ^ 25 ≤ N' → (N' : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → N' * D ≤ h * sc.T / 2 → (m : ℝ) ≤ n → 0 < η → η ≤ 1 / 10000 →
    (∀ α, (a α).ConvexMeasureSitesNs2 m 0 (logDef_38 η)) → (∀ α, (b α).ConvexMeasureSitesNs2 r k₀ ⌈Real.log 2 / η⌉) → k₀ ≤ 0 →
    c * Real.log (h * sc.T) ≤ n → sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ eq₂ → η ≤ (eq * Real.log 2) ^ (-3 : ℝ) →
    Real.exp (-(k₀ * η)) ≤ Θ → ((2 : ℝ) ^ eq₂) * sc.T ^ 10 ≤ 2 ^ eq → (q₃ : ℝ) * sc.T ^ 10 ≤ 2 ^ eq₂ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q₃ → eq * Real.log 2 ≤ Θ → 1 ≤ R → R ≤ Θ → Nonempty σ₀ → (r : ℝ) ≤ sc.n → CoreArithmeticNs3798 = sc.T ^ (1 / 1000 : ℝ) → 0 ≤ D → D ≤ h * sc.T →
    0 ≤ e → e ≤ 1 / 2 → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 → 0 ≤ δ₁ → 0 ≤ em → 0 ≤ h_step_hyp_51048 → h_step_hyp_51048 ≤ sc.T ^ (1 / 100 : ℝ) →
    CoreArithmeticStruct398 w sc h η (σ₀ × Fin (r + 1)) (2 ^ eq) (2 ^ eq₂) q₃ a b (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048
      em →
    Nonempty (CoreArithmeticStruct356 w sc h η ((σ₀ × Fin (r + 1)) × Fin N') (2 ^ eq₂) q₃ (fun α => coreArithmeticDef_1882 (a α.1) (1 / 2))
      (fun α => b α.1) 0 (1 / 2)
      (N' * (D - h * (∑ α, AbelianHeightsNs136.wt (coreArithmeticDef_464 (a α) (1 / 2)) η m 0 (logDef_38 η)) * (eq * Real.log 2)) +
        C * h * Fintype.card (σ₀ × Fin (r + 1)) * N' * (n ^ 2 + e * n * (eq * Real.log 2) ^ 2 + 1))
      (Θ ^ C * N') (Real.sqrt N' * o + sc.T ^ (-(9 / 10 : ℝ))) (C * Real.sqrt ((m + 1) * Fintype.card ((σ₀ × Fin N') × Fin (r + 1))))
      (C * e + ConvexMeasureNs1482.tendstoDef sc 9) (3 * sc.n * Real.log sc.Y) (U - eq * Real.log 2 - c * Real.log sc.T) (C * δ + ConvexMeasureNs1482.tendstoDef sc 9)
      (δ₁ + ConvexMeasureNs1482.tendstoDef sc 9) CoreArithmeticNs3798 (C * N' * (h_step_hyp_51048 + Θ ^ C)) (C * N' * em)) := by
  obtain ⟨h_step_hyp_17068, C, hC, hc⟩ := log_prop_lem_18 hH
  refine ⟨h_step_hyp_17068, C, hC, fun ce hce => ?_⟩
  obtain ⟨c, hc'⟩ := hc ce hce
  refine ⟨c, ?_⟩
  intro Θ B x w sc h η n m r σ₀ _ _ N' eq eq₂ q₃ _ k₀ a b D R o ν e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em
    matrix_linear_le_lem_662 h_ne_hyp_266 h_ne_zero_hyp_410 h_step_hyp_48080 h_log_le_hyp_42 h_eq_hyp_7046 h_step_hyp_28852 h_step_hyp_52878 h_step_hyp_52048 h_step_hyp_48100 h_step_hyp_13094 h12 h13 h_step_hyp_27294 h_norm_lt_hyp_10 h_norm_lt_hyp_22 h_le_hyp_4630 h_step_hyp_41014 h_eq_hyp_1574 h_le_hyp_11598
    h21 h_step_hyp_13280 h23 h_le_hyp_12202 h_le_hyp_6742 h_step_hyp_31432 h_eq_hyp_3496 h_eq_hyp_7938 h_step_hyp_53966 h_le_hyp_10858 h31 h32 h_step_hyp_36580 complex_analytic_lt_lem_12 h_step_hyp_20874 h_eq_hyp_8478 h_dvd_hyp_30 h_le_hyp_14880 s
  have hcard : (Fintype.card ((σ₀ × Fin N') × Fin (r + 1)) : ℝ) =
      Fintype.card ((σ₀ × Fin (r + 1)) × Fin N') := by
    simp only [Fintype.card_prod]
    push_cast
    ring
  rw [hcard]
  exact hc' Θ B x w sc h η n m r (σ₀ × Fin (r + 1)) N' eq eq₂ q₃ k₀ a b D R o ν e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em
    ⟨matrix_linear_le_lem_662, h_ne_hyp_266, h_ne_zero_hyp_410, h_step_hyp_48080, h_log_le_hyp_42, h_eq_hyp_7046, h_step_hyp_28852, h_step_hyp_52878, h_step_hyp_52048, h_step_hyp_48100, h_step_hyp_13094, h12, h13, h_step_hyp_27294, h_norm_lt_hyp_10, h_norm_lt_hyp_22, h_le_hyp_4630, h_step_hyp_41014, h_eq_hyp_1574, h_le_hyp_11598, h21, h_step_hyp_13280,
      ⟨(h23.some, 0)⟩, h_le_hyp_12202, h_le_hyp_6742, h_step_hyp_31432, h_eq_hyp_3496, h_eq_hyp_7938, h_step_hyp_53966, h_le_hyp_10858, h31, h32, h_step_hyp_36580, complex_analytic_lt_lem_12, h_step_hyp_20874, h_eq_hyp_8478, h_dvd_hyp_30, h_le_hyp_14880⟩ s

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs436
