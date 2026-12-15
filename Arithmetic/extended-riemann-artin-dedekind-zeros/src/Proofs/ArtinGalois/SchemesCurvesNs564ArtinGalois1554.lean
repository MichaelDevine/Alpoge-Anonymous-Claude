module

public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois652
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois
public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.ArtinGalois.ArtinGaloisNs2024ArtinGaloisLe
public import Proofs.ArtinGalois.ArtinGaloisNs2024ArtinGaloisEq

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.SchemesCurvesNs564

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_prop_lem_1554 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ inf_place_fld_8 k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (core_arithmetic_eq_lem_17920 : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → towerBound → convexMeasureDef_696 E.w.D q) (artinGaloisDef_1172 : ι → towerBound → convexMeasureDef_696 E.w.D q'),
      E.IsArtinGaloisPropPred136 inf_place_fld_8 core_arithmetic_eq_lem_17920 m q q' X artinGaloisDef_1172 →
    ∀ (r : ℕ) (Θ : ι → ConvexMeasureNs884 L) (s : ℝ), (∀ b, ConvexMeasureNs884.ArtinGaloisNs2186 E.g m (Θ b)) → (∀ b, E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ (Θ b)) →
      E.SchemesCurvesNs40 m r q → E.SchemesCurvesNs40 m r q' → (r : ℝ) ≤ E.Z ^ 3 → (∀ b τ j μ, (E.A : ℝ) * (Θ b τ j μ : ℝ) ≤ s) →
      s ≤ E.A → E.g.β ≤ s →
    ∀ f : κ → ArtinGaloisNs950 L, (∀ k τ j, f k τ j ≤ m) →
      (∀ k k', k ≠ k' → core_arithmetic_eq_lem_17920 k = core_arithmetic_eq_lem_17920 k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) →
      E.S.b (core_arithmetic_prop_lem_1546 Finset.univ (fun k₁ => E.ℛ.matrix_linear_exists_lem_470 (E.IsSubmoduleIffPred (f k₁)) q (X k₁)) ⊞₂ E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172)
            (E.S.nu_2 (E.artinGaloisDef_1304 core_arithmetic_eq_lem_17920 Θ s X artinGaloisDef_1172)) ≤
          ∑ b, (E.A : ℝ) * sumDef_566 m (Θ b) + s * E.logCardDef_2 κ q + E.g.β * (E.Z ^ k)⁻¹ ∧
        s * E.logCardDef_2 κ q - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b (E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172) (E.S.nu_2 (E.artinGaloisDef_1304 core_arithmetic_eq_lem_17920 Θ s X artinGaloisDef_1172)) := by
  intro inf_place_fld_8 k
  obtain ⟨k₁, c₁, h₁⟩ := ArtinDedekindLSeries.ArtinGaloisNs2024.IsAbsPropPred hH inf_place_fld_8 k
  obtain ⟨k₂, c₂, h₂⟩ := ArtinDedekindLSeries.ArtinGaloisNs2024.sum_le_lem_4 hH inf_place_fld_8 k
  refine ⟨max k₁ k₂, max c₁ c₂, ?_⟩
  intro E hE ι κ _ _ _ _ core_arithmetic_eq_lem_17920 m q q' _ _ X artinGaloisDef_1172 hF r Θ s h_mem_hyp_1824 h_step_hyp_33862 hS hS' hr hΘ hsA hβ f hf hd
  have hz : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have h_step_hyp_53118 : ∀ i, i ≤ max k₁ k₂ → ∀ b, E.ArtinGaloisNs1166 m r (E.Z ^ i)⁻¹ (Θ b) := fun i hi b =>
    SchemesCurvesNs564.ArtinGaloisNs1166.mono le_rfl le_rfl
      (inv_anti₀ (pow_pos (lt_of_lt_of_le one_pos hz) _) (pow_le_pow_right₀ hz hi)) (h_step_hyp_33862 b)
  exact ⟨h₁ E (hE.mono (le_max_left _ _)) core_arithmetic_eq_lem_17920 m q q' X artinGaloisDef_1172 hF r Θ s h_mem_hyp_1824 (h_step_hyp_53118 k₁ (le_max_left _ _)) hS hS' hr hΘ
      hsA hβ f hf hd,
    h₂ E (hE.mono (le_max_right _ _)) core_arithmetic_eq_lem_17920 m q q' X artinGaloisDef_1172 hF r Θ s h_mem_hyp_1824 (h_step_hyp_53118 k₂ (le_max_right _ _)) hS hS' hr hΘ
      hsA hβ f hf hd⟩

end ArtinDedekindLSeries.SchemesCurvesNs564

end
