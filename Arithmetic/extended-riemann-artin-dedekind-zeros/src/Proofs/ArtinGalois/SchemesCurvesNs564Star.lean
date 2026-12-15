module

public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.ArtinGalois.ArtinGaloisNs2452CardLe230
public import Proofs.ArtinGalois.ArtinGaloisNs2452CardLe922

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem star : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r e : ℕ) (s₀ s₁ : ConvexMeasureNs884 L) (b : ι → ConvexMeasureNs884 L)
      (X : towerBound → convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : towerBound → convexMeasureDef_696 E.w.D (E.P ^ e))
      (H : towerBound → convexMeasureDef_696 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → towerBound → convexMeasureDef_696 E.w.D (E.P ^ e)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e → (∀ τ j μ, s₀ τ j μ ≤ s₁ τ j μ) →
      E.ArtinGaloisNs1154 m s₀ (E.P ^ e) → E.ArtinGaloisNs1154 m s₀ (E.P ^ e * E.Υ ^ 2) → E.ArtinGaloisNs1154 m s₁ (E.P ^ e * E.Υ ^ 2) →
      E.ArtinGaloisNs1154 m s₁ (E.P ^ e * E.Υ ^ 4) → (∀ z, E.ArtinGaloisNs1154 m (b z) (E.P ^ e)) →
      E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ s₀ → E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ s₁ → (∀ z, E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ (b z)) →
      E.SchemesCurvesNs40 m r (E.P ^ e) → E.SchemesCurvesNs40 m r (E.P ^ e * E.Υ ^ 4) →
      MatrixLinearNs1134 (fun ω => (X ω, Y ω, H ω, fun z => T z ω)) →
      let β := E.ℛ.matrix_linear_exists_lem_470 s₁ _ (E.mvpoly_poly_deriv_exists_lem_52 (E.zmodDef_134 r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂ E.ℛ.matrix_linear_exists_lem_470 s₀ _ X ⊞₂
        E.artinGaloisDef_332 b (fun _ => E.P ^ e) T
      dist (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 s₁ _ (E.mvpoly_poly_deriv_exists_lem_52 X Y) ⊞₂ E.ℛ.matrix_linear_exists_lem_470 s₀ _ Y ⊞₂ E.artinGaloisDef_332 b (fun _ => E.P ^ e) T))
          (E.S.zmodZmodDef β) ≤ (E.Z ^ k)⁻¹ ∧
        |tensorLiouvilleDef_126 (E.S.CoreArithmeticNs2796 X) (E.S.zmodZmodDef β) - sumDef_566 m s₀| ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k₁, c₁, h₁⟩ := ArtinGaloisNs2452.card_le_lem_230 (L := L) κ k
  obtain ⟨k₂, c₂, h₂⟩ := ArtinGaloisNs2452.card_le_lem_922 (L := L) κ k
  refine ⟨max k₁ k₂, max c₁ c₂, ?_⟩
  intro E hE ι _ _ m r e s₀ s₁ b X Y H T hι hr core_arithmetic_eq_of_has_deriv_lem_2 hs f₁ f₂ f₃ f₄ fb r₀ r₁ IsCoreArithmeticEqPred2272 h_step_hyp_25174 h_step_hyp_13340 hU
  have IsConvexMeasureExistsPred82 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have hδ : ∀ k₀, k₀ ≤ max k₁ k₂ → (E.Z ^ max k₁ k₂)⁻¹ ≤ (E.Z ^ k₀)⁻¹ := fun k₀ hk =>
    inv_anti₀ (pow_pos (lt_of_lt_of_le one_pos IsConvexMeasureExistsPred82) _) (pow_le_pow_right₀ IsConvexMeasureExistsPred82 hk)
  have hR : ∀ (a : ConvexMeasureNs884 L) (k₀ : ℕ), k₀ ≤ max k₁ k₂ → E.ArtinGaloisNs1166 m r (E.Z ^ max k₁ k₂)⁻¹ a →
      E.ArtinGaloisNs1166 m r (E.Z ^ k₀)⁻¹ a := fun a k₀ hk h => ArtinGaloisNs1166.mono le_rfl le_rfl (hδ k₀ hk) h
  have hk₁ : k₁ ≤ max k₁ k₂ := le_max_left _ _
  have hk₂ : k₂ ≤ max k₁ k₂ := le_max_right _ _
  exact ⟨h₁ E (hE.mono (le_max_left _ _)) m r e s₀ s₁ b X Y H T hι hr core_arithmetic_eq_of_has_deriv_lem_2 hs f₁ f₂ f₃ f₄ fb
      (hR _ _ hk₁ r₀) (hR _ _ hk₁ r₁) (fun z => hR _ _ hk₁ (IsCoreArithmeticEqPred2272 z)) h_step_hyp_25174 h_step_hyp_13340 hU,
    h₂ E (hE.mono (le_max_right _ _)) m r e s₀ s₁ b X Y H T hι hr core_arithmetic_eq_of_has_deriv_lem_2 hs f₁ f₂ f₃ f₄ fb
      (hR _ _ hk₂ r₀) (hR _ _ hk₂ r₁) (fun z => hR _ _ hk₂ (IsCoreArithmeticEqPred2272 z)) h_step_hyp_25174 h_step_hyp_13340 hU⟩

end ArtinDedekindLSeries.SchemesCurvesNs564

end
