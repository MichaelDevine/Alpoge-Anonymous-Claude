module
public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.ArtinGalois.ConvexMeasureNs1894SumLt90

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs764
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem card_le_lem_330 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r e : ℕ) (s₀ s₁ : ConvexMeasureNs884 L) (b : ι → ConvexMeasureNs884 L)
      (X : towerBound → convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : towerBound → convexMeasureDef_696 E.w.D (E.P ^ e))
      (H H' : towerBound → convexMeasureDef_696 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → towerBound → convexMeasureDef_696 E.w.D (E.P ^ e)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e → (∀ τ j μ, s₀ τ j μ ≤ s₁ τ j μ) →
      E.ArtinGaloisNs1154 m s₀ (E.P ^ e) → E.ArtinGaloisNs1154 m s₀ (E.P ^ e * E.Υ ^ 2) → E.ArtinGaloisNs1154 m s₁ (E.P ^ e * E.Υ ^ 2) →
      E.ArtinGaloisNs1154 m s₁ (E.P ^ e * E.Υ ^ 4) → (∀ z, E.ArtinGaloisNs1154 m (b z) (E.P ^ e)) →
      E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ s₀ → E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ s₁ → (∀ z, E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ (b z)) →
      E.SchemesCurvesNs40 m r (E.P ^ e) → E.SchemesCurvesNs40 m r (E.P ^ e * E.Υ ^ 4) →
      MatrixLinearNs1134 (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω)) →
      dist (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 s₁ _ (E.mvpoly_poly_deriv_exists_lem_52 X Y) ⊞₂ E.ℛ.matrix_linear_exists_lem_470 s₀ _ (E.mvpoly_poly_deriv_exists_lem_52 (E.zmodDef_134 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) (E.mvpoly_poly_deriv_exists_lem_52 X Y)) ⊞₂ E.artinGaloisDef_332 b (fun _ => E.P ^ e) T))
          (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 s₁ _ (E.mvpoly_poly_deriv_exists_lem_52 X Y) ⊞₂ E.ℛ.matrix_linear_exists_lem_470 s₀ _ (E.zmodDef_134 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) ⊞₂ E.artinGaloisDef_332 b (fun _ => E.P ^ e) T)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₀, h₀⟩ := ConvexMeasureNs1894.artin_galois_le_lem_3332 (L := L) k
  obtain ⟨c₁, h₁⟩ := ConvexMeasureNs1894.artin_galois_ne_lem_160 (L := L)
  refine ⟨0, max (max c₀ c₁) 1, ?_⟩
  intro E hE ι _ _ m r e s₀ s₁ b X Y H H' T hι hr core_arithmetic_eq_of_has_deriv_lem_2 hs core_arithmetic_eq_zero_lem_46 h_ne_zero_hyp_494 hf1 h_le_hyp_1408 hfb h_step_hyp_14068 hR1 hRb hS hS' hU
  have hVU := ConvexMeasureNs1894.artin_galois_eq_lem_6660 E r e core_arithmetic_eq_of_has_deriv_lem_2 X Y H H' T hU
  have hW := ConvexMeasureNs1894.artin_galois_eq_lem_6984 E r e core_arithmetic_eq_of_has_deriv_lem_2 X Y H H' T hU
  have h_step_hyp_55576 := h₁ E (hE.mono (by omega)) e (E.zmodDef_134 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4))
    (E.mvpoly_poly_deriv_exists_lem_52 X Y) hW
  have hc : 1 ≤ E.matrixDef_284 := le_trans (by omega) hE.1
  have h_coeff_eq_hyp_48 := ArtinDedekindLSeries.ArtinGaloisNs36.convex_measure_le_of_zmod_lem_128 E.ℛ (a := s₀) (a' := s₁) hc
    ⟨core_arithmetic_eq_zero_lem_46.1, core_arithmetic_eq_zero_lem_46.2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, core_arithmetic_eq_zero_lem_46.2.2.2.1⟩ ⟨hf1.1, hf1.2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, hf1.2.2.2.1⟩
    hs h_le_hyp_1408.2.2.2.2 hf1.2.2.2.2 h_le_hyp_1408.2.2.2.2 hVU hW (-1) (Or.inr rfl) h_step_hyp_55576
  have he := h₀ E (hE.mono (by omega))
  refine (ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_606 E.S _ _).trans ?_
  refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
  rw [dist_self, add_zero, convex_measure_eq_lem_5090 (E.ℛ.matrix_linear_exists_lem_470 s₁ _ _), convex_measure_eq_lem_5090 (E.ℛ.matrix_linear_exists_lem_470 s₁ _ _), dist_comm]
  exact h_coeff_eq_hyp_48.trans he

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs764

end
