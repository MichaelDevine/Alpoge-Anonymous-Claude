module
public import Proofs.ArtinGalois.ArtinGaloisNs1176SumLe1500
public import Proofs.ArtinGalois.ArtinGaloisNs1360ArtinGalois2542
public import Proofs.ArtinGalois.ArtinGaloisNs1176ArtinGaloisLe

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs724
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field ArtinDedekindLSeries.ArtinGaloisNs66

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_ne_lem_40 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ k : ℕ, ∃ c cF : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ (m r : ℕ) (F : ℕ → SchemesCurvesNs564.ArtinGaloisNs950 L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → 1 ≤ r → (r : ℝ) ≤ E.Z ^ 3 →
      E.CoreArithmeticNs114 m r F → ∀ h_eq_hyp_8074 : ℕ, cF ≤ h_eq_hyp_8074 → ∀ (K : ArtinGaloisStruct606 E m r F h_eq_hyp_8074) (j : Fin 2)
      (A : towerBound → convexMeasureDef_696 E.w.D E.top), MatrixLinearNs1134 A →
      card_abs_prod_le_lem (fun ω => E.w.artinGaloisDef_1058 1 A ω ≠
        E.w.artinGaloisDef_1058 1 (convex_measure_eq_lem_1760 (K.g j) fun ω => zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (K.G.M 0) (K.G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 ω)) ω) ≤ E.sc.τ / 4 →
      sumDef_634 m (E.IsSubmoduleIffPred (F r)) (E.IsSubmoduleIffPred (F r)) - (E.Z ^ k)⁻¹ ≤
        tensorLiouvilleDef_126 (E.S.zmodZmodDef (artinGaloisDef_1188 E.ℛ K.G K.C.convex_measure_ne_zero_lem_166)) (E.core_arithmetic_le_lem_14 (E.IsSubmoduleIffPred (F r)) E.top A) := by
  intro k
  obtain ⟨c₁, f₁, h₁⟩ := ArtinGaloisNs1176.artin_galois_ne_lem_50 hH k
  obtain ⟨c₂, f₂, h₂⟩ := ArtinGaloisNs1176.artin_galois_le_lem_1928 hH k
  obtain ⟨c₃, f₃, h₃⟩ := ArtinGaloisNs1176.artin_galois_le_lem_3450 hH k
  refine ⟨max c₁ (max c₂ c₃), max f₁ (max f₂ f₃), ?_⟩
  intro E hE m r F hm h_mem_hyp_2948 hmn hr h_lin_indep_hyp_70 hF h_eq_hyp_8074 hcF K j A hA hpr
  have e₁ := h₁ E (hE.mono (le_max_left _ _)) m r F hm h_mem_hyp_2948 hmn hr h_lin_indep_hyp_70 hF h_eq_hyp_8074
    (le_trans (le_max_left _ _) hcF) K j A hA hpr
  have e₂ := h₂ E (hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))) m r F hm h_mem_hyp_2948 hmn hr h_lin_indep_hyp_70 hF h_eq_hyp_8074
    (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hcF) K j
  have e₃ := h₃ E (hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))) m r F hm h_mem_hyp_2948 hmn hr h_lin_indep_hyp_70 hF h_eq_hyp_8074
    (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hcF) K j
  linarith

end ArtinDedekindLSeries.ArtinGaloisNs724

end
