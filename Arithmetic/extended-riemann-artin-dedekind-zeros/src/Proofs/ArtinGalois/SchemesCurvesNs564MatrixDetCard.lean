module
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois1584
public import Proofs.ArtinGalois.SchemesCurvesNs564MatrixDetLe
public import Proofs.ArtinGalois.SchemesCurvesNs564CardLe992
public import Proofs.ArtinGalois.SchemesCurvesNs564LogCardLePart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs194

theorem matrix_det_card_eq_zero_lem_2 : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (r : ℕ) (G : Matrix ι ι ℤ) (mvpoly_poly_tot_deg_eq_lem_10 h_step_hyp_62858 : ι → ℕ) [∀ i, NeZero (mvpoly_poly_tot_deg_eq_lem_10 i)]
      [∀ i, NeZero (h_step_hyp_62858 i)] (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (mvpoly_poly_tot_deg_eq_lem_10 i)) (D : ∀ i, towerBound → convexMeasureDef_696 E.w.D (h_step_hyp_62858 i))
      (H : ι → towerBound → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i j, G i j = 0 ∨ G i j = 1) → G.det = 1 →
      (∀ i, E.P ^ r ∣ mvpoly_poly_tot_deg_eq_lem_10 i) → (∀ i, E.P ^ r ∣ h_step_hyp_62858 i) → (∀ i, h_step_hyp_62858 i * E.Υ ≤ mvpoly_poly_tot_deg_eq_lem_10 i) → (∀ i, mvpoly_poly_tot_deg_eq_lem_10 i * E.Υ ≤ E.top) →
      MatrixLinearNs1134 (fun ω => ((fun i => X i ω), ((fun i => D i ω), (fun i => H i ω)))) →
      MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω i => ArtinGaloisNs2074.matrixDef_102 E G r D H i ω) (fun ω i => ArtinGaloisNs2074.computable_eq_lem_108 (X i) (D i) ω)) ∧
      (∀ i, card_abs_prod_le_lem (fun o => E.w.artinGaloisDef_1058 1 (ArtinGaloisNs2074.matrixDef_486 E G (ArtinGaloisNs2074.matrixDef_102 E G r D H)
          (fun l => ArtinGaloisNs2074.computable_eq_lem_108 (X l) (D l)) i) o ≠
          1 * E.w.artinGaloisDef_1058 1 (ArtinGaloisNs2074.matrixDef_102 E G r D H i) o +
            ∑ l, (G i l : 𝓞 L) * core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (ArtinGaloisNs2074.computable_eq_lem_108 (X l) (D l) o)) ≤ E.sc.τ / 8) ∧
      Real.log (Fintype.card (∀ i, convexMeasureDef_696 E.w.D (mvpoly_poly_tot_deg_eq_lem_10 i))) ≤ E.sc.T ^ 2 := by
  intro κ
  obtain ⟨c₁, h₁⟩ := ArtinGaloisNs1800.matrix_det_card_eq_zero_lem (L := L) κ
  obtain ⟨c₂, h₂⟩ := ArtinGaloisNs1224.log_card_le_lem_230 (L := L) κ
  refine ⟨max c₁ c₂, fun E hE => ?_⟩
  intro ι _ _ r G mvpoly_poly_tot_deg_eq_lem_10 h_step_hyp_62858 _ _ X D H hι hr hG diff_det_eq_of_matrix_lem_6 hX hD h_le_hyp_12776 hqX hU
  exact ⟨ArtinGaloisNs1362.matrix_det_le_lem_36 E r G mvpoly_poly_tot_deg_eq_lem_10 h_step_hyp_62858 X D H hr diff_det_eq_of_matrix_lem_6 hD hU,
    h₁ E (hE.mono (le_max_left _ _)) r G mvpoly_poly_tot_deg_eq_lem_10 h_step_hyp_62858 X D H hι hr hG diff_det_eq_of_matrix_lem_6 hX hD h_le_hyp_12776 hqX hU,
    h₂ E (hE.mono (le_max_right _ _)) mvpoly_poly_tot_deg_eq_lem_10 hι hqX⟩

end ArtinGaloisNs194

end ArtinDedekindLSeries.SchemesCurvesNs564

end
