module
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois1584
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisEqPart7

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs2074

theorem card_le_lem_384 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (a c : ι → ConvexMeasureNs884 L) (s : ConvexMeasureNs884 L) (mvpoly_poly_tot_deg_eq_lem_10 h_step_hyp_25526 h_step_hyp_62858 : ι → ℕ)
      [∀ i, NeZero (mvpoly_poly_tot_deg_eq_lem_10 i)] [∀ i, NeZero (h_step_hyp_25526 i)] [∀ i, NeZero (h_step_hyp_62858 i)] (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (mvpoly_poly_tot_deg_eq_lem_10 i))
      (W : ∀ i, towerBound → convexMeasureDef_696 E.w.D (h_step_hyp_25526 i)) (D : ∀ i, towerBound → convexMeasureDef_696 E.w.D (h_step_hyp_62858 i)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.ArtinGaloisNs1154 m (a i) (mvpoly_poly_tot_deg_eq_lem_10 i)) →
      (∀ i, E.ArtinGaloisNs1154 m (c i) (h_step_hyp_25526 i)) → (∀ i, E.ArtinGaloisNs1154 m s (h_step_hyp_62858 i)) → E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ s →
      (∀ i, E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ (c i)) → (∀ i, E.SchemesCurvesNs40 m r (h_step_hyp_62858 i)) → (∀ i, E.SchemesCurvesNs40 m r (h_step_hyp_25526 i)) →
      E.IsArtinGaloisPropPred54 X → E.IsArtinGaloisPropPred54 W → E.IsArtinGaloisPropPred54 D → MatrixLinearNs1134 (fun ω => ((fun i => X i ω), (fun i => D i ω))) →
      PlacedTensorLiouville.MatrixLinearNs370.Indep (fun ω => ((fun i => X i ω), (fun i => W i ω))) (fun ω i => D i ω) →
      tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 a mvpoly_poly_tot_deg_eq_lem_10 X)) (E.S.zmodZmodDef (E.artinGaloisDef_332 c h_step_hyp_25526 W)) ≤
        tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 a mvpoly_poly_tot_deg_eq_lem_10 X ⊞₂ E.artinGaloisDef_332 (fun _ => s) h_step_hyp_62858 D)) (E.S.zmodZmodDef (E.artinGaloisDef_332 c h_step_hyp_25526 W)) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c₀, h⟩ := ArtinGaloisNs1318.card_le_lem_40 (L := L) κ k
  refine ⟨k', c₀, ?_⟩
  intro E hE ι _ _ m r a c s mvpoly_poly_tot_deg_eq_lem_10 h_step_hyp_25526 h_step_hyp_62858 _ _ _ X W D hcard hr hFa hFc hFs hRs _ h_step_hyp_56438 _ hX hW hD hXD _
  exact h E hE m r a c s mvpoly_poly_tot_deg_eq_lem_10 h_step_hyp_25526 h_step_hyp_62858 X W D hcard hr hFa hFc hFs hRs h_step_hyp_56438 hX hW hD hXD

end ArtinGaloisNs2074

end ArtinDedekindLSeries.SchemesCurvesNs564

end
