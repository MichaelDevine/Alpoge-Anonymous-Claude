module

public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.ArtinGalois.ArtinGaloisNs1070DisjointExists62
public import Proofs.ArtinGalois.ArtinGaloisNs1070CardLe560
public import Proofs.ArtinGalois.ArtinGaloisNs1070CardLe850
public import Proofs.ArtinGalois.ArtinGaloisNs1070ConvexMeasure1222
public import Proofs.ArtinGalois.ArtinGaloisNs1070ArtinGaloisEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs286

theorem card_le_lem_254 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (b c : ι → ConvexMeasureNs884 L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.ArtinGaloisNs1154 m (b i) (q i)) → (∀ i, E.ArtinGaloisNs1154 m (c i) (q i)) → (∀ i, E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ (c i)) →
      (∀ i, E.SchemesCurvesNs40 m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) → E.IsArtinGaloisPropPred54 X →
      tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 b q X)) (E.S.zmodZmodDef (E.artinGaloisDef_332 c q X)) ≤ ∑ i, sumDef_566 m (c i) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := ArtinGaloisNs1070.card_le_lem_560 (L := L) κ (k + 1)
  obtain ⟨k₂, c₂, h₂⟩ := ArtinGaloisNs1070.card_le_lem_850 (L := L) κ (k + 1)
  obtain ⟨c₃, h₃⟩ := ArtinGaloisNs1070.card_le_lem_900 (L := L) κ (k + 1)
  obtain ⟨c₄, h₄⟩ := ArtinGaloisNs1070.card_le_lem_800 (L := L) κ (k + 1)
  refine ⟨k₂, max (max c₁ c₂) (max c₃ c₄), ?_⟩
  intro E hE ι _ _ m r b c q _ X hι hr hb hc h_mem_hyp_2456 h_step_hyp_57970 htop matrix_eq_zero_lem_168
  obtain ⟨D, H, hU⟩ := ArtinGaloisNs1070.disjoint_exists_lem_62 E r q X matrix_eq_zero_lem_168
  have e₁ := h₁ E (hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))) m r b c q X D H hι hr hb hc h_step_hyp_57970
    htop hU
  have e₂ := h₂ E (hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))) m r b c q X D H hι hr hb hc h_mem_hyp_2456
    h_step_hyp_57970 htop hU
  have e₃ := h₃ E (hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))) m r b c q X D H hι hr hb hc h_step_hyp_57970
    htop hU
  have e₄ := h₄ E (hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))) m r b c q X D H hι hr hb hc h_step_hyp_57970
    htop hU
  have val_fld_588 : (0 : ℝ) < E.Z := by linarith [E.prop_fld_1142]
  have h_lt_hyp_1880 : (0 : ℝ) < (E.Z ^ k)⁻¹ := inv_pos.2 (pow_pos val_fld_588 k)
  have h_step_hyp_14122 : E.Z⁻¹ ≤ 1 / 4 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [E.prop_fld_1142])
  have IsConvexMeasureExistsPred82 : 4 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_succ, mul_inv]
    nlinarith
  linarith

end ArtinGaloisNs286

end ArtinDedekindLSeries.SchemesCurvesNs564

end
