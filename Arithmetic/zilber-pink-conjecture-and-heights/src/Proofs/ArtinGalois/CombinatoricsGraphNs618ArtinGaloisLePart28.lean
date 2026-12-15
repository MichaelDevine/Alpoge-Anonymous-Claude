module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisStruct158
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois2812
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart10
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureEqPart4
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MonoPart3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_496 (hH : IsExpGaloisExistsPred L) (c₂ : ℕ) (hc₂ : 10 ≤ c₂) : ∃ h_le_hyp_11838 : ℕ, c₂ ≤ h_le_hyp_11838 ∧ ∀ cF : ℕ, h_le_hyp_11838 ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA artinGaloisDef_970 : κ → ℕ) (S : κ → WittSubspaceNs8 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.PolynomialRingsNs1196 sc (q α) (fun τ' => (artinGaloisDef_316 σ (g.convexMeasureDef_346 (iA α) (artinGaloisDef_970 α)) (S α) τ').convex_measure_eq_lem_2594))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, towerBound → convexMeasureDef_696 w.D (q α)) (V : ∀ α, towerBound → Θ α) (Ps : Finset (CoreArithmeticNs226 L)) (s : κ → CoreArithmeticNs226 L → ℝ),
      ArtinGaloisNs1908 w c sc g σ iA artinGaloisDef_970 S q X V Ps s →
    Nonempty (ArtinGaloisStruct158 w c c₂ cF sc g σ iA artinGaloisDef_970 S q J X V Ps) := by
  obtain ⟨artinGaloisDef_1328, prop_fld_2202, hL⟩ := artin_galois_le_lem_1630 hH c₂ hc₂
  obtain ⟨mvpoly_poly_coeff_le_lem_92, h_eq_zero_hyp_128, hC⟩ := artin_galois_le_lem_2042 hH c₂ hc₂
  refine ⟨max artinGaloisDef_1328 mvpoly_poly_coeff_le_lem_92, le_trans prop_fld_2202 (le_max_left _ _), ?_⟩
  intro cF hcF
  obtain ⟨cS, hS⟩ := artin_galois_prop_lem_2812 (L := L) c₂ cF (by omega)
  obtain ⟨c₁, hL'⟩ := hL cF (le_trans (le_max_left _ _) hcF)
  obtain ⟨c₃, hC'⟩ := hC cF (le_trans (le_max_right _ _) hcF)
  refine ⟨max cS (max c₁ c₃), ?_⟩
  intro c hc w sc g σ κ _ _ iA artinGaloisDef_970 S q _ J Θ _ _ _ X V Ps s hyp
  have h_mem_hyp_1054 : cS ≤ c := le_trans (le_max_left _ _) hc
  have hc₁ : c₁ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have hc₃ : c₃ ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  obtain ⟨sc₂, hI⟩ := hS w sc g (CombinatoricsGraphNs232.ArtinGaloisNs1530.mono w h_mem_hyp_1054 hyp.exp_eventually_lem_18) hyp.eta
  obtain ⟨lv⟩ := hL' c hc₁ w sc g σ κ iA artinGaloisDef_970 S q J Θ X V Ps s hyp sc₂ hI
  have hK := hC' c hc₃ w sc g σ κ iA artinGaloisDef_970 S q J Θ X V Ps s hyp sc₂ hI
  choose K hK using hK
  exact ⟨⟨sc₂, hI, lv, K, fun p hp ↦ (hK p hp).1, fun p hp ↦ (hK p hp).2.1, fun p hp ↦ (hK p hp).2.2⟩⟩

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
