module

public import Proofs.ArtinGalois.ArtinGaloisNs36ArtinGaloisLePart2
public import Proofs.ArtinGalois.QuantitativeCardLt12

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs1772.ArtinGaloisNs350
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field ArtinDedekindLSeries.ArtinGaloisNs36

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {c : ℕ} {B : ℝ}
  (R : ArtinGaloisNs36 w sc c B)

theorem artin_galois_prop_of_card_lem_26 {m q n : ℕ} [NeZero q] {a : ConvexMeasureNs884 L} (hc : 1 ≤ c) (ha : ArtinGaloisNs2378 w sc c B m a)
    (hq : ConvexMeasureNs1540 w sc m q) (hn : n ≤ m) {submoduleAbsDef_18 matrixDetMatrixDef_18 e₁ τ₁ ε₁ : ℝ}
    (J : ∀ τ : L ≃ₐ[ℚ] L, w.ArtinGaloisNs814 sc.ω τ q n (a τ) submoduleAbsDef_18 matrixDetMatrixDef_18 e₁ τ₁ ε₁)
    (hst : ∀ τ, ConvexMeasureNs1910 n (a τ)) (he₁ : e₁ ≤ 1) {G' : ℝ} (hG : sc.G ≤ G') (hΛ : (G' / sc.e) ^ 20 ≤ sc.ω.Λ)
    (hR : submoduleAbsDef_18 ≤ G') (h_step_hyp_18248 : matrixDetMatrixDef_18 ≤ G') (hε : ε₁ ≤ 1 / (20 * Fintype.card w.D)) {X : towerBound → convexMeasureDef_696 w.D q}
    (hX : MatrixLinearNs1134 X)
    (h_eq_hyp_4374 : ∀ P ∈ sc.ω.S, ∀ τ : L ≃ₐ[ℚ] L, ∃ E : towerBound → ZMod ((P : ℕ) ^ n), w.ConvexMeasureNs1418 P n τ₁ E (w.artinGaloisDef_1058 τ X)) :
    dist (core_arithmetic_prop_lem_1546 Finset.univ fun τ => (J τ).Y X) (R.matrix_linear_exists_lem_470 a q X) ≤
      Fintype.card w.D * (1000 * e₁ + 1000 * coreArithmeticDef_620 (2 * τ₁) sc.T) + sc.e * sc.T ^ 2 := by
  have hmono : ∀ {x : w.W.M.F} {e : ℝ}, w.ConvexMeasureNs14 x sc.G sc.G e → w.ConvexMeasureNs14 x G' G' e := fun h =>
    AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ConvexMeasureNs14.mono (h := h) (hR := hG) (hB := hG) (he := le_rfl)
  let sc' : CoreArithmeticNs3364 := { sc with G := G', polynomial_rings_le_lem_1844 := sc.polynomial_rings_le_lem_1844.trans hG, prop_fld_1558 := hΛ }
  let R' : ArtinGaloisNs36 w sc' c B :=
    { matrix_linear_exists_lem_470 := R.matrix_linear_exists_lem_470
      eqv := fun ha hq => R.eqv ha hq
      coreArithmeticDef_824 := fun X ha hq hX => R.coreArithmeticDef_824 X ha hq hX
      fix := fun X ha hq hX => R.fix X ha hq hX
      approx := fun X ha hq hX => hmono (R.approx X ha hq hX)
      zero := R.zero
      prop_fld_2346 := fun m a q _ X κ hν ha hq hX hκ => by
        have h := R.prop_fld_2346 m a q X κ hν ha hq hX hκ
        unfold AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ArtinGaloisNs2986 at h ⊢
        exact ⟨h.1, hmono h.2.1, h.2.2⟩ }
  exact R'.artin_galois_prop_of_card_zmod_lem hc ha hq hn J hst he₁ hR h_step_hyp_18248 hε hX h_eq_hyp_4374

end ArtinDedekindLSeries.ArtinGaloisNs1772.ArtinGaloisNs350

end
