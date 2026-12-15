module
public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGaloisStruct10
public import Proofs.ArtinGalois.QuantitativeSchemesCurvesNs116
public import Proofs.ArtinGalois.QuantitativeLogCardExists

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ArtinDedekindLSeries.ArtinGaloisNs66
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def IsArtinGaloisLePred134 (c : ℕ) (w : CombinatoricsGraphNs232 L) {cp : ArtinGaloisStruct10 w.toExt} {p : CoreArithmeticNs226 L} (S : ConvexMeasureIncNs w.toConvexMeasureReductionNs cp p) : Prop :=
  ∀ (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), w.ArtinGaloisNs1530 c sc g → ((p.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
      (h_step_hyp_47426 h_step_hyp_44734 : Type) [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734]
      (N : ℕ) [NeZero N] (AlgebraicNumbers : σ₀ ⊕ σ₁ → ℕ) [∀ γ, NeZero (AlgebraicNumbers γ)] (MatrixLinearNs2022 : ArtinGaloisNs2146 w sc g c σ₀ σ₁ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers),
    ∀ (lo hi : ℝ), g.β ≤ lo → lo ≤ hi → hi ≤ g.β * sc.T ^ 2 → hi / lo ≤ (p.1.P : ℕ) * (1 - 1 / sc.T) →
      MatrixLinearNs2022.ConvexMeasureNs1968 lo hi →
    ∀ (u u' : 𝓞 L), p.1.ι (MatrixLinearNs2022.τ • u) = 0 → p.1.ι (MatrixLinearNs2022.τ • u') = 0 →
      Real.log (1 + NumberField.house (u : L)) ≤ sc.T → Real.log (1 + NumberField.house (u' : L)) ≤ sc.T →
    ∀ (V₀ V₀' : towerBound → 𝓞 L), Loc V₀ → Loc V₀' →
      card_abs_prod_le_lem (fun o => V₀ o ≠ w.artinGaloisDef_1058 1 MatrixLinearNs2022.X o + u * w.artinGaloisDef_1058 1 (MatrixLinearNs2022.U (.inr MatrixLinearNs2022.j)) o) ≤ sc.τ / 4 →
      card_abs_prod_le_lem (fun o => V₀' o ≠ w.artinGaloisDef_1058 1 MatrixLinearNs2022.X o + u' * w.artinGaloisDef_1058 1 (MatrixLinearNs2022.U (.inr MatrixLinearNs2022.j)) o) ≤ sc.τ / 4 →
    ∀ x x' : w.W.M.F,
      w.ArtinGaloisNs2986 sc MatrixLinearNs2022.a (fun α => α.elim V₀ fun γ => w.artinGaloisDef_1058 1 (MatrixLinearNs2022.U γ)) x →
      w.ArtinGaloisNs2986 sc MatrixLinearNs2022.a (fun α => α.elim V₀' fun γ => w.artinGaloisDef_1058 1 (MatrixLinearNs2022.U γ)) x' →
      dist (S.nu_2 (MatrixLinearNs2022.MatrixLinearNs298.toNNReal • x)) (S.nu_2 (MatrixLinearNs2022.MatrixLinearNs298.toNNReal • x')) ≤ g.β / sc.T

def IsCardLePred112 (c : ℕ) (w : CombinatoricsGraphNs232 L) {cp : ArtinGaloisStruct10 w.toExt} {p : CoreArithmeticNs226 L} (S : ConvexMeasureIncNs w.toConvexMeasureReductionNs cp p) : Prop :=
  ∀ (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), w.ArtinGaloisNs1530 c sc g → ((p.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁),
      (Fintype.card w.D : ℝ) * Fintype.card (Option (σ₀ ⊕ σ₁)) ≤ sc.T →
    ∀ (τ : L ≃ₐ[ℚ] L) (PolynomialRingsNs1658 : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → WittSubspaceNs8 g), (∀ α i, (PolynomialRingsNs1658 α).φ i = 1) →
      (∀ α i, (PolynomialRingsNs1658 α).f i ≤ sc.n) →
    ∀ (l Lw : ℕ), (∀ i, l ≤ i → i < l + Lw → (PolynomialRingsNs1658 (none, τ)).f i = (PolynomialRingsNs1658 (some (.inr j), τ)).f i + 1) →
      (∀ i, (i < l ∨ l + Lw ≤ i) → (PolynomialRingsNs1658 (none, τ)).f i = (PolynomialRingsNs1658 (some (.inr j), τ)).f i) →
      Real.exp (Lw * g.η) ≤ (p.1.P : ℕ) * (1 - 1 / sc.T) →
      (∀ τ', τ' ≠ τ → ∀ i, (PolynomialRingsNs1658 (none, τ')).f i = (PolynomialRingsNs1658 (some (.inr j), τ')).f i) →
    ∀ (N : ℕ) [NeZero N] (h_step_hyp_47426 h_step_hyp_44734 : Type) [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734]
      (X : towerBound → convexMeasureDef_696 w.D N) (T₀ : towerBound → h_step_hyp_47426) (T₁ : towerBound → h_step_hyp_44734),
      (Fintype.card h_step_hyp_47426 : ℝ) ≤ Real.exp sc.T → (Fintype.card h_step_hyp_44734 : ℝ) ≤ Real.exp sc.T →
      MatrixLinearNs1134 (fun o => (X o, T₀ o, T₁ o)) →
    ∀ (AlgebraicNumbers : σ₀ ⊕ σ₁ → ℕ) [∀ γ, NeZero (AlgebraicNumbers γ)] (U : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)),
      (∀ γ, MatrixLinearNs1134 (U γ)) → (∀ a, IsConvexMeasureEqPred184 (U (.inl a)) T₀) → (∀ b, IsConvexMeasureEqPred184 (U (.inr b)) T₁) →
      (∀ γ, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ AlgebraicNumbers γ ∧ (Fintype.card w.D : ℝ) * Real.log (AlgebraicNumbers γ) ≤ sc.T) →
      (∀ P ∈ sc.ω.S, ∃ E : (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ sc.n),
        w.IsPrimeZmodPropPred2 P sc.n (sc.τ / 4) E (fun γ => w.artinGaloisDef_1058 1 (U γ))) →
      (AlgebraicNumbers (.inr j) : ℝ) * sc.T ^ c ≤ N → (Fintype.card w.D : ℝ) * Real.log N ≤ sc.T →
    ∀ (u u' : 𝓞 L), p.1.ι (τ • u) = 0 → p.1.ι (τ • u') = 0 →
      Real.log (1 + NumberField.house (u : L)) ≤ sc.T → Real.log (1 + NumberField.house (u' : L)) ≤ sc.T →
    ∀ (V₀ V₀' : towerBound → 𝓞 L), Loc V₀ → Loc V₀' →
      card_abs_prod_le_lem (fun o => V₀ o ≠ w.artinGaloisDef_1058 1 X o + u * w.artinGaloisDef_1058 1 (U (.inr j)) o) ≤ sc.τ / 4 →
      card_abs_prod_le_lem (fun o => V₀' o ≠ w.artinGaloisDef_1058 1 X o + u' * w.artinGaloisDef_1058 1 (U (.inr j)) o) ≤ sc.τ / 4 →
    ∀ x x' : w.W.M.F,
      w.ArtinGaloisNs2986 sc (fun i => (PolynomialRingsNs1658 i).convex_measure_eq_lem_2594) (fun α => α.elim V₀ fun γ => w.artinGaloisDef_1058 1 (U γ)) x →
      w.ArtinGaloisNs2986 sc (fun i => (PolynomialRingsNs1658 i).convex_measure_eq_lem_2594) (fun α => α.elim V₀' fun γ => w.artinGaloisDef_1058 1 (U γ)) x' →
      dist (S.nu_2 (g.β.toNNReal • x)) (S.nu_2 (g.β.toNNReal • x')) ≤ g.β / sc.T

end ArtinDedekindLSeries.ArtinGaloisNs66
