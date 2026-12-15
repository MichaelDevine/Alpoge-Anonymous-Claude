module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogExpGalois
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois706
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Zmod96
public import Proofs.ArtinGalois.AnalyticZeroFreeFrobeniusConvexMeasureNs2038
public import Proofs.CoreArithmetic.FieldZmod370
public import Proofs.ArtinGalois.CombinatoricsGraphNs618GaloisDegStruct
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasure346

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

def IsLogCardExistsPred4 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), w.ArtinGaloisNs1530 c sc g → ∀ (convexMeasureDef_462 : L ≃ₐ[ℚ] L),
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ sc.T →
    ∀ (S : σ → WittSubspaceNs8 g), (∀ α i, (S α).f i ≤ sc.n) → ∀ (hi : σ → ℝ), (∀ α, (S α).Below (hi α)) →
    ∀ (q : σ → ℕ) [∀ α, NeZero (q α)] (z : ℝ), (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α) →
      (∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) → z ≤ sc.T →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc convexMeasureDef_462 (q α) (S α).convex_measure_eq_lem_2594) (R D ε : ℝ), w.CoreArithmeticNs3442 J R D ε → 1 ≤ R → R ≤ sc.G →
      D ≤ sc.G → 0 ≤ ε → ε ≤ 1 →
    ∀ (Ω : σ → ℕ), (∀ α, 1 ≤ Ω α) → (∀ α, (Ω α : ℝ) * sc.T ^ c ≤ q α) →
    ∀ (Ps : Finset (CoreArithmeticNs226 L)), (∀ p ∈ Ps, ((p.1.P : ℕ) : ℝ) ≤ sc.T) →
    ∀ (π : CoreArithmeticNs226 L → 𝓞 L) (𝔫 : CoreArithmeticNs226 L → Ideal (𝓞 L)), (∀ p ∈ Ps, p.1.ι (π p) = 0 ∧ π p ≠ 0 ∧
      NumberField.house ((π p : 𝓞 L) : L) ≤ sc.T ∧ NumberField.house ((π p : L)⁻¹) ≤ sc.T ∧ 𝔫 p ≠ ⊥ ∧
      𝔫 p ≤ Ideal.span {π p} ∧
      ∀ α, sc.T ^ c * ((Ideal.absNorm (𝔫 p) : ℝ)) ^ ((1 : ℝ) / Fintype.card w.D) ≤ Ω α) →
    ∀ (s : σ → CoreArithmeticNs226 L → ℝ) (val_fld_2002 : CoreArithmeticNs226 L → ℝ),
      (∀ α p, s α p = 0 ∨ g.β / sc.T ≤ s α p ∧ s α p ≤ g.β * sc.T) → (∀ α p, s α p ≤ val_fld_2002 p) →
      (∀ p, 0 ≤ val_fld_2002 p) →
    ∀ (N : ℕ), sc.T ^ c ≤ N → (N : ℝ) ≤ g.β →
    ∀ (h_eq_hyp_460 : σ → Type) [∀ α, Fintype (h_eq_hyp_460 α)] [∀ α, Nonempty (h_eq_hyp_460 α)] [∀ α, DecidableEq (h_eq_hyp_460 α)],
      (∀ α, Real.log (Fintype.card (h_eq_hyp_460 α)) ≤ z) →
    ∀ (X : ∀ k : σ × Fin N, towerBound → convexMeasureDef_696 w.D (q k.1)) (Rx : ∀ k : σ × Fin N, towerBound → h_eq_hyp_460 k.1),
      MatrixLinearNs1134 (fun o k => (X k o, Rx k o)) →
    ∀ ν : w.ConvexMeasureNs, ν.supp = Ps →
      (∀ p ∈ Ps, ν.n p = (w.norm_iff_lem p).nu_2 (core_arithmetic_prop_lem_1546 Finset.univ fun k : σ × Fin N =>
        (s k.1 p).toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.W
          (fun o => (Ideal.Quotient.mk (𝔫 p) (w.artinGaloisDef_1058 convexMeasureDef_462 (X k) o), injDef_126 (Ω k.1) (X k o), Rx k o)))) →
    ∃ y : w.W.M.F, w.IsRat y ((N * R * sc.T) ^ c) (N * D + (N * R * sc.T) ^ c) ∧
      dist y (w.IsZmodEqPred2 (fun k : σ × Fin N => J k.1) X) ≤
        4 * w.artinGaloisDef_1328 * (ε + 1 / sc.T) * Real.sqrt (Fintype.card σ * N) ∧
      w.logSumDef_14 ν y ≤ N * (D - ∑ p ∈ Ps, w.galoisLogCardDef p * ∑ α, ((S α).wittSubspaceDef_534 (hi α) (s α p) (p.1.P : ℕ) - g.β / sc.T -
          400 * w.artinGaloisDef_1328 * ε * val_fld_2002 p * Real.sqrt z)) + (N * R * sc.T * Real.log (g.β * sc.G)) ^ c

def IsPrimeCardExistsPred2 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), w.ArtinGaloisNs1530 c sc g →
    ∀ (p : CoreArithmeticNs226 L), ((p.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁),
      (Fintype.card w.D : ℝ) * Fintype.card (Option (σ₀ ⊕ σ₁)) ≤ sc.T →
    ∀ (τ : L ≃ₐ[ℚ] L) (S : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → WittSubspaceNs8 g), (∀ α i, (S α).φ i = 1) →
      (∀ α i, (S α).f i ≤ sc.n) →
    ∀ (l Lw : ℕ), (∀ i, l ≤ i → i < l + Lw → (S (none, τ)).f i = (S (some (.inr j), τ)).f i + 1) →
      (∀ i, (i < l ∨ l + Lw ≤ i) → (S (none, τ)).f i = (S (some (.inr j), τ)).f i) →
      Real.exp (Lw * g.η) ≤ (p.1.P : ℕ) * (1 - 1 / sc.T) →
      (∀ τ', τ' ≠ τ → ∀ i, (S (none, τ')).f i = (S (some (.inr j), τ')).f i) →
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
      w.ArtinGaloisNs2986 sc (fun i => (S i).convex_measure_eq_lem_2594) (fun α => α.elim V₀ fun γ => w.artinGaloisDef_1058 1 (U γ)) x →
      w.ArtinGaloisNs2986 sc (fun i => (S i).convex_measure_eq_lem_2594) (fun α => α.elim V₀' fun γ => w.artinGaloisDef_1058 1 (U γ)) x' →
      dist ((w.norm_iff_lem p).nu_2 (g.β.toNNReal • x)) ((w.norm_iff_lem p).nu_2 (g.β.toNNReal • x')) ≤ g.β / sc.T

def IsCardGaloisExistsPred (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), w.ArtinGaloisNs1530 c sc g → sc.T⁻¹ ≤ g.η →
    ∀ (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ], (Fintype.card κ : ℝ) ≤ sc.T →
    ∀ (iA artinGaloisDef_970 : κ → ℕ), (∀ α, iA α ≤ artinGaloisDef_970 α ∧ artinGaloisDef_970 α ≤ g.K) →
    ∀ (S : κ → WittSubspaceNs8 g), (∀ α i, (S α).φ i = 1) → (∀ α i, (S α).f i ≤ sc.n) →
      (∀ α i, iA α ≤ i → (S α).f i = 0) →
    ∀ (q : κ → ℕ) [∀ α, NeZero (q α)], (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ q α) →
    ∀ (J : ∀ α, w.PolynomialRingsNs1196 sc (q α) (fun τ' => (artinGaloisDef_316 σ (g.convexMeasureDef_346 (iA α) (artinGaloisDef_970 α)) (S α) τ').convex_measure_eq_lem_2594)),
    ∀ (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)],
      (∀ α, Real.log (Fintype.card (Θ α)) ≤ sc.T) →
    ∀ (X : ∀ α, towerBound → convexMeasureDef_696 w.D (q α)) (V : ∀ α, towerBound → Θ α), MatrixLinearNs1134 (fun o α => (X α o, V α o)) →
    ∀ (Ps : Finset (CoreArithmeticNs226 L)), (∀ p ∈ Ps, (∀ a : 𝓞 L, p.1.ι (σ • a) = p.1.ι a ^ (p.1.P : ℕ)) ∧
      w.artinGaloisDef_1328 < ((p.1.P : ℕ) : ℝ) ∧ (((p.1.P : ℕ) : ℝ)) ^ Fintype.card w.D ≤ sc.T ∧
      ∀ α, 16 * Real.exp ((artinGaloisDef_970 α - iA α : ℝ) * g.η) ≤ (p.1.P : ℕ)) →
    ∀ (s : κ → CoreArithmeticNs226 L → ℝ), (∀ α p, 0 ≤ s α p ∧ s α p ≤ g.β * sc.T) →
    ∃ (witt_fld : Type) (_ : Fintype witt_fld) (_ : DecidableEq witt_fld) (Z : towerBound → witt_fld) (MatrixLinearNs1282 : w.W.M.F),
      MatrixLinearNs1134 (fun o => ((fun α => (X α o, V α o)), Z o)) ∧ ConvexMeasureConeNs14 MatrixLinearNs1282 ∧ ConvexMeasureConeNs2 Z MatrixLinearNs1282 ∧ norm_integral_eq_of_measurable_lem MatrixLinearNs1282 ≤ sc.T ^ 4 ∧
      w.ConvexMeasureNs14 MatrixLinearNs1282 (sc.T ^ c) (g.β * sc.T ^ c) (sc.T ^ 20)⁻¹ ∧
      ∀ p ∈ Ps, (w.norm_iff_lem p).b ((w.artinGaloisDef_958 J X ⊞₂ MatrixLinearNs1282) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W (fun o α => V α o))
          ((w.norm_iff_lem p).nu_2 (coreArithmeticDef_1216 w.W (fun α o => (p.1.ι (w.artinGaloisDef_1058 1 (X α) o), V α o))
            (fun α => (s α p).toNNReal))) ≤
        ∑ α, (s α p * (Real.log (p.1.P : ℕ) + Real.log (Fintype.card (Θ α)) + 3 * g.η) +
          200 * sc.n * Real.log (g.β * sc.T) * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ)) + g.β / sc.T

def IsConvexMeasureLtPred54 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  IsGaloisGaloisExistsPred L → IsExpGaloisExistsPred L → IsLogGaloisExistsPred L → IsLogCardExistsPred4 L → IsPrimeCardExistsPred2 L → IsCardGaloisExistsPred L →
    ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → IsLogPrimeCardEventuallyPred (idealDiscrPrimeDef L) (primeAbsDef_8 L) δ

end AnalyticZeroFree.Field.Quantitative
