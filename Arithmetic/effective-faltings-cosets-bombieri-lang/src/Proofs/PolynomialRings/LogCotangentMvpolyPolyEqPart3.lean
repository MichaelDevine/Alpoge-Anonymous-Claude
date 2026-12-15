module
public import Proofs.ArtinGalois.LogCotangentMvpolyPolyEqPart2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial Arithmetic2.V.EffectiveForm

def IsMvpolyPolyEqPred112 (A : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι ι' : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ → ∀ (ω : PolynomialRingsNs1216 ρ) (G : ω.PolynomialRingsNs1508), ω.IsMvpolyPolySumExistsPred →
    ω.Closed2 → PolynomialRingsNs1504 g θ ρ ω → G.IsMvpolyPolyPropPred236 g θ →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ζ : Fin (r + 1) → K), ω.IsMvpolyPolyEqZeroPred o ζ →
    ∀ σ : ι' → MvPolynomial (Fin (r + 1)) k, Homogeneous2 σ → (∀ i, Sized2 g θ (σ i)) →
    ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
      [IsScalarTower k F E] [IsAlgClosure F E] (N : ℕ),
      ∃ s : Finset (G.CoreArithmeticNs62 E × AddSubgroup (G.CoreArithmeticNs62 E)), s.card ≤ A (g + N + (discr F).natAbs) ∧
        (∀ c ∈ s, ∀ b ∈ c.2, (c.1 + b).ArtinGaloisNs2186 σ) ∧ ∀ (z : Fin (r + 1) → F) (P : G.CoreArithmeticNs62 E),
          P.ConvexMeasureNs74 (fun l => algebraMap F E (z l)) → P.ArtinGaloisNs2186 σ → ω.IsPrimeSpectrumIdealNormIdealExistsPred14 z ≤ N → ∃ c ∈ s, P - c.1 ∈ c.2

def IsMvpolyPolyEqPred134 (A : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι ι' : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ → ∀ (ω : PolynomialRingsNs1216 ρ) (G : ω.PolynomialRingsNs1508), ω.IsMvpolyPolySumExistsPred →
    ω.Closed2 → (∀ b, ω.Λ b = ∅) → PolynomialRingsNs1504 g θ ρ ω → G.IsMvpolyPolyPropPred236 g θ →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ζ : Fin (r + 1) → K), ω.IsMvpolyPolyEqZeroPred o ζ →
    ∀ σ : ι' → MvPolynomial (Fin (r + 1)) k, Homogeneous2 σ → (∀ i, Sized2 g θ (σ i)) →
    ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
      [IsScalarTower k F E] [IsAlgClosure F E],
      ∃ s : Finset (G.CoreArithmeticNs62 E × AddSubgroup (G.CoreArithmeticNs62 E)), s.card ≤ A (g + (discr F).natAbs) ∧
        (∀ c ∈ s, ∀ b ∈ c.2, (c.1 + b).ArtinGaloisNs2186 σ) ∧ ∀ (P : G.CoreArithmeticNs62 E) (n : ℕ) (z : Fin (r + 1) → F), P.ArtinGaloisNs2186 σ → n ≠ 0 →
          (n • P).ConvexMeasureNs74 (fun l => algebraMap F E (z l)) → ∃ c ∈ s, P - c.1 ∈ c.2

def IsPolynomialRingsEqPred740 : Prop := ∀ G G', CoreArithmeticNs78 1 G G' → CosetListWith G (wittSubspaceDef_390 G) → IsMvpolyPolyEqPred112 G'

def IsPolynomialRingsEqPred866 : Prop := ∀ G G', CoreArithmeticNs78 1 G G' → IsMvpolyPolyEqPred106 G → IsMvpolyPolyEqPred134 G'

end Corollaries.LogCotangent
