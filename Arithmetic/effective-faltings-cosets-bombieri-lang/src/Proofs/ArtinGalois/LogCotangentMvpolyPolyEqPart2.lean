module
public import Proofs.ArtinGalois.LogCotangentMvpolyPolyPred158

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial

def IsMvpolyPolyEqPred106 (A : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι ι' : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ → ∀ (ω : PolynomialRingsNs1216 ρ) (G : ω.PolynomialRingsNs1508), ω.IsMvpolyPolySumExistsPred →
    ω.Closed2 → (∀ b, ω.Λ b = ∅) → PolynomialRingsNs1504 g θ ρ ω → G.IsMvpolyPolyPropPred236 g θ →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ζ : Fin (r + 1) → K), ω.IsMvpolyPolyEqZeroPred o ζ →
    ∀ σ : ι' → MvPolynomial (Fin (r + 1)) k, Homogeneous2 σ → (∀ i, Sized2 g θ (σ i)) →
    ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
      [IsScalarTower k F E] [IsAlgClosure F E] (P : G.CoreArithmeticNs62 E) (n : ℕ) (z : Fin (r + 1) → F), P.ArtinGaloisNs2186 σ → n ≠ 0 →
      (n • P).ConvexMeasureNs74 (fun l => algebraMap F E (z l)) →
      ∃ (H : AddSubgroup (G.CoreArithmeticNs62 E)) (Q : G.CoreArithmeticNs62 E) (F' : IntermediateField F E) (_ : NumberField F')
        (y : Fin (r + 1) → F'), G.IsMvpolyPolyPropPred158 (A (g + finrank ℚ F)) H ∧ Q.ConvexMeasureNs74 (fun l => (y l : E)) ∧ P - Q ∈ H ∧
        (∀ b ∈ H, (Q + b).ArtinGaloisNs2186 σ) ∧ finrank F F' ≤ A (g + finrank ℚ F) ∧
        logHeight y ≤ A (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

end Corollaries.LogCotangent
