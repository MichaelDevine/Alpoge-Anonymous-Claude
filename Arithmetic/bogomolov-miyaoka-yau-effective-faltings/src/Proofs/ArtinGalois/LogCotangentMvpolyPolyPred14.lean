import Proofs.PolynomialRings.LogCotangentSubmodulePrimeSubmodule
import Proofs.ArtinGalois.LogCotangentMvpolyPolyPred158

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial

def PolynomialRingsNs1216.PolynomialRingsNs1508.IsMvpolyPolyPropPred14 {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : PolynomialRingsNs1216 ρ} (G : ω.PolynomialRingsNs1508) (N : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [Algebra k L] (O : ValuationSubring L), (N : L)⁻¹ ∈ O →
    ∀ (n : ℕ) (P : G.CoreArithmeticNs62 L) x y, n ≠ 0 → P.ConvexMeasureNs74 x → (n • P).ConvexMeasureNs74 y →
      (∃ o, ω.Λ o = ∅ ∧ y o ≠ 0 ∧ ∀ l, y l / y o ∈ O) → ∃ o, ω.Λ o = ∅ ∧ x o ≠ 0 ∧ ∀ l, x l / x o ∈ O

def MvpolyPolyStruct132 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k) (ω : PolynomialRingsNs1216 ρ)
    (G : ω.PolynomialRingsNs1508), G.IsSubmodulePrimeSubmoduleExistsPred → ∃ N₀, N₀ ≠ 0 ∧ ∀ N, N ≠ 0 → N₀ ∣ N → G.IsMvpolyPolyPropPred14 N

def IsMvpolyPolyCardNeZeroPred (A : ℕ → ℕ) : Prop :=
  ∀ (g N : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι ι' : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ → ∀ (ω : PolynomialRingsNs1216 ρ) (G : ω.PolynomialRingsNs1508), ω.IsMvpolyPolySumExistsPred →
    ω.Closed2 → N ≠ 0 → N.primeFactors.card ≤ g → G.IsMvpolyPolyPropPred14 N → PolynomialRingsNs1504 g θ ρ ω → G.IsMvpolyPolyPropPred236 g θ →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ζ : Fin (r + 1) → K), ω.IsMvpolyPolyEqZeroPred o ζ →
    ∀ σ : ι' → MvPolynomial (Fin (r + 1)) k, Homogeneous2 σ → (∀ i, Sized2 g θ (σ i)) →
    ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
      [IsScalarTower k F E] [IsAlgClosure F E] (P : G.CoreArithmeticNs62 E) (n : ℕ) (z : Fin (r + 1) → F), P.ArtinGaloisNs2186 σ → n ≠ 0 →
      (n • P).ConvexMeasureNs74 (fun l => algebraMap F E (z l)) →
      (∀ w : FinitePlace F, w N = 1 → ∃ b, ω.Λ b = ∅ ∧ ∀ l, w (z l) ≤ w (z b)) →
      ∃ (H : AddSubgroup (G.CoreArithmeticNs62 E)) (Q : G.CoreArithmeticNs62 E) (F' : IntermediateField F E) (_ : NumberField F')
        (y : Fin (r + 1) → F'), G.IsMvpolyPolyPropPred158 (A (g + finrank ℚ F)) H ∧ Q.ConvexMeasureNs74 (fun l => (y l : E)) ∧ P - Q ∈ H ∧
        (∀ b ∈ H, (Q + b).ArtinGaloisNs2186 σ) ∧ finrank F F' ≤ A (g + finrank ℚ F) ∧
        logHeight y ≤ A (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)| + Real.log N)

end Corollaries.LogCotangent
