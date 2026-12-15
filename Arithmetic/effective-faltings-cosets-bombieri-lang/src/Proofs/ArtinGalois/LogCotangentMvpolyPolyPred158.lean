module
public import Proofs.ArtinGalois.LogCotangentMvpolyPolyEq
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsEqPart2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial

def PolynomialRingsNs1216.PolynomialRingsNs1508.IsMvpolyPolyPropPred158 {k : Type} [Field k] [CharZero k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : PolynomialRingsNs1216 ρ} (G : ω.PolynomialRingsNs1508) (g : ℕ) {E : Type} [Field E] [Algebra k E]
    (H : AddSubgroup (G.CoreArithmeticNs62 E)) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (_ : Algebra E L) (_ : IsScalarTower k E L) (δ : G.CoreArithmeticNs62 L)
    (o : Fin (r + 1)) (b : Fin (r + 1) → L) (T : Finset (Fin (r + 1))), δ.ConvexMeasureNs74 b ∧ b o = 1 ∧
    AlgebraicIndependent E (fun t : T => b t) ∧ (∀ l, Arithmetic2.V.EffectiveForm.AlgOfSize g (fun t : T => b t) (b l)) ∧
    ∀ p : G.CoreArithmeticNs62 E, p ∈ H ↔ δ.Specialises E p

def PolynomialRingsNs1216.PolynomialRingsNs1508.IsMvpolyPolyPropPred236 {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : PolynomialRingsNs1216 ρ} (G : ω.PolynomialRingsNs1508) (g : ℕ) (θ : k) : Prop :=
  ∀ j l, ∃ q, Arithmetic2.V.EffectiveForm.Bounded2 g q ∧
    aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) q = G.law j l

def CosetListWith (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι ι' : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ → ∀ (ω : PolynomialRingsNs1216 ρ) (G : ω.PolynomialRingsNs1508), ω.IsMvpolyPolySumExistsPred →
    ω.Closed2 → PolynomialRingsNs1504 g θ ρ ω → G.IsMvpolyPolyPropPred236 g θ →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ζ : Fin (r + 1) → K), ω.IsMvpolyPolyEqZeroPred o ζ →
    ∀ σ : ι' → MvPolynomial (Fin (r + 1)) k, Homogeneous2 σ → (∀ i, Sized2 g θ (σ i)) →
    ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
      [IsScalarTower k F E] [IsAlgClosure F E] (z : Fin (r + 1) → F) (P : G.CoreArithmeticNs62 E),
      P.ConvexMeasureNs74 (fun l => algebraMap F E (z l)) → P.ArtinGaloisNs2186 σ →
      ∃ (H : AddSubgroup (G.CoreArithmeticNs62 E)) (Q : G.CoreArithmeticNs62 E) (F' : IntermediateField F E) (_ : NumberField F')
        (y : Fin (r + 1) → F'), G.IsMvpolyPolyPropPred158 (A g) H ∧ Q.ConvexMeasureNs74 (fun l => (y l : E)) ∧ P - Q ∈ H ∧
        (∀ b ∈ H, (Q + b).ArtinGaloisNs2186 σ) ∧ finrank F F' ≤ A g ∧
        logHeight y ≤ A g * ω.IsPrimeSpectrumIdealNormIdealExistsPred14 z + B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def PolynomialRingsNs904 : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k) (ω : PolynomialRingsNs1216 ρ)
    (G : ω.PolynomialRingsNs1508) (g : ℕ) (E : Type) [Field E] [Algebra k E], {H : AddSubgroup (G.CoreArithmeticNs62 E) | G.IsMvpolyPolyPropPred158 g H}.Finite

end Corollaries.LogCotangent
