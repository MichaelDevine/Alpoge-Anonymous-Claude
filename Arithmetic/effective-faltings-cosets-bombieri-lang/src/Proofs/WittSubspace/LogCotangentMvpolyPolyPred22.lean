module
public import Proofs.ArtinGalois.LogCotangentMvpolyPolyPred158

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial GeneratedCotangent

def PolynomialRingsNs1216.IsMvpolyPolyPropPred22 {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : PolynomialRingsNs1216 ρ) {K : Type} [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) : Prop :=
  ∀ D : Derivation k K K, (∀ a, ω.value_2 a o ξ D ∈ (algebraMap k K).range) →
    ∀ b l, D (ξ l / ξ b) ∈ Algebra.adjoin k (Set.range fun j => ξ j / ξ b)

def IsMvpolyPolyEqPred10 (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ → ∀ (ω : PolynomialRingsNs1216 ρ) (G : ω.PolynomialRingsNs1508), ω.IsMvpolyPolySumExistsPred →
    ω.Closed2 → PolynomialRingsNs1504 g θ ρ ω →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.IsMvpolyPolyEqZeroPred o ξ →
    ω.IsMvpolyPolyPropPred22 o ξ → ∀ (s : MvPolynomial (Fin (r + 1)) k) (e : ℕ), s.IsHomogeneous e → Sized2 g θ s →
    ω.CombinatoricsGraphNs10 ξ s → ω.IsMvpolyPolyValExistsPred4 o ξ (fun _ : Unit => s) →
    ∃ (q : MvPolynomial (Fin (r + 1)) k) (m : ℕ), Sized2 (A g) θ q ∧ q.IsHomogeneous m ∧ aeval ξ q ≠ 0 ∧
      ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
        [IsScalarTower k F E] [IsAlgClosure F E] (z : Fin (r + 1) → F) (P : G.CoreArithmeticNs62 E),
        P.ConvexMeasureNs74 (fun l => algebraMap F E (z l)) →
        (∃ H : AddSubgroup (G.CoreArithmeticNs62 E), Infinite H ∧ ∀ b ∈ H, (P + b).ArtinGaloisNs2186 fun _ : Unit => q) ∨
          (e - 1 / (g + 1) : ℝ) * logHeight z ≤ abelianHeightsDef_184 z (aeval z s) e + A g * ω.IsPrimeSpectrumIdealNormIdealExistsPred14 z +
            B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def IsMvpolyPolyEqPred44 (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ → ∀ (ω : PolynomialRingsNs1216 ρ) (G : ω.PolynomialRingsNs1508), ω.IsMvpolyPolySumExistsPred →
    ω.Closed2 → PolynomialRingsNs1504 g θ ρ ω →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.IsMvpolyPolyEqZeroPred o ξ →
    ω.IsMvpolyPolyPropPred22 o ξ → ∀ (ι' : Type) [Fintype ι'] (σ : ι' → MvPolynomial (Fin (r + 1)) k) (e : ℕ),
    (∀ i, (σ i).IsHomogeneous e) → Fintype.card ι' ≤ g → (∀ i, Sized2 g θ (σ i)) → ω.MvpolyPolyStruct128 K σ → ω.IsMvpolyPolyValExistsPred4 o ξ σ →
    ∃ (q : MvPolynomial (Fin (r + 1)) k) (m : ℕ), Sized2 (A g) θ q ∧ q.IsHomogeneous m ∧ aeval ξ q ≠ 0 ∧
      ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
        [IsScalarTower k F E] [IsAlgClosure F E] (z : Fin (r + 1) → F) (P : G.CoreArithmeticNs62 E),
        P.ConvexMeasureNs74 (fun l => algebraMap F E (z l)) →
        (∃ H : AddSubgroup (G.CoreArithmeticNs62 E), Infinite H ∧ ∀ b ∈ H, (P + b).ArtinGaloisNs2186 fun _ : Unit => q) ∨
          (e - 1 / (g + 1) : ℝ) * logHeight z ≤ logHeight (fun i => aeval z (σ i)) + A g * ω.IsPrimeSpectrumIdealNormIdealExistsPred14 z +
            B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def IsFinrankSumExistsPred {F n ι' : Type} [Field F] [NumberField F] (e : ℕ) (x : n → F) (t : ι' → F) (V : Finset (FinitePlace F)) :
    ℝ :=
  ∑ v : InfinitePlace F, v.mult * Real.log ((⨆ l, v (x l)) ^ e / ⨆ i, v (t i)) +
    ∑ w ∈ V, Real.log ((⨆ l, w (x l)) ^ e / ⨆ i, w (t i))

def IsDiscrFinrankLogExistsPred20 (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ → ∀ (ω : PolynomialRingsNs1216 ρ) (G : ω.PolynomialRingsNs1508), ω.IsMvpolyPolySumExistsPred →
    ω.Closed2 → (∀ b, ω.Λ b = ∅) → PolynomialRingsNs1504 g θ ρ ω → G.IsMvpolyPolyPropPred236 g θ →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.IsMvpolyPolyEqZeroPred o ξ →
    ∀ (ι' : Type) [Fintype ι'] (σ : ι' → MvPolynomial (Fin (r + 1)) k) (e : ℕ), (∀ i, (σ i).IsHomogeneous e) →
    Fintype.card ι' ≤ g → (∀ i, Sized2 g θ (σ i)) →
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F), z ≠ 0 → (∀ i, aeval z (ρ i) = 0) →
      (∃ i, aeval z (σ i) ≠ 0) → ∀ V : Finset (FinitePlace F),
      IsFinrankSumExistsPred e z (fun i => aeval z (σ i)) V ≤ (1 / (g + 1) : ℝ) * logHeight z +
        A g * ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) +
          B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def MvpolyPolyStruct224 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k),
    Homogeneous2 ρ → ∀ (ω : PolynomialRingsNs1216 ρ) (_ : ω.PolynomialRingsNs1508), ω.IsMvpolyPolySumExistsPred → ω.Closed2 →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.IsMvpolyPolyEqZeroPred o ξ →
      (∀ b, ω.Λ b = ∅) → ω.IsMvpolyPolyPropPred22 o ξ

end Corollaries.LogCotangent
