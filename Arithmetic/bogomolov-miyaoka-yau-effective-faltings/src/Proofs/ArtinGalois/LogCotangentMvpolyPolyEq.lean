module
public import Proofs.AbelianHeights.LogCotangentHomogeneous2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial GeneratedCotangent

namespace PolynomialRingsNs1216
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : PolynomialRingsNs1216 ρ)
  {K : Type} [Field K] [Algebra k K]

def IsMvpolyPolyEqZeroPred (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) : Prop :=
  ω.IsAbelianHeightsEqZeroPred8 o ξ ∧ IntermediateField.adjoin k (Set.range ξ) = ⊤ ∧
    ∀ (L : Type) [Field L] [Algebra k L] (P : ω.CoreArithmeticNs62 L) (q : MvPolynomial (Fin (r + 1)) k) (m : ℕ),
      q.IsHomogeneous m → aeval ξ q = 0 → aeval P.1.rep q = 0

def IsMvpolyPolyValExistsPred4 (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (σ : ι' → MvPolynomial (Fin (r + 1)) k) : Prop :=
  ∀ (O : ValuationSubring K) (b : Fin (r + 1)), (∀ c, algebraMap k K c ∈ O) → ξ b ≠ 0 → (∀ l, ξ l / ξ b ∈ O) →
    ∃ (i : ι') (w : List (Derivation k K K)), (∀ D ∈ w, ∀ a, ω.value_2 a o ξ D ∈ (algebraMap k K).range) ∧
      1 ≤ O.valuation (w.foldr (fun D f => D f) (aeval (fun l => ξ l / ξ b) (σ i)))

def CombinatoricsGraphNs10 (ξ : Fin (r + 1) → K) (s : MvPolynomial (Fin (r + 1)) k) : Prop :=
  ∀ b, ω.Λ b = ∅ → ξ b ≠ 0 → (RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) ⊔ Ideal.span {s}).IsRadical

def MvpolyPolyStruct128 (K : Type) [Field K] [Algebra k K] (σ : ι' → MvPolynomial (Fin (r + 1)) k) : Prop :=
  ∀ (L : Type) [Field L] [Algebra k L] (b : Fin (r + 1)) (x : Fin (r + 1) → L), ω.IsAbelianHeightsEqZeroPred8 b x →
    (∀ i, aeval x (σ i) = 0) → Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) + 2 ≤ Algebra.trdeg k K

end PolynomialRingsNs1216

def MvpolyPolyStruct364 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) [Finite ι] (ρ : ι → MvPolynomial (Fin (r + 1)) k),
    Homogeneous2 ρ → ∀ (ω : PolynomialRingsNs1216 ρ) (G : ω.PolynomialRingsNs1508), ω.IsMvpolyPolySumExistsPred → ω.Closed2 →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.IsMvpolyPolyEqZeroPred o ξ →
    ∀ (s : MvPolynomial (Fin (r + 1)) k) (e : ℕ), s.IsHomogeneous e → ω.CombinatoricsGraphNs10 ξ s → ω.IsMvpolyPolyValExistsPred4 o ξ (fun _ : Unit => s) →
    ∀ ε > (0 : ℝ), ∃ (q : MvPolynomial (Fin (r + 1)) k) (m : ℕ) (A : ℝ) (B : ℕ → ℝ), q.IsHomogeneous m ∧ aeval ξ q ≠ 0 ∧
      ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
        [IsScalarTower k F E] [IsAlgClosure F E] (z : Fin (r + 1) → F) (P : G.CoreArithmeticNs62 E),
        P.ConvexMeasureNs74 (fun l => algebraMap F E (z l)) →
        (∃ H : AddSubgroup (G.CoreArithmeticNs62 E), Infinite H ∧ ∀ b ∈ H, (P + b).ArtinGaloisNs2186 fun _ : Unit => q) ∨
          (e - ε) * logHeight z ≤ abelianHeightsDef_184 z (aeval z s) e + A * ω.IsPrimeSpectrumIdealNormIdealExistsPred14 z +
            B (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def MvpolyPolyStruct240 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) [Finite ι] (ρ : ι → MvPolynomial (Fin (r + 1)) k),
    Homogeneous2 ρ → ∀ (ω : PolynomialRingsNs1216 ρ) (G : ω.PolynomialRingsNs1508), ω.IsMvpolyPolySumExistsPred → ω.Closed2 →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.IsMvpolyPolyEqZeroPred o ξ →
    ∀ (ι' : Type) [Finite ι'] (σ : ι' → MvPolynomial (Fin (r + 1)) k) (e : ℕ), (∀ i, (σ i).IsHomogeneous e) →
    ω.MvpolyPolyStruct128 K σ → ω.IsMvpolyPolyValExistsPred4 o ξ σ →
    ∀ ε > (0 : ℝ), ∃ (q : MvPolynomial (Fin (r + 1)) k) (m : ℕ) (A : ℝ) (B : ℕ → ℝ), q.IsHomogeneous m ∧ aeval ξ q ≠ 0 ∧
      ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
        [IsScalarTower k F E] [IsAlgClosure F E] (z : Fin (r + 1) → F) (P : G.CoreArithmeticNs62 E),
        P.ConvexMeasureNs74 (fun l => algebraMap F E (z l)) →
        (∃ H : AddSubgroup (G.CoreArithmeticNs62 E), Infinite H ∧ ∀ b ∈ H, (P + b).ArtinGaloisNs2186 fun _ : Unit => q) ∨
          (e - ε) * logHeight z ≤ logHeight (fun i => aeval z (σ i)) + A * ω.IsPrimeSpectrumIdealNormIdealExistsPred14 z +
            B (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def MvpolyPolyStruct232 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) [Finite ι] (ρ : ι → MvPolynomial (Fin (r + 1)) k),
    Homogeneous2 ρ → ∀ (ω : PolynomialRingsNs1216 ρ) (_ : ω.PolynomialRingsNs1508), ω.IsMvpolyPolySumExistsPred → ω.Closed2 →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.IsMvpolyPolyEqZeroPred o ξ →
    (∀ b, ω.Λ b = ∅) → ∀ (ι' : Type) (σ : ι' → MvPolynomial (Fin (r + 1)) k), Homogeneous2 σ →
      (∃ i, aeval ξ (σ i) ≠ 0) → ω.IsMvpolyPolyValExistsPred4 o ξ σ

end Corollaries.LogCotangent
