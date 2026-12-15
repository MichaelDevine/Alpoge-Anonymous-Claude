import Proofs.WittSubspace.CoreArithmeticNs3806MatrixDetLog

noncomputable section
namespace Arithmetic2.Variants.CoreArithmeticNs3806
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module Arithmetic2.V Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 WittSubspaceNs70 Arithmetic2.AllDegreesForm
  Arithmetic2.AllDegreesForm.WittSubspaceNs612
open Arithmetic2.V.WittSubspaceNs60 (WittSubspaceNs468)

def IsMvpolyPolyPrimeLePred36 : Prop := ∀ (N n k a a' κ E : ℕ), 0 < n → ∀ G k' : ℕ,
  16 * (a + a' + κ + E + k + N + G + 4) ^ 3 ≤ k' →
  ∀ (p : ℕ) [Fact p.Prime] (α β σ μ : Type) [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : MvPolynomial α (WittSubspaceNs46 p)) (num : β → MvPolynomial α (WittSubspaceNs46 p)) (e : σ → α) (u : α) (mon : μ → σ →₀ ℕ)
    (τ : MvpolyPolyAbsStruct α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ), den.totalDegree ≤ N → Function.Injective mon →
    (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) → (∀ l, 0 ≤ τ l) → (∀ l, τ (.inl l) ≤ t) →
    (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) → WittSubspaceNs468 p _ n den num e u (τ ∘ .inl) γ' a a' κ E k →
    ((E + 1) * (N + 1) * (κ + 1) * (a' + 1) + a + k : ℕ) * t ≤ γ 0 → γ' ≤ γ 1 →
    ((E + 1) * (N + 1) * (κ + 1) * (a' + 1) + a + k : ℕ) * t + (a' + G) * s ≤ γ 2 → ∀ x : MvpolyPolyAbsStruct α β μ → WittSubspaceNs46 p,
      IsMvpolyPolyPropPred136 p n 3 k' x (mvpolyPolyAbsDef_8 den num e E mon) (IsAbsPropPred38 u) (IsAbsPropPred4 a G) τ γ →
      (eval (fun l => x (.inl (.inl l))) den * (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det).coeff 0 = 0

def ArtinGaloisDegreesNs : Prop := PolynomialRingsNs54 → IsMvpolyPolyPrimeLePred36

end Arithmetic2.Variants.CoreArithmeticNs3806
