module
public import Proofs.WittSubspace.WittSubspaceNs1034PolynomialRingsNs2130

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.WittSubspaceNs612.WittSubspaceNs1034
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module AbcStatement Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 Arithmetic2.V.WittSubspaceNs60
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2 discrLogAbsDef_6)
open Arithmetic2.V (abelianHeightsDef_36)

def IsMvpolyPolyEqPred4 : Prop := ∀ (γ α R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (c : γ → R) (x : α → R)
  (g : MvPolynomial (γ ⊕ α) ℤ), eval (f ∘ x) (specialize (f ∘ c) g) = f (abelianHeightsDef_36 c x g)

def WittSubspaceNs260 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (α β : Type)
  (den : MvPolynomial α (WittVector p K)) (x : α → WittVector p K), 0 < n → (eval x den).coeff 0 ≠ 0 →
    coeffDef_64 p K n (β := β) den ≠ 0

def IsWittMvpolyPolyExistsPred36 : Prop := ∀ (d N n k a a' κ E : ℕ), 0 < n → ∃ c₀ : ℕ, ∀ G : ℕ → ℕ, ∃ k₀ : ℕ, ∀ k' ≥ k₀,
  ∀ (γ α β σ μ : Type) [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (mon : μ → σ →₀ ℕ) (τ : MvpolyPolyAbsStruct α β μ → ℝ)
    (γ' t s : ℝ) (h_step_hyp_9052 : ℕ → ℝ) (F : Type) [Field F] [NumberField F] (c : γ → 𝓞 F) (x : MvpolyPolyAbsStruct α β μ → 𝓞 F)
    (p : ℕ) [Fact p.Prime] (ϕ : Fin d → (𝓞 F →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))),
    (∀ y, ∏ i, ϕ i y = ((Algebra.norm ℤ y : ℤ) : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) →
    (∀ i, (specialize (ϕ i ∘ c) den).totalDegree ≤ N) → Function.Injective mon →
    (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ t) → (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) →
    (∀ i, WittSubspaceNs468 p (MatrixLinearNs370.AlgClosureLoc6 p) n (specialize (ϕ i ∘ c) den) (fun l => specialize (ϕ i ∘ c) (num l)) e u
      (τ ∘ .inl) γ' a a' κ E k) →
    d * (γ' + E * τ (.inr (.inl 1))) ≤ h_step_hyp_9052 0 →
    (∀ j < d, c₀ * t + ∑ i ∈ Finset.range (j + 1), ((a' + G i) * s + G i * (d - 1) * τ (.inr (.inl 3))) ≤
      h_step_hyp_9052 (j + 1)) →
    (∀ Q ∈ null (ι := MvpolyPolyAbsStruct α β μ × Fin d) (κ := (β ⊕ Bool ⊕ μ × μ) × Fin d) (φ := Unit) p (MatrixLinearNs370.AlgClosureLoc6 p) n k'
        (fun q => eval₂ ((WittVector.map C).comp (ϕ q.2))
          (fun l => threeSiteGhzOrWittVar p (fun _ : MvpolyPolyAbsStruct α β μ × Fin d => n) (MatrixLinearNs370.AlgClosureLoc6 p) (l, q.2))
          (mvpolyPolyAbsDef_8 (specialize c den) (fun l => specialize c (num l)) e u a E mon q.1))
        (fun q => τ q.1) h_step_hyp_9052
        (fun j _ => (∏ i, IsPolynomialRingsExistsPred102 p _ (MatrixLinearNs370.AlgClosureLoc6 p) (X (.inr (.inl (if j = 0 then 2 else 3)), i))) ^
          (if j = 0 then 1 else G (j - 1))) (d + 1),
      ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun q => ϕ q.2 (x q.1)) Q = 0) →
    (p : ℤ) ∣ Algebra.norm ℤ (x (.inr (.inl 1)) * abelianHeightsDef_36 c (fun l => x (.inl (.inl l))) den * x (.inr (.inl 3)) *
      (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det)

def IsWittSubspaceEqPred1274 : Prop :=
  ArtinGaloisNs2402 → WittPrimeCoeffStruct → IsMvpolyPolyEqPred62 → IsMvpolyPolyEqPred4 → IsWittMvpolyPolyExistsPred36

end Arithmetic2.Variants.WittSubspaceNs612.WittSubspaceNs1034
