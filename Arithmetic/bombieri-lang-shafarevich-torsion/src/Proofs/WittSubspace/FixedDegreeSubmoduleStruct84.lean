import Proofs.WittSubspace.FixedDegreeWittSubspaceNs8

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166 wittMvpolyPolyDef_6 IsConvexMeasureLePred100)
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2 ArtinGaloisNs544)

def SubmoduleStruct84 : Prop := ∀ (K S φ : Type) [Field K] [CommRing S] [Algebra K S] (𝒪 𝓡 : Submodule K S)
  (𝓕 : ℕ → φ → Submodule K S) (len : ℕ) (G : ℕ → Set S), (1 : S) ∈ 𝒪 →
  (∀ a < len, G a ⊆ 𝒪 ∧ ∀ f, G a ⊆ 𝓕 a f ⊔ (Submodule.span K (⋃ b < a, G b) ⊔ 𝓡) * 𝒪) →
  (1 : S) ∈ (Submodule.span K (⋃ b < len, G b) ⊔ 𝓡) * 𝒪 → CoreArithmeticNs114 𝒪 𝓡 𝓕 len

def MatrixLinearNs1548 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K σ ν : Type) [Field K] [CharP K p] [Fintype ν]
  [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (θ θ' k k' : ℕ) (Q : MatrixLinearNs166 K (m + 1) (σ ⊕ ν)),
  θ' ≤ θ → k ≤ k' → IsWittMvpolyPropPred4 p m ρ θ k Q → IsWittMvpolyPropPred4 p m ρ θ' k' Q

def IsPrimeEqPred118 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K S ι : Type) [Field K] [CommRing S] [Algebra K S]
  [Fintype ι] [DecidableEq ι] (x : ArtinGaloisNs1088 p ι S) (Q : MatrixLinearNs166 K (m + 1) ι), mvpolyPolyDerivDef_50 p m x 1 Q = shift p m x Q

def MatrixLinearNs532 : Prop := CombinatoricsGraphNs30.IsWittPrimeMonoMemPred → PolynomialRingsNs2118 → ∀ (p : ℕ) [Fact p.Prime] (m Γ θ c d : ℕ) (K S ι κ η : Type) [Field K] [CharP K p]
  [CommRing S] [Algebra K S] [Fintype κ] [DecidableEq κ] (Q : MatrixLinearNs166 K (m + 1) ι) (x : ArtinGaloisNs1088 p ι S)
  (ν : Matrix ι κ (WittVector p S)) (a : Matrix κ κ (WittVector p S)) (A : Finset κ) (w : η → WittVector p S)
  (𝔅 : Submodule K S), 2 * m + 2 ≤ Γ → (∀ i k, ArtinGaloisNs544 p K (m + 1) w c (a i k)) →
  (∀ i k, i ∉ A → k ∈ A → a i k = 0) →
  (∀ I : CombinatoricsGraphNs4 fun _ : κ => m + 1, index p m Γ I < θ * p ^ m → ∑ i ∈ Aᶜ, absDef_436 p I i < d →
    (mvpolyPolyDerivDef_50 p m x ν Q).coeff I ∈ 𝔅) →
  ∀ I : CombinatoricsGraphNs4 fun _ : κ => m + 1, index p m Γ I < θ * p ^ m → ∑ i ∈ Aᶜ, absDef_436 p I i < d →
    (mvpolyPolyDerivDef_50 p m x (ν * a) Q).coeff I ∈ 𝔅 * wittSubmoduleWittDef_2 p K (m + 1) w (c * θ : ℕ)

end Arithmetic2.FixedDegree
