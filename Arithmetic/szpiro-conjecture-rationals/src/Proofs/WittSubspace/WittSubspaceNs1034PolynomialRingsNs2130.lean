module
public import Proofs.WittSubspace.WittSubspaceNs60Specialize

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.WittSubspaceNs612.WittSubspaceNs1034
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module AbcStatement Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 Arithmetic2.V.WittSubspaceNs60
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2 discrLogAbsDef_6)

def PolynomialRingsNs2130 : Prop := ∀ (σ μ : Type) [Fintype μ] (κ : ℕ) (mon : μ → σ →₀ ℕ), Function.Injective mon →
  (∀ b, Finsupp.degree (mon b) = κ) → ∀ (F : Type) [Field F] [NumberField F] (y : σ → 𝓞 F) (L : ℝ) (c : μ → 𝓞 F),
    0 ≤ L → (∀ b, logHeightFinrankDef_2 (c b) ≤ L) → c ≠ 0 → ∑ b, c b * (mon b).prod (fun j m => y j ^ m) = 0 → CoreArithmeticNs596 κ L y

def WittPrimeCoeffStruct : Prop := ∀ (F : Type) [Field F] [NumberField F] (d p : ℕ) [Fact p.Prime]
  (σ : Fin d → (𝓞 F →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) (x : 𝓞 F),
  (∀ y, ∏ i, σ i y = ((Algebra.norm ℤ y : ℤ) : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) → ¬ (p : ℤ) ∣ Algebra.norm ℤ x →
    ∀ i, (σ i x).coeff 0 ≠ 0

def IsMvpolyPolyEqPred62 : Prop :=
  (∀ (α β σ μ R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (den : MvPolynomial α R)
    (num : β → MvPolynomial α R) (e : σ → α) (u : α) (a E : ℕ) (mon : μ → σ →₀ ℕ) (q : β ⊕ Bool ⊕ μ × μ),
    map f (mvpolyPolyAbsDef_8 den num e u a E mon q) = mvpolyPolyAbsDef_8 (map f den) (fun l => map f (num l)) e u a E mon q) ∧
  ∀ (γ α R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (c : γ → R) (g : MvPolynomial (γ ⊕ α) ℤ),
    specialize (f ∘ c) g = map f (specialize c g)

def ExpStruct26 : Prop := ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (D : 𝓞 F) (T : ℝ), D ≠ 0 → logHeightFinrankDef_2 D ≤ T → ∃ ζ : 𝓞 F, ζ ≠ 0 ∧ logHeightFinrankDef_2 ζ ≤ d * T + C * discrLogAbsDef_6 F ∧
    logHeightFinrankDef_2 (ζ * D) ≤ T + C * discrLogAbsDef_6 F ∧ d * T ≤ artinGaloisDef (Algebra.norm ℤ (ζ * D)) + C * discrLogAbsDef_6 F

def IsWittSubspaceEqPred862 : Prop := InfPlaceFinrankLogStruct4 → WittSubspaceNs124 → ExpStruct26

end Arithmetic2.Variants.WittSubspaceNs612.WittSubspaceNs1034
