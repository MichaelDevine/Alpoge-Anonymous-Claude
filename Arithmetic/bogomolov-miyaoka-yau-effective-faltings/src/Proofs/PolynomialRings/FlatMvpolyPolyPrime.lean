import Proofs.WittSubspace.AllDegreesFormCalculusWittSubspaceNs46Part2

open scoped BigOperators
noncomputable section
namespace Arithmetic2.Flat
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Module

def IsMvpolyPolyPrimeExistsPred78 (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (n s k Q : ℕ) (J : ℝ) : Prop :=
  ∀ (pl : ℕ → ι) (w : ℕ → 𝓞 F) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), 4 * idealFinrankLogDef_2 n F ≤ J →
    (∀ l, idealFinrankLogDef_2 n F ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ w j ∣ M ∧ logNorm (w j) ≤ J / 4 ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (logNorm (w j) / J)) →
    M ≠ 0 → logNorm M ≤ k * J → ∃ q : ℕ, q.Prime ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ (y : ι → 𝓞 F) (e : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ),
      (∀ l, SumStruct134 n (y l) ∧ e l * Real.log q ≤ τ l * J ∧ Q * (logHeightFinrankDef_2 (y l) - e l * Real.log q) ≤ J) →
      (∀ i, ArtinGaloisNs60 k Q J (ρ i) ∧ aeval (fun l => (y l : F) / (q : F) ^ e l) (ρ i) = 0) →
      (∀ j < s, y (pl j) = w j) →
      ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* WittSubspaceNs46 p), p ≠ q ∧ IsUnit (σ M) ∧ k < p ∧
        ∀ z : ι → WittSubspaceNs46 p, (∀ l, (q : WittSubspaceNs46 p) ^ e l * z l = σ (y l)) →
          IsMvpolyPolyPropPred136 p n s k z (fun i => MvPolynomial.map (Int.castRingHom (WittSubspaceNs46 p)) (ρ i)) pl g τ γ

def FinrankLogCardStruct2 (E n a : ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (s k : ℕ) (J : ℝ), Fintype.card ι ≤ a →
    Fintype.card κ ≤ a → s ≤ a → a ≤ k → B k * (1 + Real.log (finrank ℚ F)) ^ E ≤ J → IsMvpolyPolyPrimeExistsPred78 F ι κ n s k (B k) J

end Arithmetic2.Flat
