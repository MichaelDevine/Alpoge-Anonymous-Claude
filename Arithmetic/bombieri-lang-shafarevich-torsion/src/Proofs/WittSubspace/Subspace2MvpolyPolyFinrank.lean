module
public import Proofs.PolynomialRings.Arithmetic2PolynomialRings1122

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Arithmetic2

def IsMvpolyPolyFinrankExistsPred32 (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k J₀ Q : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (M : ℤ), J₀ ≤ J → Q * (1 + Real.log |(discr F : ℝ)|) ≤ J →
    (∀ l, Real.log (max 1 (house (z l : F))) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (ρ i).totalDegree ≤ k ∧ (∀ a, Q * Real.log (max 1 (house (((ρ i).coeff a : 𝓞 F) : F))) ≤ J) ∧
      eval z (ρ i) = 0) →
    (∀ j < s, g j ≤ k ∧ artinGaloisDef (Algebra.norm ℤ (z (u j))) ≤ k * J ∧ 0 ≤ γ j ∧
      γ j + 1 / k ≤ g j * (artinGaloisDef (Algebra.norm ℤ (z (u j))) / J)) →
    M ≠ 0 → artinGaloisDef M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : Fin d → (𝓞 F →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) ∧
      ∀ G ∈ null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (MatrixLinearNs370.AlgClosureLoc6 p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
          (fun l => threeSiteGhzOrWittVar p (fun _ : ι × Fin d => n) (MatrixLinearNs370.AlgClosureLoc6 p) (l, q.2)) (ρ q.1)) (fun q => τ q.1) γ
        (fun j _ => (∏ i, IsPolynomialRingsExistsPred102 p _ _ (X (u j, i))) ^ g j) s,
        ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) G = 0

def IsCardLePred42 (B : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    d ≤ k → 0 < n → n ≤ k → s ≤ k → MvpolyPolyDiscrStruct4 d ι κ n s k (B k) (B k)

def IsWittSubspaceLtPred56 : Prop :=
  ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k J₀ Q : ℕ), 0 < k →
    MvpolyPolyDiscrStruct4 d ι κ n s (5 * k ^ 2) J₀ Q → IsMvpolyPolyFinrankExistsPred32 d ι κ n s k J₀ Q

def kappa31 (B blockSize : ℕ → ℕ) (k : ℕ) : ℕ := (B (blockSize k) + 1) * (blockSize k + 1)

def IsWittSubspaceEqPred1494 : Prop :=
  ∀ B blockSize : ℕ → ℕ, IsCardLePred14 B → IsCardLePred122 blockSize → IsCardLePred42 (kappa31 B blockSize)

end Arithmetic2.Roth.Subspace2
