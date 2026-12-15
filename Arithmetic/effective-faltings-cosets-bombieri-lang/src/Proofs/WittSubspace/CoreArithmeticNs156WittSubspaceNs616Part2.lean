module
public import Proofs.WittSubspace.CoreArithmeticNs156Matrix690Part2

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

def WittSubspaceNs616 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m q : ℕ) (θ : Fin q → WittVector p K) (r : ℕ) (l T s : ℝ)
    (P : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))) (I : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))),
    P ∈ IsWittSubmoduleWittLePred2 p K m θ r l T s → 2 * (m + 1) * deg_ne_lem p 1 I ≤ T → D p K I P ∈ IsWittSubmoduleWittLePred2 p K m θ r l T (s + 1)

def WittSubspaceNs294 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m q : ℕ) (θ : Fin q → WittVector p K) (r : ℕ) (l T s : ℝ)
    (P : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))), P ∈ IsWittSubmoduleWittLePred2 p K m θ r l T s → P ≠ 0 →
    ∃ (P₁ : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))) (γ : ℝ), P₁ ≠ 0 ∧ P₁ ∈ IsWittSubmoduleWittLePred2 p K m θ r l T s ∧ P₁ ∈ submoduleAbsDef_16 p _ K 1 γ

def MatrixLinearNs2590 : Prop :=
  ∀ q s m l κ : ℕ, IsPrimeExistsPred152 q s m l → IsMvpolyPolyPrimeExistsPred28 (2 * m) (2 * (8 * (m + 1) ^ 2 * (l + s))) κ →
    IsWittMvpolyPolyExistsPred10 q (s + 1) l m κ

end Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156
