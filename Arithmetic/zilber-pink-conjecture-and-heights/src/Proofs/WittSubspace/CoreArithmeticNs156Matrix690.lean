module
public import Proofs.WittSubspace.WittSubspaceNs82TargetCoeffSum4
public import Foundations.WittJets.WittJetPolynomialsWittPolynomialRingsNs1934
public import Proofs.WittSubspace.WittSubspaceNs1048MvpolyPoly646Part2

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

def matrixDef_690 {A : Type} [CommRing A] (θ : A) : Matrix (Fin 2) (Fin 2) A := !![0, 1; 1, θ]

def IsWittMatrixPrimeExistsPred (n q c m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (T : ℕ), (m + 1) * (m + 2) * p ^ m ≤ T → ∀ (k : Type) [Field k] [CharP k p]
    (B' : Fin q → Matrix (Fin n) (Fin n) (WittVector p k)), ∃ P, WittJetPolynomials.IsValidWittAuxiliaryPolynomial B' m (l * T) ((l + c) * T) T P

def IsPrimeExistsPred152 (q s m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (θ : Fin q → WittVector p K) (r T : ℕ),
    r < p → (m + 1) * (m + 2) ≤ T → ∃ P, P ≠ 0 ∧ P ∈ IsWittSubmoduleWittLePred2 p K m θ r l T s

def IsMvpolyPolyPrimeExistsPred28 (m N₁ κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], κ < p → ∀ (K : Type) [Field K] [CharP K p] (Q : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))) (γ : ℝ),
    Q ≠ 0 → Q ∈ submoduleAbsDef_16 p _ K 1 γ → γ ≤ N₁ → ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      IsPolynomialRingsExistsPred102 p _ K h ∈ IsIdealSuppAbsExistsPred p (2 * ((2 : ℕ) * m) + 1 + (2 : ℕ)) Q

def wittSubspaceDef_62 (q : ℕ) : ℕ := q + 4

def wittSubspaceDef_584 (q : ℕ) : ℕ := 3 * q + 16

def wittSubspaceDef_688 (q : ℕ) : ℕ := wittSubspaceDef_62 q + 1 + 2 * wittSubspaceDef_584 q

def wittSubspaceDef_768 (q : ℕ) : ℕ := wittSubspaceDef_688 q + 3

def wittSubspaceDef_748 (q l : ℕ) : ℕ := 4 ^ ((l + wittSubspaceDef_62 q + 1) / 2) - 1

def mvpolyPolyDef_960 (q l : ℕ) : ℕ :=
  (2 * (8 * (wittSubspaceDef_748 q l + 1) ^ 2 * (l + (wittSubspaceDef_688 q + 2))) + 1) ^ (4 * wittSubspaceDef_748 q l + 2)

end Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156
