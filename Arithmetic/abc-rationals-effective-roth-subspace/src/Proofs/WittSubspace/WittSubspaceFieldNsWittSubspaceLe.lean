import Proofs.WittSubspace.WittSubspaceNs696WittWittTeichmullerCoeff
import Proofs.WittSubspace.WittSubspaceNs696WittMatrix12

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696.WittSubspaceFieldNs
open Arithmetic2 Arithmetic2.Roth Arithmetic2.Roth.Subspace2
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2
open scoped ENNReal

def IsWittSubspaceLePred88 (p : ℕ) {m : ℕ} (α : Fin (m + 1) → ℕ) : ℕ := ∑ j : Fin (m + 1), p ^ (j : ℕ) * α j

def expSumDef_2 (p m : ℕ) (θ c : ℝ) : ℝ≥0∞ :=
  ∑' α : Fin (m + 1) → ℕ, ENNReal.ofReal (Real.exp (-(c * IsWittSubspaceLePred88 p α / (θ * p ^ m))))

def IsExpNeZeroPred2 : Prop := ∀ (p m : ℕ) (θ c : ℝ), 2 ≤ p → 0 < θ → 0 < c → expSumDef_2 p m θ 1 ≠ 0 ∧
    expSumDef_2 p m θ 1 ≠ ⊤ ∧
  expSumDef_2 p m θ c ≤ ENNReal.ofReal (Real.exp (2 * c / θ) / c ^ (m + 1)) * expSumDef_2 p m θ 1

def IsNcardAbsSumExistsPred : Prop := ∀ (p N q b X m : ℕ) (θ : ℝ), 2 ≤ p → 1 ≤ N → 8 * (q + 1) * N ≤ 2 ^ b →
    16 ≤ X →
  m + 1 = X ^ 2 * (2 * b) → 8 * (N : ℝ) ≤ θ → ∃ S : ℕ, (S : ℝ) ≤
      N * (m + 1) * (1 + 2 / X) * θ * p ^ m ∧
    q * ∑ i : Fin N, Set.ncard {a : Fin N → Fin (m + 1) → ℕ | ∑ k, IsWittSubspaceLePred88 p (a k) = S ∧
        (IsWittSubspaceLePred88 p (a i) : ℝ) < (m + 1) * (1 - 1 / X) * θ * p ^ m} <
      Set.ncard {a : Fin N → Fin (m + 1) → ℕ | ∑ k, IsWittSubspaceLePred88 p (a k) = S}

def IsWittMatrixPrimeExistsPred4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (N q b X m : ℕ) (θ : ℝ)
    (MatrixLinearNs730 : Fin q → Matrix (Fin N) (Fin N) (WittVector p K)), 1 ≤ N → 8 * (q + 1) * N ≤ 2 ^ b →
             16 ≤ X →
    m + 1 = X ^ 2 * (2 * b) → 8 * (N : ℝ) ≤ θ →
    ∃ (P₀ : CoreArithmeticNs16 K fun _ : Fin N => m + 1) (γ : ℝ), P₀ ≠ 0 ∧
        P₀ ∈ submoduleAbsDef_16 p (fun _ : Fin N => m + 1) K 1 γ ∧
      γ ≤ N * (m + 1) * (1 + 2 / X) * θ ∧ ∀ f i,
          ev K (fun _ : Fin N => m + 1) (wittMatrixDef_12 p K m N (MatrixLinearNs730 f)) P₀ ∈
        IsSubmoduleAbsLePred4 p (fun _ : Fin N => m + 1) K (wittSubspaceDef_564 {i}) ((m + 1) * (1 - 1 / X) * θ)

def LinIndepMatrixDetStruct2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι]
      (N m r c : ℕ)
    (u : Fin N → ι) (W : ArtinGaloisNs1088 p (Fin N) (CoreArithmeticNs16 K fun _ : ι => m + 1)) (Q : CoreArithmeticNs16 K fun _ : Fin N => m + 1)
    (γ : ℝ), m ≤ r →
    (∀ k, ∀ l < m + 1, (W k).coeff l ∈ IsSubmoduleAbsLePred p (fun _ : ι => m + 1) K 1
        ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1))) →
    Q ∈ IsSubmoduleAbsLePred p (fun _ : Fin N => m + 1) K 1 γ →
        (∀ k, Q ∈ IsSubmoduleAbsLePred4 p (fun _ : Fin N => m + 1) K (wittSubspaceDef_564 {k}) c) →
    ∃ Q' ∈ IsSubmoduleAbsLePred p (fun _ : ι => m + 1) K 1 ((r + 1) * γ),
      ev K (fun _ : Fin N => m + 1) (fun k => threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K (u k) ^ r * W k) Q =
        (∏ k, IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K (X (u k)) ^ ((r - m) * c)) * Q'

def _root_.ExplicitBounds.WittSubspaceNs696.IsWittTeichmullerPrimeLePred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [CharP S p] (r m : ℕ), m ≤ r →
      ∀ (u : WittVector p S),
    ∀ j ≤ m, (u ^ r).coeff j = (WittVector.teichmuller p
        (u.coeff 0) ^ (r - m) * wittTeichmullerCoeffDef_8 p r m u).coeff j

def IsWittSubspaceEqPred80 : Prop := IsWittTeichmullerPrimeLePred → LinIndepMatrixDetStruct2
def IsWittSubspaceEqPred1422 : Prop := IsExpNeZeroPred2 → IsNcardAbsSumExistsPred
def IsWittSubspaceEqPred1438 : Prop := IsNcardAbsSumExistsPred → IsWittMatrixPrimeExistsPred4

end ExplicitBounds.WittSubspaceNs696.WittSubspaceFieldNs
