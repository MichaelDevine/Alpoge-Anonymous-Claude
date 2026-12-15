import Proofs.CoreArithmetic.CoreArithmeticNs156CoreArithmetic2210
import Foundations.TensorSpectrum.WittJetPolynomialsFinPlaceLogPart2
import Foundations.WittJets.WittJetPolynomialsPolyPolynomialRings952Part2

open MvPolynomial
open scoped ENNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs156
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

def IsSumExistsPred48 (n q c m l : ℕ) : Prop :=
  ∀ p : ℕ, 0 < p → ∀ T : ℕ, (m + 1) * (m + 2) * p ^ m ≤ T → ∃ x : ℝ≥0∞, 0 < x ∧ x < 1 ∧
    (q : ℝ≥0∞) * (∑ i : Fin n, WittJetPolynomials.mass_2 (m := m) x (WittJetPolynomials.wittSubspaceDef_598 p) (fun a => WittJetPolynomials.CombinatoricsGraphNs4.wt (WittJetPolynomials.wittSubspaceDef_654 p i) a < l * T)
      + ∑ i : Fin n, WittJetPolynomials.mass_2 (m := m) x (WittJetPolynomials.wittSubspaceDef_598 p) (fun a => (l + c) * T < WittJetPolynomials.CombinatoricsGraphNs4.wt (WittJetPolynomials.wittSubspaceDef_654 p i) a)
      + ∑' e : Fin n → ℕ, ∑ i0 : Fin n, WittJetPolynomials.mass_2 (m := m) x (WittJetPolynomials.wittSubspaceDef_308 p)
          (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ (l + c) * T + 2 * T * ∑ i, e i < WittJetPolynomials.CombinatoricsGraphNs4.wt (WittJetPolynomials.wittSubspaceDef_1018 p i0) a))
    < WittJetPolynomials.mass_2 (n := n) (m := m) x (WittJetPolynomials.wittSubspaceDef_598 p) (fun _ => True)

def IsWittSubspaceLePred104 (n q b c' : ℕ) : Prop :=
  8 * q * n ≤ 2 ^ b → 8 * q * n * 2 ^ n * 2 ^ ((b + 1) * n) ≤ 2 ^ c' →
    ∀ l : ℕ, IsSumExistsPred48 n q (b + 1 + 2 * c') (coreArithmeticDef_2210 b l) l
def IsArtinGaloisEqPred1396 : Prop := ∀ n q b c' : ℕ, IsWittSubspaceLePred104 n q b c'

def IsWittMatrixPrimeExistsPred6 (n q c m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (T : ℕ), (m + 1) * (m + 2) * p ^ m ≤ T → ∀ (k : Type) [Field k] [CharP k p]
    (B' : Fin q → Matrix (Fin n) (Fin n) (WittVector p k)), ∃ P, WittJetPolynomials.IsValidWittAuxiliaryPolynomial B' m (l * T) ((l + c) * T) T P

def IsWittSubspaceEqPred1352 : Prop := ∀ n q c m l : ℕ, IsSumExistsPred48 n (q + 1) c m l → IsWittMatrixPrimeExistsPred6 n q c m l

def IsPrimeExistsPred46 (s m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (r T : ℕ), r < p →
    (m + 1) * (m + 2) ≤ T → ∃ P, P ≠ 0 ∧ P ∈ TensorLiouvilleNs122 p K m r l T s

def IsWittSubspaceEqPred892 : Prop := ∀ c m l : ℕ, IsWittMatrixPrimeExistsPred6 2 3 c m l → IsPrimeExistsPred46 (c + 2) m l

def IsMvpolyPolyPrimeExistsPred70 (S N₁ κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], κ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Q : CoreArithmeticNs16 K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 → Q ∈ submoduleAbsDef_16 p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧ IsPolynomialRingsExistsPred102 p dep K h ∈ IsIdealSuppAbsExistsPred p (2 * S) Q

def IsPolynomialRingsEqPred1396 : Prop := ∀ S N₁ : ℕ, IsMvpolyPolyPrimeExistsPred70 S N₁ (coreArithmeticDef_220 S N₁)

def IsCoreArithmeticEqPred726 : Prop := ∀ s m l κ : ℕ, IsPrimeExistsPred46 s m l → IsMvpolyPolyPrimeExistsPred70 (2 * m) (2 * (8 * (m + 1) ^ 2 * (l + s))) κ →
  WittSubspaceNs70.IsArtinGaloisPropPred28 (s + 1) l m κ

end Arithmetic2.E.CoreArithmeticNs156
