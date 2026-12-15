import Proofs.WittSubspace.FixedDegreeDefsIndex

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V
open Fintype (card)

def IsPrimeSuppSumLePred : Prop := ∀ (p : ℕ) [Fact p.Prime] (m N j T y : ℕ)
  (I : CombinatoricsGraphNs4 fun _ : Fin N × Fin N => m + 1), (∀ v ∈ I.support, v.1.1.1 ≤ v.1.1.2) →
  2 * Finsupp.weight (fun q => q.1.2 * p ^ q.1.2) I < p ^ m →
  (∀ i, ∑ k, absDef_436 p I (i, k) ≤ T * p ^ m) → (∀ k, ∑ i, absDef_436 p I (i, k) ≤ T * p ^ m) →
  (N - j) * T * p ^ m ≤ ∑ i : Fin N with j ≤ i.val, ∑ k, absDef_436 p I (i, k) + y * p ^ m →
    ∀ i : Fin N, j ≤ i.val → (T - 2 * y - 1) * p ^ m ≤ I ⟨((i, i), 0), Nat.succ_pos m⟩

def IsWittPrimeCoeffNeZeroPred4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m σ : ℕ) (K S η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (w : η → WittVector p S) (o o' : η) (a : WittVector p S),
  (w o).coeff 0 ≠ 0 → a * w o ^ σ = w o' → ∀ j ≤ m,
    (w o).coeff 0 ^ (σ * (j + 1) * p ^ j) * a.coeff j ∈
      CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p K (m + 1) w (((1 + σ * j) * p ^ j : ℕ) / p ^ m : ℝ)

def IsWittPrimeCoeffNeZeroPred6 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m N : ℕ) (K S : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (a b : Fin N × Fin N → WittVector p S) (v : WittVector p S) (σ : Fin N → ℕ)
  (J : CombinatoricsGraphNs4 fun _ : Fin N × Fin N => m + 1) (E : ℕ), v.coeff 0 ≠ 0 → (∀ q, a q * v ^ σ q.2 = b q) →
  Finsupp.weight (fun q => σ q.1.1.2 * (q.1.2 + 1) * p ^ q.1.2) J ≤ E →
    v.coeff 0 ^ E * ev K _ a (monomial J 1) ∈ CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p K (m + 1)
      (fun o : Option (Fin N × Fin N) => o.elim v b)
      ((E + Finsupp.weight (fun q => p ^ q.1.2) J : ℕ) / p ^ m : ℝ)

def IsWittSubspaceEqPred232 : Prop := IsWittPrimeCoeffNeZeroPred4 → IsWittPrimeCoeffNeZeroPred6
def IsWittSubspaceEqPred748 : Prop := IsPrimeSuppSumLePred → IsWittPrimeCoeffNeZeroPred6 → IsWittPrimeCoeffNeZeroPred12

end Arithmetic2.FixedDegree
