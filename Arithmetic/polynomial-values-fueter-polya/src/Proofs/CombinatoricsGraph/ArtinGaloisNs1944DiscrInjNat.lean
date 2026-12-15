module
public import Proofs.CoreArithmetic.ArtinGaloisNs1944DiscrProdStruct

@[expose] public section

noncomputable section

namespace Arithmetic2.ArtinGaloisNs1944

open Polynomial Real ComplexConjugate

def DiscrInjNatDegStruct : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℤ[X]) (n : ℕ) (α : Fin n → K), p.natDegree = n →
    p.discr ≠ 0 → IsProdEqPred16 p α → Function.Injective α

def IsInjExistsPred4 : Prop :=
  ∀ (p : ℤ[X]) (n : ℕ) (α : Fin n → ℂ), p ≠ 0 → IsProdEqPred16 p α → Function.Injective α →
    ∃ σ : Equiv.Perm (Fin n), ∀ i, α (σ i) = conj (α i)

def IsInjNormExistsPred : Prop :=
  ∀ (n : ℕ) (α : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) (M : ℝ), 3 ≤ n → 0 ≤ M →
    Function.Injective α → (∀ i, α (σ i) = conj (α i)) →
    (∀ i j k l : Fin n, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ‖abelianHeightsDef_500 (α i) (α j) (α k) (α l)‖ ≤ exp M) →
    ∃ (c : Fin n → ℝ) (s : ℝ), 0 < s ∧ (∀ i, 0 < c i) ∧ (∀ i, c (σ i) = c i) ∧
      ∀ i j, i ≠ j → exp (-2 * M) ≤ s * matrixDef_204 α c i j ∧ s * matrixDef_204 α c i j ≤ exp (2 * M)

def IsCombinatoricsGraphNePred6 : Prop :=
  ∀ (n : ℕ) (α : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) (c : Fin n → ℝ) (E : ℝ),
    (∀ i, α (σ i) = conj (α i)) → (∀ i, 0 < c i) → (∀ i, c (σ i) = c i) → 0 ≤ E →
      (∀ i j, i ≠ j → matrixDef_204 α c i j ≤ E) → normSumDef_8 α c ≤ (n : ℝ) ^ 2 * E

def IsDiscrNatDegNormExistsPred2 : Prop :=
  ∀ (p : ℤ[X]) (n : ℕ) (α : Fin n → ℂ) (M : ℝ), 3 ≤ n → p.natDegree = n → p.discr ≠ 0 →
    IsProdEqPred16 p α → 0 ≤ M →
    (∀ i j k l : Fin n, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ‖abelianHeightsDef_500 (α i) (α j) (α k) (α l)‖ ≤ exp M) →
    ∃ q : ℤ[X], q.natDegree ≤ n ∧ IsMatrixDetExistsPred4 n p q ∧ (height_2 q : ℝ) ≤ absDef_96 n M p.discr

def IsCombinatoricsGraphEqPred4 : Prop :=
  IsDiscrNatDegAbsExistsPred2 → DiscrInjNatDegStruct → IsInjExistsPred4 → IsInjNormExistsPred → IsCombinatoricsGraphNePred6 → IsInjLePred2 →
    IsDiscrNatDegNormExistsPred2

end Arithmetic2.ArtinGaloisNs1944
