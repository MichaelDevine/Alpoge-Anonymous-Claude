module
public import Proofs.AbelianHeights.ConductorCountAbsNeZero

@[expose] public section

namespace Corollaries.ConductorCount

open Corollaries.ConvexMeasureNs782 MeasureTheory

def IsNcardAbsLePred34 : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ V : ℝ, 0 ≤ V → ∀ m : ℕ, 1 ≤ m → ∀ A b : ℤ,
    |(({B : ℤ | B ≡ b [ZMOD m] ∧ 0 < σ * wittSubspaceDef_222 A B ∧
        ((σ * wittSubspaceDef_222 A B : ℤ) : ℝ) ≤ V}.ncard : ℕ) : ℝ) - absDef_206 σ V A / m| ≤ 2

def IsMonoExistsPred4 : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ V : ℝ, 0 ≤ V →
    (∀ a : ℝ, 0 ≤ absDef_206 σ V a ∧ absDef_206 σ V a ≤ V ^ ((1 : ℝ) / 2)) ∧
    ∃ c : ℝ, MonotoneOn (absDef_206 σ V) (Set.Iic c) ∧ AntitoneOn (absDef_206 σ V) (Set.Ici c)

def IsMonoAbsSumLePred : Prop :=
  ∀ (g : ℝ → ℝ) (M c : ℝ), (∀ x, 0 ≤ g x ∧ g x ≤ M) → MonotoneOn g (Set.Iic c) →
    AntitoneOn g (Set.Ici c) → ∀ m : ℕ, 1 ≤ m → ∀ a l r : ℤ,
      |∑ A ∈ Finset.Icc l r with A ≡ a [ZMOD m], g A - (∑ A ∈ Finset.Icc l r, g A) / m| ≤ 4 * M

def IsNcardAbsLePred10 : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ V Z : ℝ, 1 ≤ V → V ≤ Z → ∀ m : ℕ, 1 ≤ m → ∀ a b : ℤ,
    |(({q : ℤ × ℤ | q ∈ IsAbsLePred184 σ V Z ∧ q.1 ≡ a [ZMOD m] ∧ q.2 ≡ b [ZMOD m]}.ncard : ℕ) :
        ℝ) - convexMeasureDef_480 σ * V ^ ((5 : ℝ) / 6) / (m : ℝ) ^ 2| ≤
      8 * (Z ^ ((1 : ℝ) / 3) + V ^ ((1 : ℝ) / 2) + V * Z ^ (-(1 : ℝ) / 6))

def IsConvexMeasureEqPred230 : Prop :=
  IsNcardAbsLePred34 → IsMonoExistsPred4 → IsMonoAbsSumLePred → IsAbsSumLePred28 → IsConvexMeasureNePred4 → IsAbsLePred158 →
    IsConvexMeasureEqPred52 → IsNcardAbsLePred10

def NcardAbsStruct2 : Prop :=
  ∀ V Z : ℝ, 0 < V → V ≤ Z → 1 ≤ Z → ∀ m : ℕ, 1 ≤ m → ∀ a b : ℤ, ∀ S : Finset (ℤ × ℤ),
    (∀ q : ℤ × ℤ, q ∈ S ↔ wittSubspaceDef_222 q.1 q.2 ≠ 0 ∧ ((|wittSubspaceDef_222 q.1 q.2| : ℤ) : ℝ) ≤ V ∧
      ((|q.1| ^ 3 : ℤ) : ℝ) ≤ Z ∧ q.1 ≡ a [ZMOD m] ∧ q.2 ≡ b [ZMOD m]) →
    |(S.card : ℝ) - wittSubspaceDef_256 * V ^ ((5 : ℝ) / 6) / (m : ℝ) ^ 2| ≤
      16 * (Z ^ ((1 : ℝ) / 3) + V ^ ((1 : ℝ) / 2) + V * Z ^ (-(1 : ℝ) / 6))

def CombinatoricsGraphNs346 : Prop := IsNcardAbsLePred10 → IsConvexMeasureNePred4 → NcardAbsStruct2

def CoreArithmeticNs3324 : Prop :=
  ∀ (m k l : ℕ) (φ : ℤ → ℤ → ℝ), IsWittSubspaceEqPred346 m φ →
    ∑ a ∈ Finset.range (m * k), ∑ b ∈ Finset.range (m * l), φ a b =
      k * l * ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, φ a b

def IsCoprimeLePred16 : Prop :=
  ∀ (m n : ℕ) (φ ψ : ℤ → ℤ → ℝ), 1 ≤ m → 1 ≤ n → m.Coprime n → IsWittSubspaceEqPred346 m φ →
    IsWittSubspaceEqPred346 n ψ →
    sumDef_338 (m * n) (fun A B => φ A B * ψ A B) = sumDef_338 m φ * sumDef_338 n ψ

def IsPrimeLePred8 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n M : ℕ, 1 ≤ n → n ≤ M →
    sumDef_338 (p ^ M) (fun A B => wittSubspaceDef_934 (IsWittSubspaceDvdPred4 p n A B)) =
      (1 - 1 / (p : ℝ)) / (p : ℝ) ^ n

def IsConvexMeasureEqPred102 : Prop := CoreArithmeticNs3324 → IsPrimeLePred8

def IsConvexMeasureLePred82 : Prop :=
  ∀ p : ℕ, 1 ≤ p → ∀ i j M : ℕ, i ≤ M → j ≤ M →
    sumDef_338 (p ^ M) (fun A B => wittSubspaceDef_934 (IsWittSubspaceDvdPred8 p i j A B)) = 1 / (p : ℝ) ^ (i + j)

def IsPrimeLePred34 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n M : ℕ, 1 ≤ n → n + 6 ≤ M →
    sumDef_338 (p ^ M) (fun A B => wittSubspaceDef_934 (IsAbsDvdPred p n A B)) =
      (1 - 1 / (p : ℝ)) / (p : ℝ) ^ (n + 5)

def IsConvexMeasureEqPred180 : Prop := CoreArithmeticNs3324 → IsPrimeLePred8 → IsPrimeLePred34

def IsConvexMeasureLePred72 : Prop :=
  ∀ p : ℕ, (p = 2 ∨ p = 3) → ∀ k M : ℕ, k ≤ M →
    sumDef_338 (p ^ M)
        (fun A B => wittSubspaceDef_934 (IsWittSubspaceDvdPred2 p A B ∧ (p : ℤ) ^ k ∣ wittSubspaceDef_222 A B)) ≤
      (p : ℝ) ^ 12 / (p : ℝ) ^ k

def SumProdStruct12 : Prop :=
  ∀ (R : Type) [CommSemiring R] (g : ℕ → ℕ → R), (∀ p, g p 0 = 1) → ∀ M : ℕ, M ≠ 0 →
    ∑ n ∈ M.divisors, n.factorization.prod g =
      ∏ p ∈ M.primeFactors, ∑ e ∈ Finset.range (M.factorization p + 1), g p e

end Corollaries.ConductorCount
