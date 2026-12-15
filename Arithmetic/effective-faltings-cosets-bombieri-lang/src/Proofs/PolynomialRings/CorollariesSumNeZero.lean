module
public import Proofs.AbelianHeights.AbcStatementMvpolyPolyAbs
public import Proofs.CoreArithmetic.CorollariesCoreArithmetic1038

@[expose] public section

namespace Corollaries

open AbcStatement MvPolynomial

def IsSumNeZeroPred34 {n : ℕ} (a : Fin n → ℤ) : Prop :=
  ∀ s : Finset (Fin n), s.Nonempty → s ≠ Finset.univ → ∑ i ∈ s, a i ≠ 0

def IsAbsSumProdEqZeroPred (n : ℕ) (κ C : ℝ) : Prop :=
  ∀ a : Fin n → ℤ, ∑ i, a i = 0 → Finset.univ.gcd a = 1 → IsSumNeZeroPred34 a →
    ∀ i, |(a i : ℝ)| ≤ C * (naturalRadical (∏ j, a j).natAbs : ℝ) ^ κ

def IsPolynomialRingsExistsPred462 : Prop := ∀ n : ℕ, 3 ≤ n → ∃ κ C : ℝ, IsAbsSumProdEqZeroPred n κ C

def IsSumExistsPred140 : Prop :=
  ∀ r s : ℕ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (x : Fin r → ℕ) (y : Fin s → ℕ),
    (∀ i, 0 < x i) → (∀ j, 0 < y j) → ∑ i, x i ^ N = ∑ j, y j ^ N →
      Finset.univ.val.map x = Finset.univ.val.map y

def IsMvpolyPolyInjExistsPred8 : Prop :=
  ∃ f : MvPolynomial (Fin 2) ℚ, Function.Injective fun p : ℚ × ℚ => eval ![p.1, p.2] f

def IsInjExistsPred26 : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Odd N → Function.Injective fun p : ℚ × ℚ => p.1 ^ N + 3 * p.2 ^ N

def IsAbsLePred44 : Prop :=
  ∀ N : ℕ, 13 ≤ N → {v : Fin 4 → ℤ | v 0 ^ N + v 1 ^ N = v 2 ^ N + v 3 ^ N ∧
    Finset.univ.gcd v = 1 ∧ IsSumNeZeroPred34 ![v 0 ^ N, v 1 ^ N, -v 2 ^ N, -v 3 ^ N]}.Finite

def IsMvpolyPolyAbsExistsPred40 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ e : ℝ, 0 < e → ∃ (G : MvPolynomial (Fin n) ℤ) (k : ℕ),
    G.IsHomogeneous k ∧ ¬ (∑ i, X i) ∣ G ∧
    {u : Fin n → ℤ | ∑ i, u i = 0 ∧ Finset.univ.gcd u = 1 ∧ (∀ i, u i ≠ 0) ∧
      (∃ p : Fin n → ℕ, (∀ i, 1 ≤ p i) ∧ ∑ i, (1 : ℝ) / p i ≤ 1 - e ∧
        ∀ i, IsArtinGaloisExistsPred114 (p i) (u i).natAbs) ∧ eval u G ≠ 0}.Finite

def IsPolynomialRingsExistsPred388 : Prop := ∃ κ C : ℝ, κ < 13 / 4 ∧ IsAbsSumProdEqZeroPred 4 κ C

def IsPolynomialRingsEqPred1262 : Prop := IsAbelianHeightsExistsPred142 → IsPolynomialRingsExistsPred462

def IsPolynomialRingsEqPred26 : Prop := IsPolynomialRingsExistsPred462 → IsSumExistsPred140

def IsPolynomialRingsEqPred1286 : Prop := IsPolynomialRingsExistsPred462 → IsMvpolyPolyInjExistsPred8

def IsPolynomialRingsEqPred1354 : Prop := IsPolynomialRingsExistsPred388 → IsAbsLePred44

def IsPolynomialRingsEqPred1226 : Prop := IsMvpolyPolyAbsExistsPred42 → IsMvpolyPolyAbsExistsPred40

def IsPolynomialRingsLePred126 : Prop :=
  ∀ (n : ℕ) (κ κ' C : ℝ), κ ≤ κ' → 0 ≤ C → IsAbsSumProdEqZeroPred n κ C → IsAbsSumProdEqZeroPred n κ' C

def IsProdNeZeroPred6 : Prop :=
  ∀ (n N : ℕ) (c x : Fin n → ℤ), (∀ i, c i ≠ 0) → Finset.univ.gcd x = 1 →
    Finset.univ.gcd (fun i => c i * x i ^ N) ∣ ∏ i, c i

def IsAbsSumProdNeZeroPred2 (n : ℕ) (κ C : ℝ) : Prop :=
  ∀ (c x : Fin n → ℤ) (N : ℕ), (∀ i, c i ≠ 0) → ∑ i, c i * x i ^ N = 0 →
    Finset.univ.gcd x = 1 → IsSumNeZeroPred34 (fun i => c i * x i ^ N) →
    ∀ H : ℝ, (∀ j, |(x j : ℝ)| ≤ H) →
      ∀ i, |(x i : ℝ)| ^ N ≤ |((∏ j, c j : ℤ) : ℝ)| * C * (|((∏ j, c j : ℤ) : ℝ)| * H ^ n) ^ κ

def IsPolynomialRingsLePred102 : Prop :=
  ∀ (n : ℕ) (κ C : ℝ), 0 ≤ κ → IsProdNeZeroPred6 → IsAbsSumProdEqZeroPred n κ C → IsAbsSumProdNeZeroPred2 n κ C

def IsAbsSumNeZeroPred8 (n : ℕ) (κ : ℝ) : Prop :=
  ∀ c : Fin n → ℤ, (∀ i, c i ≠ 0) → ∀ N : ℕ, (n : ℝ) * κ < N →
    {x : Fin n → ℤ | ∑ i, c i * x i ^ N = 0 ∧ Finset.univ.gcd x = 1 ∧
      IsSumNeZeroPred34 (fun i => c i * x i ^ N)}.Finite

def IsPolynomialRingsLePred22 : Prop :=
  ∀ (n : ℕ) (κ C : ℝ), 0 ≤ κ → IsAbsSumProdNeZeroPred2 n κ C → IsAbsSumNeZeroPred8 n κ

def IsDisjointSumExistsPred : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℤ), (∀ i, a i ≠ 0) → ∑ i, a i = 0 →
    ∃ B : Finset (Finset (Fin n)), (B : Set (Finset (Fin n))).PairwiseDisjoint id ∧
      B.biUnion id = Finset.univ ∧ ∀ b ∈ B, b.Nonempty ∧ ∑ i ∈ b, a i = 0 ∧
        ∀ s ⊆ b, s.Nonempty → s ≠ b → ∑ i ∈ s, a i ≠ 0

def IsSumEqZeroPred38 : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℤ), 0 < n → (∀ i, a i = 1 ∨ a i = -1) → ∑ i, a i = 0 →
    IsSumNeZeroPred34 a → n = 2

def IsPolynomialRingsEqPred588 : Prop :=
  IsPolynomialRingsLePred102 → IsProdNeZeroPred6 → IsPolynomialRingsLePred126 → IsDisjointSumExistsPred → IsSumEqZeroPred38 →
    IsPolynomialRingsEqPred26

def IsPolynomialRingsEqPred1136 : Prop :=
  IsPolynomialRingsLePred102 → IsProdNeZeroPred6 → IsPolynomialRingsLePred126 → IsPolynomialRingsLePred22 → IsPolynomialRingsEqPred1354

def IsPolynomialRingsNePred : Prop := ∀ N : ℕ, 2 ≤ N → ∀ q : ℚ, q ^ N ≠ 3 ∧ q ^ N ≠ -3

def IsPolynomialRingsEqPred662 : Prop :=
  IsPolynomialRingsLePred102 → IsProdNeZeroPred6 → IsPolynomialRingsLePred126 → IsDisjointSumExistsPred → IsPolynomialRingsNePred →
    IsPolynomialRingsExistsPred462 → IsInjExistsPred26

def IsPolynomialRingsEqPred720 : Prop := IsInjExistsPred26 → IsMvpolyPolyInjExistsPred8

def IsPolynomialRingsLePred20 : Prop :=
  ∀ k m : ℕ, 1 ≤ k → IsArtinGaloisExistsPred114 k m → (naturalRadical m : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / k)

def IsProdLePred2 : Prop :=
  ∀ (n : ℕ) (u : Fin n → ℤ), naturalRadical (∏ i, u i).natAbs ≤ ∏ i, naturalRadical (u i).natAbs

def IsPolynomialRingsEqPred1024 : Prop :=
  IsPolynomialRingsLePred20 → IsProdLePred2 → IsPolynomialRingsEqPred1226

end Corollaries
