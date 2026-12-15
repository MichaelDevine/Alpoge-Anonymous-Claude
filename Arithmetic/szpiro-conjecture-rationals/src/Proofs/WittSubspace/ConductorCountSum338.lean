module
public import Proofs.ConvexMeasure.ConvexMeasureNs782ConvexMeasureNe
public import Proofs.CoreArithmetic.ConvexMeasureNs782CoprimeNeZero
public import Proofs.AbelianHeights.ConductorCountAbelianHeightsNs354

@[expose] public section

namespace Corollaries.ConductorCount

open Corollaries.ConvexMeasureNs782

noncomputable def sumDef_338 (m : ℕ) (φ : ℤ → ℤ → ℝ) : ℝ :=
  (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, φ a b) / (m : ℝ) ^ 2

def IsWittSubspaceEqPred346 (m : ℕ) (φ : ℤ → ℤ → ℝ) : Prop :=
  ∀ A B A' B' : ℤ, A ≡ A' [ZMOD m] → B ≡ B' [ZMOD m] → φ A B = φ A' B'

open Classical in
noncomputable def wittSubspaceDef_934 (P : Prop) : ℝ := if P then 1 else 0

def IsWittSubspaceDvdPred2 (p : ℕ) (A B : ℤ) : Prop := ¬ ((p : ℤ) ^ 4 ∣ A ∧ (p : ℤ) ^ 6 ∣ B)

def padicValDef (p : ℕ) (A B : ℤ) : ℕ := padicValInt p (wittSubspaceDef_222 A B)

def IsWittSubspaceNeZeroPred30 (f : ℕ → ℤ → ℤ → ℕ) : Prop :=
  ∀ p : ℕ, (p = 2 ∨ p = 3) → ∀ A B A' B' : ℤ, wittSubspaceDef_222 A B ≠ 0 →
    A ≡ A' [ZMOD (p : ℤ) ^ (6 * (padicValDef p A B + 2))] →
    B ≡ B' [ZMOD (p : ℤ) ^ (6 * (padicValDef p A B + 2))] → f p A B = f p A' B'

theorem witt_subspace_eq_lem_2552 : IsWittSubspaceNeZeroPred30 fun _ _ _ => 0 :=
  fun _ _ _ _ _ _ _ _ _ => rfl

def wittSubspaceDef_542 (f : ℕ → ℤ → ℤ → ℕ) (A B : ℤ) : ℕ :=
  2 ^ f 2 A B * 3 ^ f 3 A B * IsProdLePred24 A B

noncomputable def wittSubspaceDef_638 (f : ℕ → ℤ → ℤ → ℕ) (p k : ℕ) : ℝ :=
  sumDef_338 (p ^ (6 * (k + 2))) fun A B =>
    wittSubspaceDef_934 (wittSubspaceDef_222 A B ≠ 0 ∧ IsWittSubspaceDvdPred2 p A B ∧ padicValDef p A B = k) *
      ((p : ℝ) ^ k / (p : ℝ) ^ f p A B) ^ ((5 : ℝ) / 6)

noncomputable def sumDef_318 (f : ℕ → ℤ → ℤ → ℕ) (p : ℕ) : ℝ := ∑' k : ℕ, wittSubspaceDef_638 f p k

noncomputable def wittSubspaceDef_358 (x : ℝ) : ℝ :=
  1 + x ^ 6 + x ^ 7 + x ^ 8 + x ^ 9 + 2 * x ^ 10 + 2 * x ^ 11 + 3 * x ^ 12 + 3 * x ^ 13 +
    3 * x ^ 14 + x ^ 15 + x ^ 16

noncomputable def wittSubspaceDef_958 (p : ℕ) : ℝ :=
  (1 - 1 / (p : ℝ)) * wittSubspaceDef_358 ((p : ℝ) ^ (-(1 : ℝ) / 6))

noncomputable def polynomialRingsDef_60 (f : ℕ → ℤ → ℤ → ℕ) (p : ℕ) : ℝ :=
  if p < 5 then sumDef_318 f p else wittSubspaceDef_958 p

noncomputable def wittSubspaceDef_256 : ℝ := convexMeasureDef_480 1 + convexMeasureDef_480 (-1)

noncomputable def IsSeparableAbsEqZeroPred (f : ℕ → ℤ → ℤ → ℕ) : ℝ :=
  wittSubspaceDef_256 * ∏' p : Nat.Primes, polynomialRingsDef_60 f p

noncomputable def wittSubspaceDef_868 : ℝ := IsSeparableAbsEqZeroPred primeDef_272

def IsWittSubspaceLtPred6 (p : ℕ) (A B : ℤ) : ℕ :=
  if p < 5 then 0 else if (p : ℤ) ∣ wittSubspaceDef_222 A B then if (p : ℤ) ∣ A then 2 else 1 else 0

def wittSubspaceDef_744 (p : ℕ) (A B : ℤ) : ℕ := padicValDef p A B - IsWittSubspaceLtPred6 p A B

def wittSubspaceDef_476 (A B : ℤ) : ℕ := (wittSubspaceDef_222 A B).natAbs / IsProdLePred24 A B

def IsWittSubspaceLtPred32 (p : ℕ) (A B : ℤ) : Prop :=
  p < 5 ∨ ((p : ℤ) ^ 2 ∣ wittSubspaceDef_222 A B ∧ ((p : ℤ) ∣ A → (p : ℤ) ^ 2 ∣ B))

open Classical in
noncomputable def wittSubspaceDef_1056 (p e : ℕ) (A B : ℤ) : ℤ :=
  if e = 0 then 1
  else if e = 1 then if IsWittSubspaceLtPred32 p A B then -1 else 0
  else if wittSubspaceDef_222 A B ≠ 0 ∧ IsWittSubspaceLtPred32 p A B ∧ IsWittSubspaceDvdPred2 p A B ∧ wittSubspaceDef_744 p A B + 2 = e
    then 1 else 0

noncomputable def IsWittSubspaceLtPred12 (f : ℕ → ℤ → ℤ → ℕ) (p e : ℕ) (A B : ℤ) : ℝ :=
  if e < 2 then 1 else (p : ℝ) ^ (e - 2) / (p : ℝ) ^ (if p < 5 then f p A B else 0)

noncomputable def wittSubspaceDef_884 (n : ℕ) (A B : ℤ) : ℤ :=
  n.factorization.prod fun p e => wittSubspaceDef_1056 p e A B

noncomputable def wittSubspaceDef_886 (f : ℕ → ℤ → ℤ → ℕ) (n : ℕ) (A B : ℤ) : ℝ :=
  n.factorization.prod fun p e => IsWittSubspaceLtPred12 f p e A B

noncomputable def wittSubspaceDef_632 (f : ℕ → ℤ → ℤ → ℕ) (n : ℕ) : ℝ :=
  sumDef_338 (n ^ 6) fun A B => (wittSubspaceDef_884 n A B : ℝ) * wittSubspaceDef_886 f n A B ^ ((5 : ℝ) / 6)

noncomputable def IsAbsLePred176 (f : ℕ → ℤ → ℤ → ℕ) (X : ℝ) (n : ℕ) (A B : ℤ) : ℝ :=
  (wittSubspaceDef_884 n A B : ℝ) * wittSubspaceDef_934 (((|wittSubspaceDef_222 A B| : ℤ) : ℝ) ≤ wittSubspaceDef_886 f n A B * X)

def IsAbsExistsPred336 (f : ℕ → ℤ → ℤ → ℕ) (X Y : ℝ) (A B : ℤ) : Prop :=
  wittSubspaceDef_222 A B ≠ 0 ∧ ∃ n : ℕ, Y < n ∧ wittSubspaceDef_884 n A B ≠ 0 ∧
    ((|wittSubspaceDef_222 A B| : ℤ) : ℝ) ≤ wittSubspaceDef_886 f n A B * X

def IsWittSubspaceDvdPred4 (p n : ℕ) (A B : ℤ) : Prop := ¬ (p : ℤ) ∣ A ∧ (p : ℤ) ^ n ∣ wittSubspaceDef_222 A B

def IsWittSubspaceDvdPred8 (p i j : ℕ) (A B : ℤ) : Prop := (p : ℤ) ^ i ∣ A ∧ (p : ℤ) ^ j ∣ B

def IsAbsDvdPred (p n : ℕ) (A B : ℤ) : Prop :=
  (p : ℤ) ^ 2 ∣ A ∧ ¬ (p : ℤ) ^ 3 ∣ A ∧ (p : ℤ) ^ 3 ∣ B ∧ (p : ℤ) ^ (n + 6) ∣ wittSubspaceDef_222 A B

noncomputable def absDef_376 (p : ℕ) (A B : ℤ) : ℕ → ℝ
  | 1 => wittSubspaceDef_934 (IsWittSubspaceDvdPred8 p 1 2 A B) - wittSubspaceDef_934 (IsWittSubspaceDvdPred8 p 2 2 A B)
  | 2 => wittSubspaceDef_934 (IsWittSubspaceDvdPred8 p 2 2 A B) - wittSubspaceDef_934 (IsWittSubspaceDvdPred8 p 2 3 A B)
  | 4 => wittSubspaceDef_934 (IsWittSubspaceDvdPred8 p 2 3 A B) - wittSubspaceDef_934 (IsAbsDvdPred p 1 A B) -
      wittSubspaceDef_934 (IsWittSubspaceDvdPred8 p 3 4 A B)
  | 6 => wittSubspaceDef_934 (IsWittSubspaceDvdPred8 p 3 4 A B) - wittSubspaceDef_934 (IsWittSubspaceDvdPred8 p 3 5 A B)
  | 7 => wittSubspaceDef_934 (IsWittSubspaceDvdPred8 p 3 5 A B) - wittSubspaceDef_934 (IsWittSubspaceDvdPred8 p 4 5 A B)
  | 8 => wittSubspaceDef_934 (IsWittSubspaceDvdPred8 p 4 5 A B) - wittSubspaceDef_934 (IsWittSubspaceDvdPred8 p 4 6 A B)
  | _ => 0

noncomputable def IsWittSubspaceEqZeroPred8 (p k : ℕ) : ℝ :=
  if k = 0 then 0 else
    (1 - 1 / (p : ℝ)) ^ 2 / (p : ℝ) ^ (k + 1) +
    (if 5 ≤ k then (1 - 1 / (p : ℝ)) ^ 2 / (p : ℝ) ^ (k + 1) else 0) +
    (if k = 1 ∨ k = 2 then (1 - 1 / (p : ℝ)) / (p : ℝ) ^ (k + 2)
      else if k = 4 ∨ k = 6 ∨ k = 7 ∨ k = 8 then (1 - 1 / (p : ℝ)) / (p : ℝ) ^ (k + 1) else 0)

def wittSubspaceDef_176 : ℕ := 6 ^ 17 * 3 ^ 240

def wittSubspaceDef_572 (C₁ C₂ : ℕ → ℕ) (n : ℕ) : ℕ := 2 * convexMeasureDef_114 n + 8 * (C₁ n + C₂ n)

def wittSubspaceDef_334 (C₁ C₂ : ℕ → ℕ) (n : ℕ) : ℕ :=
  48 + 2 * wittSubspaceDef_176 + 9 * coreArithmeticDef_2496 (3 * n + 2) ^ 2 * wittSubspaceDef_572 C₁ C₂ (3 * n + 2) +
    convexMeasureDef_114 n + C₁ n

end Corollaries.ConductorCount
