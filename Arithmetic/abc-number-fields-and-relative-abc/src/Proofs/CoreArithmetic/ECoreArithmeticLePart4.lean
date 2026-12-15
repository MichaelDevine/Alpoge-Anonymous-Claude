import Proofs.CoreArithmetic.EConvexMeasureNs412Part2
import Proofs.CoreArithmetic.MatrixLinearNs1650PrimeSum208

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.Heights.CombinatoricsGraphNs786 CoreArithmeticNs3666

def IsCoreArithmeticLePred168 : Prop := ∀ (Q x : ℝ) (w w' : ℤ), 1 ≤ Q → AbelianHeightsNs314 Q x w → w ≤ w' → AbelianHeightsNs314 Q x w'
def IsCoreArithmeticLePred312 : Prop := ∀ (Q x y : ℝ) (w w' : ℤ) [Fact (1 ≤ Q)] [AbelianHeightsNs314 Q x w] [AbelianHeightsNs314 Q y w'],
    AbelianHeightsNs314 Q (x * y) (w + w')
def IsCoreArithmeticLePred234 : Prop := ∀ (Q x y : ℝ) (w w' : ℤ) [Fact (2 ≤ Q)] [AbelianHeightsNs314 Q x w] [AbelianHeightsNs314 Q y w'],
    AbelianHeightsNs314 Q (x + y) (max w w' + 1)
def IsCoreArithmeticLePred248 : Prop := ∀ (Q x : ℝ) (w : ℤ) (k : ℕ) [Fact (1 ≤ Q)] [AbelianHeightsNs314 Q x w], AbelianHeightsNs314 Q (x ^ k) (k * w)
def IsCoreArithmeticLePred420 : Prop := ∀ (Q x : ℝ) (w : ℤ) [Fact (1 ≤ Q)] [AbelianHeightsNs314 Q x w], AbelianHeightsNs314 Q (√x) ((w + 1) / 2)
def IsCoreArithmeticLePred98 : Prop := ∀ (Q : ℝ) (k : ℕ) [Fact (2 ≤ Q)], AbelianHeightsNs314 Q (k : ℝ) k
def CardSumStruct4 : Prop := ∀ {ι : Type} (Q : ℝ) (s : Finset ι) (f : ι → ℝ) (w : ℤ) (k : ℕ), 1 ≤ Q →
    (s.card : ℝ) ≤ Q ^ k →
  (∀ i ∈ s, AbelianHeightsNs314 Q (f i) w) → AbelianHeightsNs314 Q (∑ i ∈ s, f i) (k + w)

def IsPrimeLePred84 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) (m m' : ℝ)
    (q q' : Nat.Primes → Prop),
  S.ConvexMeasureNs2124 m q → m ≤ m' → (∀ P ∈ S.W, q P → q' P) → S.ConvexMeasureNs2124 m' q'
def IsPrimeEqPred62 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) (m m' : ℝ)
    (q q' : Nat.Primes → Prop),
  S.ConvexMeasureNs2124 m q → S.ConvexMeasureNs2124 m' q' → S.ConvexMeasureNs2124 (m + m') fun P => q P ∧ q' P
def IsPrimeCardMemPred : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) {ι : Type}
    (s : Finset ι) (m : ℝ)
  (r : ι → Nat.Primes → Prop), (∀ i ∈ s, S.ConvexMeasureNs2124 m (r i)) → S.ConvexMeasureNs2124 (s.card * m) fun P =>
      ∀ i ∈ s, r i P
def IsPrimeCardExistsPred16 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) (m : ℝ)
    (q : Nat.Primes → Prop),
  S.ConvexMeasureNs2124 m q → m < S.W.card → ∃ P ∈ S.W, q P
def IsPrimeMemPred12 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n)
    (q : Nat.Primes → Prop),
  (∀ P ∈ S.W, q P) → S.ConvexMeasureNs2124 0 q
def IsLogPrimeSumLePred8 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) (f : Nat.Primes → ℝ)
    (T ε : ℝ),
  (∀ P, 0 ≤ f P) → 0 < ε → (∀ s : Finset Nat.Primes, ∑ P ∈ s, f P * Real.log (P : ℕ) ≤ T) →
  S.ConvexMeasureNs2124 (2 * T / ε) fun P => f P ≤ ε
def IsExpPrimeAbsNeZeroPred : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) (u : ℤ) (T : ℝ), u ≠ 0 →
    (|u| : ℝ) ≤ Real.exp T →
  S.ConvexMeasureNs2124 (2 * T) fun P => ¬ ((P : ℕ) : ℤ) ∣ u ∧ IsUnit (u : ZMod ((P : ℕ) ^ n))

def coreArithmeticDef_1512 (M n : ℕ) : ℕ := max (max n 10) M
def combinatoricsGraphDef_180 (M n : ℕ) : ℕ := 17 * 1755 ^ n + coreArithmeticDef_1512 M n + 5
def coreArithmeticDef_1054 (n : ℕ) : ℕ := 1729 * 2 ^ n
def coreArithmeticDef_1114 (M n : ℕ) : ℕ := max (combinatoricsGraphDef_180 M n * coreArithmeticDef_1054 n) (10 * ((n + 4) * 10 + 21))
def coreArithmeticDef_1440 (M n : ℕ) : ℕ := coreArithmeticDef_1114 M n + 10 * (combinatoricsGraphDef_180 M n + 30) + combinatoricsGraphDef_180 M n * coreArithmeticDef_1054 n

def IsPrimeSumNePred : Prop := ∀ {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}, α ≠ γ →
    ∀ (a : σ × Fin n → ℝ≥0),
  IsConvexMeasureLePred8 (fun j => a (α, j)) (fun j => a (γ, j)) →
      ∀ (k p : ℕ) [Fact p.Prime] [NeZero p] (W : MatrixLinearNs370.primeZmodDef_40 p)
  (η : ℝ) (Λ : Finset ℝ) (𝒥 : MatrixLinearNs370.ConvexMeasureNs280 W n η Λ) (l : ℝ),
  𝒥.IsCardZmodLePred → 0 < η → η < 1 / 4 → (∀ x ∈ Λ, 0 < x ∧ MatrixLinearNs370.polynomial_rings_prop_lem_12 η x ≤ l) → 2 * k + 8 ≤ p →
  IsPolynomialRingsEqPred228 (absDef_114 𝒥) (∑ x ∈ Λ, MatrixLinearNs370.lo η x ^ 2 * MatrixLinearNs370.absDef_16 η) α γ a k
    (η * (n * ∑ x ∈ Λ, MatrixLinearNs370.lo η x ^ 2 * MatrixLinearNs370.absDef_16 η) +
      2 * n * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (Λ.card + 1) ^ 2 * l ^ 2 / p)

def IsCoreArithmeticLePred274 : Prop := ∀ J : ℝ, (361 : ℝ) ^ 2 ≤ J → J ^ 9 ≤ (IsDisjointAbsPrimeEventuallyPred J : ℝ)

def primeDef_198 (J : ℝ) : Finset Nat.Primes := ((Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter
    Nat.Prime).subtype Nat.Prime

namespace CombinatoricsGraphNs232
variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (W : CombinatoricsGraphNs232 d n)
def coreArithmeticDef_2088 : ℕ := ⌊W.t ^ (W.b + 5)⌋₊
def coreArithmeticDef_2040 : ℝ := 3 / √W.t
def coreArithmeticDef_1596 : ℝ := 2 * W.t ^ 2 * (W.t ^ (W.b + W.C) + 2 * W.c₀ * W.t ^ (2 * W.b + 10))
def coreArithmeticDef_974 : ℝ := 2 * W.t ^ 2 * (3 + 2 * W.t ^ (W.b - 5))
def coreArithmeticDef_2188 : ℝ := √(2 * n) * IsConvexMeasureLePred W.J * (IsConvexMeasureLePred94 W.b W.J : ℝ)
def cardDef_92 (k : ℕ) (s : ℝ) : ℝ := IsConvexMeasureLePred W.J * (n * ackermannBound W.J W.Λ) +
  2 * n * k * (2 + 2 * n + n * s) * (W.Λ.card + 1) ^ 2 * (IsConvexMeasureLePred94 W.b W.J : ℝ) ^ 2 / ⌈W.J ^ 10⌉₊
end CombinatoricsGraphNs232

def IsLogPrimeCardLePred2 : Prop := ∀ J : ℝ, (361 : ℝ) ^ 2 ≤ J → ∀ B : Finset Nat.Primes,
  (B.card : ℝ) ≤ (IsDisjointAbsPrimeEventuallyPred J : ℝ) / 50 + J ^ 5 → J ^ 9 / 2 ≤ ((primeDef_198 J) \ B).card ∧
    ∀ P ∈ primeDef_198 J, J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 ∧ ⌈J ^ 10⌉₊ ≤ (P : ℕ) ∧
        Real.log (P : ℕ) ≤ 11 * Real.log J
def IsCoreArithmeticEqPred546 : Prop := IsCoreArithmeticLePred274 → IsLogPrimeCardLePred2

def IsCoreArithmeticLePred220 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) (b C : ℕ) (J t : ℝ),
    CombinatoricsGraphNs S b J t →
  ContainsSpecialLinear n b C S.c₀ J t → S.coreArithmeticDef_1400 ≤ 5 * J ^ 5 ∧ S.mvpoly_poly_eq_lem_4 ≤ 3 * J ^ (-7 / 8 : ℝ) ∧
    ∀ p : ℝ, 0 ≤ p → p ≤ 2 * J ^ (-1 / 3 : ℝ) → S.coreArithmeticDef_620 p ≤ S.lam / t ^ 6

def IsCoreArithmeticEqPred1778 : Prop :=
  IsCoreArithmeticLePred168 ∧ IsCoreArithmeticLePred312 ∧ IsCoreArithmeticLePred234 ∧ IsCoreArithmeticLePred248 ∧ IsCoreArithmeticLePred420 ∧ IsCoreArithmeticLePred98 ∧ CardSumStruct4 ∧
  IsPrimeLePred84 ∧ IsPrimeEqPred62 ∧ IsPrimeCardMemPred ∧ IsPrimeCardExistsPred16 ∧ IsPrimeMemPred12 ∧ IsLogPrimeSumLePred8 ∧ IsExpPrimeAbsNeZeroPred ∧
  IsCoreArithmeticLePred220

end Arithmetic2.E
