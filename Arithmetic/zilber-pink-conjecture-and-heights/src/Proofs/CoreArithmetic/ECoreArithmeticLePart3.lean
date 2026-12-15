import Proofs.CoreArithmetic.EConvexMeasureNs412
import Proofs.CoreArithmetic.MatrixLinearNs1650PrimeSum208Part3

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.Heights.CombinatoricsGraphNs786 CoreArithmeticNs3666

def IsCoreArithmeticLePred168 : Prop := ∀ (Q x : ℝ) (w w' : ℤ), 1 ≤ Q → AbelianHeightsNs314 Q x w → w ≤ w' → AbelianHeightsNs314 Q x w'
def IsCoreArithmeticLePred312 : Prop := ∀ (Q x y : ℝ) (w w' : ℤ) [Fact (1 ≤ Q)] [AbelianHeightsNs314 Q x w] [AbelianHeightsNs314 Q y w'], AbelianHeightsNs314 Q (x * y) (w + w')
def IsCoreArithmeticLePred234 : Prop := ∀ (Q x y : ℝ) (w w' : ℤ) [Fact (2 ≤ Q)] [AbelianHeightsNs314 Q x w] [AbelianHeightsNs314 Q y w'], AbelianHeightsNs314 Q (x + y) (max w w' + 1)
def IsCoreArithmeticLePred248 : Prop := ∀ (Q x : ℝ) (w : ℤ) (k : ℕ) [Fact (1 ≤ Q)] [AbelianHeightsNs314 Q x w], AbelianHeightsNs314 Q (x ^ k) (k * w)
def IsCoreArithmeticLePred420 : Prop := ∀ (Q x : ℝ) (w : ℤ) [Fact (1 ≤ Q)] [AbelianHeightsNs314 Q x w], AbelianHeightsNs314 Q (√x) ((w + 1) / 2)
def IsCoreArithmeticLePred98 : Prop := ∀ (Q : ℝ) (k : ℕ) [Fact (2 ≤ Q)], AbelianHeightsNs314 Q (k : ℝ) k
def CardSumStruct4 : Prop := ∀ {ι : Type} (Q : ℝ) (s : Finset ι) (f : ι → ℝ) (w : ℤ) (k : ℕ), 1 ≤ Q → (s.card : ℝ) ≤ Q ^ k →
  (∀ i ∈ s, AbelianHeightsNs314 Q (f i) w) → AbelianHeightsNs314 Q (∑ i ∈ s, f i) (k + w)

def IsPrimeLePred84 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) (m m' : ℝ) (q q' : Nat.Primes → Prop),
  S.ConvexMeasureNs2124 m q → m ≤ m' → (∀ P ∈ S.W, q P → q' P) → S.ConvexMeasureNs2124 m' q'
def IsPrimeEqPred62 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) (m m' : ℝ) (q q' : Nat.Primes → Prop),
  S.ConvexMeasureNs2124 m q → S.ConvexMeasureNs2124 m' q' → S.ConvexMeasureNs2124 (m + m') fun P => q P ∧ q' P
def IsPrimeCardMemPred : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) {ι : Type} (s : Finset ι) (m : ℝ)
  (r : ι → Nat.Primes → Prop), (∀ i ∈ s, S.ConvexMeasureNs2124 m (r i)) → S.ConvexMeasureNs2124 (s.card * m) fun P => ∀ i ∈ s, r i P
def IsPrimeCardExistsPred16 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) (m : ℝ) (q : Nat.Primes → Prop),
  S.ConvexMeasureNs2124 m q → m < S.W.card → ∃ P ∈ S.W, q P
def IsPrimeMemPred12 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) (q : Nat.Primes → Prop),
  (∀ P ∈ S.W, q P) → S.ConvexMeasureNs2124 0 q
def IsLogPrimeSumLePred8 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) (f : Nat.Primes → ℝ) (T ε : ℝ),
  (∀ P, 0 ≤ f P) → 0 < ε → (∀ s : Finset Nat.Primes, ∑ P ∈ s, f P * Real.log (P : ℕ) ≤ T) →
  S.ConvexMeasureNs2124 (2 * T / ε) fun P => f P ≤ ε
def IsExpPrimeAbsNeZeroPred : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) (u : ℤ) (T : ℝ), u ≠ 0 → (|u| : ℝ) ≤ Real.exp T →
  S.ConvexMeasureNs2124 (2 * T) fun P => ¬ ((P : ℕ) : ℤ) ∣ u ∧ IsUnit (u : ZMod ((P : ℕ) ^ n))

open Classical in
def primeDef_88 {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A)
    (Q : ∀ (p : Nat.Primes) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), MatrixLinearNs370.ConvexMeasureNs280 (p := p) (A.res p) n η Λ → Prop)
    (n C₀ : ℕ) (C₁ : ℝ) (b C : ℕ) (J : ℝ) : Prop :=
    ∀ Λ : Finset ℝ, (∀ l ∈ Λ, Real.log J ^ b / 2 ≤ l ∧ l ≤ Real.log J ^ b) →
    (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → MatrixLinearNs370.polynomial_rings_prop_lem_12 ((Real.log J)⁻¹ ^ 2) l ≤ MatrixLinearNs370.lo ((Real.log J)⁻¹ ^ 2) l') →
    ∃ 𝒥 : ∀ p : Nat.Primes, J ^ C₀ ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ C₀ →
        MatrixLinearNs370.ConvexMeasureNs280 (p := p) (A.res p) n ((Real.log J)⁻¹ ^ 2) Λ,
      (∀ p h h', (𝒥 p h h').IsCardZmodLePred ∧ Q p _ _ _ (𝒥 p h h')) ∧
      ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : towerBound → ℤ), C * Real.log J ≤ z → z ≤ C₁ * J → MatrixLinearNs370.ConvexMeasureNs40 J z L →
        ∃ (y : A.M.F) (schemes_curves_prop_lem_1272 : Finset ℕ), A.ConvexMeasureReductionNs2 y ∧ y.integrable_integral_eq_of_tendsto_lem = 0 ∧
          y.step (Real.log J + 2) = ⊥ ∧ y.step (-(Real.log J + 2)) = ⊤ ∧
          d.D y ≤ (1 + 3 / √(Real.log J)) * (j + 1) * MatrixLinearNs370.lo ((Real.log J)⁻¹ ^ 2) l *
            MatrixLinearNs370.absDef_16 ((Real.log J)⁻¹ ^ 2) * z + Real.log J ^ C ∧
          (schemes_curves_prop_lem_1272.card : ℝ) ≤ (Real.log J)⁻¹ ^ 5 *
            ((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime).card ∧
          ∀ (p : Nat.Primes) h h', p.1 ∉ schemes_curves_prop_lem_1272 → ∀ (E : towerBound → ZMod ((p : ℕ) ^ n)) (I : Finset CombinatoricsGraphNs16), MatrixLinearNs1134 E →
            ConvexMeasureNs106.ArtinGaloisNs2186 (Setoid.ker E) I → ConvexMeasureNs106.ArtinGaloisNs2186 (Setoid.ker L) I →
            MatrixLinearNs370.convexMeasureDef_588 I (fun ω => E ω ≠ L ω) ≤ J⁻¹ ^ 4 →
            dist (A.primeDef_126 p y) ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 = (l, j) then 1 else 0) ≤
              2 * (Real.log J)⁻¹ ^ 5

def IsLogLePred76 : Prop := ∀ {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) (c₀ : ℝ), d.IsLogLePred30 c₀ → ∀ (n C₀ m b c : ℕ) (C₁ J : ℝ),
  10 ≤ C₀ → n ≤ m → C₀ ≤ m → C₁ ≤ m → c₀ ≤ m → 17 * 1755 ^ n + m + 5 ≤ b → 1729 * 2 ^ n ≤ c →
  10 ^ 6 * ((m : ℝ) + 1) ^ 3 ≤ Real.log J → Real.log J ^ (b * c) ≤ J →
  primeDef_88 d (fun p _ _ _ 𝒥 => MatrixLinearNs1650.CoreArithmeticPrimeNs (p := p) 𝒥) n C₀ C₁ b (max (b * c) (10 * ((n + 4) * C₀ + 21))) J

def IsLogEqPred12 : Prop := ∀ {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) (c₀ : ℝ) (n b C : ℕ) (J : ℝ), d.IsLogLePred30 c₀ → ContainsSpecialLinear n b C c₀ J (Real.log J) →
  primeDef_88 d (fun p _ _ _ 𝒥 => MatrixLinearNs1650.CoreArithmeticPrimeNs (p := p) 𝒥) n 10 2 b C J →
  ∃ W : CombinatoricsGraphNs232 d n, W.J = J ∧ W.b = b ∧ W.C = C ∧ W.c₀ = c₀

def coreArithmeticDef_1512 (M n : ℕ) : ℕ := max (max n 10) M
def combinatoricsGraphDef_180 (M n : ℕ) : ℕ := 17 * 1755 ^ n + coreArithmeticDef_1512 M n + 5
def coreArithmeticDef_1054 (n : ℕ) : ℕ := 1729 * 2 ^ n
def coreArithmeticDef_1114 (M n : ℕ) : ℕ := max (combinatoricsGraphDef_180 M n * coreArithmeticDef_1054 n) (10 * ((n + 4) * 10 + 21))

def coreArithmeticDef_1440 (M n : ℕ) : ℕ := coreArithmeticDef_1114 M n + 10 * (combinatoricsGraphDef_180 M n + 30) + combinatoricsGraphDef_180 M n * coreArithmeticDef_1054 n
def TensorLiouvilleNs142 (M n : ℕ) : ℕ := coreArithmeticDef_1440 M n ^ 2 + 10 ^ 6 * (coreArithmeticDef_1512 M n + 1) ^ 3 + coreArithmeticDef_1114 M n + 11 * n + 20 + 10 ^ 30
def ConvexMeasureNs1716 (M n : ℕ) : ℕ := 3 ^ TensorLiouvilleNs142 M n

def IsLogLePred34 : Prop := ∀ (M n : ℕ) (J : ℝ), (ConvexMeasureNs1716 M n : ℝ) ≤ J → MatrixLinearNs2180 ≤ Real.log J ∧
  10 ^ 6 * ((coreArithmeticDef_1512 M n : ℝ) + 1) ^ 3 ≤ Real.log J ∧ Real.log J ^ (combinatoricsGraphDef_180 M n * coreArithmeticDef_1054 n) ≤ J ∧
  ∀ c₀ : ℝ, c₀ ≤ M → ContainsSpecialLinear n (combinatoricsGraphDef_180 M n) (coreArithmeticDef_1114 M n) c₀ J (Real.log J)

def IsAbsExistsPred22 : Prop := ∀ {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) (c₀ : ℝ) (M : ℕ), d.IsLogLePred30 c₀ → c₀ ≤ M →
  ∀ (n : ℕ) (J : ℝ), (ConvexMeasureNs1716 M n : ℝ) ≤ J →
    ∃ W : CombinatoricsGraphNs232 d n, W.J = J ∧ W.c₀ = c₀ ∧ W.b = combinatoricsGraphDef_180 M n ∧ W.C = coreArithmeticDef_1114 M n ∧ W ∈ {W : CombinatoricsGraphNs232 d n | MatrixLinearNs2180 ≤ W.t}

def IsPrimeExistsPred92 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (W : CombinatoricsGraphNs232 d n) (j : Fin n) (z : ℝ),
  W.t ^ 2 ≤ z → z ≤ 2 * W.J → ∃ (y : A.M.F) (schemes_curves_prop_lem_1272 : Finset ℕ) (err : Nat.Primes → ℝ),
    (A.ConvexMeasureReductionNs2 y ∧ ConvexMeasureNs2026.ConvexMeasureNs836 y ⌊W.t ^ (W.b + 5)⌋₊) ∧ PrimeStruct70 d W.c₀ W.b W.C W.J (ackermannBound W.J W.Λ) W.ζ j z (MatrixLinearNs370.expDef z 0) y schemes_curves_prop_lem_1272 err

def IsPrimeSumNePred : Prop := ∀ {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}, α ≠ γ → ∀ (a : σ × Fin n → ℝ≥0),
  IsConvexMeasureLePred8 (fun j => a (α, j)) (fun j => a (γ, j)) → ∀ (k p : ℕ) [Fact p.Prime] [NeZero p] (W : MatrixLinearNs370.primeZmodDef_40 p)
  (η : ℝ) (Λ : Finset ℝ) (𝒥 : MatrixLinearNs370.ConvexMeasureNs280 W n η Λ) (l : ℝ),
  𝒥.IsCardZmodLePred → 0 < η → η < 1 / 4 → (∀ x ∈ Λ, 0 < x ∧ MatrixLinearNs370.polynomial_rings_prop_lem_12 η x ≤ l) → 2 * k + 8 ≤ p →
  IsPolynomialRingsEqPred228 (absDef_114 𝒥) (∑ x ∈ Λ, MatrixLinearNs370.lo η x ^ 2 * MatrixLinearNs370.absDef_16 η) α γ a k
    (η * (n * ∑ x ∈ Λ, MatrixLinearNs370.lo η x ^ 2 * MatrixLinearNs370.absDef_16 η) +
      2 * n * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (Λ.card + 1) ^ 2 * l ^ 2 / p)

def IsCoreArithmeticLePred274 : Prop := ∀ J : ℝ, (361 : ℝ) ^ 2 ≤ J → J ^ 9 ≤ (IsDisjointAbsPrimeEventuallyPred J : ℝ)

def IsCoreArithmeticLePred208 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (W : CombinatoricsGraphNs232 d n),
  ((IsConvexMeasureLePred94 W.b W.J : ℕ) : ℝ) ^ 2 / 3 ≤ ackermannBound W.J W.Λ ∧ ackermannBound W.J W.Λ ≤ MatrixLinearNs1650.sumDef_208 (IsConvexMeasureLePred W.J) W.Λ ∧
  MatrixLinearNs1650.sumDef_208 (IsConvexMeasureLePred W.J) W.Λ ≤ (1 + 3 / W.t ^ 2) * ackermannBound W.J W.Λ ∧
  MatrixLinearNs1650.sumDef_208 (IsConvexMeasureLePred W.J) W.Λ ≤ 2 / 5 * ((IsConvexMeasureLePred94 W.b W.J : ℕ) : ℝ) ^ 2

def primeDef_198 (J : ℝ) : Finset Nat.Primes := ((Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime).subtype Nat.Prime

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
    ∀ P ∈ primeDef_198 J, J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 ∧ ⌈J ^ 10⌉₊ ≤ (P : ℕ) ∧ Real.log (P : ℕ) ≤ 11 * Real.log J
def IsCoreArithmeticEqPred546 : Prop := IsCoreArithmeticLePred274 → IsLogPrimeCardLePred2

def IsPrimeCardExistsPred18 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (W : CombinatoricsGraphNs232 d n) (j : Fin n) (z : ℝ),
  W.t ^ 2 ≤ z → z ≤ 2 * W.J → ∃ (y : A.M.F) (B : Finset Nat.Primes),
    A.ConvexMeasureReductionNs2 y ∧ ConvexMeasureNs2026.ConvexMeasureNs836 y W.coreArithmeticDef_2088 ∧ d.D y ≤ (1 + W.coreArithmeticDef_2040) * ((j : ℕ) + 1) * ackermannBound W.J W.Λ * z + W.coreArithmeticDef_1596 ∧
    (B.card : ℝ) ≤ 2 * W.t⁻¹ ^ 3 * IsDisjointAbsPrimeEventuallyPred W.J + 2 * W.J ^ 4 ∧
    ∀ P ∈ primeDef_198 W.J, P ∉ B → ∃ E, IsZmodZmodExistsPred4 ((P : ℕ) ^ n) (fun _ : Unit => MatrixLinearNs370.expDef z 0) E (W.J⁻¹ ^ 4) ∧
      dist (A.primeDef_126 P y) (W.ζ P E (Pi.single ((), j) 1)) ≤ W.coreArithmeticDef_974
def IsCoreArithmeticEqPred1388 : Prop := IsPrimeExistsPred92 → IsPrimeCardExistsPred18

def IsSumNePred8 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (W : CombinatoricsGraphNs232 d n),
  (∀ P ∈ primeDef_198 W.J, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0) (k : ℕ), α ≠ γ →
    IsConvexMeasureLePred8 (fun j => a (α, j)) (fun j => a (γ, j)) → 2 * k + 8 ≤ ⌈W.J ^ 10⌉₊ →
    IsPolynomialRingsEqPred228 (W.ζ P) (ackermannBound W.J W.Λ) α γ a k (W.cardDef_92 k (∑ q, (a q : ℝ)))) ∧
  ∀ (k : ℕ) (s : ℝ), (k : ℝ) ≤ W.J → 0 ≤ s → s ≤ W.J →
    0 ≤ W.cardDef_92 k s ∧ W.cardDef_92 k s ≤ n * ((IsConvexMeasureLePred94 W.b W.J : ℕ) : ℝ) ^ 2 / (2 * W.t ^ 2)
def IsCoreArithmeticEqPred1096 : Prop := IsPrimeSumNePred → IsSumNePred8

def IsSumZmodLePred2 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (W : CombinatoricsGraphNs232 d n), ∀ P ∈ primeDef_198 W.J,
  ZmodZmodStruct (W.ζ P) (ackermannBound W.J W.Λ) (IsPrimeSumMemPred W.J W.Λ) (IsConvexMeasureLePred94 W.b W.J) ∧
  MatrixLinearNs1650.PolynomialRingsNs34 (W.ζ' P) (MatrixLinearNs1650.sumDef_208 (IsConvexMeasureLePred W.J) W.Λ) ∧
  (∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → towerBound → ZMod ((P : ℕ) ^ n)) (a : σ × Fin n → ℝ≥0),
    MatrixLinearNs1134 (fun ω α => E α ω) → dist (W.ζ' P E a) (W.ζ P E a) ≤ W.coreArithmeticDef_2188 * ∑ q, (a q : ℝ)) ∧
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → towerBound → ZMod ((P : ℕ) ^ n)) a (β : σ → (ZMod ((P : ℕ) ^ n))ˣ),
    MatrixLinearNs1134 (fun ω α => E α ω) → W.ζ P (fun α ω => β α * E α ω) a = W.ζ P E a

def IsCardExistsPred56 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (W : CombinatoricsGraphNs232 d n) (𝔖 : Finset ℝ),
  (∀ z ∈ 𝔖, W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J) → 100 * (n : ℝ) * 𝔖.card ≤ W.t ^ 3 →
  ∃ S : ConvexMeasureNs412 d n, CombinatoricsGraphNs S W.b W.J W.t ∧ S.sizes = 𝔖 ∧ S.c₀ = W.c₀ ∧ S.ζ = W.ζ ∧ S.ζ' = W.ζ'

def IsCoreArithmeticEqPred2386 : Prop := IsLogPrimeCardLePred2 → IsPrimeCardExistsPred18 → IsSumNePred8 → IsSumZmodLePred2 → IsCoreArithmeticLePred208 → IsCardExistsPred56

def IsCoreArithmeticLePred220 : Prop := ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) (b C : ℕ) (J t : ℝ), CombinatoricsGraphNs S b J t →
  ContainsSpecialLinear n b C S.c₀ J t → S.coreArithmeticDef_1400 ≤ 5 * J ^ 5 ∧ S.mvpoly_poly_eq_lem_4 ≤ 3 * J ^ (-7 / 8 : ℝ) ∧
    ∀ p : ℝ, 0 ≤ p → p ≤ 2 * J ^ (-1 / 3 : ℝ) → S.coreArithmeticDef_620 p ≤ S.lam / t ^ 6

def IsCoreArithmeticEqPred1778 : Prop :=
  IsCoreArithmeticLePred168 ∧ IsCoreArithmeticLePred312 ∧ IsCoreArithmeticLePred234 ∧ IsCoreArithmeticLePred248 ∧ IsCoreArithmeticLePred420 ∧ IsCoreArithmeticLePred98 ∧ CardSumStruct4 ∧
  IsPrimeLePred84 ∧ IsPrimeEqPred62 ∧ IsPrimeCardMemPred ∧ IsPrimeCardExistsPred16 ∧ IsPrimeMemPred12 ∧ IsLogPrimeSumLePred8 ∧ IsExpPrimeAbsNeZeroPred ∧
  IsAbsExistsPred22 ∧ IsCardExistsPred56 ∧ IsCoreArithmeticLePred220

end Arithmetic2.E
