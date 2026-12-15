module
public import Proofs.AbelianHeights.ConductorCountAbsNeZero

@[expose] public section

namespace Corollaries.ConductorCount

open Corollaries.ConvexMeasureNs782 WeierstrassCurve

def AbelianHeightsNs274 {p : ℕ} [Fact p.Prime] (W W' : WeierstrassCurve ℤ_[p]) : Prop :=
  ∃ r s t : ℤ_[p], W' = (⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W

def IsPrimeExistsPred124 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (a b c : ℤ_[p]), ¬ (p : ℤ_[p]) ∣ a → (p : ℤ_[p]) ∣ b ^ 2 - 4 * a * c →
    ∃ x : ℤ_[p], (p : ℤ_[p]) ∣ 2 * a * x + b ∧ (p : ℤ_[p]) ∣ a * x ^ 2 + b * x + c

def IsPrimeExistsPred190 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (a b c : ℤ_[p]),
    (p : ℤ_[p]) ∣ a ^ 2 * b ^ 2 - 4 * b ^ 3 - 4 * a ^ 3 * c + 18 * a * b * c - 27 * c ^ 2 →
    ∃ x : ℤ_[p], (p : ℤ_[p]) ∣ 3 * x ^ 2 + 2 * a * x + b ∧
      (p : ℤ_[p]) ∣ x ^ 3 + a * x ^ 2 + b * x + c

def IsPrimeExistsPred150 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]), (p : ℤ_[p]) ∣ W.Δ → (p : ℤ_[p]) ∣ W.c₄ →
    ∃ W' : WeierstrassCurve ℤ_[p], AbelianHeightsNs274 W W' ∧ HasCuspAtOrigin W'

def IsPrimeExistsPred48 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]), HasCuspAtOrigin W →
    (p : ℤ_[p]) ^ 2 ∣ W.a₆ → (p : ℤ_[p]) ^ 3 ∣ W.b₈ → (p : ℤ_[p]) ^ 3 ∣ W.b₆ →
    ∃ W' : WeierstrassCurve ℤ_[p], AbelianHeightsNs274 W W' ∧ HasCoefficientOrders W' 1 1 2 2 3

def IsPrimeExistsPred18 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]),
    (HasCoefficientOrders W 1 1 2 2 3 → (p : ℤ_[p]) ^ 7 ∣ cubicDisc W →
      ∃ W' : WeierstrassCurve ℤ_[p], AbelianHeightsNs274 W W' ∧ HasCoefficientOrders W' 1 1 2 3 4) ∧
    (HasCoefficientOrders W 1 2 2 3 4 → (p : ℤ_[p]) ^ 5 ∣ W.b₆ →
      ∃ W' : WeierstrassCurve ℤ_[p], AbelianHeightsNs274 W W' ∧ HasCoefficientOrders W' 1 2 3 3 5)

def IsWittSubspaceEqPred958 : Prop := IsPrimeExistsPred124 → IsPrimeExistsPred190 → IsPrimeExistsPred18

def IsPrimeExistsPred58 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (n : ℕ), 1 ≤ n → HasStarOrders W n →
    ¬ SatisfiesStarCondition W n →
    ∃ W' : WeierstrassCurve ℤ_[p], AbelianHeightsNs274 W W' ∧ HasStarOrders W' (n + 1)

def IsWittSubspaceEqPred1232 : Prop := IsPrimeExistsPred124 → IsPrimeExistsPred58

def IsPrimeNePred10 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (n : ℕ), 1 ≤ n → HasStarOrders W n →
    (p : ℤ_[p]) ^ (n + 6) ∣ W.Δ ∧ ¬ (p : ℤ_[p]) ^ 7 ∣ W.c₄ ∧ (p ≠ 2 → ¬ (p : ℤ_[p]) ^ 3 ∣ W.c₄)

def IsPrimeExistsPred168 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]), W.Δ ≠ 0 →
    ∃ W' : WeierstrassCurve ℤ_[p], AbelianHeightsNs274 W W' ∧
      ((∃ κ, IsAbsEqZeroPred26 W' κ) ∨ HasCoefficientOrders W' 1 2 3 4 6)

def IsWittSubspaceEqPred88 : Prop := IsPrimeExistsPred150 → IsPrimeExistsPred48 → IsPrimeExistsPred18 → IsPrimeExistsPred58 → IsPrimeNePred10 → IsPrimeExistsPred168

def IsWittSubspaceEqPred1078 : Prop := IsPrimeExistsPred168 → IsPrimeExistsPred14

def IsPrimeDvdPred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W W' : WeierstrassCurve ℤ_[p]), AbelianHeightsNs274 W W' →
    HasCuspAtOrigin W → HasCuspAtOrigin W' →
    ((p : ℤ_[p]) ^ 2 ∣ W.a₆ → (p : ℤ_[p]) ^ 2 ∣ W'.a₆) ∧
    ((p : ℤ_[p]) ^ 2 ∣ W.a₆ → (p : ℤ_[p]) ^ 3 ∣ W.b₈ → (p : ℤ_[p]) ^ 3 ∣ W'.b₈) ∧
    ((p : ℤ_[p]) ^ 2 ∣ W.a₆ → (p : ℤ_[p]) ^ 3 ∣ W.b₈ → (p : ℤ_[p]) ^ 3 ∣ W.b₆ →
      (p : ℤ_[p]) ^ 3 ∣ W'.b₆)

def IsPrimeDvdPred8 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W W' : WeierstrassCurve ℤ_[p]), AbelianHeightsNs274 W W' →
    (HasCoefficientOrders W 1 1 2 2 3 → HasCoefficientOrders W' 1 1 2 2 3 →
      (p : ℤ_[p]) ^ 7 ∣ cubicDisc W → (p : ℤ_[p]) ^ 7 ∣ cubicDisc W') ∧
    (HasCoefficientOrders W 1 1 2 3 4 → HasCoefficientOrders W' 1 1 2 3 4 →
      (p : ℤ_[p]) ^ 2 ∣ W.a₂ → (p : ℤ_[p]) ^ 2 ∣ W'.a₂)

def IsPrimeDvdPred26 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W W' : WeierstrassCurve ℤ_[p]), AbelianHeightsNs274 W W' →
    (HasCoefficientOrders W 1 2 2 3 4 → HasCoefficientOrders W' 1 2 2 3 4 →
      (p : ℤ_[p]) ^ 5 ∣ W.b₆ → (p : ℤ_[p]) ^ 5 ∣ W'.b₆) ∧
    (HasCoefficientOrders W 1 2 3 3 5 → HasCoefficientOrders W' 1 2 3 3 5 →
      (p : ℤ_[p]) ^ 4 ∣ W.a₄ → (p : ℤ_[p]) ^ 4 ∣ W'.a₄) ∧
    (HasCoefficientOrders W 1 2 3 4 5 → HasCoefficientOrders W' 1 2 3 4 5 →
      (p : ℤ_[p]) ^ 6 ∣ W.a₆ → (p : ℤ_[p]) ^ 6 ∣ W'.a₆)

def IsPrimeLePred106 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W W' : WeierstrassCurve ℤ_[p]) (n : ℕ), AbelianHeightsNs274 W W' → 1 ≤ n →
    HasStarOrders W n → HasStarOrders W' n → SatisfiesStarCondition W n → SatisfiesStarCondition W' n

def IsPrimeEqPred36 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W W' : WeierstrassCurve ℤ_[p]) (κ : AbelianHeightsNs354),
    AbelianHeightsNs274 W W' → IsAbsEqZeroPred26 W κ →
    (∀ κ' : AbelianHeightsNs354, IsAbsEqZeroPred26 W' κ' → κ = κ') ∧ ¬ HasCoefficientOrders W' 1 2 3 4 6

def IsWittSubspaceEqPred1224 : Prop :=
  IsPrimeDvdPred → IsPrimeDvdPred8 → IsPrimeDvdPred26 → IsPrimeLePred106 → IsPrimeEqPred36

def IsWittSubspaceEqPred30 : Prop := IsPrimeEqPred36 → IsPrimeValNeZeroPred10

def IsPrimeValNeZeroPred2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (κ : AbelianHeightsNs354), W.Δ ≠ 0 →
    IsAbsEqZeroPred26 W κ → κ.IsPrimeAbsPropPred4 ≤ W.Δ.valuation + 1

def IsWittSubspaceEqPred1402 : Prop := IsPrimeNePred10 → IsPrimeValNeZeroPred2

def IsWittSubspaceEqPred750 : Prop := IsPrimeValNeZeroPred10 → IsPrimeValNeZeroPred2 → IsPrimeValNeZeroPred8

def IsPrimeValNeZeroPred6 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W W' : WeierstrassCurve ℤ_[p]) (κ : AbelianHeightsNs354) (T : ℕ), 7 ≤ T →
    (∀ n, κ = .val_fld_2836 n → n + 5 ≤ T) → W'.a₁ = W.a₁ → W'.a₂ = W.a₂ → W'.a₃ = W.a₃ →
    (p : ℤ_[p]) ^ T ∣ W'.a₄ - W.a₄ → (p : ℤ_[p]) ^ T ∣ W'.a₆ - W.a₆ → W'.Δ ≠ 0 →
    W'.Δ.valuation = W.Δ.valuation → W.Δ ≠ 0 → IsAbsEqZeroPred26 W κ → IsAbsEqZeroPred26 W' κ

def IsPadicValPrimeValNeZeroPred2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A B : ℤ) (W : WeierstrassCurve ℤ_[p]), wittSubspaceDef_222 A B ≠ 0 →
    IsModelOf W ((abelianHeightsDef_798 A B).baseChange ℚ_[p]) →
    W.Δ ≠ 0 ∧
    (padicValInt p (16 * wittSubspaceDef_222 A B) < W.Δ.valuation → 48 * (p : ℤ_[p]) ^ 4 ∣ W.c₄) ∧
    ∀ (A' B' : ℤ) (M T : ℕ), A ≡ A' [ZMOD (p : ℤ) ^ M] → B ≡ B' [ZMOD (p : ℤ) ^ M] →
      2 * T + padicValInt p (16 * wittSubspaceDef_222 A B) ≤ 2 * M + W.Δ.valuation →
      3 * T + 6 + padicValInt p (16 * wittSubspaceDef_222 A B) ≤ 3 * M + W.Δ.valuation →
      ∃ W' : WeierstrassCurve ℤ_[p], IsModelOf W' ((abelianHeightsDef_798 A' B').baseChange ℚ_[p]) ∧
        W'.a₁ = W.a₁ ∧ W'.a₂ = W.a₂ ∧ W'.a₃ = W.a₃ ∧ (p : ℤ_[p]) ^ T ∣ W'.a₄ - W.a₄ ∧
        (p : ℤ_[p]) ^ T ∣ W'.a₆ - W.a₆ ∧
        W'.Δ * (wittSubspaceDef_222 A B : ℤ_[p]) = W.Δ * (wittSubspaceDef_222 A' B' : ℤ_[p])

def IsWittSubspaceEqPred816 : Prop :=
  IsPadicValPrimeValNeZeroPred2 → IsPrimeValNeZeroPred6 → IsPrimeNePred10 → IsWittSubspaceNeZeroPred30 primeDef_272

def IsPrimeValNeZeroPred4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (W : WeierstrassCurve ℤ_[p]) (κ : AbelianHeightsNs354),
    W.Δ ≠ 0 → IsAbsEqZeroPred26 W κ → ¬ ((p : ℤ_[p]) ^ 4 ∣ W.c₄ ∧ (p : ℤ_[p]) ^ 12 ∣ W.Δ) ∧
    (¬ (p : ℤ_[p]) ∣ W.Δ → κ.IsPrimeAbsPropPred4 = W.Δ.valuation + 1) ∧
    ((p : ℤ_[p]) ∣ W.Δ → ¬ (p : ℤ_[p]) ∣ W.c₄ → 1 + κ.IsPrimeAbsPropPred4 = W.Δ.valuation + 1) ∧
    ((p : ℤ_[p]) ∣ W.Δ → (p : ℤ_[p]) ∣ W.c₄ → 2 + κ.IsPrimeAbsPropPred4 = W.Δ.valuation + 1)

def IsPrimeValNeZeroPred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (W : WeierstrassCurve ℤ_[p]) (κ : AbelianHeightsNs354),
    (∀ n, κ ≠ .val_fld_2236 n) → (∀ n, κ ≠ .val_fld_2836 (n + 1)) → W.Δ ≠ 0 → IsAbsEqZeroPred26 W κ →
    (p : ℤ_[p]) ∣ W.c₄ ∧ W.Δ.valuation = κ.IsPrimeAbsPropPred4 + 1

def IsPrimeValNeZeroPred12 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (W : WeierstrassCurve ℤ_[p]) (n : ℕ), 1 ≤ n → W.Δ ≠ 0 →
    HasStarOrders W n → SatisfiesStarCondition W n → (p : ℤ_[p]) ∣ W.c₄ ∧ W.Δ.valuation = n + 6

def IsWittSubspaceEqPred218 : Prop := IsPrimeValNeZeroPred → IsPrimeValNeZeroPred12 → IsPrimeNePred10 → IsPrimeValNeZeroPred4

def IsPrimeNeZeroPred36 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ A B : ℤ, IsWittSubspaceDvdPred2 p A B → wittSubspaceDef_222 A B ≠ 0 →
    primeDef_272 p A B = IsWittSubspaceLtPred6 p A B

def IsWittSubspaceEqPred566 : Prop := IsPrimeExistsPred14 → IsPrimeValNeZeroPred4 → IsPrimeNeZeroPred36

def IsWittSubspaceEqPred1546 : Prop := IsPrimeNeZeroPred36 → IsAbelianHeightsNeZeroPred44

def IsWittSubspaceEqPred1512 : Prop :=
  ∀ (C : VariableChange ℚ) (E : WeierstrassCurve ℚ), conductor_2 (C • E) = conductor_2 E

def IsWittSubspaceExistsPred170 : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.Δ ≠ 0 → ∃ A B : ℤ, IsPrimeDvdPred4 A B ∧ wittSubspaceDef_222 A B ≠ 0 ∧
    abelianHeightsDef_618 (abelianHeightsDef_798 A B) = abelianHeightsDef_618 E

def IsWittSubspaceEqPred260 : Prop :=
  ∀ A B A' B' : ℤ, IsPrimeDvdPred4 A B → IsPrimeDvdPred4 A' B' →
    abelianHeightsDef_618 (abelianHeightsDef_798 A B) = abelianHeightsDef_618 (abelianHeightsDef_798 A' B') → A = A' ∧ B = B'

def IsWittSubspaceEqPred1170 : Prop :=
  ∀ X : ℝ, Set.BijOn (fun q : ℤ × ℤ => abelianHeightsDef_618 (abelianHeightsDef_798 q.1 q.2))
    (IsAbsNeZeroPred46 primeDef_272 X) (IsAbsExistsPred378 X)

def IsWittSubspaceEqPred930 : Prop :=
  IsWittSubspaceExistsPred170 → IsWittSubspaceEqPred260 → IsWittSubspaceEqPred1512 → IsAbelianHeightsNeZeroPred44 →
    IsWittSubspaceEqPred1170

end Corollaries.ConductorCount
