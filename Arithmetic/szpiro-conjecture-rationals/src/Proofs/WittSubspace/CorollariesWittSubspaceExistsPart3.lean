module
public import Proofs.AbelianHeights.ConductorCountAbelianHeightsNs354
public import Proofs.AbelianHeights.CorollariesSizeRoot

@[expose] public section

namespace Corollaries

open AbcStatement Corollaries.ConductorCount Real WeierstrassCurve CongruenceSubgroup
open scoped Classical

def IsWittSubspaceExistsPred160 : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.Δ ≠ 0 → ∃ (C : VariableChange ℚ) (W : WeierstrassCurve ℤ),
    W.baseChange ℚ = C • E ∧ IsGloballyMinimal W ∧ conductor_2 (W.baseChange ℚ) = conductor_2 E

def IsWittSubspaceNeZeroPred10 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal W →
    1 ≤ conductor_2 (W.baseChange ℚ) ∧ abelianHeightsDef_422 W ∣ conductor_2 (W.baseChange ℚ)

def IsPrimeNeZeroPred20 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal W →
    conductor_2 (W.baseChange ℚ) ∣ 1728 * abelianHeightsDef_422 W

def nonsingularPoints {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) :
    Set (W.baseChange ℚ_[p]).toAffine.Point :=
  {P | ∀ x y h, P = .some x y h → ¬ (‖x‖ ≤ 1 ∧ ‖2 * y + W.a₁ * x + W.a₃‖ < 1 ∧
    ‖W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)‖ < 1)}

noncomputable def localIndex {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) : ℕ :=
  (AddSubgroup.closure (nonsingularPoints W)).index

noncomputable def tamagawaProduct (W : WeierstrassCurve ℤ) : ℕ :=
  ∏ᶠ p : Nat.Primes,
    haveI : Fact (p : ℕ).Prime := ⟨p.2⟩
    localIndex (W.baseChange ℤ_[p])

def IsPadicValPrimeCardNeZeroPred : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal W →
    (∀ (p : ℕ) [Fact p.Prime], 1 ≤ localIndex (W.baseChange ℤ_[p]) ∧
      localIndex (W.baseChange ℤ_[p]) ≤ max 1 (padicValInt p W.Δ)) ∧
    tamagawaProduct W ≤ W.Δ.natAbs.divisors.card

def IsAbsNeZeroPred70 : Prop :=
  ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → NaturalInequalityAt ε K → ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 →
    IsGloballyMinimal W → ∀ N : ℕ, N = conductor_2 (W.baseChange ℚ) →
      ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) ≤ sizeRoot ε K N ^ 12 ∧
      faltingsHeightInt W ≤ log (sizeRoot ε K N) ∧
      ∀ k : ℕ, 1 ≤ k → (tamagawaProduct W : ℝ) ≤ (2 * k) ^ 2 ^ k * sizeRoot ε K N ^ (12 / k : ℝ)

def IsWittSubspaceExistsPred228 : Prop :=
  IsCoeffProdExistsPred → ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → NaturalInequalityAt ε K →
    ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal W → ∀ N : ℕ, N = conductor_2 (W.baseChange ℚ) →
      ∃ (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (c D : ℕ), IsAbelianHeightsPropPred32 W L f ∧
        M ∣ 1728 * N ∧ N ∣ 1728 * M ∧ 1 ≤ c ∧ IsAbelianHeightsMemPred4 (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
        IsNcardAbsExistsPred38 (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧
        (D : ℝ) ≤ 10 ^ 18 * N * (9 + log N) ^ 6 * sizeRoot ε K N ^ 2

def IsPrimeExistsPred212 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime], W.Δ ≠ 0 → IsGloballyMinimal W →
    ∃ (C : VariableChange ℤ_[p]) (κ : AbelianHeightsNs354), C.u = 1 ∧ IsAbsEqZeroPred26 (C • W.baseChange ℤ_[p]) κ

def IsPadicValPrimeValNeZeroPred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (κ : AbelianHeightsNs354), W.Δ ≠ 0 → IsAbsEqZeroPred26 W κ →
    (∀ n, κ ≠ .val_fld_2236 n) → (p : ℤ_[p]) ∣ W.c₄ ∧ κ.IsPrimeAbsPropPred4 + 1 ≤ W.Δ.valuation ∧
      W.Δ.valuation ≤ κ.IsPrimeAbsPropPred4 + 1 + padicValNat p 1728

def IsPrimeNeZeroPred4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]), W.Δ ≠ 0 →
    (AddSubgroup.closure (nonsingularPoints W) : Set _) = nonsingularPoints W

def IsPrimeEqPred12 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (C : VariableChange ℤ_[p]),
    localIndex (C • W) = localIndex W

def IsPrimeNormLePred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (x₁ y₁ x₂ y₂ : ℚ_[p]) (h₁ h₂) (r : ℝ),
    HasCoefficientOrders W 1 1 1 1 1 → ‖x₁‖ < 1 → ‖x₂‖ < 1 → 0 < r →
    (‖x₁ - x₂‖ ≤ r ∧ r ≤ ‖y₁ - y₂‖ ∨ ‖y₁ + y₂ + W.a₁ * x₁ + W.a₃‖ ≤ r ∧
      r ≤ ‖x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₂‖) →
      (.some x₁ y₁ h₁ + .some x₂ y₂ h₂ : (W.baseChange ℚ_[p]).toAffine.Point) ∈ nonsingularPoints W

def IsPrimeNeZeroPred38 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (κ : AbelianHeightsNs354), W.Δ ≠ 0 → IsAbsEqZeroPred26 W κ →
    (∀ n, κ ≠ .val_fld_2236 n) → 1 ≤ localIndex W ∧ localIndex W ≤ min 4 κ.IsPrimeAbsPropPred4

def IsWittSubspaceEqPred668 : Prop := IsPrimeEqPred12 → IsPrimeNormLePred → IsPrimeNeZeroPred38

def IsPrimeLePred2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (n : ℕ), IsAbsEqZeroPred26 W (.val_fld_2236 n) →
    1 ≤ localIndex W ∧ localIndex W ≤ max n 1

def IsWittSubspaceEqPred1456 : Prop := IsPrimeEqPred12 → AbelianHeightsStruct120 → IsPrimeLePred2

def IsWittSubspaceEqPred1532 : Prop :=
  IsPrimeExistsPred212 → IsPadicValPrimeValNeZeroPred → IsPrimeEqPred12 → IsPrimeNeZeroPred38 → IsPrimeLePred2 →
    IsPadicValPrimeCardNeZeroPred

def IsWittSubspaceEqPred902 : Prop :=
  conductor_2 (⟨0, -1, 1, -10, -20⟩ : WeierstrassCurve ℚ) = 11 ∧
    tamagawaProduct (⟨0, -1, 1, -10, -20⟩ : WeierstrassCurve ℤ) = 5

end Corollaries
