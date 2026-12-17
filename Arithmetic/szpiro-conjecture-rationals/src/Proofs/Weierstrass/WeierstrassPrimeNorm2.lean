module
public import Proofs.Weierstrass.WeierstrassPrimeProd
public import Proofs.Weierstrass.WeierstrassNumberFieldMvpoly7

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 AuxNs3019.AuxNs531 Real WeierstrassCurve CongruenceSubgroup
open scoped Classical

def weierstrassDef_36 : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.Δ ≠ 0 → ∃ (C : VariableChange ℚ) (W : WeierstrassCurve ℤ),
    W.baseChange ℚ = C • E ∧ IsGloballyMinimalInternal W ∧ aux_decl_261 (W.baseChange ℚ) = aux_decl_261 E

def weierstrassDef_13 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimalInternal W →
    1 ≤ aux_decl_261 (W.baseChange ℚ) ∧ aux_sym_5228 W ∣ aux_decl_261 (W.baseChange ℚ)

def weierstrassDef_44 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimalInternal W →
    aux_decl_261 (W.baseChange ℚ) ∣ 1728 * aux_sym_5228 W

def nonsingularPoints_2 {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) :
    Set (W.baseChange ℚ_[p]).toAffine.Point :=
  {P | ∀ x y h, P = .some x y h → ¬ (‖x‖ ≤ 1 ∧ ‖2 * y + W.a₁ * x + W.a₃‖ < 1 ∧
    ‖W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)‖ < 1)}

noncomputable def auxDef_1900 {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) : ℕ :=
  (AddSubgroup.closure (nonsingularPoints_2 W)).index

noncomputable def tamagawaProduct_2 (W : WeierstrassCurve ℤ) : ℕ :=
  ∏ᶠ p : Nat.Primes,
    haveI : Fact (p : ℕ).Prime := ⟨p.2⟩
    auxDef_1900 (W.baseChange ℤ_[p])

def weierstrassPrimeCardDef : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimalInternal W →
    (∀ (p : ℕ) [Fact p.Prime], 1 ≤ auxDef_1900 (W.baseChange ℤ_[p]) ∧
      auxDef_1900 (W.baseChange ℤ_[p]) ≤ max 1 (padicValInt p W.Δ)) ∧
    tamagawaProduct_2 W ≤ W.Δ.natAbs.divisors.card

def weierstrassLogDef_11 : Prop :=
  ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → NaturalInequalityAtInternal ε K → ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 →
    IsGloballyMinimalInternal W → ∀ N : ℕ, N = aux_decl_261 (W.baseChange ℚ) →
      ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) ≤ aux_sym_7981 ε K N ^ 12 ∧
      faltingsHeightIntInternal W ≤ log (aux_sym_7981 ε K N) ∧
      ∀ k : ℕ, 1 ≤ k → (tamagawaProduct_2 W : ℝ) ≤ (2 * k) ^ 2 ^ k * aux_sym_7981 ε K N ^ (12 / k : ℝ)

def weierstrassLogDef_6 : Prop :=
  weierstrassComplexCoeffDef → ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → NaturalInequalityAtInternal ε K →
    ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimalInternal W → ∀ N : ℕ, N = aux_decl_261 (W.baseChange ℚ) →
      ∃ (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (c D : ℕ), weierstrassComplexDef_33 W L f ∧
        M ∣ 1728 * N ∧ N ∣ 1728 * M ∧ 1 ≤ c ∧ subgroupDef_36 (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
        subgroupComplexISupDef (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧
        (D : ℝ) ≤ 10 ^ 18 * N * (9 + log N) ^ 6 * aux_sym_7981 ε K N ^ 2

def weierstrassPrimeDef_53 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime], W.Δ ≠ 0 → IsGloballyMinimalInternal W →
    ∃ (C : VariableChange ℤ_[p]) (κ : KodairaSymbolInternal), C.u = 1 ∧ weierstrassDef_58 (C • W.baseChange ℤ_[p]) κ

def weierstrassPrimeDef_43 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (κ : KodairaSymbolInternal), W.Δ ≠ 0 → weierstrassDef_58 W κ →
    (∀ n, κ ≠ .ctor_4 n) → (p : ℤ_[p]) ∣ W.c₄ ∧ κ.auxDef_7558 + 1 ≤ W.Δ.valuation ∧
      W.Δ.valuation ≤ κ.auxDef_7558 + 1 + padicValNat p 1728

def weierstrassPrimeDef_11 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]), W.Δ ≠ 0 →
    (AddSubgroup.closure (nonsingularPoints_2 W) : Set _) = nonsingularPoints_2 W

def weierstrassPrimeDef_7 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (C : VariableChange ℤ_[p]),
    auxDef_1900 (C • W) = auxDef_1900 W

def weierstrassPrimeNormDef_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (x₁ y₁ x₂ y₂ : ℚ_[p]) (h₁ h₂) (r : ℝ),
    AuxNs631 W 1 1 1 1 1 → ‖x₁‖ < 1 → ‖x₂‖ < 1 → 0 < r →
    (‖x₁ - x₂‖ ≤ r ∧ r ≤ ‖y₁ - y₂‖ ∨ ‖y₁ + y₂ + W.a₁ * x₁ + W.a₃‖ ≤ r ∧
      r ≤ ‖x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₂ * (x₁ + x₂) + W.a₄ - W.a₁ * y₂‖) →
      (.some x₁ y₁ h₁ + .some x₂ y₂ h₂ : (W.baseChange ℚ_[p]).toAffine.Point) ∈ nonsingularPoints_2 W

def weierstrassPrimeDef_56 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (κ : KodairaSymbolInternal), W.Δ ≠ 0 → weierstrassDef_58 W κ →
    (∀ n, κ ≠ .ctor_4 n) → 1 ≤ auxDef_1900 W ∧ auxDef_1900 W ≤ min 4 κ.auxDef_7558

def auxDef_5786 : Prop := weierstrassPrimeDef_7 → weierstrassPrimeNormDef_2 → weierstrassPrimeDef_56

def weierstrassPrimeDef_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (n : ℕ), weierstrassDef_58 W (.ctor_4 n) →
    1 ≤ auxDef_1900 W ∧ auxDef_1900 W ≤ max n 1

def auxDef_12968 : Prop := weierstrassPrimeDef_7 → weierstrassMultisetDef_2 → weierstrassPrimeDef_2

def auxDef_13627 : Prop :=
  weierstrassPrimeDef_53 → weierstrassPrimeDef_43 → weierstrassPrimeDef_7 → weierstrassPrimeDef_56 → weierstrassPrimeDef_2 →
    weierstrassPrimeCardDef

def weierstrassDef_40 : Prop :=
  aux_decl_261 (⟨0, -1, 1, -10, -20⟩ : WeierstrassCurve ℚ) = 11 ∧
    tamagawaProduct_2 (⟨0, -1, 1, -10, -20⟩ : WeierstrassCurve ℤ) = 5

end AuxNs3019
