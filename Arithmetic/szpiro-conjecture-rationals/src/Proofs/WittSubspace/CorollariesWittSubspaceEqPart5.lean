module
public import Proofs.WittSubspace.CorollariesWittSubspaceExistsPart3
public import Proofs.WittSubspace.ConductorCountAbelianHeightsNs274

@[expose] public section

namespace Corollaries

open Corollaries.ConductorCount WeierstrassCurve

def IsWittSubspaceEqPred1132 : Prop := IsWittSubspaceEqPred1512 → IsWittSubspaceExistsPred160

def IsWittSubspaceEqPred1162 : Prop := IsPrimeExistsPred168 → IsPrimeExistsPred212

def IsPrimeNePred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (κ : AbelianHeightsNs354), IsAbsEqZeroPred26 W κ →
    (∀ n, κ ≠ .val_fld_2236 n) → (p : ℤ_[p]) ∣ W.c₄ ∧ (p : ℤ_[p]) ^ (κ.IsPrimeAbsPropPred4 + 1) ∣ W.Δ

def IsPrimeEqPred56 : Prop := IsPrimeNePred10 → IsPrimeNePred

def IsPrimeDvdPred20 (p : ℕ) [Fact p.Prime] (κ : AbelianHeightsNs354) (e : ℕ) : Prop :=
  ∀ W : WeierstrassCurve ℤ_[p], IsAbsEqZeroPred26 W κ → ¬ (p : ℤ_[p]) ^ e ∣ W.Δ

def IsPrimeLePred108 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (n : ℕ), 1 ≤ n → HasStarOrders W n →
    SatisfiesStarCondition W n → (p : ℤ_[p]) ^ (n + 4) ∣ W.b₈ ∧ ¬ (p : ℤ_[p]) ^ (n + 5) ∣ W.b₈

def IsWittSubspaceEqPred956 : Prop :=
  IsPrimeDvdPred20 3 .val_fld_5436 6 ∧ IsPrimeDvdPred20 3 .val_fld_5670 7 ∧ IsPrimeDvdPred20 3 .val_fld_2224 8

def IsWittSubspaceEqPred866 : Prop :=
  IsPrimeDvdPred20 3 .val_fld_1134 12 ∧ IsPrimeDvdPred20 3 .val_fld_1782 13 ∧
    IsPrimeDvdPred20 3 .val_fld_6626 14

def IsWittSubspaceEqPred1010 : Prop := ∀ n : ℕ, IsPrimeDvdPred20 3 (.val_fld_2836 n) (n + 10)

def IsWittSubspaceEqPred120 : Prop := IsPrimeLePred108 → IsWittSubspaceEqPred1010

def IsWittSubspaceEqPred1210 : Prop :=
  IsPrimeDvdPred20 2 .val_fld_5436 9 ∧ IsPrimeDvdPred20 2 .val_fld_2224 11 ∧ IsPrimeDvdPred20 2 .val_fld_1134 15

def IsWittSubspaceEqPred688 : Prop := IsPrimeDvdPred20 2 .val_fld_5670 10 ∧ IsPrimeDvdPred20 2 .val_fld_1782 16

def IsWittSubspaceEqPred848 : Prop := IsPrimeDvdPred20 2 (.val_fld_2836 0) 13 ∧ IsPrimeDvdPred20 2 .val_fld_6626 17

def IsWittSubspaceEqPred228 : Prop := ∀ n : ℕ, Odd n → IsPrimeDvdPred20 2 (.val_fld_2836 n) (n + 13)

def IsWittSubspaceEqPred896 : Prop := IsPrimeLePred108 → IsWittSubspaceEqPred228

def IsWittSubspaceLePred84 : Prop :=
  ∀ n : ℕ, Even n → 1 ≤ n → IsPrimeDvdPred20 2 (.val_fld_2836 n) (n + 13)

def IsWittSubspaceEqPred644 : Prop := IsPrimeLePred108 → IsWittSubspaceLePred84

def IsPadicValPrimeNeZeroPred4 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime], W.Δ ≠ 0 → IsGloballyMinimal W →
    ∀ f : ℕ, f = conductorExponent ((W.baseChange ℚ).baseChange ℚ_[p]) →
      (¬ (p : ℤ) ∣ W.Δ → f = 0) ∧ ((p : ℤ) ∣ W.Δ → ¬ (p : ℤ) ∣ W.c₄ → f = 1) ∧
        ((p : ℤ) ∣ W.Δ → (p : ℤ) ∣ W.c₄ → 2 ≤ f ∧ f ≤ 2 + padicValNat p 1728)

def IsWittSubspaceEqPred1182 : Prop :=
  IsPrimeValNeZeroPred8 → IsPrimeExistsPred212 → IsPadicValPrimeValNeZeroPred → IsPadicValPrimeNeZeroPred4

def IsWittSubspaceEqPred560 : Prop := IsPadicValPrimeNeZeroPred4 → IsWittSubspaceNeZeroPred10 ∧ IsPrimeNeZeroPred20

def IsWittSubspaceEqPred1008 : Prop := conductor_2 (⟨0, -1, 1, -10, -20⟩ : WeierstrassCurve ℚ) = 11

def IsWittSubspaceEqPred608 : Prop := IsPrimeValNeZeroPred8 → IsWittSubspaceEqPred1008

end Corollaries
