module
public import Proofs.Finset.FinsetSumProd9
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

@[expose] public section

namespace AuxNs3019.AuxNs531

open aux_sym_4157 AuxNs3019.AuxNs2509 WeierstrassCurve

def auxDef_9055 (f : ℕ → ℤ → ℤ → ℕ) (X : ℝ) : Set (ℤ × ℤ) :=
  {q | aux_sym_1463 q.1 q.2 ∧ aux_sym_2112 q.1 q.2 ≠ 0 ∧ (auxDef_7081 f q.1 q.2 : ℝ) ≤ X}

def auxDef_6809 (C : ℕ → ℕ) : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, auxDef_8062 f → ∀ n : ℕ, ∀ X : ℝ, 1 ≤ X →
    (auxDef_9055 f X).Finite ∧
    |((auxDef_9055 f X).ncard : ℝ) - auxDef_3162 f * X ^ ((5 : ℝ) / 6)| ≤
      C n * X ^ ((5 : ℝ) / 6 - 1 / 3240 + 1 / ((n : ℝ) + 1))

def auxDef_895 : Prop :=
  ∀ K C : ℕ → ℕ, auxDef_907 K → coprimeFinsetCardDef_2 C →
    auxDef_6809 (auxDef_4026 (auxDef_11723 K C) (auxDef_11053 (auxDef_11723 K C)))

def auxDef_9452 : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, auxDef_8062 f →
    Multipliable (fun p : Nat.Primes => auxDef_427 f p) ∧ 0 < auxDef_3162 f

def auxDef_5621 (C : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ X : ℝ, 1 ≤ X → (weierstrassDef_76 X).Finite ∧
    |((weierstrassDef_76 X).ncard : ℝ) - auxDef_11689 * X ^ ((5 : ℝ) / 6)| ≤
      C n * X ^ ((5 : ℝ) / 6 - 1 / 3240 + 1 / ((n : ℝ) + 1))

def auxDef_10496 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X → (weierstrassDef_76 X).Finite ∧
    |((weierstrassDef_76 X).ncard : ℝ) - auxDef_11689 * X ^ ((5 : ℝ) / 6)| ≤
      C * X ^ ((5 : ℝ) / 6 - 1 / 3240 + ε)

def filterDef_6 : Prop :=
  0 < auxDef_11689 ∧ (∀ X : ℝ, (weierstrassDef_76 X).Finite) ∧
    Asymptotics.IsEquivalent Filter.atTop (fun X : ℝ => ((weierstrassDef_76 X).ncard : ℝ))
      fun X : ℝ => auxDef_11689 * X ^ ((5 : ℝ) / 6)

def auxDef_4630 : Prop :=
  ∀ K C : ℕ → ℕ, auxDef_907 K → coprimeFinsetCardDef_2 C →
    auxDef_5621 (auxDef_4026 (auxDef_11723 K C) (auxDef_11053 (auxDef_11723 K C)))

def auxDef_6548 : Prop := aux_decl_844 → finsetCardDef_9 → auxDef_10496

def auxDef_3713 : Prop := aux_decl_844 → finsetCardDef_9 → filterDef_6

def computableDef_196 : Prop :=
  ∀ K C : ℕ → ℕ, Computable K → Computable C →
    Computable (auxDef_4026 (auxDef_11723 K C) (auxDef_11053 (auxDef_11723 K C)))

def weierstrassPrimeDef_4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E : WeierstrassCurve ℚ_[p]), E.Δ ≠ 0 →
    ∃ (W : WeierstrassCurve ℤ_[p]) (κ : KodairaSymbolInternal), IsModelOfInternal W E ∧ weierstrassDef_58 W κ

def weierstrassPrimeDef_46 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E : WeierstrassCurve ℚ_[p]), E.Δ ≠ 0 →
    ∀ (W W' : WeierstrassCurve ℤ_[p]) (κ κ' : KodairaSymbolInternal), IsModelOfInternal W E → IsModelOfInternal W' E →
      weierstrassDef_58 W κ → weierstrassDef_58 W' κ' → κ = κ' ∧ W.Δ.valuation = W'.Δ.valuation

def weierstrassPrimeDef_35 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E : WeierstrassCurve ℚ_[p]), E.Δ ≠ 0 →
    ∀ (W : WeierstrassCurve ℤ_[p]) (κ : KodairaSymbolInternal), IsModelOfInternal W E → weierstrassDef_58 W κ →
      conductorExponentInternal E + κ.auxDef_7558 = W.Δ.valuation + 1

def auxDef_6898 : Prop :=
  ∀ A B : ℤ, aux_sym_1463 A B → aux_sym_2112 A B ≠ 0 →
    aux_decl_261 (weierstrassDef_71 A B) = auxDef_7081 aux_sym_10456 A B

end AuxNs3019.AuxNs531
