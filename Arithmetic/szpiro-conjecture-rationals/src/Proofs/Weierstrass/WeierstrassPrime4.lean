module
public import Proofs.Weierstrass.WeierstrassPrimeNorm2
public import Proofs.Weierstrass.WeierstrassPrime3

@[expose] public section

namespace AuxNs3019

open AuxNs3019.AuxNs531 WeierstrassCurve

def auxDef_9980 : Prop := weierstrassDef_72 → weierstrassDef_36

def auxDef_10216 : Prop := weierstrassPrimeDef_40 → weierstrassPrimeDef_53

def weierstrassPrimeDef_19 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (κ : KodairaSymbolInternal), weierstrassDef_58 W κ →
    (∀ n, κ ≠ .ctor_4 n) → (p : ℤ_[p]) ∣ W.c₄ ∧ (p : ℤ_[p]) ^ (κ.auxDef_7558 + 1) ∣ W.Δ

def auxDef_6475 : Prop := weierstrassPrimeDef_48 → weierstrassPrimeDef_19

def weierstrassPrimeDef_38 (p : ℕ) [Fact p.Prime] (κ : KodairaSymbolInternal) (e : ℕ) : Prop :=
  ∀ W : WeierstrassCurve ℤ_[p], weierstrassDef_58 W κ → ¬ (p : ℤ_[p]) ^ e ∣ W.Δ

def weierstrassPrimeDef_51 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (n : ℕ), 1 ≤ n → HasStarOrdersInternal W n →
    SatisfiesStarConditionInternal W n → (p : ℤ_[p]) ^ (n + 4) ∣ W.b₈ ∧ ¬ (p : ℤ_[p]) ^ (n + 5) ∣ W.b₈

def auxDef_8539 : Prop :=
  weierstrassPrimeDef_38 3 .ctor_8 6 ∧ weierstrassPrimeDef_38 3 .ctor_9 7 ∧ weierstrassPrimeDef_38 3 .ctor_3 8

def auxDef_7530 : Prop :=
  weierstrassPrimeDef_38 3 .ctor 12 ∧ weierstrassPrimeDef_38 3 .ctor_2 13 ∧
    weierstrassPrimeDef_38 3 .ctor_10 14

def auxDef_8909 : Prop := ∀ n : ℕ, weierstrassPrimeDef_38 3 (.ctor_5 n) (n + 10)

def auxDef_1256 : Prop := weierstrassPrimeDef_51 → auxDef_8909

def auxDef_10733 : Prop :=
  weierstrassPrimeDef_38 2 .ctor_8 9 ∧ weierstrassPrimeDef_38 2 .ctor_3 11 ∧ weierstrassPrimeDef_38 2 .ctor 15

def auxDef_5938 : Prop := weierstrassPrimeDef_38 2 .ctor_9 10 ∧ weierstrassPrimeDef_38 2 .ctor_2 16

def auxDef_7414 : Prop := weierstrassPrimeDef_38 2 (.ctor_5 0) 13 ∧ weierstrassPrimeDef_38 2 .ctor_10 17

def auxDef_2131 : Prop := ∀ n : ℕ, Odd n → weierstrassPrimeDef_38 2 (.ctor_5 n) (n + 13)

def auxDef_7926 : Prop := weierstrassPrimeDef_51 → auxDef_2131

def auxDef_5029 : Prop :=
  ∀ n : ℕ, Even n → 1 ≤ n → weierstrassPrimeDef_38 2 (.ctor_5 n) (n + 13)

def auxDef_5543 : Prop := weierstrassPrimeDef_51 → auxDef_5029

def weierstrassPrimeDef_32 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime], W.Δ ≠ 0 → IsGloballyMinimalInternal W →
    ∀ f : ℕ, f = conductorExponentInternal ((W.baseChange ℚ).baseChange ℚ_[p]) →
      (¬ (p : ℤ) ∣ W.Δ → f = 0) ∧ ((p : ℤ) ∣ W.Δ → ¬ (p : ℤ) ∣ W.c₄ → f = 1) ∧
        ((p : ℤ) ∣ W.Δ → (p : ℤ) ∣ W.c₄ → 2 ≤ f ∧ f ≤ 2 + padicValNat p 1728)

def auxDef_10352 : Prop :=
  weierstrassPrimeDef_35 → weierstrassPrimeDef_53 → weierstrassPrimeDef_43 → weierstrassPrimeDef_32

def auxDef_4737 : Prop := weierstrassPrimeDef_32 → weierstrassDef_13 ∧ weierstrassDef_44

def weierstrassDef_47 : Prop := aux_decl_261 (⟨0, -1, 1, -10, -20⟩ : WeierstrassCurve ℚ) = 11

def auxDef_5162 : Prop := weierstrassPrimeDef_35 → weierstrassDef_47

end AuxNs3019
