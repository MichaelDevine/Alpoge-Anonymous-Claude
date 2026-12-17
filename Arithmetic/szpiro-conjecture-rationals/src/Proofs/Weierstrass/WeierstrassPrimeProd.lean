module
public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Algebra.BigOperators.Finprod

@[expose] public section

namespace AuxNs3019.AuxNs531

open WeierstrassCurve

inductive KodairaSymbolInternal where
  | ctor_4 (n : ℕ)
  | ctor_8
  | ctor_9
  | ctor_3
  | ctor_5 (n : ℕ)
  | ctor
  | ctor_2
  | ctor_10

def KodairaSymbolInternal.auxDef_7558 : KodairaSymbolInternal → ℕ
  | ctor_4 n => max n 1
  | ctor_8 => 1
  | ctor_9 => 2
  | ctor_3 => 3
  | ctor_5 n => n + 5
  | ctor => 7
  | ctor_2 => 8
  | ctor_10 => 9

variable {p : ℕ} [Fact p.Prime]

def AuxNs631 (W : WeierstrassCurve ℤ_[p]) (i₁ i₂ i₃ i₄ i₆ : ℕ) : Prop :=
  (p : ℤ_[p]) ^ i₁ ∣ W.a₁ ∧ (p : ℤ_[p]) ^ i₂ ∣ W.a₂ ∧ (p : ℤ_[p]) ^ i₃ ∣ W.a₃ ∧
    (p : ℤ_[p]) ^ i₄ ∣ W.a₄ ∧ (p : ℤ_[p]) ^ i₆ ∣ W.a₆

def HasCuspAtOriginInternal (W : WeierstrassCurve ℤ_[p]) : Prop :=
  (p : ℤ_[p]) ∣ W.a₃ ∧ (p : ℤ_[p]) ∣ W.a₄ ∧ (p : ℤ_[p]) ∣ W.a₆ ∧ (p : ℤ_[p]) ∣ W.b₂

noncomputable def aux_sym_4929 (W : WeierstrassCurve ℤ_[p]) : ℤ_[p] :=
  W.a₂ ^ 2 * W.a₄ ^ 2 - 4 * W.a₄ ^ 3 - 4 * W.a₂ ^ 3 * W.a₆ + 18 * W.a₂ * W.a₄ * W.a₆ -
    27 * W.a₆ ^ 2

def HasStarOrdersInternal (W : WeierstrassCurve ℤ_[p]) (n : ℕ) : Prop :=
  AuxNs631 W 1 1 ((n + 4) / 2) ((n + 5) / 2) (n + 3) ∧ ¬ (p : ℤ_[p]) ^ 2 ∣ W.a₂

def SatisfiesStarConditionInternal (W : WeierstrassCurve ℤ_[p]) (n : ℕ) : Prop :=
  if Odd n then ¬ (p : ℤ_[p]) ^ (n + 4) ∣ W.b₆
  else ¬ (p : ℤ_[p]) ^ (n + 5) ∣ W.a₄ ^ 2 - 4 * W.a₂ * W.a₆

def weierstrassDef_58 (W : WeierstrassCurve ℤ_[p]) : KodairaSymbolInternal → Prop
  | .ctor_4 n => (p : ℤ_[p]) ^ n ∣ W.Δ ∧ ¬ (p : ℤ_[p]) ^ (n + 1) ∣ W.Δ ∧
      (n = 0 ∨ ¬ (p : ℤ_[p]) ∣ W.c₄)
  | .ctor_8 => HasCuspAtOriginInternal W ∧ ¬ (p : ℤ_[p]) ^ 2 ∣ W.a₆
  | .ctor_9 => HasCuspAtOriginInternal W ∧ (p : ℤ_[p]) ^ 2 ∣ W.a₆ ∧ ¬ (p : ℤ_[p]) ^ 3 ∣ W.b₈
  | .ctor_3 => HasCuspAtOriginInternal W ∧ (p : ℤ_[p]) ^ 2 ∣ W.a₆ ∧ (p : ℤ_[p]) ^ 3 ∣ W.b₈ ∧
      ¬ (p : ℤ_[p]) ^ 3 ∣ W.b₆
  | .ctor_5 0 => AuxNs631 W 1 1 2 2 3 ∧ ¬ (p : ℤ_[p]) ^ 7 ∣ aux_sym_4929 W
  | .ctor_5 (n + 1) => HasStarOrdersInternal W (n + 1) ∧ SatisfiesStarConditionInternal W (n + 1)
  | .ctor => AuxNs631 W 1 2 2 3 4 ∧ ¬ (p : ℤ_[p]) ^ 5 ∣ W.b₆
  | .ctor_2 => AuxNs631 W 1 2 3 3 5 ∧ ¬ (p : ℤ_[p]) ^ 4 ∣ W.a₄
  | .ctor_10 => AuxNs631 W 1 2 3 4 5 ∧ ¬ (p : ℤ_[p]) ^ 6 ∣ W.a₆

def IsModelOfInternal (W : WeierstrassCurve ℤ_[p]) (E : WeierstrassCurve ℚ_[p]) : Prop :=
  ∃ C : VariableChange ℚ_[p], C • E = W.baseChange ℚ_[p]

def oggValues_2 (E : WeierstrassCurve ℚ_[p]) : Set ℕ :=
  {f | ∃ (W : WeierstrassCurve ℤ_[p]) (κ : KodairaSymbolInternal), IsModelOfInternal W E ∧ weierstrassDef_58 W κ ∧
    f + κ.auxDef_7558 = W.Δ.valuation + 1}

noncomputable def conductorExponentInternal (E : WeierstrassCurve ℚ_[p]) : ℕ := sInf (oggValues_2 E)

noncomputable def aux_decl_261 (E : WeierstrassCurve ℚ) : ℕ :=
  ∏ᶠ p : Nat.Primes,
    haveI : Fact (p : ℕ).Prime := ⟨p.2⟩
    (p : ℕ) ^ conductorExponentInternal (E.baseChange ℚ_[p])

def weierstrassDef_41 : Type :=
  Quotient (MulAction.orbitRel (VariableChange ℚ) (WeierstrassCurve ℚ))

def weierstrassDef_54 (E : WeierstrassCurve ℚ) : weierstrassDef_41 := Quotient.mk _ E

def weierstrassDef_76 (X : ℝ) : Set weierstrassDef_41 :=
  {κ | ∃ E : WeierstrassCurve ℚ, weierstrassDef_54 E = κ ∧ E.Δ ≠ 0 ∧ (aux_decl_261 E : ℝ) ≤ X}

def weierstrassDef_71 (A B : ℤ) : WeierstrassCurve ℚ := ⟨0, 0, 0, A, B⟩

noncomputable def aux_sym_10456 (p : ℕ) (A B : ℤ) : ℕ :=
  if h : p.Prime then
    haveI : Fact p.Prime := ⟨h⟩
    conductorExponentInternal ((weierstrassDef_71 A B).baseChange ℚ_[p])
  else 0

end AuxNs3019.AuxNs531
