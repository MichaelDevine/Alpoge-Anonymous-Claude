module
public import Proofs.Weierstrass.WeierstrassNumberFieldFinrank
public import Proofs.NumberField.NumberFieldFinrankLog5

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module

def auxDef_12547 : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAtInternal (1 / ((n : ℝ) + 1)) (K n)) → auxDef_6502 (auxDef_357 K)

def auxDef_11223 : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAtInternal (1 / ((n : ℝ) + 1)) (K n)) → auxDef_11175 (auxDef_11543 K)

def auxDef_3017 : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAtInternal (1 / ((n : ℝ) + 1)) (K n)) → weierstrassDef_64 (auxDef_10742 K)

def auxDef_1646 : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAtInternal (1 / ((n : ℝ) + 1)) (K n)) → weierstrassDef_11 (auxDef_10742 K)

def auxDef_12565 : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAtInternal (1 / ((n : ℝ) + 1)) (K n)) →
    weierstrassDef_28 (auxDef_7705 K)

def auxDef_1203 : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAtInternal (1 / ((n : ℝ) + 1)) (K n)) → weierstrassLogDef_10 (auxDef_4914 K)

def auxDef_8006 : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAtInternal (1 / ((n : ℝ) + 1)) (K n)) → weierstrassComplexNormDef_7 (auxDef_3665 K)

def auxDef_12216 : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAtInternal (1 / ((n : ℝ) + 1)) (K n)) →
    weierstrassProdDef (auxDef_12858 K)

def computableDef_153 : Prop :=
  ∀ K : ℕ → ℕ, Computable K →
    Computable (auxDef_357 K) ∧ Computable (auxDef_11543 K) ∧ Computable (auxDef_10742 K) ∧
      Computable (auxDef_7705 K) ∧ Computable (auxDef_4914 K) ∧
      Computable (auxDef_3665 K) ∧ Computable (auxDef_12858 K)

def auxDef_6668 : Prop :=
  ∀ A : ℕ → ℕ → ℕ, (∀ d t : ℕ, aux_sym_6738 d (1 / ((t : ℝ) + 1)) (A d t)) →
    weierstrassNumberFieldFinrankDef_76 (auxDef_13226 A) ∧ weierstrassNumberFieldFinrankDef_51 (auxDef_13226 A)

def auxDef_9709 : Prop :=
  ∀ C : ℕ → ℕ → ℕ, (∀ d t : ℕ, SharpInequalityAtInternal d (1 / ((t : ℝ) + 1)) (C d t)) →
    SzpiroFieldSharpWithInternal (szpiroFieldSharpConst_2 C) ∧ JInvariantHeightFieldSharpWithInternal (szpiroFieldSharpConst_2 C)

def auxDef_5566 : Prop :=
  ∀ A : ℕ → ℕ → ℕ, (∀ d t : ℕ, aux_sym_6738 d (1 / ((t : ℝ) + 1)) (A d t)) →
    weierstrassNumberFieldFinrankDef_21 (auxDef_13226 A) ∧ weierstrassNumberFieldFinrankDef_75 (auxDef_5952 A)

def auxDef_3045 : Prop :=
  ∀ C : ℕ → ℕ → ℕ, (∀ d t : ℕ, SharpInequalityAtInternal d (1 / ((t : ℝ) + 1)) (C d t)) →
    GeneralisedSzpiroFieldSharpWithInternal (szpiroFieldSharpConst_2 C) ∧
      weierstrassNumberFieldFinrankDef_30 (auxDef_11739 C)

def auxDef_12388 : Prop :=
  ∀ A : ℕ → ℕ → ℕ, (∀ d t : ℕ, aux_sym_6738 d (1 / ((t : ℝ) + 1)) (A d t)) →
    weierstrassNumberFieldFinrankDef_45 (auxDef_8322 A)

def computableDef_55 : Prop :=
  ∀ A : ℕ → ℕ → ℕ, Computable₂ A →
    Computable₂ (auxDef_13226 A) ∧ Computable₂ (szpiroFieldSharpConst_2 A) ∧
      Computable₂ (auxDef_5952 A) ∧ Computable₂ (auxDef_11739 A) ∧
      Computable (auxDef_8322 A)

def auxDef_11665 : Prop := auxDef_2113 → auxDef_12689 → auxDef_12547

def auxDef_1761 : Prop := auxDef_2113 → auxDef_4039 → auxDef_11223

def auxDef_10177 : Prop :=
  auxDef_2113 → auxDef_4039 → weierstrassDef_67 → auxDef_2401 → auxDef_3017

def auxDef_7875 : Prop := auxDef_3017 → auxDef_1646 ∧ auxDef_12565

def auxDef_13118 : Prop := weierstrassLogDef_9 → auxDef_1203

def auxDef_3587 : Prop :=
  weierstrassDef_37 → weierstrassComplexNormDef_2 →
    (∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → NaturalInequalityAtInternal ε K → weierstrassDef_56 ε K) → auxDef_8006

def cardDef_145 : Prop :=
  ∀ k n : ℕ, 1 ≤ k → (n.divisors.card : ℝ) ≤ ((2 * k) ^ 2 ^ k : ℕ) * (n : ℝ) ^ (1 / (k : ℝ))

def auxDef_10316 : Prop :=
  cardDef_145 → auxDef_3017 → auxDef_12216

def auxDef_1712 : Prop :=
  auxDef_5115 → auxDef_13143 → weierstrassNumberFieldFinrankDef_29 → weierstrassNumberFieldLogDef_5 → auxDef_6668

def auxDef_894 : Prop :=
  auxDef_11261 → auxDef_13143 → weierstrassNumberFieldFinrankDef_29 → weierstrassNumberFieldLogDef_5 → auxDef_9709

def auxDef_12589 : Prop := weierstrassNumberFieldLogDef_2 → weierstrassNumberFieldLogDef_4 → auxDef_5566

def auxDef_8363 : Prop :=
  weierstrassNumberFieldLogDef_2 → weierstrassNumberFieldLogDef_4 → auxDef_3045

def auxDef_13046 : Prop :=
  ∀ A : ℕ → ℕ → ℕ, weierstrassNumberFieldFinrankDef_51 (auxDef_13226 A) → weierstrassNumberFieldFinrankDef_45 (auxDef_8322 A)

def auxDef_11154 : Prop :=
  (∀ C : ℕ → ℕ, weierstrassDef_64 C → weierstrassDef_55) ∧ (∀ C : ℕ → ℕ, weierstrassDef_11 C → weierstrassDef_9) ∧
    (∀ C : ℕ → ℕ, weierstrassLogDef_10 C → weierstrassLogDef_7) ∧
    (∀ A : ℕ → ℕ → ℕ, weierstrassNumberFieldFinrankDef_76 A → weierstrassNumberFieldFinrankDef_61) ∧
    (∀ A : ℕ → ℕ → ℕ, weierstrassNumberFieldFinrankDef_75 A → weierstrassNumberFieldFinrankDef_33)

end AuxNs3019
