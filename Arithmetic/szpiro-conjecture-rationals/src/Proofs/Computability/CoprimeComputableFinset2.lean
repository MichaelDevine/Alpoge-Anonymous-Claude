module
public import Proofs.Finset.FinsetCard25

@[expose] public section

namespace AuxNs3019.AuxNs2509

open aux_sym_4157

def coprimeDef_23 : Prop :=
  ∀ A B : ℤ, A ≠ 0 → B ≠ 0 → aux_sym_2112 A B ≠ 0 →
    0 < (aux_sym_9843 A B).1 ∧ 0 < (aux_sym_9843 A B).2 ∧
    (aux_sym_9843 A B).1.Coprime (aux_sym_9843 A B).2 ∧
    ((aux_sym_9843 A B).1 + (aux_sym_9843 A B).2) * auxDef_10842 A B =
      max (max (4 * A.natAbs ^ 3) (27 * B.natAbs ^ 2)) (aux_sym_2112 A B).natAbs ∧
    (aux_sym_9843 A B).1 * (aux_sym_9843 A B).2 * ((aux_sym_9843 A B).1 + (aux_sym_9843 A B).2) *
      auxDef_10842 A B ^ 3 = 4 * A.natAbs ^ 3 * (27 * B.natAbs ^ 2) * (aux_sym_2112 A B).natAbs

def auxDef_748 : Prop :=
  ∀ A B : ℤ, aux_sym_1463 A B → A ≠ 0 → B ≠ 0 → aux_sym_2112 A B ≠ 0 →
    aux_sym_9553 ((aux_sym_9843 A B).1 * (aux_sym_9843 A B).2 * ((aux_sym_9843 A B).1 + (aux_sym_9843 A B).2)) *
        auxDef_10842 A B * aux_sym_8484 A B ≤
      auxDef_6670 * aux_sym_9248 A B * A.natAbs * B.natAbs

def auxDef_3439 : Prop := coprimeDef_23 → auxDef_748

def auxDef_4870 : Prop :=
  ∀ A B : ℤ, aux_sym_1463 A B → A ≠ 0 → B ≠ 0 → aux_sym_2112 A B ≠ 0 →
    (aux_sym_9553 ((aux_sym_9843 A B).1 * (aux_sym_9843 A B).2 * ((aux_sym_9843 A B).1 + (aux_sym_9843 A B).2)) :
        ℝ) * aux_sym_8484 A B ≤
      auxDef_6670 * aux_sym_9248 A B * (((aux_sym_9843 A B).1 + (aux_sym_9843 A B).2 : ℕ) : ℝ) *
        (aux_sym_3874 A B : ℝ) ^ (-(1 : ℝ) / 6) ∧
    (aux_sym_9843 A B).1 + (aux_sym_9843 A B).2 ≤ 31 * aux_sym_3874 A B

def auxDef_7735 : Prop := coprimeDef_23 → auxDef_748 → auxDef_4870

def coprimeDef_13 (K : ℕ → ℕ) : Prop :=
  ∀ L : ℝ, 1 ≤ L → ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
    (aux_sym_9553 (a * b * (a + b)) : ℝ) ≤ L * ((a + b : ℕ) : ℝ) ^ ((5 : ℝ) / 6) →
    ((a + b : ℕ) : ℝ) ≤ (K 34 : ℝ) ^ 7 * L ^ 8

def auxDef_7480 : Prop := ∀ K : ℕ → ℕ, auxDef_907 K → coprimeDef_13 K

def cardDef_46 : Prop :=
  ∀ (a b s : ℕ) (F : Finset (ℤ × ℤ)),
    (∀ q ∈ F, aux_sym_1463 q.1 q.2 ∧ q.1 ≠ 0 ∧ q.2 ≠ 0 ∧ aux_sym_2112 q.1 q.2 ≠ 0 ∧
      aux_sym_9843 q.1 q.2 = (a, b) ∧ aux_sym_8484 q.1 q.2 = s) →
    F.card ≤ 6 * 2 ^ (6 * a * b * (a + b)).primeFactors.card

def auxDef_4584 : Prop := coprimeDef_23 → cardDef_46

def cardDef_112 : Prop :=
  ∀ n m : ℕ, 1 ≤ m →
    (2 : ℝ) ^ m.primeFactors.card ≤ auxDef_12130 n * (m : ℝ) ^ (1 / ((n : ℝ) + 1))

def finsetCardDef_26 (K C : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ X Z : ℝ, 1 ≤ X → 1 ≤ Z → ∀ s : ℕ, 1 ≤ s → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, auxDef_10215 X Z q.1 q.2 ∧ aux_sym_8484 q.1 q.2 = s) →
    (S.card : ℝ) ≤
      auxDef_8017 K C n * X ^ (1 + 1 / (2 * ((n : ℝ) + 1))) * Z ^ (-(1 : ℝ) / 6) / s

def auxDef_9394 : Prop :=
  auxDef_4870 → cardDef_46 → cardDef_112 → ∀ K C : ℕ → ℕ, auxDef_907 K →
    coprimeDef_13 K → coprimeFinsetCardDef_2 C → finsetCardDef_26 K C

def auxDef_8509 : Prop :=
  auxDef_4870 → ∀ K C : ℕ → ℕ, coprimeDef_13 K → finsetCardDef_26 K C →
    finsetCardDef_65 (auxDef_11723 K C)

def finsetCardDef_50 : Prop :=
  ∀ n : ℕ, ∀ X : ℝ, 1 ≤ X → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, aux_sym_1463 q.1 q.2 ∧ (q.1 = 0 ∨ q.2 = 0) ∧ aux_sym_2112 q.1 q.2 ≠ 0 ∧
      (aux_sym_9248 q.1 q.2 : ℝ) ≤ X) →
    (S.card : ℝ) ≤ auxDef_1678 n * X ^ ((1 : ℝ) / 2 + 1 / ((n : ℝ) + 1))

def auxDef_6026 : Prop := cardDef_112 → finsetCardDef_50

def AuxNs5925 : Prop :=
  ∀ Z : ℝ, 1 ≤ Z → ∀ S : Finset (ℤ × ℤ), (∀ q ∈ S, (aux_sym_3874 q.1 q.2 : ℝ) ≤ Z) →
    (S.card : ℝ) ≤ 9 * Z ^ ((5 : ℝ) / 6)

def auxDef_10067 : Prop :=
  ∀ C : ℕ → ℕ, finsetCardDef_65 C → finsetCardDef_50 → AuxNs5925 → finsetCardDef_76 (auxDef_11053 C)

def auxDef_4863 : Prop :=
  ∀ A B : ℤ, aux_sym_2112 A B ≠ 0 → auxDef_6541 A B ≤ 6912 * aux_sym_3874 A B

def auxDef_6160 : Prop :=
  ∀ C₁ C₂ : ℕ → ℕ, finsetCardDef_65 C₁ → finsetCardDef_76 C₂ → auxDef_4863 →
    finsetCardDef_82 (auxDef_12471 C₁ C₂)

def computableDef_93 : Prop :=
  ∀ K C : ℕ → ℕ, Computable K → Computable C →
    Computable (auxDef_11723 K C) ∧ Computable (auxDef_11053 (auxDef_11723 K C)) ∧
    Computable (auxDef_12471 (auxDef_11723 K C) (auxDef_11053 (auxDef_11723 K C))) ∧
    Computable (auxDef_10586 (auxDef_11723 K C))

end AuxNs3019.AuxNs2509
