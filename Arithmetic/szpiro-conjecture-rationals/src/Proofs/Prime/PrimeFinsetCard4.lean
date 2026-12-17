module
public import Proofs.Measure.MeasurePrimeCoprime3

@[expose] public section

namespace AuxNs3019.AuxNs531

open AuxNs3019.AuxNs2509

def primeDef_159 : Prop :=
  ∀ A B : ℤ, aux_sym_2112 A B ≠ 0 →
    aux_sym_9248 A B * auxDef_5920 A B = (aux_sym_2112 A B).natAbs ∧
    ∀ p : ℕ, p.Prime → (auxDef_5920 A B).factorization p = auxDef_9711 p A B ∧
      auxDef_9711 p A B + auxDef_1166 p A B = auxDef_13015 p A B ∧
      (aux_sym_9248 A B).factorization p = auxDef_1166 p A B ∧
      (5 ≤ p → (auxDef_9249 p A B ↔ 1 ≤ auxDef_9711 p A B))

def auxDef_8906 : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (n : ℕ) (A B : ℤ), |aux_sym_9229 n A B| ≤ 1 ∧
    (1 ≤ n → 0 < prodDef_65 f n A B ∧ prodDef_65 f n A B ≤ n)

def primeDef_65 : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, auxDef_8062 f → ∀ p : ℕ, p.Prime → ∀ e : ℕ,
    ∀ A B A' B' : ℤ, A ≡ A' [ZMOD (p : ℤ) ^ (6 * e)] → B ≡ B' [ZMOD (p : ℤ) ^ (6 * e)] →
      aux_sym_10987 p e A B = aux_sym_10987 p e A' B' ∧
      (aux_sym_10987 p e A B ≠ 0 → aux_sym_1667 f p e A B = aux_sym_1667 f p e A' B')

def auxDef_1771 : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, auxDef_8062 f → ∀ n : ℕ,
    ∀ A B A' B' : ℤ, A ≡ A' [ZMOD (n : ℤ) ^ 6] → B ≡ B' [ZMOD (n : ℤ) ^ 6] →
      aux_sym_9229 n A B = aux_sym_9229 n A' B' ∧
      (aux_sym_9229 n A B ≠ 0 → prodDef_65 f n A B = prodDef_65 f n A' B')

def auxDef_9700 : Prop := primeDef_65 → auxDef_1771

def cardDef_151 : Prop :=
  ∀ A B : ℤ, aux_sym_2112 A B ≠ 0 →
    (∀ n : ℕ, 1 ≤ n → aux_sym_9229 n A B ≠ 0 → n ∣ 36 * (aux_sym_2112 A B).natAbs ^ 3) ∧
    ((36 * (aux_sym_2112 A B).natAbs ^ 3).divisors.filter fun n => aux_sym_9229 n A B ≠ 0).card ≤
      9 * 3 ^ (aux_sym_9248 A B).primeFactors.card

def auxDef_12085 : Prop := primeDef_159 → finsetSumProdDef_5 → cardDef_151

def sumDef_204 : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (A B : ℤ), aux_sym_2112 A B ≠ 0 → ∀ φ : ℝ → ℝ,
    ∑ n ∈ (36 * (aux_sym_2112 A B).natAbs ^ 3).divisors,
        (aux_sym_9229 n A B : ℝ) * φ (prodDef_65 f n A B) =
      aux_sym_9688 (aux_sym_1463 A B) *
        φ (((|aux_sym_2112 A B| : ℤ) : ℝ) / auxDef_7081 f A B)

def auxDef_4874 : Prop := primeDef_159 → finsetSumProdDef_5 → sumDef_204

def finsetCardSumDef_22 : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (X Y : ℝ), 1 ≤ Y → ∀ A B : ℤ, aux_sym_2112 A B ≠ 0 →
    |aux_sym_9688 (aux_sym_1463 A B ∧ (auxDef_7081 f A B : ℝ) ≤ X) -
        ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, auxDef_12064 f X n A B| ≤
      aux_sym_9688 (auxDef_12102 f X Y A B) * (9 * 3 ^ (aux_sym_9248 A B).primeFactors.card)

def auxDef_6650 : Prop :=
  sumDef_204 → cardDef_151 → auxDef_8906 → finsetCardSumDef_22

def auxDef_11184 : Prop :=
  ∀ A B : ℤ, aux_sym_2112 A B ≠ 0 → ∃ (d : ℕ) (A' B' : ℤ), 1 ≤ d ∧ A = (d : ℤ) ^ 4 * A' ∧
    B = (d : ℤ) ^ 6 * B' ∧ aux_sym_1463 A' B'

def auxDef_13718 : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (d : ℕ) (A' B' : ℤ), 1 ≤ d → aux_sym_1463 A' B' →
    aux_sym_2112 A' B' ≠ 0 → ∀ n : ℕ, 1 ≤ n →
      aux_sym_9229 n ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B') ≠ 0 →
      n ∣ 36 * d * auxDef_5920 A' B' ^ 3 ∧
      prodDef_65 f n ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B') ≤ auxDef_5920 A' B'

def auxDef_7322 : Prop := primeDef_159 → auxDef_13718

def cardDef_103 : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (X Y : ℝ), 1 ≤ X → 1 ≤ Y → ∀ A B : ℤ, auxDef_12102 f X Y A B →
    ∃ (d : ℕ) (A' B' : ℤ), 1 ≤ d ∧ A = (d : ℤ) ^ 4 * A' ∧ B = (d : ℤ) ^ 6 * B' ∧
      aux_sym_1463 A' B' ∧ aux_sym_2112 A' B' ≠ 0 ∧
      (d : ℝ) ^ 12 * aux_sym_9248 A' B' ≤ X ∧
      Y < 36 * (d : ℝ) * (auxDef_5920 A' B' : ℝ) ^ 3 ∧
      (aux_sym_9248 A B).primeFactors.card ≤
        (d * aux_sym_9248 A' B').primeFactors.card

def auxDef_8079 : Prop :=
  auxDef_11184 → auxDef_13718 → primeDef_159 → cardDef_103

def finsetCardDef_83 (C₁ C₂ : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ X T : ℝ, 1 ≤ X → 0 < T → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, aux_sym_1463 q.1 q.2 ∧ aux_sym_2112 q.1 q.2 ≠ 0 ∧
      (aux_sym_9248 q.1 q.2 : ℝ) ≤ X ∧ T < auxDef_5920 q.1 q.2) →
    (S.card : ℝ) ≤ auxDef_1678 n * X ^ ((1 : ℝ) / 2 + 1 / ((n : ℝ) + 1)) +
      2 * (C₁ n + C₂ n) * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * T ^ (-(1 : ℝ) / 12)

def auxDef_13273 : Prop :=
  primeDef_159 → finsetCardDef_50 → ∀ C₁ C₂ : ℕ → ℕ, finsetCardDef_65 C₁ → finsetCardDef_76 C₂ →
    finsetCardDef_83 C₁ C₂

def finsetCardDef_29 (C₁ C₂ : ℕ → ℕ) : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (n : ℕ) (X Y : ℝ), 1 ≤ Y → Y ≤ X → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, auxDef_12102 f X Y q.1 q.2) →
    (S.card : ℝ) ≤
      auxDef_7498 C₁ C₂ n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * Y ^ (-(1 : ℝ) / 36)

def auxDef_5312 : Prop :=
  cardDef_103 → ∀ C₁ C₂ : ℕ → ℕ, finsetCardDef_83 C₁ C₂ → finsetCardDef_29 C₁ C₂

def cardDef_12 : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (n : ℕ) (X Y : ℝ), 1 ≤ X → 1 ≤ Y → ∀ A B : ℤ, auxDef_12102 f X Y A B →
    (3 : ℝ) ^ (aux_sym_9248 A B).primeFactors.card ≤
      (auxDef_12130 n : ℝ) ^ 2 * X ^ (2 / ((n : ℝ) + 1))

def auxDef_1552 : Prop := cardDef_103 → cardDef_112 → cardDef_12

def finsetCardDef_89 (C : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ X : ℝ, 1 ≤ X → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, aux_sym_1463 q.1 q.2 ∧ aux_sym_2112 q.1 q.2 ≠ 0 ∧
      (aux_sym_9248 q.1 q.2 : ℝ) ≤ X ∧ X ^ 2 < ((|q.1| ^ 3 : ℤ) : ℝ)) →
    (S.card : ℝ) ≤ (auxDef_1678 n + C n) * X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1))

def auxDef_10431 : Prop := finsetCardDef_50 → ∀ C : ℕ → ℕ, finsetCardDef_65 C → finsetCardDef_89 C

def finsetSumDef_43 : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, auxDef_8062 f → ∀ (n : ℕ) (X : ℝ), 1 ≤ n → (n : ℝ) ≤ X →
    ∀ U : Finset (ℤ × ℤ),
      (∀ q ∈ U, aux_sym_2112 q.1 q.2 ≠ 0 ∧ ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2) →
      (∀ q : ℤ × ℤ, aux_sym_2112 q.1 q.2 ≠ 0 → ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2 →
        ((|aux_sym_2112 q.1 q.2| : ℤ) : ℝ) ≤ n * X → q ∈ U) →
      |∑ q ∈ U, auxDef_12064 f X n q.1 q.2 - auxDef_3035 * auxDef_8328 f n * X ^ ((5 : ℝ) / 6)| ≤
        48 * (n : ℝ) ^ 13 * X ^ ((2 : ℝ) / 3)

def auxDef_1405 : Prop := cardDef_6 → auxDef_1771 → auxDef_8906 → finsetSumDef_43

def finsetCardSumDef_16 (C₁ C₂ : ℕ → ℕ) : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, auxDef_8062 f → ∀ (n : ℕ) (X Y : ℝ), 1 ≤ Y → Y ≤ X →
    ∀ S : Finset (ℤ × ℤ),
      (∀ q : ℤ × ℤ, q ∈ S ↔ q ∈ auxDef_9055 f X ∧ ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2) →
      |(S.card : ℝ) -
          auxDef_3035 * (∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, auxDef_8328 f m) * X ^ ((5 : ℝ) / 6)| ≤
        48 * Y ^ 14 * X ^ ((2 : ℝ) / 3) + 9 * (auxDef_12130 n : ℝ) ^ 2 * auxDef_7498 C₁ C₂ n *
          X ^ ((5 : ℝ) / 6 + 3 / ((n : ℝ) + 1)) * Y ^ (-(1 : ℝ) / 36)

def auxDef_4190 : Prop :=
  finsetCardSumDef_22 → finsetSumDef_43 → auxDef_2711 → cardDef_12 →
    ∀ C₁ C₂ : ℕ → ℕ, finsetCardDef_29 C₁ C₂ → finsetCardSumDef_16 C₁ C₂

end AuxNs3019.AuxNs531
