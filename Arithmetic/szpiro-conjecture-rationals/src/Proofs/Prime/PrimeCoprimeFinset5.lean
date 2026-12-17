module
public import Proofs.Prime.PrimeFinsetCard4

@[expose] public section

namespace AuxNs3019.AuxNs531

open AuxNs3019.AuxNs2509

def coprimeDef_12 : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, auxDef_8062 f →
    auxDef_8328 f 0 = 0 ∧ auxDef_8328 f 1 = 1 ∧
    ∀ m n : ℕ, m.Coprime n → auxDef_8328 f (m * n) = auxDef_8328 f m * auxDef_8328 f n

def auxDef_3175 : Prop :=
  coprimeDef_24 → auxDef_1771 → auxDef_8906 → coprimeDef_12

def primeDef_130 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ A B : ℤ,
    (aux_sym_10987 p 1 A B : ℝ) =
      -(aux_sym_9688 (auxDef_7820 p 2 A B) + aux_sym_9688 (auxDef_14049 p 1 2 A B)) ∧
    aux_sym_10987 p 2 A B = 0 ∧
    ∀ k : ℕ, 1 ≤ k → (aux_sym_10987 p (k + 2) A B : ℝ) =
      aux_sym_9688 (auxDef_7820 p (k + 1) A B) - aux_sym_9688 (auxDef_7820 p (k + 2) A B) +
      (if 5 ≤ k then
        aux_sym_9688 (auxDef_8618 p (k - 4) A B) - aux_sym_9688 (auxDef_8618 p (k - 3) A B)
      else 0) + auxDef_9207 p A B k

def primeDef_116 : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (p : ℕ), p.Prime → 5 ≤ p →
    auxDef_8328 f p = -1 / (p : ℝ) ^ 2 ∧
    ∀ k : ℕ, auxDef_8328 f (p ^ (k + 2)) = aux_sym_2327 p k * ((p : ℝ) ^ k) ^ ((5 : ℝ) / 6)

def auxDef_5127 : Prop := primeDef_130 → primeDef_8 → auxDef_8089 → primeDef_41 → primeDef_116

def auxDef_6949 : Prop :=
  ∀ p : ℕ, 5 ≤ p →
    (∀ k : ℕ, 0 ≤ aux_sym_2327 p k ∧ aux_sym_2327 p k ≤ 3 / (p : ℝ) ^ (k + 1)) ∧
    HasSum (fun k : ℕ => aux_sym_2327 p k * ((p : ℝ) ^ k) ^ ((5 : ℝ) / 6))
      (auxDef_12957 p - 1 + 1 / (p : ℝ) ^ 2) ∧ 1 ≤ auxDef_12957 p

def auxDef_13966 : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (p : ℕ), (p = 2 ∨ p = 3) →
    auxDef_8328 f p = -1 ∧ (∀ k : ℕ, auxDef_8328 f (p ^ (k + 2)) = auxDef_8354 f p k) ∧
    (∀ k : ℕ, 0 ≤ auxDef_8354 f p k ∧
      auxDef_8354 f p k ≤ (p : ℝ) ^ 12 * (p : ℝ) ^ (-(k : ℝ) / 6)) ∧ 0 < auxDef_8354 f p 0

def auxDef_7566 : Prop := auxDef_7359 → auxDef_13966

def primeFinsetSumDef_7 : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (p : ℕ), p.Prime → 5 ≤ p →
    HasSum (fun e : ℕ => auxDef_8328 f (p ^ e)) (auxDef_12957 p) ∧
    ∀ E : ℕ, ∑ e ∈ Finset.range E, |auxDef_8328 f (p ^ e)| * ((p : ℝ) ^ e) ^ ((1 : ℝ) / 36) ≤
      1 + 20 * (p : ℝ) ^ (-(13 : ℝ) / 12)

def auxDef_7502 : Prop := primeDef_116 → auxDef_6949 → primeFinsetSumDef_7

def finsetSumDef_157 : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (p : ℕ), (p = 2 ∨ p = 3) →
    HasSum (fun e : ℕ => auxDef_8328 f (p ^ e)) (sumDef_121 f p) ∧ 0 < sumDef_121 f p ∧
    ∀ E : ℕ, ∑ e ∈ Finset.range E, |auxDef_8328 f (p ^ e)| * ((p : ℝ) ^ e) ^ ((1 : ℝ) / 36) ≤
      (p : ℝ) ^ 17

def auxDef_8040 : Prop := auxDef_13966 → finsetSumDef_157

def finsetSumDef_156 : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, auxDef_8062 f → ∀ N : ℕ,
    ∑ n ∈ Finset.Icc 1 N, |auxDef_8328 f n| * (n : ℝ) ^ ((1 : ℝ) / 36) ≤ auxDef_1803

def auxDef_1223 : Prop :=
  coprimeDef_12 → finsetSumProdDef_5 → primeFinsetSumDef_7 → finsetSumDef_157 → finsetSumDef_156

def finsetSumProdDef : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, auxDef_8062 f →
    Multipliable (fun p : Nat.Primes => auxDef_427 f p) ∧ ∀ Y : ℝ, 1 ≤ Y →
      |∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, auxDef_8328 f n - ∏' p : Nat.Primes, auxDef_427 f p| ≤
        auxDef_1803 * Y ^ (-(1 : ℝ) / 36)

def auxDef_11588 : Prop :=
  coprimeDef_12 → finsetSumDef_156 → primeFinsetSumDef_7 → finsetSumDef_157 → finsetSumProdDef

def auxDef_12304 : Prop :=
  finsetSumProdDef → auxDef_6949 → finsetSumDef_157 → measureDef_14 → auxDef_9452

def auxDef_13016 : Prop :=
  finsetSumProdDef → measureDef_14 → ∀ C₁ C₂ : ℕ → ℕ, finsetCardDef_76 C₂ → finsetCardDef_89 C₁ →
    finsetCardSumDef_16 C₁ C₂ → auxDef_6809 (auxDef_4026 C₁ C₂)

def auxDef_7749 : Prop :=
  0 < auxDef_11689 → auxDef_10496 → filterDef_6

def auxDef_7469 : Prop := computableDef_93 → computableDef_196

end AuxNs3019.AuxNs531
