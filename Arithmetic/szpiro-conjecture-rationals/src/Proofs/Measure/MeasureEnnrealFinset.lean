module
public import Proofs.Finset.FinsetCard25

@[expose] public section

namespace AuxNs3019.AuxNs2509

open aux_sym_4157 MeasureTheory

def measureDef_14 : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
    volume (auxDef_12146 σ 1) ≠ ⊤ ∧ 0 < measureDef_10 σ ∧ measureDef_10 σ ≤ 1 ∧
    ∀ X : ℝ, 0 < X → (volume (auxDef_12146 σ X)).toReal = measureDef_10 σ * X ^ ((5 : ℝ) / 6)

def measureEnnrealDef_2 : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ X Z : ℝ, 0 < X → X ≤ Z →
    volume {p : ℝ × ℝ | p ∈ auxDef_12146 σ X ∧ Z < |p.1| ^ 3} ≤
      ENNReal.ofReal (X * Z ^ (-(1 : ℝ) / 6))

def auxDef_1381 : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ X : ℝ, 0 ≤ X → ∀ A : ℤ,
    {B : ℤ | 0 < σ * aux_sym_2112 A B ∧ ((σ * aux_sym_2112 A B : ℤ) : ℝ) ≤ X}.Finite ∧
    |(({B : ℤ | 0 < σ * aux_sym_2112 A B ∧ ((σ * aux_sym_2112 A B : ℤ) : ℝ) ≤ X}.ncard : ℕ) : ℝ) -
      measureDef_7 σ X A| ≤ 2

def measureFinsetSumDef_2 : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ X Z : ℝ, 1 ≤ X → 1 ≤ Z →
    |∑ A ∈ Finset.Icc (-(⌊Z ^ ((1 : ℝ) / 3)⌋₊ : ℤ)) (⌊Z ^ ((1 : ℝ) / 3)⌋₊ : ℤ),
        measureDef_7 σ X A - (volume (auxDef_7385 σ X Z)).toReal| ≤ 4 * X ^ ((1 : ℝ) / 2)

def auxDef_2711 : Prop := ∀ (σ : ℤ) (X Z : ℝ), (auxDef_12425 σ X Z).Finite

def AuxNs1262 : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ X Z : ℝ, 1 ≤ X → 1 ≤ Z →
    |(((auxDef_12425 σ X Z).ncard : ℕ) : ℝ) - (volume (auxDef_7385 σ X Z)).toReal| ≤
      8 * (Z ^ ((1 : ℝ) / 3) + X ^ ((1 : ℝ) / 2))

def auxDef_5846 : Prop := auxDef_1381 → measureFinsetSumDef_2 → auxDef_2711 → AuxNs1262

def finsetSumDef_93 : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ X Z : ℝ, 0 ≤ Z → ∀ M : ℕ, X < ((M : ℝ) + 1) ^ 12 →
    (({q : ℤ × ℤ | q ∈ auxDef_12425 σ X Z ∧ aux_sym_1463 q.1 q.2}.ncard : ℕ) : ℤ) =
      ∑ d ∈ Finset.Icc 1 M, ArithmeticFunction.moebius d *
        (((auxDef_12425 σ (X / (d : ℝ) ^ 12) (Z / (d : ℝ) ^ 12)).ncard : ℕ) : ℤ)

def finsetSumDef_56 : Prop :=
  ∀ M : ℕ, 1 ≤ M →
    |∑ d ∈ Finset.Icc 1 M, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 10 - 1 / sumDef_165| ≤
      1 / (M : ℝ) ^ 9

def auxDef_436 : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ X : ℝ, 1 ≤ X →
    |(({q : ℤ × ℤ | q ∈ auxDef_12425 σ X (X ^ 2) ∧ aux_sym_1463 q.1 q.2}.ncard : ℕ) : ℝ) -
        measureDef_10 σ / sumDef_165 * X ^ ((5 : ℝ) / 6)| ≤
      (512 * measureDef_10 σ + 20) * X ^ ((2 : ℝ) / 3)

def auxDef_4755 : Prop :=
  measureDef_14 → measureEnnrealDef_2 → AuxNs1262 → auxDef_2711 → finsetSumDef_93 →
    finsetSumDef_56 → auxDef_436

def finsetCardDef_71 (C : ℕ → ℕ) : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ n : ℕ, ∀ X : ℝ, 1 ≤ X → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, aux_sym_1463 q.1 q.2 ∧ 0 < σ * aux_sym_2112 q.1 q.2 ∧
      ((σ * aux_sym_2112 q.1 q.2 : ℤ) : ℝ) ≤ X ∧ X ^ 2 < ((|q.1| ^ 3 : ℤ) : ℝ)) →
    (S.card : ℝ) ≤ C n * X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1))

def auxDef_13198 : Prop := ∀ C : ℕ → ℕ, finsetCardDef_65 C → finsetCardDef_71 C

def auxDef_2473 : Prop :=
  ∀ C : ℕ → ℕ, auxDef_436 → measureDef_14 → auxDef_2711 → finsetCardDef_71 C →
    finsetCardDef_67 (auxDef_10586 C)

end AuxNs3019.AuxNs2509
