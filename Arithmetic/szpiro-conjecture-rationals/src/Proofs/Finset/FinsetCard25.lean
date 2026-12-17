module
public import Proofs.Measure.MeasurePrimeCoprime4

@[expose] public section

namespace AuxNs3019.AuxNs2509

open aux_sym_4157

def finsetCardDef_65 (C : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ X Z : ℝ, 1 ≤ X → 1 ≤ Z → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, auxDef_10215 X Z q.1 q.2) →
    (S.card : ℝ) ≤ C n * X ^ (1 + 1 / ((n : ℝ) + 1)) * Z ^ (-(1 : ℝ) / 6)

def finsetCardDef_49 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ X Z : ℝ, 1 ≤ X → 1 ≤ Z → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, auxDef_10215 X Z q.1 q.2) → (S.card : ℝ) ≤ C * X ^ (1 + ε) * Z ^ (-(1 : ℝ) / 6)

def auxDef_2299 : Prop :=
  ∀ K C : ℕ → ℕ, auxDef_907 K → coprimeFinsetCardDef_2 C → finsetCardDef_65 (auxDef_11723 K C)

def auxDef_12561 : Prop := aux_decl_844 → finsetCardDef_9 → finsetCardDef_49

def finsetCardDef_76 (C : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ X : ℝ, 1 ≤ X → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, aux_sym_1463 q.1 q.2 ∧ aux_sym_2112 q.1 q.2 ≠ 0 ∧
      (aux_sym_9248 q.1 q.2 : ℝ) ≤ X) →
    (S.card : ℝ) ≤ C n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1))

def AuxNs4620 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, aux_sym_1463 q.1 q.2 ∧ aux_sym_2112 q.1 q.2 ≠ 0 ∧
      (aux_sym_9248 q.1 q.2 : ℝ) ≤ X) →
    (S.card : ℝ) ≤ C * X ^ ((5 : ℝ) / 6 + ε)

def auxDef_5903 : Prop :=
  ∀ K C : ℕ → ℕ, auxDef_907 K → coprimeFinsetCardDef_2 C → finsetCardDef_76 (auxDef_11053 (auxDef_11723 K C))

def auxDef_7423 : Prop := aux_decl_844 → finsetCardDef_9 → AuxNs4620

def finsetCardDef_82 (C : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ X Z : ℝ, 1 ≤ X → 1 ≤ Z → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, aux_sym_1463 q.1 q.2 ∧ aux_sym_2112 q.1 q.2 ≠ 0 ∧
      (aux_sym_9248 q.1 q.2 : ℝ) ≤ X ∧ Z ≤ (auxDef_6541 q.1 q.2 : ℝ)) →
    (S.card : ℝ) ≤ C n * X ^ (1 + 1 / ((n : ℝ) + 1)) * Z ^ (-(1 : ℝ) / 6)

def finsetCardDef_22 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ X Z : ℝ, 1 ≤ X → 1 ≤ Z → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, aux_sym_1463 q.1 q.2 ∧ aux_sym_2112 q.1 q.2 ≠ 0 ∧
      (aux_sym_9248 q.1 q.2 : ℝ) ≤ X ∧ Z ≤ (auxDef_6541 q.1 q.2 : ℝ)) →
    (S.card : ℝ) ≤ C * X ^ (1 + ε) * Z ^ (-(1 : ℝ) / 6)

def auxDef_12151 : Prop :=
  ∀ K C : ℕ → ℕ, auxDef_907 K → coprimeFinsetCardDef_2 C →
    finsetCardDef_82 (auxDef_12471 (auxDef_11723 K C) (auxDef_11053 (auxDef_11723 K C)))

def auxDef_13588 : Prop := aux_decl_844 → finsetCardDef_9 → finsetCardDef_22

def finsetCardDef_67 (C : ℕ → ℕ) : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ n : ℕ, ∀ X : ℝ, 1 ≤ X → ∃ S : Finset (ℤ × ℤ),
    (∀ q : ℤ × ℤ, q ∈ S ↔ aux_sym_1463 q.1 q.2 ∧ 0 < σ * aux_sym_2112 q.1 q.2 ∧
      ((σ * aux_sym_2112 q.1 q.2 : ℤ) : ℝ) ≤ X) ∧
    |(S.card : ℝ) - measureDef_10 σ / sumDef_165 * X ^ ((5 : ℝ) / 6)| ≤
      C n * X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1))

def finsetCardDef_40 : Prop :=
  ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X →
    ∃ S : Finset (ℤ × ℤ),
      (∀ q : ℤ × ℤ, q ∈ S ↔ aux_sym_1463 q.1 q.2 ∧ 0 < σ * aux_sym_2112 q.1 q.2 ∧
        ((σ * aux_sym_2112 q.1 q.2 : ℤ) : ℝ) ≤ X) ∧
      |(S.card : ℝ) - measureDef_10 σ / sumDef_165 * X ^ ((5 : ℝ) / 6)| ≤ C * X ^ ((2 : ℝ) / 3 + ε)

def auxDef_9931 : Prop :=
  ∀ K C : ℕ → ℕ, auxDef_907 K → coprimeFinsetCardDef_2 C → finsetCardDef_67 (auxDef_10586 (auxDef_11723 K C))

def auxDef_5034 : Prop := aux_decl_844 → finsetCardDef_9 → finsetCardDef_40

end AuxNs3019.AuxNs2509
