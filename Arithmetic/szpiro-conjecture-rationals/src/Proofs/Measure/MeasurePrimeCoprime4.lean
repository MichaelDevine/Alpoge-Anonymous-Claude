module
public import Proofs.NumberField.NumberFieldFinrankIdeal6

@[expose] public section

namespace AuxNs3019.AuxNs2509

open aux_sym_4157 MeasureTheory

def aux_sym_2112 (A B : ℤ) : ℤ := 4 * A ^ 3 + 27 * B ^ 2

def aux_sym_1463 (A B : ℤ) : Prop := ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ 4 ∣ A ∧ (p : ℤ) ^ 6 ∣ B)

def aux_sym_9248 (A B : ℤ) : ℕ :=
  ∏ p ∈ (aux_sym_2112 A B).natAbs.primeFactors with 5 ≤ p, if (p : ℤ) ∣ A then p ^ 2 else p

def aux_sym_3874 (A B : ℤ) : ℕ := max (A.natAbs ^ 3) (B.natAbs ^ 2)

def auxDef_10842 (A B : ℤ) : ℕ := Nat.gcd (4 * A.natAbs ^ 3) (27 * B.natAbs ^ 2)

def auxDef_9697 (A B : ℤ) : ℤ := 4 * A ^ 3 / (auxDef_10842 A B : ℤ)

def auxDef_11545 (A B : ℤ) : ℤ := 27 * B ^ 2 / (auxDef_10842 A B : ℤ)

def auxDef_5766 (A B : ℤ) : ℤ := auxDef_9697 A B + auxDef_11545 A B

def aux_sym_9843 (A B : ℤ) : ℕ × ℕ :=
  if 0 < auxDef_9697 A B then ((auxDef_9697 A B).natAbs, (auxDef_11545 A B).natAbs)
  else if 0 < auxDef_5766 A B then ((auxDef_5766 A B).natAbs, (auxDef_9697 A B).natAbs)
  else ((auxDef_11545 A B).natAbs, (auxDef_5766 A B).natAbs)

def aux_sym_8484 (A B : ℤ) : ℕ :=
  ∏ p ∈ (Nat.gcd A.natAbs B.natAbs).primeFactors with
    (5 : ℕ) ≤ p ∧ ¬ ((p : ℕ) : ℤ) ∣ auxDef_9697 A B * auxDef_11545 A B * auxDef_5766 A B, p

def auxDef_4728 (A B : ℤ) : ℚ := ((6912 * A ^ 3 : ℤ) : ℚ) / (aux_sym_2112 A B : ℚ)

def auxDef_6541 (A B : ℤ) : ℕ := max (auxDef_4728 A B).num.natAbs (auxDef_4728 A B).den

def auxDef_10215 (X Z : ℝ) (A B : ℤ) : Prop :=
  aux_sym_1463 A B ∧ A ≠ 0 ∧ B ≠ 0 ∧ aux_sym_2112 A B ≠ 0 ∧
    (aux_sym_9248 A B : ℝ) ≤ X ∧ Z ≤ (aux_sym_3874 A B : ℝ)

def auxDef_12146 (σ : ℤ) (X : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < (σ : ℝ) * (4 * p.1 ^ 3 + 27 * p.2 ^ 2) ∧ (σ : ℝ) * (4 * p.1 ^ 3 + 27 * p.2 ^ 2) ≤ X}

def auxDef_7385 (σ : ℤ) (X Z : ℝ) : Set (ℝ × ℝ) := {p | p ∈ auxDef_12146 σ X ∧ |p.1| ^ 3 ≤ Z}

noncomputable def measureDef_10 (σ : ℤ) : ℝ := (volume (auxDef_12146 σ 1)).toReal

noncomputable def measureDef_7 (σ : ℤ) (X a : ℝ) : ℝ :=
  (volume {b : ℝ | (a, b) ∈ auxDef_12146 σ X}).toReal

noncomputable def sumDef_165 : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 10

def auxDef_12425 (σ : ℤ) (X Z : ℝ) : Set (ℤ × ℤ) :=
  {q | 0 < σ * aux_sym_2112 q.1 q.2 ∧ ((σ * aux_sym_2112 q.1 q.2 : ℤ) : ℝ) ≤ X ∧
    ((|q.1| ^ 3 : ℤ) : ℝ) ≤ Z}

def auxDef_907 (K : ℕ → ℕ) : Prop := ∀ n : ℕ, NaturalInequalityAtInternal (1 / ((n : ℝ) + 1)) (K n)

def coprimeFinsetCardDef_2 (C : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ X Y : ℝ, 2 ≤ X → 1 ≤ Y → ∀ S : Finset (ℕ × ℕ),
    (∀ t ∈ S, 0 < t.1 ∧ 0 < t.2 ∧ t.1.Coprime t.2 ∧ ((t.1 + t.2 : ℕ) : ℝ) ≤ X ∧
      (aux_sym_9553 (t.1 * t.2 * (t.1 + t.2)) : ℝ) ≤ ((t.1 + t.2 : ℕ) : ℝ) * Y) →
    (S.card : ℝ) ≤ C n * Y * X ^ (1 / ((n : ℝ) + 1))

def finsetCardDef_9 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ X Y : ℝ, 2 ≤ X → 1 ≤ Y → ∀ S : Finset (ℕ × ℕ),
    (∀ t ∈ S, 0 < t.1 ∧ 0 < t.2 ∧ t.1.Coprime t.2 ∧ ((t.1 + t.2 : ℕ) : ℝ) ≤ X ∧
      (aux_sym_9553 (t.1 * t.2 * (t.1 + t.2)) : ℝ) ≤ ((t.1 + t.2 : ℕ) : ℝ) * Y) →
    (S.card : ℝ) ≤ C * Y * X ^ η

def auxDef_6670 : ℕ := 2 ^ 12 * 3 ^ 14

def auxDef_12130 (n : ℕ) : ℕ := 2 ^ 2 ^ (n + 1)

def auxDef_12659 (K : ℕ → ℕ) : ℕ := max 2 (K 34 ^ 7 * (31 * auxDef_6670) ^ 8)

def auxDef_8017 (K C : ℕ → ℕ) (n : ℕ) : ℕ :=
  36 * auxDef_6670 * auxDef_12130 (80 * n + 79) * C (80 * n + 79) * max 1 (K (80 * n + 79)) *
    auxDef_12659 K

def auxDef_11723 (K C : ℕ → ℕ) (n : ℕ) : ℕ :=
  auxDef_8017 K C n * (1 + auxDef_6670 * auxDef_12659 K + 36 * (n + 1))

def auxDef_1678 (n : ℕ) : ℕ := 104 * auxDef_12130 (3 * n + 2) ^ 3

def auxDef_11053 (C : ℕ → ℕ) (n : ℕ) : ℕ := auxDef_1678 n + 9 + C n

def auxDef_12471 (C₁ C₂ : ℕ → ℕ) (n : ℕ) : ℕ := 5 * (C₁ n + C₂ n)

def auxDef_10586 (C : ℕ → ℕ) (n : ℕ) : ℕ := 1044 + C n

end AuxNs3019.AuxNs2509
