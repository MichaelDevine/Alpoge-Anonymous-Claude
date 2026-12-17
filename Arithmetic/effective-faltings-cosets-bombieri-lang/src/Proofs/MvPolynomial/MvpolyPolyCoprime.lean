module
public import Mathlib

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191
open MvPolynomial

def wt (a b : ℕ) : Fin 2 → ℕ := ![a, b]

def aux_sym_2598 (Φ : MvPolynomial (Fin 2) ℤ) (x y : ℤ) : ℤ := eval ![x, y] Φ

def aux_sym_9593 (Φ : MvPolynomial (Fin 2) ℤ) : ℝ := ∑ m ∈ Φ.support, |(Φ.coeff m : ℝ)|

def aux_sym_1849 (a b : ℕ) (x y : ℤ) : ℝ := max (|(x : ℝ)| ^ ((1 : ℝ) / a)) (|(y : ℝ)| ^ ((1 : ℝ) / b))

def aux_sym_4938 (a b δ : ℕ) : ℝ := Real.sqrt (δ * (a + b))

structure AuxStruct29 (a b δ : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) : Prop where
  pos : 0 < a
  le : a ≤ b
  aux_sym_1175 : Nat.Coprime a b
  aux_sym_7269 : a + b < δ
  iso : IsWeightedHomogeneous (wt a b) Φ δ
  aux_sym_5767 : Squarefree (MvPolynomial.map (Int.castRingHom ℚ) Φ)
  aux_sym_9431 : (a = 1 ∧ b = 1) ∨ (¬ (X 0 : MvPolynomial (Fin 2) ℤ) ∣ Φ ∧ ¬ (X 1 : MvPolynomial (Fin 2) ℤ) ∣ Φ)

def AuxNs203 (a b δ : ℕ) (β C0 C1 : ℝ) (Φ : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ x y : ℤ, aux_sym_2598 Φ x y ≠ 0 → C0 + C1 * Real.log (aux_sym_9593 Φ) ≤ Real.log (aux_sym_1849 a b x y) →
    aux_sym_1849 a b x y ^ ((δ : ℝ) - aux_sym_4938 a b δ - β) < |(aux_sym_2598 Φ x y : ℝ)|

def mvpolyDef_15 : Prop :=
  ∀ a b δ : ℕ, ∀ β : ℝ, 0 < β → β ≤ δ - aux_sym_4938 a b δ →
    ∃ C0 C1 : ℝ, ∀ Φ : MvPolynomial (Fin 2) ℤ, AuxStruct29 a b δ Φ → AuxNs203 a b δ β C0 C1 Φ

def mvpolyDef_189 : Prop :=
  ∀ a b δ : ℕ, ∀ β : ℝ, 0 < β → β ≤ δ - aux_sym_4938 a b δ →
    ∀ Φ : MvPolynomial (Fin 2) ℤ, AuxStruct29 a b δ Φ → ∃ C0 : ℝ, AuxNs203 a b δ β C0 0 Φ

def mvpolyComputableDef : Prop :=
  ∃ C0 C1 : ℕ × ℕ × ℕ × ℕ → ℕ, Computable C0 ∧ Computable C1 ∧
    ∀ a b δ n : ℕ, 1 / ((n : ℝ) + 1) ≤ δ - aux_sym_4938 a b δ →
      ∀ Φ : MvPolynomial (Fin 2) ℤ, AuxStruct29 a b δ Φ →
        AuxNs203 a b δ (1 / ((n : ℝ) + 1)) (C0 (a, b, δ, n)) (C1 (a, b, δ, n)) Φ

def mvpolyDef_311 (C0 C1 : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ a b δ n : ℕ, 1 / ((n : ℝ) + 1) ≤ δ - aux_sym_4938 a b δ → ∀ Φ : MvPolynomial (Fin 2) ℤ, AuxStruct29 a b δ Φ →
    AuxNs203 a b δ (1 / ((n : ℝ) + 1)) (C0 a b δ n) (C1 a b δ n) Φ

def mvpolyLogSqrtDef (d : ℕ) (β C0 C1 : ℝ) : Prop :=
  ∀ F : MvPolynomial (Fin 2) ℤ, F.IsHomogeneous d → Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F) →
    ∀ x y : ℤ, aux_sym_2598 F x y ≠ 0 → C0 + C1 * Real.log (aux_sym_9593 F) ≤ Real.log (max |(x : ℝ)| |(y : ℝ)|) →
      max |(x : ℝ)| |(y : ℝ)| ^ ((d : ℝ) - Real.sqrt (2 * d) - β) < |(aux_sym_2598 F x y : ℝ)|

def sqrtDef_8 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ β : ℝ, 0 < β → β ≤ d - Real.sqrt (2 * d) → ∃ C0 C1 : ℝ, mvpolyLogSqrtDef d β C0 C1

def AuxNs382 (f : Polynomial ℤ) : ℝ := ∑ i ∈ f.support, |(f.coeff i : ℝ)|

def polyLogSqrtDef (d : ℕ) (β C0 C1 : ℝ) : Prop :=
  ∀ f : Polynomial ℤ, f.natDegree = d → Irreducible (f.map (Int.castRingHom ℚ)) →
    ∀ α : ℝ, Polynomial.aeval α f = 0 → ∀ x y : ℤ, 0 < y → C0 + C1 * Real.log (AuxNs382 f) ≤ Real.log y →
      (y : ℝ) ^ (-Real.sqrt (2 * d) - 2 * β) < |α - x / y|

def sqrtDef_11 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ β : ℝ, 0 < β → β ≤ d - Real.sqrt (2 * d) → ∃ C0 C1 : ℝ, polyLogSqrtDef d β C0 C1

def sqrtComputableDef : Prop :=
  ∃ C0 C1 : ℕ × ℕ → ℕ, Computable C0 ∧ Computable C1 ∧
    ∀ d n : ℕ, 3 ≤ d → 1 / ((n : ℝ) + 1) ≤ d - Real.sqrt (2 * d) →
      mvpolyLogSqrtDef d (1 / ((n : ℝ) + 1)) (C0 (d, n)) (C1 (d, n)) ∧
      polyLogSqrtDef d (1 / ((n : ℝ) + 1)) (C0 (d, n)) (C1 (d, n))

def sqrtDef_19 (C0 C1 : ℕ → ℕ → ℕ) : Prop :=
  ∀ d n : ℕ, 3 ≤ d → 1 / ((n : ℝ) + 1) ≤ d - Real.sqrt (2 * d) →
    mvpolyLogSqrtDef d (1 / ((n : ℝ) + 1)) (C0 d n) (C1 d n) ∧ polyLogSqrtDef d (1 / ((n : ℝ) + 1)) (C0 d n) (C1 d n)

def sqrtDef_9 (β aux_sym_2679 : ℝ) : Prop :=
  ∀ x y : ℤ,
    (x ^ 3 ≠ y ^ 2 → aux_sym_2679 ≤ aux_sym_1849 2 3 x y → aux_sym_1849 2 3 x y ^ (6 - Real.sqrt 30 - β) < |((x ^ 3 - y ^ 2 : ℤ) : ℝ)|) ∧
    (4 * x ^ 3 ≠ y ^ 2 → aux_sym_2679 ≤ aux_sym_1849 2 3 x y →
      aux_sym_1849 2 3 x y ^ (6 - Real.sqrt 30 - β) < |((4 * x ^ 3 - y ^ 2 : ℤ) : ℝ)|)

def sqrtDef_28 : Prop := ∀ β : ℝ, 0 < β → β ≤ 6 - Real.sqrt 30 → ∃ aux_sym_2679 : ℝ, sqrtDef_9 β aux_sym_2679

def sqrtDef_10 (aux_sym_2679 : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 6 - Real.sqrt 30 → sqrtDef_9 (1 / ((n : ℝ) + 1)) (aux_sym_2679 n)

def aux_sym_10335 (c : Fin 4 → ℤ) (x y : ℤ) : ℤ := c 0 * x ^ 3 + c 1 * x ^ 2 * y + c 2 * x * y ^ 2 + c 3 * y ^ 3

def auxDef_6363 (c : Fin 4 → ℤ) : ℤ :=
  c 1 ^ 2 * c 2 ^ 2 - 4 * c 0 * c 2 ^ 3 - 4 * c 1 ^ 3 * c 3 - 27 * c 0 ^ 2 * c 3 ^ 2 + 18 * c 0 * c 1 * c 2 * c 3

def aux_sym_5587 (c : Fin 4 → ℤ) (x y : ℤ) : ℤ :=
  (c 1 ^ 2 - 3 * c 0 * c 2) * x ^ 2 + (c 1 * c 2 - 9 * c 0 * c 3) * x * y + (c 2 ^ 2 - 3 * c 1 * c 3) * y ^ 2

def aux_sym_8878 (c : Fin 4 → ℤ) (x y : ℤ) : ℤ :=
  (27 * c 0 ^ 2 * c 3 - 9 * c 0 * c 1 * c 2 + 2 * c 1 ^ 3) * x ^ 3
  + (27 * c 0 * c 1 * c 3 - 18 * c 0 * c 2 ^ 2 + 3 * c 1 ^ 2 * c 2) * x ^ 2 * y
  + (-27 * c 0 * c 2 * c 3 + 18 * c 1 ^ 2 * c 3 - 3 * c 1 * c 2 ^ 2) * x * y ^ 2
  + (-27 * c 0 * c 3 ^ 2 + 9 * c 1 * c 2 * c 3 - 2 * c 2 ^ 3) * y ^ 3

theorem aux_eq_lem_12837 (c : Fin 4 → ℤ) (x y : ℤ) :
    4 * aux_sym_5587 c x y ^ 3 - aux_sym_8878 c x y ^ 2 = 27 * auxDef_6363 c * aux_sym_10335 c x y ^ 2 := by
  unfold aux_sym_5587 aux_sym_8878 auxDef_6363 aux_sym_10335; ring

def sqrtDef_6 (β : ℝ) : ℝ := Real.sqrt (15 / 2) + β / 2

def auxDef_13927 (β aux_sym_2679 : ℝ) : Prop :=
  ∀ (c : Fin 4 → ℤ) (x y : ℤ), auxDef_6363 c ≠ 0 → aux_sym_10335 c x y ≠ 0 → aux_sym_2679 ≤ aux_sym_1849 2 3 (aux_sym_5587 c x y) (aux_sym_8878 c x y) →
    aux_sym_1849 2 3 (aux_sym_5587 c x y) (aux_sym_8878 c x y) ^ (6 - 2 * sqrtDef_6 β) < 27 * |(auxDef_6363 c : ℝ)| * (aux_sym_10335 c x y : ℝ) ^ 2

def sqrtDef_17 : Prop := ∀ β : ℝ, 0 < β → β ≤ 6 - Real.sqrt 30 → ∃ aux_sym_2679 : ℝ, auxDef_13927 β aux_sym_2679

def aux_sym_393 (c : Fin 4 → ℤ) : ℝ := max (max |(c 0 : ℝ)| |(c 1 : ℝ)|) (max |(c 2 : ℝ)| |(c 3 : ℝ)|)

def auxDef_11594 (β aux_sym_2679 : ℝ) : Prop :=
  ∀ (c : Fin 4 → ℤ) (α : ℝ) (x y : ℤ), c 0 ≠ 0 → (∀ u v : ℤ, v ≠ 0 → aux_sym_10335 c u v ≠ 0) →
    (c 0 : ℝ) * α ^ 3 + c 1 * α ^ 2 + c 2 * α + c 3 = 0 → |α| ≤ 1 → 0 < y → 30 * aux_sym_393 c * max 1 aux_sym_2679 ≤ y →
      (2 * aux_sym_393 c * y) ^ (-sqrtDef_6 β) / 150 < |α - x / y|

def sqrtDef_16 : Prop := ∀ β : ℝ, 0 < β → β ≤ 6 - Real.sqrt 30 → ∃ aux_sym_2679 : ℝ, auxDef_11594 β aux_sym_2679

def auxDef_376 (aux_sym_2679 : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 6 - Real.sqrt 30 →
    auxDef_13927 (1 / ((n : ℝ) + 1)) (aux_sym_2679 n) ∧ auxDef_11594 (1 / ((n : ℝ) + 1)) (aux_sym_2679 n)

def auxDef_7741 : Prop := mvpolyDef_15 ∧ mvpolyDef_189 ∧ sqrtDef_8 ∧ sqrtDef_11 ∧ sqrtDef_28 ∧ sqrtDef_17 ∧ sqrtDef_16
def auxDef_10714 : Prop := mvpolyComputableDef ∧ sqrtComputableDef

end aux_sym_5167.AuxNs191
