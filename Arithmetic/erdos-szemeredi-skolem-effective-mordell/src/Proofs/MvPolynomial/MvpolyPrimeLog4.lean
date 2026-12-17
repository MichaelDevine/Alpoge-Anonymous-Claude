module
public import Proofs.NumberField.NumberFieldComputableCard2
public import Proofs.MvPolynomial.MvpolyPolyCoprime
public import Proofs.Polynomial.PolyComplexSqrt

@[expose] public section

namespace aux_sym_5167.AuxNs191

def auxDef_11119 (δ n : ℕ) : ℕ := (3 * δ + 4) * (n + 1)
def auxDef_5623 (δ n : ℕ) : ℕ := (δ + auxDef_11119 δ n + 2) ^ 8
def auxDef_1525 (B : ℕ → ℕ) (_a _b δ n : ℕ) : ℕ := B (auxDef_5623 δ n) + 1
def auxDef_9507 (B : ℕ → ℕ) (_a _b δ n : ℕ) : ℕ := B (auxDef_5623 δ n) + 1
def auxDef_5432 (C0 : ℕ → ℕ → ℕ → ℕ → ℕ) (d n : ℕ) : ℕ := C0 1 1 d n + 4 * d * (n + 1) + 4
def auxDef_3541 (C1 : ℕ → ℕ → ℕ → ℕ → ℕ) (d n : ℕ) : ℕ := C1 1 1 d n + 4 * (d + 1) * (n + 1)
def auxDef_8223 (C0 C1 : ℕ → ℕ → ℕ → ℕ → ℕ) (n : ℕ) : ℕ := 3 ^ (C0 2 3 6 n + 2 * C1 2 3 6 n)

end aux_sym_5167.AuxNs191

noncomputable section
namespace aux_sym_5167.AuxNs191
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

def mvpolyDef_72 (Φ : MvPolynomial (Fin 2) ℤ) : Unit → MvPolynomial (Fin 3) ℤ :=
  fun _ => X 2 - rename (Fin.castSucc : Fin 2 → Fin 3) Φ

def aux_sym_7431 (i : Fin 2) (σ : ℤ) : ℕ → Unit → MvPolynomial (Fin 3) ℤ := fun _ _ => C σ * X (Fin.castSucc i)

def aux_sym_833 (Φ : MvPolynomial (Fin 2) ℤ) (x y : ℤ) : Fin 3 → ℤ := ![x, y, aux_sym_2598 Φ x y]

def mvpolyPrimeAevalDef_5 (p : ℕ) [Fact p.Prime] (k K : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) (i : Fin 2) (σ x y : ℤ)
    (τ : Fin 3 → ℝ) (γ : ℝ) : Prop :=
  ∃ F ∈ null p (aux_sym_1256.aux_sym_7932 p) 2 k (fun j => aeval (aux_sym_3790 p (fun _ : Fin 3 => 2) (aux_sym_1256.aux_sym_7932 p)) (mvpolyDef_72 Φ j)) τ
      (fun _ => γ) (fun j f => aux_sym_2528 p _ _ (MvPolynomial.map (Int.castRingHom _) (aux_sym_7431 i σ j f)) ^ K) 1,
    ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Fin 3 => 2) (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_833 Φ x y)) F ≠ 0

def mvpolyPrimeLogDef (a b δ k K : ℕ) (e μ : ℝ) : Prop :=
  ∀ Φ : MvPolynomial (Fin 2) ℤ, AuxStruct29 a b δ Φ → ∃ D : ℤ, D ≠ 0 ∧ aux_sym_17 D ≤ k * (1 + Real.log (aux_sym_9593 Φ)) ∧
    ∀ (i : Fin 2) (σ x y : ℤ), (σ = 1 ∨ σ = -1) → x ≠ 0 → y ≠ 0 → aux_sym_2598 Φ x y ≠ 0 →
    ∀ (p : ℕ) (_ : Fact p.Prime), k < p → ¬ (p : ℤ) ∣ x * y * aux_sym_2598 Φ x y * D →
    ∀ (s : ℝ) (τ : Fin 3 → ℝ), 0 ≤ s → 0 ≤ τ 0 → τ 0 ≤ a * s → 0 ≤ τ 1 → τ 1 ≤ b * s → 0 ≤ τ 2 →
      τ 2 ≤ δ * s → mvpolyPrimeAevalDef_5 p k K Φ i σ x y τ (s * ((wt a b i : ℝ) * K + e) - (s * δ - τ 2) * μ)

def auxDef_12326 (a b δ n k K : ℕ) (e μ : ℝ) : Prop :=
  3 ≤ k ∧ δ ≤ k ∧ K ≤ k ∧ 0 < μ ∧ (δ : ℝ) * μ ≤ a * K + e ∧
    e + 4 * ((max δ b : ℕ) : ℝ) / k ≤ μ * (aux_sym_4938 a b δ + 1 / ((n : ℝ) + 1))

def auxDef_7957 : Prop :=
  ∀ a b δ n : ℕ, 0 < a → a ≤ b → a + b < δ → 1 / ((n : ℝ) + 1) ≤ δ - aux_sym_4938 a b δ →
    ∃ (K : ℕ) (e μ : ℝ), auxDef_12326 a b δ n (auxDef_5623 δ n) K e μ ∧ mvpolyPrimeLogDef a b δ (auxDef_5623 δ n) K e μ

def mvpolyDef_292 : Prop :=
  ∀ (a b δ n k K J₀ Q : ℕ) (e μ : ℝ), 0 < a → a ≤ b → a + b < δ → auxDef_12326 a b δ n k K e μ →
    mvpolyPrimeLogDef a b δ k K e μ → AuxStruct12 (Fin 3) Unit Unit 2 1 k J₀ Q →
    ∀ Φ : MvPolynomial (Fin 2) ℤ, AuxStruct29 a b δ Φ → AuxNs203 a b δ (1 / ((n : ℝ) + 1)) (J₀ + 1) (Q + 1) Φ

def auxDef_1490 : Prop := mvpolyDef_15 → sqrtDef_8
def auxDef_6657 : Prop := sqrtDef_8 → sqrtDef_11
def auxDef_4065 : Prop := mvpolyDef_15 → sqrtDef_28
def sqrtDef_18 : Prop :=
  ∀ β aux_sym_2679 : ℝ, 0 < β → β ≤ 6 - Real.sqrt 30 → auxDef_13927 β aux_sym_2679 → auxDef_11594 β aux_sym_2679 ∧ auxDef_4427 β aux_sym_2679
def auxDef_13651 : Prop := ∀ C0 C1 : ℕ → ℕ → ℕ → ℕ → ℕ, mvpolyDef_311 C0 C1 → sqrtDef_19 (auxDef_5432 C0) (auxDef_3541 C1)
def auxDef_9715 : Prop := ∀ C0 C1 : ℕ → ℕ → ℕ → ℕ → ℕ, mvpolyDef_311 C0 C1 → sqrtDef_10 (auxDef_8223 C0 C1)

end aux_sym_5167.AuxNs191
