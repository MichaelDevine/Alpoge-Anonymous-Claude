module
public import Proofs.NumberField.NumberFieldPolyFinrank6

@[expose] public section

noncomputable section

namespace AuxNs3019

open NumberField Module Polynomial

def euclideanDistDef_3 (S : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∃ t : ℚ, dist p q = t

def numberFieldFinrankDef_61 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = 2 → numberFieldPolyDef_4 F

def auxDef_5190 : Prop :=
  ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ x : ℕ → ℤ,
    (∀ i : ℕ, i + 2 < M → x (i + 2) ^ 2 - 2 * x (i + 1) ^ 2 + x i ^ 2 = 2) →
      ∃ c : ℤ, ∀ i < M, x i ^ 2 = ((i : ℤ) + c) ^ 2

def polyEvalDef_29 : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ M : ℕ, ∀ f : ℤ[X], f.Monic → f.natDegree = r →
    (f.map (Int.castRingHom ℚ)).Separable →
      ¬ ∀ i : ℕ, i < M → primeDef_135 (f.eval (i : ℤ))

def polyEvalDef_9 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ M : ℕ, ∀ f : ℤ[X], f.Monic → f.natDegree = r →
    (∀ i < M, ∃ y : ℤ, f.eval (i : ℤ) = y ^ r) → ∃ c : ℤ, f = (X + C c) ^ r

def mvpolyEuclideanEvalDef : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), euclideanDistDef_3 S →
    ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧
      ∀ p ∈ S, MvPolynomial.eval (fun i => p i) P = 0

def euclideanDef_6 : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), euclideanDistDef_3 S → ¬ Dense S

def auxDef_3688 : Prop := auxDef_11699 → auxDef_5190

def auxDef_6861 : Prop := auxDef_11699 → polyEvalDef_29

def auxDef_13090 : Prop := auxDef_11699 → polyEvalDef_9

def auxDef_11522 : Prop := numberFieldFinrankDef_61 → mvpolyEuclideanEvalDef

def auxDef_2380 : Prop := polyDef_44 → mvpolyEuclideanEvalDef

def auxDef_1937 : Prop := polyDef_44 → euclideanDef_6

end AuxNs3019
