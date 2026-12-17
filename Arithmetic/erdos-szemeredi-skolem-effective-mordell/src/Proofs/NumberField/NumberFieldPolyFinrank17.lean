module
public import Proofs.NumberField.NumberFieldFinrankLinIndep3

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField

def auxDef_14154 {F : Type} [Field F] (k : ℕ) (α : F) : Fin (k + 1) → F := fun j => α ^ (j : ℕ)

def coeffDef_3 (k : ℕ) (P : Polynomial ℤ) : Fin (k + 1) → ℤ := fun j => P.coeff j

def numberFieldDef_227 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (k : ℕ) (α : F), aux_sym_9179 (auxDef_14154 k α) ≤ k * aux_sym_9179 ![α]

def polyRingHomComplexDef_5 : Prop :=
  ∀ (F : Type) [Field F] (σ : F →+* ℂ) (k : ℕ) (α : F) (P : Polynomial ℤ), P.natDegree ≤ k →
    Polynomial.aeval (σ α) P = ∑ j, σ (auxDef_14154 k α j) * (coeffDef_3 k P j : ℂ)

def polyComplexDef_19 : Prop :=
  ∀ (k : ℕ) (P : Polynomial ℤ), P ≠ 0 → P.natDegree ≤ k →
    1 ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure ∧
      aux_sym_7327 (coeffDef_3 k P) ≤ 2 ^ k * (P.map (Int.castRingHom ℂ)).mahlerMeasure

def polyComplexNormDef_19 : Prop :=
  ∀ (k : ℕ) (P : Polynomial ℤ), P.natDegree ≤ k → ∀ a β : ℂ, Polynomial.aeval β P = 0 →
    ‖Polynomial.aeval a P‖ ≤ ‖a - β‖ * 2 ^ k * max 1 ‖a‖ ^ k * (P.map (Int.castRingHom ℂ)).mahlerMeasure

def numberFieldFinrankRingHomDef_8 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (σ : F →+* ℂ) (α : F),
    max 1 ‖σ α‖ ≤ Real.exp ((Module.finrank ℚ F : ℝ) * aux_sym_9179 ![α])

def polyComplexNormDef_4 : Prop :=
  ∀ (k : ℕ) (P : Polynomial ℤ), P ≠ 0 → P.natDegree ≤ k → ∀ a b : ℂ, Polynomial.aeval a P = 0 →
    Polynomial.aeval b P = 0 → a ≠ b →
      Real.exp (-((k : ℝ) * (k + 2))) * (P.map (Int.castRingHom ℂ)).mahlerMeasure ^ (-(k : ℝ)) ≤ ‖a - b‖

def auxDef_8256 (A : ℕ → ℕ → ℕ → ℕ) (k d t : ℕ) : ℕ := A (k + 1) d t * (k + 1) + k * d + 2 * k * (k + 2) + 1

end aux_sym_5167.AuxNs191.AuxNs380
