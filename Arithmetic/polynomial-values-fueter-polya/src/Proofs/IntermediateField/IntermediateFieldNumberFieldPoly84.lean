module
public import Proofs.Polynomial.PolyComplexNorm5

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs4236

open Polynomial Real Module NumberField IsDedekindDomain aux_sym_4157

def numberFieldPolyDef_19 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (p : ℤ[X]) (n : ℕ) (α : Fin n → L)
    (v : HeightOneSpectrum (𝓞 L)) (i j k l : Fin n), p ≠ 0 → polyProdDef_14 p α →
    v.valuation L (p.discr : L) = 1 → i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      v.valuation L (auxDef_7984 (α i) (α j) (α k) (α l)) = 1 ∧
        v.valuation L (auxDef_7984 (α i) (α j) (α k) (α l) - 1) = 1

def numberFieldLogDef : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (D : ℤ) (x : L), D ≠ 0 →
    (∀ v : HeightOneSpectrum (𝓞 L), v.valuation L (D : L) = 1 →
      v.valuation L x = 1 ∧ v.valuation L (x - 1) = 1) →
    finrankIdealLogDef_6 x ≤ log |(D : ℝ)|

def AuxNs2211 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (σ : L →+* ℂ) (x : L),
    log ‖σ x‖ ≤ finrank ℚ L * ht x

def intermediateFieldNumberFieldPolyDef : Prop :=
  ∀ (p : ℤ[X]) (n : ℕ), p.natDegree = n → 1 ≤ n →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (α : Fin n → L) (σ : L →+* ℂ),
      polyProdDef_14 p α ∧ IntermediateField.adjoin ℚ (Set.range α) = ⊤ ∧ finrank ℚ L ≤ n.factorial ∧
        polyProdDef_14 p fun i => σ (α i)

def auxDef_7855 : Prop := ∀ (d : ℕ) (ε A A' : ℝ), aux_sym_6738 d ε A → A ≤ A' → aux_sym_6738 d ε A'

def auxDef_3102 : Prop :=
  ∀ (n : ℕ) (A : ℝ), 3 ≤ n → 0 ≤ A → (∀ d, 1 ≤ d → d ≤ n.factorial → aux_sym_6738 d 1 A) → intermediateFieldNumberFieldPolyDef_8 →
    ∀ p : ℤ[X], p.natDegree = n → p.discr ≠ 0 →
      ∃ α : Fin n → ℂ, polyProdDef_14 p α ∧
        ∀ i j k l : Fin n, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
          ‖auxDef_7984 (α i) (α j) (α k) (α l)‖ ≤
            exp (n.factorial * (2 + A * n.factorial * (1 + 2 * log n.factorial)) *
              log |(p.discr : ℝ)| + n.factorial * A)

def auxDef_1084 : Prop :=
  intermediateFieldNumberFieldPolyDef → polyDef_136 → numberFieldPolyDef_19 → numberFieldLogDef → AuxNs2211 →
    auxDef_3102

def logDef_130 : Prop :=
  ∀ (n : ℕ) (A : ℝ) (D : ℤ), 3 ≤ n → 0 ≤ A → D ≠ 0 →
    expDef_16 n (n.factorial * (2 + A * n.factorial * (1 + 2 * log n.factorial)) *
      log |(D : ℝ)| + n.factorial * A) D ≤ expDef_8 n A * |(D : ℝ)| ^ logDef_36 n A

def auxDef_10817 : Prop :=
  ∀ (n : ℕ) (A : ℝ), 3 ≤ n → 0 ≤ A → (∀ d, 1 ≤ d → d ≤ n.factorial → aux_sym_6738 d 1 A) → intermediateFieldNumberFieldPolyDef_8 →
    polyDef_139 n (expDef_8 n A) (logDef_36 n A)

def auxDef_12007 : Prop := polyComplexNormDef_12 → auxDef_3102 → logDef_130 → auxDef_10817

def auxDef_10152 : Prop := polyDef_139 2 1 1

def auxDef_2405 : Prop :=
  ∀ (n : ℕ) (C e C' e' : ℝ), polyDef_139 n C e → 0 ≤ C → C ≤ C' → e ≤ e' → polyDef_139 n C' e'

def auxDef_13997 : Prop :=
  auxDef_10152 → auxDef_7855 → auxDef_10817 → auxDef_122 → intermediateFieldNumberFieldPolyDef_8 → auxDef_2004

def auxDef_10660 : Prop :=
  auxDef_10152 → auxDef_7855 → auxDef_2405 → auxDef_10817 → computableDef_123 → intermediateFieldNumberFieldPolyDef_8 →
    computableDef_175

end aux_sym_5167.AuxNs4236
