module
public import Proofs.Prime.Coprime

@[expose] public section

namespace aux_sym_4157

open NumberField Height IsDedekindDomain Real Module

def aux_sym_9553 (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

def NaturalInequalityAtInternal (ε K : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → (c : ℝ) ≤ K * (aux_sym_9553 (a * b * c) : ℝ) ^ (1 + ε)

def aux_decl_844 : Prop := ∀ ε > 0, ∃ K, NaturalInequalityAtInternal ε K

def computableDef_115 : Prop := ∃ K : ℕ → ℕ, Computable K ∧ ∀ n : ℕ, NaturalInequalityAtInternal (1 / (n + 1)) (K n)

variable {F : Type} [Field F] [NumberField F]

noncomputable def ht (x : F) : ℝ := logHeight₁ x / finrank ℚ F

noncomputable def finrankIdealLogDef_6 (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def aux_sym_6738 (d : ℕ) (ε A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
    ht x ≤ (1 + ε) * finrankIdealLogDef_6 x + A * (1 + log |(discr F : ℝ)|)

def auxDef_12059 (ε : ℝ) : Prop := ∀ d, ∃ A, aux_sym_6738 d ε A

def auxDef_122 : Prop := ∀ ε > 0, auxDef_12059 ε

def computableDef_123 : Prop := ∃ A : ℕ → ℕ → ℕ, Computable₂ A ∧ ∀ d n : ℕ, aux_sym_6738 d (1 / (n + 1)) (A d n)

def computableDef_129 : Prop := ∃ (ε : ℝ) (A : ℕ → ℕ), Computable A ∧ ∀ d, aux_sym_6738 d ε (A d)

end aux_sym_4157
