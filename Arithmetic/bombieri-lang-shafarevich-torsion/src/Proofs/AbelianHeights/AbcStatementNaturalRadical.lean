module
public import Proofs.PolynomialRings.PlacedTensorLiouvilleCoprimeExistsPred4

@[expose] public section

namespace AbcStatement

open NumberField Height IsDedekindDomain Real Module

def naturalRadical (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

def NaturalInequalityAt (ε K : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → (c : ℝ) ≤ K * (naturalRadical (a * b * c) : ℝ) ^ (1 + ε)

def IsAbelianHeightsExistsPred226 : Prop := ∀ ε > 0, ∃ K, NaturalInequalityAt ε K

def IsComputableExistsPred136 : Prop := ∃ K : ℕ → ℕ, Computable K ∧ ∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (K n)

variable {F : Type} [Field F] [NumberField F]

noncomputable def ht (x : F) : ℝ := logHeight₁ x / finrank ℚ F

noncomputable def logarithmicRadical (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def ArtinGaloisNs1958 (d : ℕ) (ε A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
    ht x ≤ (1 + ε) * logarithmicRadical x + A * (1 + log |(discr F : ℝ)|)

def IsAbelianHeightsExistsPred262 (ε : ℝ) : Prop := ∀ d, ∃ A, ArtinGaloisNs1958 d ε A

def Uniform2 : Prop := ∀ ε > 0, IsAbelianHeightsExistsPred262 ε

def IsComputableExistsPred148 : Prop := ∃ A : ℕ → ℕ → ℕ, Computable₂ A ∧ ∀ d n : ℕ, ArtinGaloisNs1958 d (1 / (n + 1)) (A d n)

def IsComputableExistsPred154 : Prop := ∃ (ε : ℝ) (A : ℕ → ℕ), Computable A ∧ ∀ d, ArtinGaloisNs1958 d ε (A d)

end AbcStatement
