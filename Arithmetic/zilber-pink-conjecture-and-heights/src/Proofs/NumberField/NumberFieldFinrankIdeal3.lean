module
public import Proofs.NumberField.NumberFieldFinrankComplex

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs2404

open aux_sym_4157 aux_sym_5167.AuxNs1607 IsDedekindDomain NumberField Real Module Height

def numberFieldFinrankIdealDef_14 : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ m : ℕ, m ≠ 0 →
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr F → p ∣ m) →
      log |(discr F : ℝ)| + (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F (m : F) < 1),
        log (Ideal.absNorm v.asIdeal)) ≤ d * log (aux_sym_9553 m) + C

def numberFieldFinrankPrimeDef_8 : Prop :=
  ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + a * x + b →
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (t : Fin 4 → F), finrank ℚ F ≤ 24 ∧
      auxDef_11912 (a : F) x y t ∧
      ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr F → (p : ℤ) ∣ 2 * (4 * a ^ 3 + 27 * b ^ 2)

def auxDef_13916 : Prop := auxDef_6299 → numberFieldFinrankPrimeDef_8

end aux_sym_5167.AuxNs2404
