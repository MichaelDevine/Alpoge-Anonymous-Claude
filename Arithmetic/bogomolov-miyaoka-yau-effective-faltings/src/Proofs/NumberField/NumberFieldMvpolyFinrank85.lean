import Proofs.Scheme.SchemeNumberFieldFinrank

noncomputable section

namespace aux_sym_5167.AuxNs6225.aux_sym_956

open Module NumberField IsDedekindDomain AuxNs2369

def AuxNs5328 : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ∀ (g d n : ℕ) (ε : ℝ), 2 ≤ g → 1 / (n + 1) ≤ ε →
  finrankIdealLogDef_2 g d ε (A (g, d, n))

def numberFieldMvpolyFinrankDef_106 : Prop := ∃ A : ℕ × ℕ → ℕ, Computable A ∧ ∀ (g d m : ℕ) (F : Type) [Field F] [NumberField F]
  (C : AuxNs2369 F), 2 ≤ g → finrank ℚ F ≤ d → C.aux_sym_2928 = g → 3 * (2 * g + 1) < m ^ 2 * (g - 1) →
  (∀ l, aux_sym_344 C l ≠ 0 → schemeLocalRingDef_3 C l m) → {l | aux_sym_344 C l ≠ 0}.Finite ∧
    ∑ᶠ (l) (_ : aux_sym_344 C l ≠ 0), Real.log (Ideal.absNorm l.asIdeal) ≤ A (g, d) * (Real.log |(discr F : ℝ)| + 1) ∧
    ∃ (z : Fin 2 → C.field) (G : MvPolynomial (Fin 2) F), Irreducible G ∧ AuxNs3650 (8 * g - 8) z G ∧
      numberFieldMvpolyCoeffDef G ≤ A (g, d) * (Real.log |(discr F : ℝ)| + 1)

end aux_sym_5167.AuxNs6225.aux_sym_956
