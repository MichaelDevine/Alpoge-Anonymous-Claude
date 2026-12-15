import Proofs.SchemesCurves.SchemeSettingSchemePred24

noncomputable section

namespace Arithmetic2.Parshin.SchemeSetting

open Module NumberField IsDedekindDomain SmoothCurve

def ComputableBounds : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ∀ (g d n : ℕ) (ε : ℝ), 2 ≤ g → 1 / (n + 1) ≤ ε →
  BoundsWith g d ε (A (g, d, n))

def IsMvpolyPolyIdealNormExistsPred : Prop := ∃ A : ℕ × ℕ → ℕ, Computable A ∧ ∀ (g d m : ℕ) (F : Type) [Field F] [NumberField F]
  (C : SmoothCurve F), 2 ≤ g → finrank ℚ F ≤ d → C.genus = g → 3 * (2 * g + 1) < m ^ 2 * (g - 1) →
  (∀ l, nu_2 C l ≠ 0 → IsIdealSchemeExistsPred C l m) → {l | nu_2 C l ≠ 0}.Finite ∧
    ∑ᶠ (l) (_ : nu_2 C l ≠ 0), Real.log (Ideal.absNorm l.asIdeal) ≤ A (g, d) * (Real.log |(discr F : ℝ)| + 1) ∧
    ∃ (z : Fin 2 → C.field) (G : MvPolynomial (Fin 2) F), Irreducible G ∧ MatrixLinearNs1476 (8 * g - 8) z G ∧
      logHeightSuppCoeffDef G ≤ A (g, d) * (Real.log |(discr F : ℝ)| + 1)

end Arithmetic2.Parshin.SchemeSetting
