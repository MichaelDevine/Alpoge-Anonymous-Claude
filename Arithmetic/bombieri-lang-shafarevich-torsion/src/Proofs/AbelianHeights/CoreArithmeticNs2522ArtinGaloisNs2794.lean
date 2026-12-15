import Proofs.AbelianHeights.CoreArithmeticNs2522LogHeightFinrank
import Proofs.CoreArithmetic.CoreArithmeticUnitPart18

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K NumberField Height MvPolynomial Module

structure ArtinGaloisNs2794 (g N : ℕ) (L : Type) [Field L] where
  Ω : Matrix (Fin g) (Fin g) ℂ
  a : V (Fin g)
  i : L →+* ℂ
  y : ℕ → MatrixLinearNs1568 (Fin g) N → L
  absDef_314 : MatrixLinearNs1282 Ω
  core_arithmetic_prop_of_matrix_lem_110 : ∀ j, PolynomialRingsRepresentsNs i (y j) (core_arithmetic_nonempty_lem N Ω (j • a))
  dense : ∀ (Q : MvPolynomial (MatrixLinearNs1568 (Fin g) N) ℂ) n, Q.IsHomogeneous n → (∀ j : ℕ, eval (core_arithmetic_nonempty_lem N Ω (j • a)) Q = 0) →
    ∀ x, eval (core_arithmetic_nonempty_lem N Ω x) Q = 0

def ArtinGaloisNs2794.AbelianHeightsNs536 {g N : ℕ} {L : Type} [Field L] [NumberField L] (o : ArtinGaloisNs2794 g N L) (η : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ j : ℕ in Filter.atTop, logHeight (o.y j) ≤ (η + ε) * j ^ 2

def AbelianHeightsNs106 (g N d c s : ℕ) : Prop := ∀ (L : Type) [Field L] [NumberField L] (o : ArtinGaloisNs2794 g N L) (η : ℝ),
  finrank ℚ L ≤ d → o.AbelianHeightsNs536 η → logHeight (o.y 0) ≤ c * (η + 1 + s * Real.log |(discr L : ℝ)|)

def CoreArithmeticNs166 (g N d c : ℕ) (P : ℤ → Prop) : Prop := ∀ (L : Type) [Field L] [NumberField L] (o : ArtinGaloisNs2794 g N L)
  (η : ℝ), finrank ℚ L ≤ d → P (discr L) → o.AbelianHeightsNs536 η → 1 + logHeight (o.y 0) ≤ c * η

def IsAbelianHeightsExistsPred96 : Prop := ∀ g N d : ℕ, g ≠ 0 → 2 * coreArithmeticDef_1530 g ≤ N → 4 ∣ N →
  (WittSubspaceNs424.PolynomialRingsNs1034 → ∃ c, CoreArithmeticNs166 g N d c fun _ => True) ∧
    (WittSubspaceNs424.PolynomialRingsNs106 → (∃ c, AbelianHeightsNs106 g N d c 1) ∧ ∀ D : ℕ, ∃ c, CoreArithmeticNs166 g N d c (·.natAbs ≤ D))

end CoreArithmeticNs2522
