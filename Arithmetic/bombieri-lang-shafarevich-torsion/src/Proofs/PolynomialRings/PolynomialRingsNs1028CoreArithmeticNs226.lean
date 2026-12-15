import Mathlib
set_option autoImplicit false

noncomputable section
namespace PolynomialRingsNs1028
open MvPolynomial Filter

abbrev CoreArithmeticNs226 (K : Type) [Field K] := MvPolynomial (Fin 2) K
abbrev LinearRecurrenceNs94 (K : Type) [Field K] := CoreArithmeticNs226 K ≃ₐ[K] CoreArithmeticNs226 K
section
variable {K : Type} [Field K]
def arithmeticAction (f : LinearRecurrenceNs94 K) (x : Fin 2 → K) : Fin 2 → K := fun i => eval x (f (X i))
def deg_ne_lem (f : LinearRecurrenceNs94 K) : ℕ := max (f (X 0)).totalDegree (f (X 1)).totalDegree
def IsPolynomialRingsExistsPred326 (f : LinearRecurrenceNs94 K) : Prop := ¬ ∃ c, ∀ n : ℕ, deg_ne_lem (f ^ n) ≤ c
def ConvexMeasureNs2114 (f : LinearRecurrenceNs94 K) : Set (Fin 2 → K) := Function.periodicPts (arithmeticAction f)
def CoreArithmeticNs1934 (P : CoreArithmeticNs226 K) : Set (Fin 2 → K) := {x | eval x P = 0}
def IsPolynomialRingsExistsPred6 (f : LinearRecurrenceNs94 K) (C : Set (Fin 2 → K)) : Prop :=
  ∃ (σ : LinearRecurrenceNs94 K) (l : ℕ), 0 < l ∧ σ * σ = 1 ∧ σ * f ^ l * σ = (f ^ l)⁻¹ ∧ Function.fixedPoints (arithmeticAction σ) = C
def ConvexMeasureCellNs6 (f g : LinearRecurrenceNs94 K) : Prop := ∃ m n : ℤ, m ≠ 0 ∧ n ≠ 0 ∧ f ^ m = g ^ n
def FewOptimal (f g : LinearRecurrenceNs94 K) (S : Set (Fin 2 → K)) : Prop :=
  ∃ T : Finset (CoreArithmeticNs226 K), (∀ P ∈ T, Irreducible P ∧ IsPolynomialRingsExistsPred6 f (CoreArithmeticNs1934 P) ∧ IsPolynomialRingsExistsPred6 g (CoreArithmeticNs1934 P)) ∧ (S \ ⋃ P ∈ T, CoreArithmeticNs1934 P).Finite
end

def IsArtinGaloisEqPred1882 : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (f : LinearRecurrenceNs94 K), IsPolynomialRingsExistsPred326 f →
  ∀ P : CoreArithmeticNs226 K, Irreducible P → ((ConvexMeasureNs2114 f ∩ CoreArithmeticNs1934 P).Infinite ↔ IsPolynomialRingsExistsPred6 f (CoreArithmeticNs1934 P))
def PolynomialRingsStruct80 : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (f g : LinearRecurrenceNs94 K), IsPolynomialRingsExistsPred326 f → IsPolynomialRingsExistsPred326 g →
  (¬ ConvexMeasureCellNs6 f g ↔ FewOptimal f g (ConvexMeasureNs2114 f ∩ ConvexMeasureNs2114 g))

abbrev ArtinGaloisStruct462 : Type := AlgebraicClosure ℚ
def height_2 (x : Fin 2 → ArtinGaloisStruct462) : ℝ := ∑ i, NumberField.absLogHeight₁ (x i)
def small (f : LinearRecurrenceNs94 ArtinGaloisStruct462) (ε : ℝ) : Set (Fin 2 → ArtinGaloisStruct462) :=
  {x | ∃ᶠ n : ℕ in atTop, height_2 (arithmeticAction (f ^ n) x) + height_2 (arithmeticAction (f ^ n)⁻¹ x) ≤ ε * deg_ne_lem (f ^ n)}
def PolynomialRingsNs1682 : Prop := ∀ f : LinearRecurrenceNs94 ArtinGaloisStruct462, IsPolynomialRingsExistsPred326 f → ∀ P : CoreArithmeticNs226 ArtinGaloisStruct462, Irreducible P → ¬ IsPolynomialRingsExistsPred6 f (CoreArithmeticNs1934 P) →
  ∃ ε > 0, (small f ε ∩ CoreArithmeticNs1934 P).Finite
def IsPolynomialRingsExistsPred172 : Prop := ∀ f g : LinearRecurrenceNs94 ArtinGaloisStruct462, IsPolynomialRingsExistsPred326 f → IsPolynomialRingsExistsPred326 g → ¬ ConvexMeasureCellNs6 f g → ∃ ε > 0, FewOptimal f g (small f ε ∩ small g ε)

end PolynomialRingsNs1028
