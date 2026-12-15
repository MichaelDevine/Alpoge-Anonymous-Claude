import Proofs.SchemesCurves.AffineGaloisSchemesCurves170
import Proofs.LinearRecurrence.LinearRecurrenceNatNs4NatComputableEq784
import Proofs.CoreArithmetic.CoreArithmeticNs2522ArtinGalois112

open ExplicitBounds.SchemesCurvesGaloisNs
namespace CoreArithmeticNs2522.CoreArithmeticNs1526

structure ArtinGaloisNs766 {s : ℕ} {f : Fin (s + 1) → ℤ} (Z : Finset (CoreArithmeticNs2216 f)) (φ : CoreArithmeticNs2216 f →+* ArtinGaloisStruct462) :
    Prop where
  injective : Function.Injective φ
  restrict : ∀ γ : RingAut ArtinGaloisStruct462, ∃ r ∈ Z, ∀ x, γ (φ x) = φ (artin_galois_eq_lem_36 r x)
  extend : ∀ r ∈ Z, artin_galois_eq_lem_36 r (matrix_linear_exists_of_poly_lem f) = r ∧ ∃ γ : RingAut ArtinGaloisStruct462, ∀ x, γ (φ x) = φ (artin_galois_eq_lem_36 r x)

def CombinatoricsGraphNs1036 (H : ℕ) (z : ArtinGaloisStruct462) : Prop :=
  ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ H ∧ (∀ i, (P.coeff i).natAbs ≤ H) ∧
    Polynomial.aeval z P = 0

end CoreArithmeticNs2522.CoreArithmeticNs1526
