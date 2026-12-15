import Proofs.ArtinGalois.CoreArithmeticNs2522PrimeNormExists
import Proofs.CoreArithmetic.CoreArithmeticNs1526Matrix352

namespace CoreArithmeticNs2522.CoreArithmeticNs1526

open SchemesCurvesGaloisNs4 WittSubspaceNs454

structure ArtinGaloisNs766 {s : ℕ} {f : Fin (s + 1) → ℤ} (Z : Finset (CoreArithmeticNs2216 f)) (φ : CoreArithmeticNs2216 f →+* AlgebraicNumbers) : Prop where
  injective : Function.Injective φ
  restrict : ∀ γ : RingAut AlgebraicNumbers, ∃ r ∈ Z, ∀ x, γ (φ x) = φ (artin_galois_eq_lem_36 r x)
  extend : ∀ r ∈ Z, artin_galois_eq_lem_36 r (matrix_linear_exists_of_poly_lem f) = r ∧ ∃ γ : RingAut AlgebraicNumbers, ∀ x, γ (φ x) = φ (artin_galois_eq_lem_36 r x)

def CombinatoricsGraphNs1036 (H : ℕ) (z : AlgebraicNumbers) : Prop :=
  ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ H ∧ (∀ i, (P.coeff i).natAbs ≤ H) ∧ Polynomial.aeval z P = 0

end CoreArithmeticNs2522.CoreArithmeticNs1526
