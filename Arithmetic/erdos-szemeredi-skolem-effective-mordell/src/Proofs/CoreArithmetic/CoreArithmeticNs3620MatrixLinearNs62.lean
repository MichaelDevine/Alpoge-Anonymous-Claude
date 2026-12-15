import Proofs.CoreArithmetic.SchemesCurvesNs286CoreArithmeticPred12
import Proofs.CoreArithmetic.CoreArithmeticNs3620MatrixMatrixExists

namespace CoreArithmeticNs3620

open ArtinGaloisNs790 SchemesCurvesNs286 PolynomialRingsNs410 CoreArithmeticNs1168.K Matrix
open SchemesCurvesNs36 NumberField Height

structure Lw {n : Type} [Fintype n] [DecidableEq n] {M : AlgClosureLoc10} (E : ℚ → AlgebraicNumbers) (θ : PolynomialRingsStruct384 n → AlgebraicNumbers)
    (Φ : CoreArithmeticNs92 M →* AddMonoid.End (PolynomialRingsStruct384 n ⧸ PolynomialRingsNs410.MatrixLinearNs2444 n)) : Prop where
  law : ∀ g (N : ℕ), N ≠ 0 → ∃ U, IsCoreArithmeticPropPred12 E θ g.1 N U ∧ ∀ a : PolynomialRingsStruct384 n, N • a ∈ PolynomialRingsNs410.MatrixLinearNs2444 n → Φ g a = U a
  cont : ∀ N : ℕ, N ≠ 0 → ∃ S : Finset AlgebraicNumbers, ∀ g : CoreArithmeticNs92 M, (∀ z ∈ S, g.1 z = z) →
    ∀ y, N • y = 0 → Φ g y = y

structure MatrixLinearNs62 {n n' ι : Type} [Fintype n] [Fintype n'] [Fintype ι] (Ω : Matrix n n ℂ)
    (Ω' : Matrix n' n' ℂ) (φ : ι → PolynomialRingsStruct384 n →ₗ[ℚ] PolynomialRingsStruct384 n') (N : ℕ) : Prop where
  lin : ∀ i, IsMatrixMatrixExistsPred6 Ω Ω' (φ i)
  sum : ∀ a b, ∑ i, IsMatrixSumEqPred2 (φ i a) (φ i b) = IsMatrixSumEqPred2 a b
  ne : N ≠ 0
  den : ∀ i, ∀ a ∈ PolynomialRingsNs410.MatrixLinearNs2444 n, N • φ i a ∈ PolynomialRingsNs410.MatrixLinearNs2444 n'

variable {k M : AlgClosureLoc10} {e : AlgebraicNumbers →+* ℂ} {E : ℚ → AlgebraicNumbers}
end CoreArithmeticNs3620
