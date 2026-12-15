import Proofs.CoreArithmetic.SchemesCurvesNs286CoreArithmeticPred12

namespace CoreArithmeticNs3620

open ArtinGaloisNs790 SchemesCurvesNs286 PolynomialRingsNs410 CoreArithmeticNs1168.K Matrix
variable {n : Type} [Fintype n] [DecidableEq n]

def CoreArithmeticStepNs2 (Ω : Matrix n n ℂ) (L : AddSubgroup (PolynomialRingsStruct384 n)) (F : V n → ℂ) : Prop :=
  ComplexAnalyticNs154 Ω 1 F ∧ ∀ b ∈ L, ∃ ε : ℂ, ε ^ 2 = 1 ∧ mvpoly_poly_eq_lem_4 1 (linear_recurrence_eq_of_computable_lem b) F = ε • F

structure MatrixLinearOneNs2 {M : AlgClosureLoc10} (E : ℚ → AlgebraicNumbers) (θ : PolynomialRingsStruct384 n → AlgebraicNumbers) (Φ : CoreArithmeticNs92 M →* AddMonoid.End (PolynomialRingsStruct384 n ⧸ MatrixLinearNs2444 n)) :
    Prop where
  matrixDef_210 : ∀ r, 2 ≤ r → PolynomialRingsNs1700 r E θ
  law : ∀ g (N : ℕ), N ≠ 0 → ∃ U, IsCoreArithmeticPropPred12 E θ g.1 N U ∧ ∀ a : PolynomialRingsStruct384 n, N • a ∈ MatrixLinearNs2444 n → Φ g a = U a
  cont : ∀ N : ℕ, N ≠ 0 → ∃ S : Finset AlgebraicNumbers, ∀ g : CoreArithmeticNs92 M, (∀ z ∈ S, g.1 z = z) →
    ∀ y, N • y = 0 → Φ g y = y
  polynomial_rings_eq_zero_of_inj_lem_4 : ∃ m, ∀ g : CoreArithmeticNs92 M, IsPrimeExistsPred200 m g.1 → ∀ (j : ℕ) y, 2 ^ j • y = 0 → Φ g y = y
  artinGaloisDef_132 : ∀ e : AlgebraicNumbers →+* ℂ, ∃ Ω F, MatrixLinearNs1282 Ω ∧ CoreArithmeticStepNs2 Ω (MatrixLinearNs2444 n) F ∧ ∀ N : ℕ, N ≠ 0 → ∃ U : PolynomialRingsStruct384 n →ₗ[ℚ] PolynomialRingsStruct384 n,
    (∀ l ∈ MatrixLinearNs2444 n, U l ∈ MatrixLinearNs2444 n) ∧ ∀ a, N • a ∈ MatrixLinearNs2444 n → e (θ a) = F (linear_recurrence_eq_of_computable_lem (U a)) ∧
      ∀ b, N • b ∈ MatrixLinearNs2444 n → e (E (IsMatrixSumEqPred2 a b)) = ex (IsMatrixSumEqPred2 (U a) (U b))

structure MatrixLinearNs1644 (e : AlgebraicNumbers →+* ℂ) (Ω : Matrix n n ℂ) (c : ℂ) (E : ℚ → AlgebraicNumbers) (θ : PolynomialRingsStruct384 n → AlgebraicNumbers) : Prop where
  sg : MatrixLinearNs1282 Ω
  ex : ∀ t, e (E t) = ex t
  mvpolyPolyDef_720 : ∀ a, CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem a) = c * e (θ a)

end CoreArithmeticNs3620
