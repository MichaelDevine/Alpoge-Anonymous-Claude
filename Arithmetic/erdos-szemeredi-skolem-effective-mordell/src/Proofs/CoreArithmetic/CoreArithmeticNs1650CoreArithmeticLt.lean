import Proofs.CoreArithmetic.CoreArithmeticNs3620CoreArithmeticStep
import Proofs.SchemesCurves.SchemesCurvesNs536ComputableEq1182
import Proofs.ArtinGalois.ArtinGaloisNs970AlgebraicNumbers

open Module Matrix CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620
open ArtinGaloisNs790 hiding AlgebraicNumbers
open ArtinGaloisNs970 (AlgebraicNumbers)
open scoped InnerProductSpace
noncomputable section
namespace CoreArithmeticNs1650

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : AlgClosureLoc10} [NumberField M] {e : AlgebraicNumbers →+* ℂ} {ε : ℚ → AlgebraicNumbers}

structure Ab (M : AlgClosureLoc10) (e : AlgebraicNumbers →+* ℂ) (ε : ℚ → AlgebraicNumbers) (n : Type) [Fintype n] [DecidableEq n] where
  θ : PolynomialRingsStruct384 n → AlgebraicNumbers
  Φ : CoreArithmeticNs92 M →* AddMonoid.End (PolynomialRingsStruct384 n ⧸ MatrixLinearNs2444 n)
  Ω : Matrix n n ℂ
  c : ℂ
  IsIntegralExistsPred : MatrixLinearOneNs2 ε θ Φ
  finrankDef_12 : MatrixLinearNs1644 e Ω c ε θ

omit [Fintype n] [DecidableEq n] in
theorem core_arithmetic_lt_lem_684 (t : ℚ) (a : PolynomialRingsStruct384 n) : linear_recurrence_eq_of_computable_lem (t • a) = (t : ℝ) • linear_recurrence_eq_of_computable_lem a := by ext <;> simp [linear_recurrence_eq_of_computable_lem]

structure MatrixLinearNs1312 (Φ : CoreArithmeticNs92 M →* AddMonoid.End (PolynomialRingsStruct384 n ⧸ MatrixLinearNs2444 n)) (l : ℕ) (L : AddSubgroup (PolynomialRingsStruct384 n)) :
    Prop where
  ne : l ≠ 0
  dual : ∀ a, a ∈ L ↔ ∀ b ∈ L, ∃ z : ℤ, IsMatrixSumEqPred2 a b = z
  le : ∀ a ∈ L, l • a ∈ MatrixLinearNs2444 n
  artin_galois_exists_of_submodule_lem : ∀ g (a a' : PolynomialRingsStruct384 n), Φ g a = a' → l • a ∈ L → l • a' ∈ L

end CoreArithmeticNs1650

end
