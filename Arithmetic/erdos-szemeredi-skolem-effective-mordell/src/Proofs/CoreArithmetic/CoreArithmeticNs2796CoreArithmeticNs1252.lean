import Proofs.CoreArithmetic.CoreArithmeticNs3620MatrixLinearNs62
import Proofs.CoreArithmetic.CoreArithmeticNs2796SchemesCurvesNs450

open ArtinGaloisNs790 SchemesCurvesNs36 SchemesCurvesNs286.T CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 Matrix Module
noncomputable section
namespace CoreArithmeticNs1650.CoreArithmeticNs2796

variable {K M L : AlgClosureLoc10} [NumberField K] [NumberField M] [NumberField L] {A : SchemesCurvesNs602 K} {e : AlgebraicNumbers →+* ℂ}
  {ε : ℚ → AlgebraicNumbers} {g l : ℕ} {X : Ab M e ε (Fin g)} {π : PolynomialRingsStruct384 (Fin g) →+ SchemesCurvesNs36.CoreArithmeticNs1034 A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → PolynomialRingsStruct384 n →ₗ[ℚ] PolynomialRingsStruct384 (Fin g)}

structure CoreArithmeticNs1252 (X : Ab M e ε (Fin g)) (π : PolynomialRingsStruct384 (Fin g) →+ SchemesCurvesNs36.CoreArithmeticNs1034 A) (W : Matrix n n ℂ)
    (φ : ι → PolynomialRingsStruct384 n →ₗ[ℚ] PolynomialRingsStruct384 (Fin g)) (l : ℕ) : Prop where
  abs_lt_lem_418 : CoreArithmeticNs1276 A X π
  sg : MatrixLinearNs1282 W
  iso : MatrixLinearNs62 W X.Ω φ l
  combinatorics_graph_eq_lem_462 : ∀ x : ι → PolynomialRingsStruct384 (Fin g), ∃ a, ∀ i, φ i a = x i
  low : ∀ a, (∀ i, π (φ i a) = 0) → a ∈ PolynomialRingsNs410.MatrixLinearNs2444 n
  up : ∀ a ∈ PolynomialRingsNs410.MatrixLinearNs2444 n, ∀ i, π (l • φ i a) = 0

def SchemesCurvesNs922 (ε : ℚ → AlgebraicNumbers) (π : PolynomialRingsStruct384 (Fin g) →+ SchemesCurvesNs36.CoreArithmeticNs1034 A) (φ : ι → PolynomialRingsStruct384 n →ₗ[ℚ] PolynomialRingsStruct384 (Fin g)) (γ : CoreArithmeticNs92 K) :
    Prop :=
  SchemesCurvesNs450 A ε γ ∧ ∃ c : ℕ, c ≠ 0 ∧ ∀ (N : ℕ) (U : PolynomialRingsStruct384 (Fin g) →ₗ[ℚ] PolynomialRingsStruct384 (Fin g)), c ∣ N →
    (∀ a, π (N • a) = 0 → γ • π a = π (U a) ∧
      ∀ b, π (N • b) = 0 → γ.1 (ε (IsMatrixSumEqPred2 a b)) = ε (IsMatrixSumEqPred2 (U a) (U b))) →
    ∃ U' : PolynomialRingsStruct384 n →ₗ[ℚ] PolynomialRingsStruct384 n, (∀ i a, φ i (U' a) = U (φ i a)) ∧
      ∀ a, 8 • a ∈ PolynomialRingsNs410.MatrixLinearNs2444 n → U' a - a ∈ PolynomialRingsNs410.MatrixLinearNs2444 n

def SchemesCurvesNs752 {C : Type} [AddCommGroup C] (w : CoreArithmeticNs92 K → C → C) (m : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (i : AlgebraicNumbers →+* PadicAlgCl p) (γ : CoreArithmeticNs92 K), m < p → IsNormAbsPrimeLePred i 1 γ.1 →
    ∀ (N : ℕ) y, ¬ p ∣ N → N • y = 0 → w γ y = y

end CoreArithmeticNs1650.CoreArithmeticNs2796

end
