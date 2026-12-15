import Proofs.MatrixLinear.KMatrixLinearNs1282

namespace PolynomialRingsNs410

open Matrix MvPolynomial CoreArithmeticNs1168.K
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k]

abbrev PolynomialRingsStruct384 (n : Type) : Type := (n → ℚ) × (n → ℚ)

def IsMatrixSumEqPred2 (a b : PolynomialRingsStruct384 n) : ℚ := a.1 ⬝ᵥ b.2 - a.2 ⬝ᵥ b.1

def MatrixLinearNs2444 (n : Type) : AddSubgroup (PolynomialRingsStruct384 n) :=
  (AddSubgroup.pi Set.univ fun _ => AddSubgroup.zmultiples 1).prod
    (AddSubgroup.pi Set.univ fun _ => AddSubgroup.zmultiples 1)

def polynomialRingsDef_1072 {m : ℕ} (b : MatrixLinearNs1568 n m) : PolynomialRingsStruct384 n := (fun i => (b.1 i : ℚ) / m, fun i => (b.2 i : ℚ) / m)

def linear_recurrence_eq_of_computable_lem (a : PolynomialRingsStruct384 n) : V n := (fun i => a.1 i, fun i => a.2 i)

structure PolynomialRingsNs1700 (r : ℕ) (e : ℚ → k) (θ : PolynomialRingsStruct384 n → k) : Prop where
  add : ∀ s t, e (s + t) = e s * e t
  one : e 1 = -1
  even : ∀ a, θ (-a) = θ a
  convex_measure_exists_lem_240 : ∀ a, ∀ l ∈ MatrixLinearNs2444 n, θ (a + l) = e (l.1 ⬝ᵥ l.2 + IsMatrixSumEqPred2 a l) * θ a
  norm_sum_exists_of_card_lem : ∃ c : MatrixLinearNs1568 n r → ℚ, ∀ a : Fin (2 * r) → PolynomialRingsStruct384 n,
    r ^ Fintype.card n * ∏ i, θ (a i - (r : ℚ)⁻¹ • ∑ j, a j) =
      ∑ b, e (c b + IsMatrixSumEqPred2 (polynomialRingsDef_1072 b) (∑ j, a j)) * ∏ i, θ (a i + polynomialRingsDef_1072 b)

def CombinatoricsGraphNs422 (r : ℕ) (θ : PolynomialRingsStruct384 n → k) : Prop := ∀ a, ∃ b, r • b ∈ MatrixLinearNs2444 n ∧ θ (a + b) ≠ 0

def polynomialRingsDef_1212 (m : ℕ) (e : ℚ → k) (θ : PolynomialRingsStruct384 n → k) (a : PolynomialRingsStruct384 n) (b : MatrixLinearNs1568 n m) : k :=
  e (IsMatrixSumEqPred2 (polynomialRingsDef_1072 b) (m • a)) * θ (m • a + polynomialRingsDef_1072 b)

end PolynomialRingsNs410
