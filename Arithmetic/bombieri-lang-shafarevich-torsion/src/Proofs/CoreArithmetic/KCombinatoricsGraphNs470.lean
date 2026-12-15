import Proofs.CoreArithmetic.CoreArithmeticUnitPart43
import Proofs.PolynomialRings.PolynomialRingsNs410MatrixLinearGen
import Proofs.CoreArithmetic.KConvexMeasureNs1594
import Proofs.PolynomialRings.PolynomialRingsNs410PolynomialRingsStruct384
import Proofs.LinearRecurrence.LinearRecurrenceNatNs8NatId
import Proofs.SchemesCurves.SchemesCurvesNs36PointsSpecMap

set_option linter.unusedSectionVars false
open Module Matrix CoreArithmeticNs1168.K PolynomialRingsNs410 ArtinGaloisNs790
noncomputable section
namespace CoreArithmeticNs1650.K

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {g r : ℕ}

structure CombinatoricsGraphNs470 (E : ℚ → k) (θ : PolynomialRingsStruct384 n → k) : Prop where
  matrixDef_210 : PolynomialRingsNs1700 2 E θ
  norm_sum_exists_of_card_lem : ∀ a : Fin 4 → PolynomialRingsStruct384 n, 2 ^ Fintype.card n * ∏ i, θ (a i - (2 : ℚ)⁻¹ • ∑ j, a j) =
    ∑ b : MatrixLinearNs1568 n 2, E (IsMatrixSumEqPred2 (polynomialRingsDef_1072 b) (∑ j, a j)) * ∏ i, θ (a i + polynomialRingsDef_1072 b)

def CoreArithmeticNs834 (a : PolynomialRingsStruct384 n) : Prop := ∃ j : ℕ, 2 ^ j • a ∈ MatrixLinearNs2444 n

def IsMultiplicativeSpectrumPoint (θ : PolynomialRingsStruct384 n → k) : Prop := ∀ a, CoreArithmeticNs834 a → ∃ b, 2 • b ∈ MatrixLinearNs2444 n ∧ θ (a + b) ≠ 0

def CoreArithmeticInjNs2 (E : ℚ → k) (θ θ' : PolynomialRingsStruct384 n → k) (a a' : PolynomialRingsStruct384 n) : Prop :=
  ∃ c : k, c ≠ 0 ∧ polynomialRingsDef_1212 4 E θ a = c • polynomialRingsDef_1212 4 E θ' a'

def CoreArithmeticNs1482 (P : MatrixLinearNs1568 n r → Prop) : Prop := ∀ b : MatrixLinearNs1568 n r, ∃ b', 4 • (polynomialRingsDef_1072 b' - polynomialRingsDef_1072 b) ∈ MatrixLinearNs2444 n ∧ P b'

def CoreArithmeticNs418 {R : Type} [CommRing R] (e : R →+* ℂ) (y : MatrixLinearNs1568 n r → R) : Prop :=
  ∃ (c : ℂ) (Ω : Matrix n n ℂ), c ≠ 0 ∧ MatrixLinearNs1282 Ω ∧ ∀ b, CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem (polynomialRingsDef_1072 b)) = c * e (y b)

def ArtinGaloisNs636 {p : ℕ} [Fact p.Prime] (ε : AlgebraicNumbers →+* PadicAlgCl p) (y : MatrixLinearNs1568 n r → AlgebraicNumbers) : Prop :=
  CoreArithmeticNs1482 fun b => y b ≠ 0 ∧ ∀ b', ‖ε (y b')‖ ≤ ‖ε (y b)‖

def mvpolyPolyMvpolyDef_106 (A : Matrix (n ⊕ n) (n ⊕ n) ℤ) (a : PolynomialRingsStruct384 n) : PolynomialRingsStruct384 n :=
  (fun i => (A.map Int.cast *ᵥ Sum.elim a.1 a.2) (.inl i),
    fun i => (A.map Int.cast *ᵥ Sum.elim a.1 a.2) (.inr i))

section
variable {l : ℕ} (m : Fin l → MatrixLinearNs1568 (Fin g) r) (f : Fin l → Fin g → ℤ)

def matrixMatrixDef_4 (i i' : Fin g) : ℤ := ∑ j, (r * f j i + (m j).1 i) * (r * f j i' + (m j).1 i')

def row (ζ : k) (M : Fin g → Fin g → ℤ) : k :=
  ∑ f ∈ Fintype.piFinset fun _ : Fin l => Fintype.piFinset fun _ : Fin g =>
    Finset.Icc (-∑ i, M i i) (∑ i, M i i) with matrixMatrixDef_4 m f = M,
      ζ ^ ∑ j, ∑ i, ((m j).1 i + 2 * r * f j i) * (m j).2 i

end

def ComplexAnalyticNs60 (ζ : k) (D : ℕ) (N : ℕ∞) (y : MatrixLinearNs1568 (Fin g) r → k) : Prop :=
  ∀ l ≤ D, ∀ x : (Fin l → MatrixLinearNs1568 (Fin g) r) → k,
    (∀ M, ((∑ i, M i i).toNat : ℕ∞) ≤ N → ∑ m, x m * row m ζ M = 0) → ∑ m, x m * ∏ j, y (m j) = 0

def primeDef_258 (g r : ℕ) : MatrixLinearNs1568 (Fin g) r ≃ Fin (r ^ g * r ^ g) :=
  (finFunctionFinEquiv.prodCongr finFunctionFinEquiv).trans finProdFinEquiv

end CoreArithmeticNs1650.K

end
