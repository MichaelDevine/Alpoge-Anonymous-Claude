module

public import Proofs.WittSubspace.PlacedTensorLiouvillePrimeZmodPrimePart2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176

def matrixMatrixDef_2 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) : ℕ :=
  Finset.univ.sup fun p : κ × ι => (t p.1 p.2).natAbs
open Classical in
def matrixDef_212 (ι κ : Type) : Matrix ι (ι ⊕ κ) ℤ := fun i j => if j = .inl i then 1 else 0
open Classical in
def matrixDef_774 (ι κ : Type) : Matrix (ι ⊕ κ) κ ℤ := fun j k => if j = .inr k then 1 else 0

open Classical in
def matrixDef_274 (R : Type) [CommRing R] {ι κ : Type} (e : ι ≃ κ) : Matrix κ ι R := fun k i => if e i = k then 1 else 0
open Classical in
def matrixLogPrimeDef {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) : ℝ :=
  ∑ k, Real.log (1 + (Finset.univ.filter fun i => g k i ≠ 0).card)

namespace MatrixLinearNs110
variable (A : MatrixLinearNs110) {ι κ : Type} [Fintype ι] [Fintype κ]
def matrixMatrixPrimeDef (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : ℝ≥0∞ :=
  (A.pl ℓ).T.rel (A.IsPolynomialRingsExistsPred102 ℓ (S.map (matrixMatrixDef_262 ℚ t))) ((A.IsPolynomialRingsExistsPred102 ℓ S).map t)
def logPrimeSumDef_10 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : ℝ≥0∞ :=
  ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * A.matrixMatrixPrimeDef ℓ t S
def matrixPrimeDef_8 (ℓ : Nat.Primes) (S S' : A.M.Sub ι) : ℝ :=
  ((A.pl ℓ).T.rel (A.IsPolynomialRingsExistsPred102 ℓ (S ⊔ S')) (A.IsPolynomialRingsExistsPred102 ℓ S ⊔ A.IsPolynomialRingsExistsPred102 ℓ S')).toReal
variable {A}
abbrev IsAbsExistsPred156 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.M.Sub κ := CoreArithmeticNs170.Sub.map (matrixMatrixDef_262 ℚ t) S
abbrev card_eq_lem_12 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.M.Sub ι := S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ t) ⊥
abbrev flat (S : A.M.Sub (ι ⊕ κ)) : A.M.Sub κ := CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ (matrixDef_774 ι κ)) S
abbrev core_arithmetic_eq_lem_20108 (S : A.M.Sub (ι ⊕ κ)) : A.M.Sub ι := CoreArithmeticNs170.Sub.map (matrixMatrixDef_262 ℚ (matrixDef_212 ι κ)) S
abbrev combinatoricsGraphDef_24 (e : ι ≃ κ) (S : A.M.Sub ι) : A.M.Sub κ := CoreArithmeticNs170.Sub.map (matrixDef_274 ℚ e) S
abbrev matrix_linear_prop_lem_1388 (S : A.M.Sub ι) (S' : A.M.Sub κ) : A.M.Sub (ι ⊕ κ) := CoreArithmeticNs170.Sub.convex_measure_eq_lem_4092 S S'
abbrev card_eq_lem_300 (n : ℕ) (S : A.M.Sub ι) : A.M.Sub (ι × Fin n) := CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : Fin n => S
end MatrixLinearNs110

open MatrixLinearNs110 in
structure ConvexMeasureNs62 (A : MatrixLinearNs110) where
  deg : ∀ {ι : Type} [Fintype ι], A.M.Sub ι → ℝ
  summable : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι), A.ConvexMeasureNs104 S → A.logPrimeSumDef_10 t S ≠ ∞
  nonpos : ∀ {ι} [Fintype ι] (S : A.M.Sub ι), A.ConvexMeasureNs104 S → deg S ≤ 0
  convex_measure_eq_lem_4092 : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (S' : A.M.Sub κ), A.ConvexMeasureNs104 S → A.ConvexMeasureNs104 S' →
    deg (matrix_linear_prop_lem_1388 S S') = deg S + deg S'
  reindex : ∀ {ι κ} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (S : A.M.Sub ι), A.ConvexMeasureNs104 S → deg (combinatoricsGraphDef_24 e S) = deg S
  act : ∀ g {ι} [Fintype ι] (S : A.M.Sub ι), A.ConvexMeasureNs104 S → deg ((A.act.hom g).app ι S) = deg S
  step : ∀ U ∈ A.IsAbsExistsPred4, -Real.binEntropy (ConvexMeasureNs826.matrixLinearDef_900 U) ≤ deg U
  IsAbsExistsPred156 : ∀ {ι κ} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) (S : A.M.Sub ι), A.ConvexMeasureNs104 S →
    Function.Injective g.mulVec →
    deg S + A.tau_2 g S - ConvexMeasureNs826.matrixLinearDef_900 S * Real.log (matrixMatrixDef_2 g) - matrixLogPrimeDef g ≤ deg (MatrixLinearNs110.IsAbsExistsPred156 g S)
  cut : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : A.M.Sub (ι ⊕ κ)), A.ConvexMeasureNs104 S →
    deg S + A.tau_2 (matrixDef_212 ι κ) S - Fintype.card (ι ⊕ κ) * Real.log 2 ≤ deg (flat S) + deg (core_arithmetic_eq_lem_20108 S)

end PlacedTensorLiouville
