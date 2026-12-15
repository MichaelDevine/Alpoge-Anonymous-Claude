import Proofs.SchemesCurves.CoreArithmeticNs1734CoprimeEq
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734
open Matrix
open Lie (MatrixLinearNs34)
def IsCoreArithmeticExistsPred448 : Prop := ∀ n l (H : PolynomialRingsNs1684.ArtinGaloisNs1828 n l), MatrixLinearNs1452.Std H → PureShimuraBounds.Y.WittSubspaceNs304 ((PureShimuraBounds.Y.CoreArithmeticNs3798 n).core_arithmetic_eq_lem_264 ((PureShimuraBounds.Y.CoreArithmeticNs3798 l).core_arithmetic_eq_lem_264 (PureShimuraBounds.Y.CoreArithmeticNs3798 H))) (PureShimuraBounds.Y.convex_measure_le_lem_54 1) PureShimuraBounds.Y.CoreArithmeticNs3798 fun (N : ℕ) => 0 < N ∧ (∀ g : CoreArithmeticNs1920 n ℂ, MatrixLinearNs34 H.L g → g ^ N ∈ MatrixLinearNs1452.G H ⊤ ⊤ ∧
  ∀ k ∈ MatrixLinearNs1452.G H ⊤ (⊤ : Subring ℂ), g * k * g⁻¹ ∈ MatrixLinearNs1452.G H ⊤ ⊤) ∧
  ∃ cl : CoreArithmeticNs1920 n ℂ → Fin N, ∀ g g', MatrixLinearNs34 H.L g → MatrixLinearNs34 H.L g' → cl g = cl g' → g * g'⁻¹ ∈ MatrixLinearNs1452.G H ⊤ ⊤
def IsPolyDetAbsExistsPred : Prop := ∀ n (L : MatrixMatrixSumStruct n), (matrix_linear_mem_lem_2370 L ℚ).det ≠ 0 → PureShimuraBounds.Y.WittSubspaceNs304 ((PureShimuraBounds.Y.CoreArithmeticNs3798 n).core_arithmetic_eq_lem_264 (PureShimuraBounds.Y.CoreArithmeticNs3798 L)) (PureShimuraBounds.Y.convex_measure_le_lem_54 1) PureShimuraBounds.Y.CoreArithmeticNs3798 fun (c : ℕ) => 0 < c ∧ ∀ (K : Type) [Field K] [CharZero K] (h : IsPolynomialRingsEqPred490 n K) (z : K),
  z ≠ 0 → (∃ s : Finset ℤ, Polynomial.aeval (ad L K h) (∏ i ∈ s, (Polynomial.X - Polynomial.C i : Polynomial ℤ)) = 0) →
  ∃ τ ∈ Submonoid.closure {u | ∃ x, IsNilpotent (ad L K x) ∧ u = IsNilpotent.exp (ad L K x)},
    ∀ (x : IsPolynomialRingsEqPred490 n K) (i : ℤ), ad L K h *ᵥ x = (i : K) • x → τ *ᵥ x = z ^ (c * i) • x
end PureShimura.CoreArithmeticNs1734
