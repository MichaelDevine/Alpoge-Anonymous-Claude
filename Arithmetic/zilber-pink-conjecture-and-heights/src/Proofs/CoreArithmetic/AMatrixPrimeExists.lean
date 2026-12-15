import Proofs.MatrixLinear.AMatrixLinearExists
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.CoreArithmeticNs1734CoreArithmeticNs2020
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.A
open Matrix PolynomialRingsNs280 K
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem IsMultiplicativeSpectrumPoint IsArtinGaloisExistsPred334 ComplexAnalyticNs64)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p M M' d d' : ℕ} {y y' y'' z z' : IsPolynomialRingsEqPred490 D.n ℝ} {α β : CoreArithmeticNs1920 D.n ℚ} {γ γ' : matrixLinearDef_768 D.n}
  {a a' a'' b k k' η : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)}
def IsMatrixPrimeExistsPred2 : Prop := CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 8)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {D _ p _} e _ => ∀ d α, ArtinGaloisNs3002 D D d α → matrix_linear_prop_lem_860 p α ∈ matrix_linear_exists_lem_1216 D p 3 → ∀ c ∈ e.𝒜 3, ∀ x y E, c.ArtinGaloisNs2186 x y E →
  ∃ g ∈ MatrixLinearNs1452.G e.H ⊤ (⊤ : Subring ℂ), E * coeff_deg_sum_mem_lem α = g * E
section
variable {v : CoreArithmeticNs3762.CoreArithmeticNs226 p}
variable [Fact p.Prime] {s : CoreArithmeticNs3762.WittSubspaceNs8} {c : ComplexAnalyticNs64 v C s M} {x x' : c.R →+* v.V} {E E' : Matrix (Fin s.N) (Fin D.n) ℂ}
end
variable [Fact p.Prime] (e : ConvexMeasureNs1330 D C p)
variable {e}
variable (h3 : 3 < p)
include h3
end PureShimura.CoreArithmeticNs1734.A
