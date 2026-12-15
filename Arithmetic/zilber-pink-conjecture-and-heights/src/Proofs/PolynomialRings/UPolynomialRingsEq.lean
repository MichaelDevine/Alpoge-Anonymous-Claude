import Proofs.PolynomialRings.UMatrixLinear486
import Proofs.ArtinGalois.PureShimuraBoundsArtinGalois144

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.U
open PureShimura PureShimura.PolynomialRingsNs280 MvPolynomial
open CoreArithmeticNs1418 (PolynomialRingsNs2300)

def IsPolynomialRingsEqPred560 : Prop := ∀ F, ArtinGaloisStruct214 F → ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) R, ArtinGaloisNs818 D R → ArtinGaloisNs452 C → IsMvpolyPolyExistsPred126 D (C.θ 3) fun d => IsCombinatoricsGraphLePred60 F (d + R)
def IsPolynomialRingsEqPred710 : Prop := ArtinGaloisNs444 → IsPolynomialRingsIffPred18 → MatrixLinearNs1244 → PolynomialRingsNs954 → PureShimuraBounds.F.IsArtinGaloisLtPred6 → PureShimuraBounds.F.IsMvpolyPolyTotDegExistsPred28 → IsPolynomialRingsEqPred560
def IsMonoLePred4 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) b (c : ℕ → ℕ) (r : ℕ) (θ' : Fin r → MatrixLinearNs718 D.L D.y₀ → ℂ) ζ a, ContainsSpecialLinear b → MatrixLinearNs1586 C 3 b → a ≤ b → Monotone c →
  ArtinGaloisNs80 D.L D.y₀ θ' 3 b ζ → PureShimuraBounds.F.CombinatoricsGraphNs618 D (C.θ 3) θ' ζ a → (∀ δ V, PolynomialRingsNs2300 D.X (C.θ 3) Set.univ δ V → IsMvpolyPolyNcardExistsPred8 D (C.θ 3) Set.univ (c δ) V) →
  OptimalBound D.L D.y₀ (core_arithmetic_eq_of_matrix_lem_476 D.L D.y₀ 3) fun δ => A 1 (c δ + b)
def IsMonoMemPred : Prop := ∀ n (L : MatrixMatrixSumStruct n), ∀ J ∈ matrix_linear_nonempty_lem_12 L, ∀ Λ Γ i (c : ℕ → ℕ), ContainsSpecialLinear i → WittSubspaceNs16 L J Λ i → WittSubspaceNs16 L J Γ i → Monotone c →
  OptimalBound L J Λ c → OptimalBound L J Γ fun δ => A 1 (c (A 1 (δ + i)) + i)
def IsArtinGaloisEqPred972 : Prop := IsPolynomialRingsEqPred560 → ArtinGaloisNs3128 → IsMonoLePred4 → IsMonoMemPred → IsArtinGaloisExistsPred218 → ∀ F, ArtinGaloisStruct214 F → IsArtinGaloisExistsPred554 F → EffectiveBound

end PureShimuraBounds.U
