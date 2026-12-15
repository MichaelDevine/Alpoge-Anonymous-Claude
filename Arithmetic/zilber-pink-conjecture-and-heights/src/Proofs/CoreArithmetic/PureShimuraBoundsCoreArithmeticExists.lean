import Proofs.PolynomialRings.PureShimuraBoundsOptimalHeights

set_option autoImplicit false
namespace PureShimuraBounds
open PureShimura

def IsCoreArithmeticExistsPred456 : Prop := CoreArithmeticNs186 fun {n} L J₀ M s => ∀ Γ, WittSubspaceNs16 L J₀ Γ s → ∀ (r : ℕ) (θ : Fin r → MatrixLinearNs718 L J₀ → ℂ) ζ,
  MvpolyPolyStruct254 L J₀ θ (Γ ⊓ core_arithmetic_eq_of_matrix_lem_476 L J₀ M) s ζ → ∃ ξ, MvpolyPolyStruct254 L J₀ θ (Γ ⊓ core_arithmetic_eq_of_matrix_lem_476 L J₀ M) (ackermannBound s) ξ ∧
    ModelBound L J₀ θ Γ ξ (towerBound n (ackermannBound (ackermannBound s))) (ackermannBound (ackermannBound s)) ∧ IsArtinGaloisEqPred172 L J₀ θ M (fun ω => ackermannBound (ω + ackermannBound s)) ∧
      OptimalHeights L J₀ θ Γ fun b => ackermannBound^[12] (b + s)

end PureShimuraBounds
