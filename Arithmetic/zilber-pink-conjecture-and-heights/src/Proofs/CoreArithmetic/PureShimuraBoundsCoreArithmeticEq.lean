import Proofs.PolynomialRings.PureShimuraBoundsHeightsAtMost

set_option autoImplicit false
namespace PureShimuraBounds
open PureShimura

def IsCoreArithmeticEqPred1702 : Prop := CoreArithmeticNs186 fun {n} L J₀ M s => ∀ (r : ℕ) (θ : Fin r → MatrixLinearNs718 L J₀ → ℂ) ζ, ArtinGaloisNs80 L J₀ θ M s ζ →
  ConvexMeasureNs48 L J₀ θ M ζ (towerBound n (ackermannBound s)) (ackermannBound s) ∧ IsSubmoduleAbsExistsPred L J₀ θ M (fun ω => ackermannBound (ω + s)) ∧ HeightsAtMost L J₀ θ M fun b => ackermannBound^[12] (b + s)

end PureShimuraBounds
