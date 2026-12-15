import Proofs.ArtinGalois.PureShimuraBoundsAbs436
import Proofs.MatrixLinear.MatrixLinearNs642CombinatoricsGraphNs30

set_option autoImplicit false
namespace PureShimuraBounds
open PureShimura

def AbelianHeightsNs252 (s : ℕ) (q : ℚ) : Prop := q.num.natAbs ≤ s ∧ q.den ≤ s

def IsCoreArithmeticLePred402 {n g m : ℕ} {L : MatrixMatrixSumStruct n} {J₀ : Fin n → ℝ} (c : MatrixLinearNs642.CombinatoricsGraphNs30 L J₀ g m) (s : ℕ) : Prop :=
  g ≤ s ∧ m ≤ s ∧ (∀ i a b, AbelianHeightsNs252 s (c.ρ i a b)) ∧ ∀ k a b, AbelianHeightsNs252 s (c.z k a b)

def IsAbsExistsPred178 : Prop := ∀ (n : ℕ) (L : MatrixMatrixSumStruct n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (s g m : ℕ)
  (c : MatrixLinearNs642.CombinatoricsGraphNs30 L J₀ g m), J₀ ∈ matrix_linear_nonempty_lem_12 L → ConvexMeasurePermNs L s → WittSubspaceNs16 L J₀ Γ s → IsCoreArithmeticLePred402 c s → (∃ J ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J₀, ∀ i, |J i| ≤ s) →
    OptimalBound L J₀ Γ fun δ => ack 12 (δ + s + 1)

end PureShimuraBounds
