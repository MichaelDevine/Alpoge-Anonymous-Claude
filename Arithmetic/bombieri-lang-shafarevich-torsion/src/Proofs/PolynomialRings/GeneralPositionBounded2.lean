import Proofs.ArtinGalois.GeneralPositionCutOutIn

set_option autoImplicit false
noncomputable section
namespace UniformBounds.GeneralPosition
open MvPolynomial IntermediateField DynamicalSetting GT

def Bounded2 : Prop := ∀ n : ℕ, ∃ m₀, ∀ m ≥ m₀, ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (z : Fin n → K) (D : Fin n → Derivation k K K),
  CoreArithmeticNs184 k K → GeneralType k K → IsTranscendenceBasis k z → (Matrix.of fun i j => D i (z j)) = 1 →
    adjoin k {a | ∃ g g', Regular2 D m g ∧ Regular2 D m g' ∧ a = g / g'} = ⊤
def Lang : Prop := Uniformly fun _ B K X => ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ points_2 K X ⊆ ⋃₀ 𝒵 ∧ ∀ Z ∈ 𝒵, Irred X Z ∧ CutOutInWeight B Z ∧ ∀ e, ¬ Dominates e Z

end UniformBounds.GeneralPosition
