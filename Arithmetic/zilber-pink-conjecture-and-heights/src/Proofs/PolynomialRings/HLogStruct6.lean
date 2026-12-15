import Proofs.CombinatoricsGraph.HAbelianHeights396
import Proofs.ArtinGalois.HMatrixLinearNs2362

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs1568.H
open MvPolynomial W
open LinearRecurrenceNs124 (MvpolyPolyStruct30)

def LogStruct6 : Prop := ∀ e n, ∃ c : ℕ, ∀ (κ : Type) [Fintype κ] ω (j : Fin e → κ) o o' q (Q w : ℕ) (B : ℝ), Fintype.card κ ≤ n →
  abelianHeightsDef_396 ω j o o' q Q w B → ∃ d, d ≠ 0 ∧ CombinatoricsGraphNs186 ((Q + B + 2) ^ c) d ∧ MatrixLinearNs1324 q (ω ∘ j) ((Q + B + 2) ^ c) w (d * (ω o / ω o'))
def CoeffSumStruct2 : Prop := ∀ e, ∃ c, MatrixLinearNs2362 e c

end PureShimura.PolynomialRingsNs1568.H
