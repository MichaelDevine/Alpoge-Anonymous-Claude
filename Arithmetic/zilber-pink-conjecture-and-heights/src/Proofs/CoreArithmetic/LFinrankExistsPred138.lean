import Proofs.WittSubspace.ArtinGaloisNs298ConvexMeasureSites
import Proofs.MatrixLinear.MatrixLinearNs1842SubmoduleAbs24
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisNs298.L
open MatrixLinearNs2372 OptimalSubvarieties
open CoreArithmeticNs1418 (E)
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 ht PolynomialRingsNs1702 combinatorics_graph_mem_lem_360)
def IsFinrankExistsPred138 : Prop := ∀ g M, ConvexMeasureSitesNs 7 g M → ∀ r R, CombinatoricsGraphNs938 g r M R → ∀ (T : ArtinGaloisNs1088 (g + r)) (k : AlgClosureLoc10) [NumberField k] y, PolynomialRingsNs1702 M T k y →
  ∃ N : ℕ, MatrixLinearNs466 (combinatorics_graph_mem_lem_360 ⊥ T) N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + ht y + 2) ^ E 40 R
end ArtinGaloisNs298.L
