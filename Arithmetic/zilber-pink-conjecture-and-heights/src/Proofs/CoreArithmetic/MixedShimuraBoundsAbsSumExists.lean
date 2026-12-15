import Proofs.CoreArithmetic.MixedShimuraBoundsCoreArithmeticExists

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds
open PureShimura MixedShimura MixedShimura.CoreArithmeticNs3622
variable (F : ℕ → ℕ) (S : WittSubspaceNs1120)
def IsAbsSumExistsPred20 : Prop := ArtinGaloisNs2186 S 6 fun _ M a _ R => ∀ (l : a.B.L a.r) V (T : Finset (a.B.P a.r)),
  CoreArithmeticNs1418.PolynomialRingsNs2300 (a.B.X a.r) (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) ((S.C a.B.D).θ M)) Set.univ R V →
  (∀ p ∈ T, ArtinGaloisNs298.IsAbsLePred72 p.1 ∧ PureShimuraBounds.ConvexMeasureNs1340 a.B.D R p.2 ∧ ConvexMeasureNs1540 l p ∧ p ∈ V) → F R < T.card →
    ∃ x : ℂ → a.B.P a.r, ArtinGaloisNs2220 x ∧ x 0 ∈ T ∧ ∀ t ∈ Metric.ball (0 : ℂ) 1, x t ∈ V ∧ ConvexMeasureNs1540 l (x t)
def IsPolynomialRingsLePred136 : Prop := ∀ g r (B : CoreArithmeticNs3622 g) R, g ≤ R → MatrixLinearNs2200 B R → ∀ x : B.P r, ArtinGaloisNs298.IsAbsLePred72 x.1 → PureShimuraBounds.ConvexMeasureNs1340 B.D R x.2 → PureShimuraBounds.ConvexMeasureNs1340 B.E (CoreArithmeticNs1418.E 9 R) (B.IsMatrixLinearLePred x)
def IsCoreArithmeticEqPred1624 : Prop := CoreArithmeticNs3820 IsAbsSumExistsPred20 IsArtinGaloisExistsPred248
end MixedShimuraBounds
