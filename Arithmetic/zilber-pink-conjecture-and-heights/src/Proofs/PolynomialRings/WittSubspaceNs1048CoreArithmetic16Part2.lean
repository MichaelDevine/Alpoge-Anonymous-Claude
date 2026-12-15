module
public import Proofs.PolynomialRings.WittSubspaceNs1048PolynomialRingsExistsPart2
public import Proofs.PolynomialRings.WittSubspaceNs1048ConvexMeasure20Part2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open MvPolynomial

theorem coreArithmeticDef_16 (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
    (K : Type) [Field K] [CharP K p] [Infinite K] : ∃ π e, ConvexMeasureConeNs4 p dep K π e ∧ ∀ (E : Type) [Ring E]
      [Algebra K E] (D : ℕ) (t : CombinatoricsGraphNs4 (convexMeasureDef_112 dep) →₀ E), MatrixLinearCommNs p K t → (∀ I (β : ConvexMeasureNs106 dep),
        p ^ (D + β.1.2 + 1) ≤ absDef_436 p I β → t I = 0) → ∃ ϱ ν, Lift p K D t e ϱ ν := by
  obtain ⟨c, hc⟩ := witt_subspace_exists_lem_58 (p := p)
  exact (polynomial_rings_exists_lem_818 (dep := dep) hc K).imp fun π hπ =>
    ⟨prodDef_148 p dep c K, hπ, fun E _ _ D t ht h_eq_hyp_4572 => convex_measure_prop_lem_20 hc D ht h_eq_hyp_4572⟩

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
