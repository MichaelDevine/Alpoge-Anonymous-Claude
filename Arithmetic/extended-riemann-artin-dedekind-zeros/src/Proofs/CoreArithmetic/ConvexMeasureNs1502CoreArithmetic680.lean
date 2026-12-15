module
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ConvexMeasureNs1502
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

theorem core_arithmetic_prop_lem_680 {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ γ, Fintype (Γ γ)]
    (X : ∀ γ, towerBound → Γ γ) (hX : MatrixLinearNs1134 fun o γ => X γ o) {x y : ν} (hxy : x ≠ y) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (X x) (X y)) := by
  let y' : {j // j ≠ x} := ⟨y, hxy.symm⟩
  let e : (∀ γ, Γ γ) ≃ (Γ x × Γ y) × ∀ j : {k : {j // j ≠ x} // k ≠ y'}, Γ j :=
    ((Equiv.piSplitAt x Γ).trans
      ((Equiv.refl (Γ x)).prodCongr (Equiv.piSplitAt y' fun j : {j // j ≠ x} => Γ j))).trans
      (Equiv.prodAssoc _ _ _).symm
  have h := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hX e
  exact CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E' := fun o => (e fun γ => X γ o).2) h

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ConvexMeasureNs1502
