module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisMemPart9
public import Proofs.ConvexMeasure.FieldZmod366

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ConvexMeasureNs2178
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332 AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs2280

theorem artin_galois_eq_of_inj_lem_6 {D : Type} [Fintype D] [DecidableEq D] {ν κ : Type} [Fintype ν] [DecidableEq ν] [Fintype κ]
    [DecidableEq κ] (AlgebraicNumbers : ν → ℕ) [∀ γ, NeZero (AlgebraicNumbers γ)] (pos : κ → ν) (hpos : Function.Injective pos)
    (X : ∀ γ, towerBound → convexMeasureDef_696 D (AlgebraicNumbers γ)) (h : MatrixLinearNs1134 (fun o γ => X γ o)) : MatrixLinearNs1134 (fun o α => X (pos α) o) := by
  let f : (∀ γ, convexMeasureDef_696 D (AlgebraicNumbers γ)) →+ (∀ α, convexMeasureDef_696 D (AlgebraicNumbers (pos α))) :=
    { toFun := fun x α => x (pos α)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := by
    intro y
    refine ⟨fun γ => if hγ : ∃ a, pos a = γ then
      cast (congrArg (fun γ => convexMeasureDef_696 D (AlgebraicNumbers γ)) hγ.choose_spec) (y hγ.choose) else 0, ?_⟩
    funext α
    have key : ∀ (a : κ) (e : pos a = pos α),
        cast (congrArg (fun γ => convexMeasureDef_696 D (AlgebraicNumbers γ)) e) (y a) = y α := by
      intro a e
      obtain rfl := hpos e
      rfl
    show (if hγ : ∃ a, pos a = pos α then
      cast (congrArg (fun γ => convexMeasureDef_696 D (AlgebraicNumbers γ)) hγ.choose_spec) (y hγ.choose) else 0) = y α
    have hα : ∃ a, pos a = pos α := ⟨α, rfl⟩
    rw [dif_pos hα]
    exact key _ hα.choose_spec
  exact MatrixLinearNs1134.comp h (convex_measure_prop_of_surj_lem_8 f hf)

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ConvexMeasureNs2178
