module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart91
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticNs3832
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart31
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ConvexMeasureEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs2530
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_eq_of_inj_lem_8 (w : CombinatoricsGraphNs232 L) (p : CoreArithmeticNs226 L) {ν : Type} [Fintype ν] [DecidableEq ν] {AlgebraicNumbers : ν → ℕ}
    [∀ γ, NeZero (AlgebraicNumbers γ)] (X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)) (hX : MatrixLinearNs1134 fun o γ => X γ o) {κ : Type} [Fintype κ]
    (pos : κ → ν) (hpos : Function.Injective pos) (s : κ → ℝ≥0) :
    CoreArithmeticNs3832 w.toConvexMeasureReductionNs (coreArithmeticDef_1216 w.W (fun α => artinGaloisDef_854 p (X (pos α))) s) := by
  classical
  let r : (∀ γ, convexMeasureDef_696 w.D (AlgebraicNumbers γ)) →+ (∀ α : κ, convexMeasureDef_696 w.D (AlgebraicNumbers (pos α))) :=
    { toFun := fun y α => y (pos α)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hr : Function.Surjective r := by
    intro z
    refine ⟨fun γ => if h : ∃ α, pos α = γ then h.choose_spec ▸ z h.choose else 0, ?_⟩
    funext α
    have key : ∀ β (e : pos β = pos α), (e ▸ z β : convexMeasureDef_696 w.D (AlgebraicNumbers (pos α))) = z α := by
      intro β e
      obtain rfl := hpos e
      rfl
    show (if h : ∃ β, pos β = pos α then h.choose_spec ▸ z h.choose else 0) = z α
    rw [dif_pos ⟨α, rfl⟩]
    exact key _ _
  have hU : MatrixLinearNs1134 fun o (α : κ) => X (pos α) o := hX.comp (convex_measure_prop_of_surj_lem_8 r hr)
  have hI : CombinatoricsGraphNs454 fun α => X (pos α) := (convex_measure_iff_lem_316.mp hU).2
  have hC : CombinatoricsGraphNs454 fun α => artinGaloisDef_854 p (X (pos α)) :=
    core_arithmetic_eq_lem_23552 hI (fun _ x => p.1.ι (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) x))
  exact artin_galois_prop_lem_1130 (h := w.toConvexMeasureReductionNs) _ hC s

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs2530
