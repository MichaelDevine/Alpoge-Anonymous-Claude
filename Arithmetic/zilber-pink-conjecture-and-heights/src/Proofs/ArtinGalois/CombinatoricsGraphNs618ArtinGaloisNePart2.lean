module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisNe

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs172.ArtinGaloisNs1192

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_ne_lem_122 (w : CombinatoricsGraphNs232 L) {ν : Type} [Fintype ν] [DecidableEq ν] {AlgebraicNumbers : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)]
    (X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)) (hX : MatrixLinearNs1134 fun o γ => X γ o) {x y : ν} (hxy : x ≠ y) (u : 𝓞 L) :
    ∃ g : convexMeasureDef_312, convex_measure_eq_lem_1760 g (X x) = w.zmodDef_188 1 (X x) (fun o => u * w.artinGaloisDef_1058 1 (X y) o) ∧
      ∀ γ, γ ≠ x → convex_measure_eq_lem_1760 g (X γ) = X γ := by
  let Z : towerBound → (∀ γ : {γ // γ ≠ x}, convexMeasureDef_696 w.D (AlgebraicNumbers γ)) := fun o γ => X γ o
  have hsplit : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (X x) Z) := convex_measure_eq_lem_4042 hX (Equiv.piSplitAt x fun γ => convexMeasureDef_696 w.D (AlgebraicNumbers γ))
  obtain ⟨h_step_hyp_31624, -, hind⟩ := convex_measure_iff_lem_102.1 hsplit
  let e : (∀ γ : {γ // γ ≠ x}, convexMeasureDef_696 w.D (AlgebraicNumbers γ)) → convexMeasureDef_696 w.D (AlgebraicNumbers x) ≃ convexMeasureDef_696 w.D (AlgebraicNumbers x) := fun z =>
    Equiv.addRight (zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (AlgebraicNumbers x) (u * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (z ⟨y, hxy.symm⟩)))
  obtain ⟨g, hg1, hg2⟩ := combinatorics_graph_eq_lem_4516 h_step_hyp_31624 hind e
  refine ⟨g, by rw [hg1]; rfl, fun γ hγ => ?_⟩
  funext o
  exact congrFun (congrFun hg2 o) ⟨γ, hγ⟩

theorem artin_galois_prop_lem_1966 (w : CombinatoricsGraphNs232 L) {ν : Type} [Fintype ν] [DecidableEq ν] {AlgebraicNumbers : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)]
    (X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)) (hX : MatrixLinearNs1134 fun o γ => X γ o) (x : ν) : MatrixLinearNs1134 (X x) :=
  (convex_measure_iff_lem_102.1 (convex_measure_eq_lem_4042 hX (Equiv.piSplitAt x fun γ => convexMeasureDef_696 w.D (AlgebraicNumbers γ)))).1

theorem artin_galois_eq_lem_3828 {w : CombinatoricsGraphNs232 L} (g : convexMeasureDef_312) (y : w.W.M.F) : norm_integral_eq_of_measurable_lem (g • y) = norm_integral_eq_of_measurable_lem y := by
  have h := convex_measure_eq_lem_3466 g y y
  rw [convex_measure_eq_zero_lem_266, convex_measure_eq_zero_lem_266] at h
  exact (pow_left_inj₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _) two_ne_zero).1 h

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs172.ArtinGaloisNs1192
