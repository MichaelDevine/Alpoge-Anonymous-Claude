import Proofs.SchemesCurves.SchemesCurvesNs522CoreArithmeticEqPart2

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.SchemesCurvesNs522
open CategoryTheory AlgebraicGeometry Module IntermediateField KaehlerDifferential
open SmoothCurve SmoothCurve.AbelianHeightsStateNs SmoothCurve.SchemesCurvesNs12

namespace SchemesCurvesNs212

theorem polynomial_rings_eq_of_mvpoly_poly_lem_744 {K : Type} [Field K] {C : SmoothCurve K} {x y : C.CoreArithmeticNs62} (h : x.polynomial_rings_prop_lem_22 = y.polynomial_rings_prop_lem_22) : x = y := by
  obtain ⟨e, he⟩ := core_arithmetic_eq_lem_13762.core_arithmetic_eq_lem_24812 K C
  refine e.injective (Subtype.ext (ValuationSubring.toSubring_injective ?_))
  rw [he, he, h]

theorem convex_measure_prop_lem_12 {X : Scheme.{0}} [IsIntegral X] {E K : Type} [Field E] [Field K] (σ : E →+* K) {n : ℕ}
    {q : Spec (.of E) ⟶ X} {s : Fin n → X.functionField} {a : Fin n → E} (h : IsImage q s a) :
    IsImage (spec σ ≫ q) s (σ ∘ a) := by
  obtain ⟨a0, u, hu⟩ := h
  refine ⟨fun e => a0 (funext fun i => σ.injective ((congrFun e i).trans (map_zero σ).symm)), u, fun i => ?_⟩
  exact (((core_arithmetic_eq_lem_13762.val_fld_1774 X E q).2.2 K σ).2 _ _).2 ⟨_, hu i, rfl⟩

end SchemesCurvesNs212
open SchemesCurvesNs212

theorem schemes_curves_eq_lem_3810 (_h : SchemesCurvesStruct100) : ConvexMeasureNs28 := by
  intro Φ m F K _ _ _ _ _ _ P w C p x ⟨E, _, _, _, σ, t, i, a, b, hi, IsConvexMeasureExistsPred82, ha, hb, hw⟩ hp hx
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  let ψ : E →ₐ[F] K := IsAlgClosed.lift
  let : Algebra E K := ψ.toRingHom.toAlgebra
  have e : spec (algebraMap F K) = spec (algebraMap E K) ≫ spec (algebraMap F E) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact ψ.comp_algebraMap.symm
  have hp' : IsPullback p C.hom P.C.hom (spec (algebraMap E K) ≫ spec (algebraMap F E)) := e ▸ hp
  obtain ⟨j, hj, jp⟩ : ∃ j : C.X ⟶ σ.C.X, IsPullback j C.hom σ.C.hom (spec (algebraMap E K)) ∧ j ≫ σ.p = p :=
    ⟨_, hp'.of_right' σ.change, IsPullback.lift_fst _ _ _ _⟩
  have jp' : ∀ z, σ.p (j z) = p z := fun z => by rw [← jp, Scheme.Hom.comp_apply]
  obtain ⟨-, c, hc, -⟩ := (core_arithmetic_eq_lem_13762.core_arithmetic_eq_lem_21906 F K P.C).2 C p hp
  have one : ∀ y : C.CoreArithmeticNs62, p y.polynomial_rings_prop_lem_22 = P.x.polynomial_rings_prop_lem_22 → y = c P.x := fun y hy =>
    polynomial_rings_eq_of_mvpoly_poly_lem_744 (show y.polynomial_rings_prop_lem_22 ∈ ({(c P.x).polynomial_rings_prop_lem_22} : Set C.X) from hc P.x ▸ hy)
  have ex : x = SchemesCurvesNs240.schemesCurvesDef_132 hj σ.x := (one x hx).trans (one _ (by
    rw [← jp', SchemesCurvesNs240.schemes_curves_eq_lem_2812 hj, σ.point])).symm
  have xj : x.1 ≫ j ≫ i = spec (algebraMap E K) ≫ σ.x.1 ≫ i := by
    rw [← Category.assoc, ← Category.assoc, ex]
    congr 1
    exact hj.lift_fst _ _ _
  refine ⟨_, j ≫ i, hj.paste_horiz hi, ?_, E, inferInstance, inferInstance, algebraMap E K, a, b, ?_, ?_, hw⟩
  · ext z
    rw [Set.mem_preimage, Scheme.Hom.comp_apply, ← Set.mem_preimage, IsConvexMeasureExistsPred82, Set.mem_preimage, jp', Set.mem_preimage]
  · exact xj ▸ convex_measure_prop_lem_12 _ ha
  · exact xj ▸ convex_measure_prop_lem_12 _ hb

end Arithmetic2.CoreArithmeticNs50.SchemesCurvesNs522
