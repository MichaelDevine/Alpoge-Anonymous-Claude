import Proofs.SchemesCurves.SchemesCurvesNs342SumProd

noncomputable section
namespace Arithmetic2.Parshin.SchemeSetting.SchemesCurvesNs342
open CategoryTheory AlgebraicGeometry SmoothCurve Limits
open scoped TensorProduct

theorem schemes_curves_prop_of_ideal_scheme_lem_152 {A : Type} [CommRing A] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of A)) [LocallyOfFiniteType f]
    (h : ∀ (k : Type) [Field k] [IsAlgClosed k] (o : Spec (.of k) ⟶ Spec (.of A)) (y : ↥(Limits.pullback f o)),
      ((Limits.pullback.snd f o).stalkMap y).hom.FormallySmooth ∨ IsNode (Limits.pullback.snd f o) y 0)
    {B : Type} [CommRing B] [Algebra A B] (a : Spec (.of B) ⟶ 𝒳) [IsOpenImmersion a]
    (ha : a ≫ f = spec (algebraMap A B)) (k : Type) [Field k] [IsAlgClosed k] [Algebra A k] (q : Ideal (k ⊗[A] B))
    (hq : q.IsPrime) : WittSubspaceNs8 k q := by
  obtain ⟨j, _, hj, -⟩ := abs_exists_lem_108 (IsPullback.of_hasPullback f (spec (algebraMap A k))) a ha
  exact combinatoricsGraphDef _ j hj ⟨q, hq⟩ (h k _ _)

theorem wittSubspaceDef_18 {A : Type} [CommRing A] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of A)) [IsProper f]
    (h : ∀ (k : Type) [Field k] [IsAlgClosed k] (o : Spec (.of k) ⟶ Spec (.of A)) (y : ↥(Limits.pullback f o)),
      ((Limits.pullback.snd f o).stalkMap y).hom.FormallySmooth ∨ IsNode (Limits.pullback.snd f o) y 0) :
    GeometricallyReduced f := by
  refine schemes_curves_prop_of_scheme_lem_92 f fun B _ _ a _ ha K _ _ => ?_
  have := mvpoly_poly_exists_of_prime_lem_2 (schemes_curves_prop_of_ideal_scheme_lem_152 f h a ha (AlgebraicClosure K))
  have := isReduced_of_injective _
    (Algebra.TensorProduct.cancelBaseChange A K (AlgebraicClosure K) (AlgebraicClosure K) B).injective
  exact isReduced_of_injective (Algebra.TensorProduct.includeRight (R := K) (A := AlgebraicClosure K))
    (Algebra.TensorProduct.includeRight_injective (algebraMap K (AlgebraicClosure K)).injective)

end Arithmetic2.Parshin.SchemeSetting.SchemesCurvesNs342
