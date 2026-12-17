import Proofs.Scheme.SchemeMvpolyIdeal6

noncomputable section
namespace aux_sym_5167.AuxNs6225.aux_sym_956.AuxNs2461
open CategoryTheory AlgebraicGeometry AuxNs2369 Limits
open scoped TensorProduct

theorem aux_sym_3035 {A : Type} [CommRing A] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of A)) [LocallyOfFiniteType f]
    (h : ∀ (k : Type) [Field k] [IsAlgClosed k] (o : Spec (.of k) ⟶ Spec (.of A)) (y : ↥(Limits.pullback f o)),
      ((Limits.pullback.snd f o).stalkMap y).hom.FormallySmooth ∨ schemeMvpolyIdealDef (Limits.pullback.snd f o) y 0)
    {B : Type} [CommRing B] [Algebra A B] (a : Spec (.of B) ⟶ 𝒳) [IsOpenImmersion a]
    (ha : a ≫ f = spec (algebraMap A B)) (k : Type) [Field k] [IsAlgClosed k] [Algebra A k] (q : Ideal (k ⊗[A] B))
    (hq : q.IsPrime) : AuxNs38 k q := by
  obtain ⟨j, _, hj, -⟩ := aux_sym_2433 (IsPullback.of_hasPullback f (spec (algebraMap A k))) a ha
  exact aux_sym_16 _ j hj ⟨q, hq⟩ (h k _ _)

theorem aux_decl_201 {A : Type} [CommRing A] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of A)) [IsProper f]
    (h : ∀ (k : Type) [Field k] [IsAlgClosed k] (o : Spec (.of k) ⟶ Spec (.of A)) (y : ↥(Limits.pullback f o)),
      ((Limits.pullback.snd f o).stalkMap y).hom.FormallySmooth ∨ schemeMvpolyIdealDef (Limits.pullback.snd f o) y 0) :
    GeometricallyReduced f := by
  refine of_scheme_alg_hom_lem f fun B _ _ a _ ha K _ _ => ?_
  have := of_ideal_lem_104 (aux_sym_3035 f h a ha (AlgebraicClosure K))
  have := isReduced_of_injective _
    (Algebra.TensorProduct.cancelBaseChange A K (AlgebraicClosure K) (AlgebraicClosure K) B).injective
  exact isReduced_of_injective (Algebra.TensorProduct.includeRight (R := K) (A := AlgebraicClosure K))
    (Algebra.TensorProduct.includeRight_injective (algebraMap K (AlgebraicClosure K)).injective)

end aux_sym_5167.AuxNs6225.aux_sym_956.AuxNs2461
