module
public import Proofs.NumberField.NumberFieldValuationDerivation2
public import Proofs.Scheme.SchemeSheafNumberField2

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416
open AlgebraicGeometry CategoryTheory aux_sym_5167.V.aux_sym_956 AuxNs4790

namespace AuxNs4914

private def aux_sym_391 {k : Type} [Field k] (V : AuxNs4790 k) (U : V.X.affineOpens) :
    k →+* Γ(V.X, U.1) :=
  ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ V.toBase.appLE ⊤ U.1 le_top).hom

private theorem aux_lem_1850 {k : Type} [Field k] (V : AuxNs4790 k) (U : V.X.affineOpens) :
    (aux_sym_391 V U).FiniteType := by
  have h : (V.toBase.appLE ⊤ U.1 le_top).hom.FiniteType :=
    HasRingHomProperty.appLE @LocallyOfFiniteType V.toBase inferInstance
      ⟨⊤, isAffineOpen_top _⟩ U le_top
  exact h.comp (RingHom.FiniteType.of_surjective _
    (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.symm.surjective)

private theorem alg_hom_eq_lem_224 {k : Type} [Field k] (V : AuxNs4790 k)
    (U : V.X.affineOpens) [Nonempty U.1] :
    (V.X.germToFunctionField U.1).hom.comp (aux_sym_391 V U) = algebraMap k V.K := by
  rw [V.algebraMap_eq, aux_sym_391, ← CommRingCat.hom_comp]
  congr 1
  simp only [Scheme.Hom.appLE, Category.assoc, Scheme.germToFunctionField,
    TopCat.Presheaf.germ_res]
  rfl

end AuxNs4914

open AuxNs4914 in
theorem aux_lem_5717 : AuxNs4914 := by
  intro k _ V U ⟨x, hx⟩
  have : Nonempty U.1 := ⟨⟨x, hx⟩⟩
  let _ : Algebra k Γ(V.X, U.1) := (aux_sym_391 V U).toAlgebra
  have hft : Algebra.FiniteType k Γ(V.X, U.1) := aux_lem_1850 V U
  obtain ⟨s, F, hF⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 hft
  let φ : Γ(V.X, U.1) →ₐ[k] V.K :=
    { (V.X.germToFunctionField U.1).hom with
      commutes' := fun c => congrArg (· c) (alg_hom_eq_lem_224 V U) }
  refine ⟨s, fun i => φ (F (MvPolynomial.X i)), fun f => ?_⟩
  rw [← aux_sym_9764 U.2, Algebra.adjoin_range_eq_range_aeval]
  have hFa : F = MvPolynomial.aeval fun i => F (MvPolynomial.X i) :=
    MvPolynomial.algHom_ext fun i => by simp
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨p, rfl⟩ := hF a
    refine ⟨p, ?_⟩
    change MvPolynomial.aeval (fun i => φ (F (MvPolynomial.X i))) p = φ (F p)
    rw [← MvPolynomial.comp_aeval_apply, ← hFa]
  · rintro ⟨p, rfl⟩
    refine ⟨F p, ?_⟩
    change φ (F p) = MvPolynomial.aeval (fun i => φ (F (MvPolynomial.X i))) p
    rw [← MvPolynomial.comp_aeval_apply, ← hFa]

end aux_sym_5167.AuxNs416
