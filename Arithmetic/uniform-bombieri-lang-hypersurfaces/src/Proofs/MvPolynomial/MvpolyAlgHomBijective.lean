module
public import Proofs.Scheme.SchemeKaehlerMvpoly

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956

open AlgebraicGeometry CategoryTheory MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma alg_hom_bijective_lem_3 :
    Function.Bijective (algebraMap ℚ (aux_sym_8591 0)) := by
  refine ⟨fun a b h => C_injective (Fin 2) ℚ (by simpa using congrArg Subtype.val h), ?_⟩
  rintro ⟨p, hp⟩
  obtain ⟨c, rfl⟩ : ∃ c, p = C c :=
    ⟨_, totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous _).2 hp)⟩
  exact ⟨c, rfl⟩

theorem aux_lem_29884 : auxDef_745 := by
  have : Algebra.FiniteType (aux_sym_8591 0) (MvPolynomial (Fin 2) ℚ) :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℚ _ _
  have : IsIso (CommRingCat.ofHom (algebraMap ℚ (aux_sym_8591 0))) :=
    (ConcreteCategory.isIso_iff_bijective _).2 alg_hom_bijective_lem_3
  unfold auxDef_745 schemeAlgHomDef_15
  infer_instance

end aux_sym_5167.V.aux_sym_956
