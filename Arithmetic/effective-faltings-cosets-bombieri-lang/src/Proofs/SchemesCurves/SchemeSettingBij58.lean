module
public import Proofs.SchemesCurves.SchemeSettingMvpolyPolySubmodule

@[expose] public section

namespace Arithmetic2.V.SchemeSetting

open AlgebraicGeometry CategoryTheory MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma bij_prop_lem_58 :
    Function.Bijective (algebraMap ℚ (mvpolyPolySubmoduleDef_20 0)) := by
  refine ⟨fun a b h => C_injective (Fin 2) ℚ (by simpa using congrArg Subtype.val h), ?_⟩
  rintro ⟨p, hp⟩
  obtain ⟨c, rfl⟩ : ∃ c, p = C c :=
    ⟨_, totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous _).2 hp)⟩
  exact ⟨c, rfl⟩

theorem mvpoly_poly_eq_lem_2378 : IsSchemesCurvesEqPred22 := by
  have : Algebra.FiniteType (mvpolyPolySubmoduleDef_20 0) (MvPolynomial (Fin 2) ℚ) :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℚ _ _
  have : IsIso (CommRingCat.ofHom (algebraMap ℚ (mvpolyPolySubmoduleDef_20 0))) :=
    (ConcreteCategory.isIso_iff_bijective _).2 bij_prop_lem_58
  unfold IsSchemesCurvesEqPred22 schemesCurvesDef_668
  infer_instance

end Arithmetic2.V.SchemeSetting
