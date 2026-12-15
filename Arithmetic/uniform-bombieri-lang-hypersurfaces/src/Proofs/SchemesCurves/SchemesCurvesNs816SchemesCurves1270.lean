module
public import Proofs.SchemesCurves.CompleteVarietiesLogStruct14
public import Proofs.SchemesCurves.CompleteVarietiesSchemeLocalRing

@[expose] public section

noncomputable section
open AlgebraicGeometry CategoryTheory IsLocalRing Arithmetic2.V.SchemeSetting

namespace Arithmetic2.CompleteVarieties.SchemesCurvesNs816

variable {X : Scheme.{0}} [IsIntegral X]

private theorem schemes_curves_prop_lem_1270 {U : X.Opens} [Nonempty U] (b : Γ(X, U))
    {x : X} (hx : x ∈ U) : PolynomialRingsNs314 x (X.germToFunctionField U b) :=
  ⟨X.presheaf.germ U x hx b, Scheme.algebraMap_germ_eq_germToFunctionField X hx b⟩

private def primeDef_112 {U : X.Opens} [Nonempty U] (O : ValuationSubring X.functionField)
    (hO : ∀ b : Γ(X, U), X.germToFunctionField U b ∈ O) : PrimeSpectrum Γ(X, U) :=
  ⟨(maximalIdeal O).comap ((X.germToFunctionField U).hom.codRestrict O.toSubring hO),
    Ideal.comap_isPrime _ _⟩

private theorem ideal_val_iff_lem_20 {U : X.Opens} [Nonempty U]
    (O : ValuationSubring X.functionField) (hO : ∀ b : Γ(X, U), X.germToFunctionField U b ∈ O)
    (b : Γ(X, U)) :
    b ∈ (primeDef_112 O hO).asIdeal ↔ O.valuation (X.germToFunctionField U b) < 1 :=
  O.valuation_lt_one_iff ⟨_, hO b⟩

private theorem schemes_curves_prop_lem_500 {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U]
    (O : ValuationSubring X.functionField) (hO : ∀ b : Γ(X, U), X.germToFunctionField U b ∈ O)
    (hy : hU.fromSpec (primeDef_112 O hO) ∈ U) :
    Dominates O
      (algebraMap (X.presheaf.stalk (hU.fromSpec (primeDef_112 O hO))) X.functionField) := by
  set p := primeDef_112 O hO
  set x : U := ⟨hU.fromSpec p, hy⟩
  change Dominates O (algebraMap (X.presheaf.stalk (x : X)) X.functionField)
  let : Algebra Γ(X, U) (X.presheaf.stalk (x : X)) := (X.presheaf.germ U x x.2).hom.toAlgebra
  have : IsLocalization.AtPrime (X.presheaf.stalk (x : X)) p.asIdeal :=
    hU.isLocalization_stalk' p hy
  have mvpoly_poly_coeff_eq_lem_106 : ∀ b : Γ(X, U), algebraMap (X.presheaf.stalk (x : X)) X.functionField
      (algebraMap Γ(X, U) _ b) = X.germToFunctionField U b :=
    fun b => Scheme.algebraMap_germ_eq_germToFunctionField X hy b
  have zmodDef_48 : ∀ (r : Γ(X, U)) (s : p.asIdeal.primeCompl),
      O.valuation (algebraMap (X.presheaf.stalk (x : X)) X.functionField
        (IsLocalization.mk' _ r s)) = O.valuation (X.germToFunctionField U r) := by
    intro r s
    have hs : O.valuation (X.germToFunctionField U s) = 1 := by
      rcases O.valuation_lt_one_or_eq_one ⟨_, hO s⟩ with h | h
      · exact absurd ((ideal_val_iff_lem_20 O hO s).mpr h) s.2
      · exact h
    have hspec := congrArg (fun a => O.valuation
      (algebraMap (X.presheaf.stalk (x : X)) X.functionField a))
      (IsLocalization.mk'_spec (X.presheaf.stalk (x : X)) r s)
    simp only [map_mul, mvpoly_poly_coeff_eq_lem_106] at hspec
    rw [hs, mul_one] at hspec
    exact hspec
  refine ⟨fun a => ?_, fun a ha => ?_⟩
  · obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.asIdeal.primeCompl a
    rw [← O.valuation_le_one_iff, zmodDef_48]
    exact O.valuation_le_one ⟨_, hO r⟩
  · obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.asIdeal.primeCompl a
    rw [zmodDef_48]
    rw [IsLocalization.AtPrime.mk'_mem_maximal_iff (S := X.presheaf.stalk (x : X))
      (I := p.asIdeal)] at ha
    exact (ideal_val_iff_lem_20 O hO r).mp ha

end Arithmetic2.CompleteVarieties.SchemesCurvesNs816

namespace Arithmetic2.CompleteVarieties

theorem schemes_curves_eq_lem_2388 : SchemesCurvesNs816 := by
  intro k _ V U O ⟨x₀, hx₀⟩ hO
  have : Nonempty U.1 := ⟨⟨x₀, hx₀⟩⟩
  have h_eq_hyp_4800 : ∀ b : Γ(V.X, U.1), V.X.germToFunctionField U.1 b ∈ O := fun b =>
    hO _ fun x hx => SchemesCurvesNs816.schemes_curves_prop_lem_1270 b hx
  have hU : IsAffineOpen U.1 := U.2
  have hy : hU.fromSpec (SchemesCurvesNs816.primeDef_112 O h_eq_hyp_4800) ∈ U.1 := by
    rw [← SetLike.mem_coe, ← hU.range_fromSpec]
    exact ⟨_, rfl⟩
  exact ⟨_, hy, SchemesCurvesNs816.schemes_curves_prop_lem_500 hU O h_eq_hyp_4800 hy⟩

end Arithmetic2.CompleteVarieties
