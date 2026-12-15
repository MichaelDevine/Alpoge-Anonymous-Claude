module
public import Proofs.SchemesCurves.CompleteVarietiesSchemesCurves680
import Proofs.SchemesCurves.CompleteVarietiesSchemeLocalRing

@[expose] public section

namespace Arithmetic2.CompleteVarieties
open AlgebraicGeometry CategoryTheory Arithmetic2.V.SchemeSetting

namespace SchemesCurvesNs190

private theorem schemes_curves_prop_of_ideal_prime_lem {X : Scheme.{0}} {U : X.Opens}
    (hU : IsAffineOpen U) (p : PrimeSpectrum Γ(X, U)) {s : Γ(X, U)} (hs : s ∉ p.asIdeal) :
    IsUnit (X.presheaf.germ U (hU.fromSpec p) (ideal_prime_iff_lem_22 hU p) s) := by
  have hx : hU.fromSpec p ∈ U := ideal_prime_iff_lem_22 hU p
  let _ : Algebra Γ(X, U) (X.presheaf.stalk (hU.fromSpec p)) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨hU.fromSpec p, hx⟩
  have : IsLocalization p.asIdeal.primeCompl (X.presheaf.stalk (hU.fromSpec p)) :=
    hU.isLocalization_stalk' p hx
  exact IsLocalization.map_units (X.presheaf.stalk (hU.fromSpec p))
    (⟨s, hs⟩ : p.asIdeal.primeCompl)

end SchemesCurvesNs190

open SchemesCurvesNs190 in
theorem schemes_curves_eq_lem_132 : SchemesCurvesNs190 := by
  intro k _ V U x f hx hf
  have hU := U.2
  have : Nonempty U.1 := ⟨⟨x, hx⟩⟩
  obtain ⟨p, rfl⟩ : x ∈ Set.range hU.fromSpec := by rw [hU.range_fromSpec]; exact hx
  obtain ⟨s, hs, a, ha⟩ := (ideal_iff_of_prime_lem_6 hU p f).1 hf
  have hreg : ∀ c : Γ(V.X, U.1), ∀ y ∈ U.1, PolynomialRingsNs314 y (V.X.germToFunctionField U.1 c) :=
    fun c ↦ (schemes_curves_iff_lem_226 hU _).1 ⟨c, rfl⟩
  refine ⟨V.X.germToFunctionField U.1 a, V.X.germToFunctionField U.1 s,
    fun y hy ↦ ⟨hreg a y hy, hreg s y hy⟩, ?_, ha.symm⟩
  rw [← Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) (ideal_prime_iff_lem_22 hU p) s,
    SchemesCurvesPointsNs.schemes_curves_iff_lem_42]
  exact schemes_curves_prop_of_ideal_prime_lem hU p hs

end Arithmetic2.CompleteVarieties
