module
public import Proofs.NumberField.NumberFieldValuationDerivation2
import Proofs.Scheme.SchemeSheafNumberField2

@[expose] public section

namespace aux_sym_5167.AuxNs416
open AlgebraicGeometry CategoryTheory aux_sym_5167.V.aux_sym_956

namespace AuxNs1423

private theorem of_scheme_lem_14 {X : Scheme.{0}} {U : X.Opens}
    (hU : IsAffineOpen U) (p : PrimeSpectrum Γ(X, U)) {s : Γ(X, U)} (hs : s ∉ p.asIdeal) :
    IsUnit (X.presheaf.germ U (hU.fromSpec p) (aux_mem_lem_2780 hU p) s) := by
  have hx : hU.fromSpec p ∈ U := aux_mem_lem_2780 hU p
  let _ : Algebra Γ(X, U) (X.presheaf.stalk (hU.fromSpec p)) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨hU.fromSpec p, hx⟩
  have : IsLocalization p.asIdeal.primeCompl (X.presheaf.stalk (hU.fromSpec p)) :=
    hU.isLocalization_stalk' p hx
  exact IsLocalization.map_units (X.presheaf.stalk (hU.fromSpec p))
    (⟨s, hs⟩ : p.asIdeal.primeCompl)

end AuxNs1423

open AuxNs1423 in
theorem aux_lem_1298 : AuxNs1423 := by
  intro k _ V U x f hx hf
  have hU := U.2
  have : Nonempty U.1 := ⟨⟨x, hx⟩⟩
  obtain ⟨p, rfl⟩ : x ∈ Set.range hU.fromSpec := by rw [hU.range_fromSpec]; exact hx
  obtain ⟨s, hs, a, ha⟩ := (aux_iff_lem_1551 hU p f).1 hf
  have hreg : ∀ c : Γ(V.X, U.1), ∀ y ∈ U.1, AuxNs1037 y (V.X.germToFunctionField U.1 c) :=
    fun c ↦ (aux_sym_9764 hU _).1 ⟨c, rfl⟩
  refine ⟨V.X.germToFunctionField U.1 a, V.X.germToFunctionField U.1 s,
    fun y hy ↦ ⟨hreg a y hy, hreg s y hy⟩, ?_, ha.symm⟩
  rw [← Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) (aux_mem_lem_2780 hU p) s,
    AuxNs4790.alg_hom_iff_lem_8]
  exact of_scheme_lem_14 hU p hs

end aux_sym_5167.AuxNs416
