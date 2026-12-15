module
public import Proofs.ArtinGalois.AbelianHeightsNs378DerivStruct10
public import Proofs.SchemesCurves.PolynomialRingsLocalNsDifferentSchemesCurvesEq

@[expose] public section

namespace Corollaries.AbelianHeightsNs378

open IntermediateField

theorem artin_galois_eq_lem_8384 : SurjStruct8 := by
  intro k K _ _ _ _ t ht _
  obtain ⟨δ, -, hD⟩ := Corollaries.Curves.ArtinGaloisNs2776.PolynomialRingsLocalNs.schemes_curves_eq_lem_130 k K t ht
  intro ω
  have hω : ω ∈ Submodule.span K (Set.range (KaehlerDifferential.D k K)) := by
    rw [KaehlerDifferential.span_range_derivation]
    exact Submodule.mem_top
  have hle : Submodule.span K (Set.range (KaehlerDifferential.D k K)) ≤
      K ∙ KaehlerDifferential.D k K t := by
    rw [Submodule.span_le]
    rintro _ ⟨u, rfl⟩
    rw [hD u]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  exact Submodule.mem_span_singleton.mp (hle hω)

end Corollaries.AbelianHeightsNs378
