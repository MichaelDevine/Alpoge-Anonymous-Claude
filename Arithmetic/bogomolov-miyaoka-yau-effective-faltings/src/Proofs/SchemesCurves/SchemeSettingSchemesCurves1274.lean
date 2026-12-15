module
public import Proofs.ArtinGalois.SchemeSettingAttributeArtinGaloisEq

@[expose] public section

namespace Arithmetic2.V.SchemeSetting

open AlgebraicGeometry NumberField

attribute [-instance] SchemesCurvesNs610.witt_eq_lem_2

private lemma schemes_curves_prop_lem_1274 :
    mvpolyPolyDef_560.IsHomogeneous 3 :=
  ((MvPolynomial.isHomogeneous_X (𝓞 ℚ) (0 : Fin 2)).mul
    (MvPolynomial.isHomogeneous_X (𝓞 ℚ) (1 : Fin 2))).mul
    ((MvPolynomial.isHomogeneous_X (𝓞 ℚ) (1 : Fin 2)).sub
      (MvPolynomial.isHomogeneous_X (𝓞 ℚ) (0 : Fin 2)))

private lemma ideal_mem_of_supp_lem {X : Scheme} (D : X.IdealSheafData) {x : X}
    (hxD : x ∈ D.support) {U : X.affineOpens} (hxU : x ∈ U.1) {f : Γ(X, U.1)}
    (hf : f ∈ D.ideal U) :
    X.presheaf.germ U.1 x hxU f ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← Scheme.mem_basicOpen X f x hxU]
  exact (Scheme.mem_zeroLocus_iff X _ x).1 ((D.mem_support_iff_of_mem hxU).1 hxD) f hf

theorem schemes_curves_eq_lem_4036 : IsArtinGaloisEqPred1000 := by
  intro h_zmod_eq_hyp_14
  refine ⟨⟨3, schemes_curves_prop_lem_1274⟩, ?_⟩
  intro x hx b hb
  obtain ⟨h, h_mem_hyp_2074, zmodDef_48⟩ := h_zmod_eq_hyp_14 b
  have hmem : h ∈ idealSchemeDef_44.ideal (schemesCurvesDef_322 b) :=
    h_mem_hyp_2074 ▸ Ideal.subset_span rfl
  exact ⟨_, ideal_mem_of_supp_lem idealSchemeDef_44 hx hb hmem, zmodDef_48 x hb⟩

end Arithmetic2.V.SchemeSetting
