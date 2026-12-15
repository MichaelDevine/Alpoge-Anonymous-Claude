import Proofs.SchemesCurves.SchemesCurvesNs232IdealIdealIdeal8

namespace AbelianSetting.SchemesCurvesNs232

open CategoryTheory AlgebraicGeometry MonObj MvPolynomial Corollaries.LogCotangent Limits

noncomputable section

namespace SchemesCurvesNs192

variable {K : Ground} {r : ℕ} {κ : Type} {ρ : κ → MvPolynomial (Fin (r + 1)) K} {G : SchemesCurvesNs232 K}
  {T : PolynomialRingsNs1094 ρ}
  {ψ : ∀ (R : Type) [CommRing R] [Algebra K R], T.ArtinGaloisNs1088 R ≃+ Additive (Over.mk (specMap (algebraMap K R)) ⟶ G.X)}
  {o : Fin (r + 1)} (ho : T.IsChart o) (hψ : PolynomialRingsNs1922 T ψ)

include hψ in
theorem schemes_curves_le_lem_22 : Mono (matrixLinearDef_1256 ψ ho) :=
  ⟨fun {Z} g₁ g₂ h => Z.affineCover.hom_ext g₁ g₂ fun _ =>
    schemes_curves_eq_lem_1904 ho hψ _ _ ((Category.assoc _ _ _).trans
      ((congrArg (Z.affineCover.f _ ≫ ·) h).trans (Category.assoc _ _ _).symm))⟩

theorem schemes_curves_exists_lem_170 : ⊤ ≤ matrixLinearDef_1256 ψ ho ⁻¹ᵁ IsSchemesCurvesIffPred34 hψ o :=
  (schemes_curves_iff_lem_248 hψ (schemesCurvesDef_90 ho) o).2 ⟨_, schemes_curves_eq_lem_1224 ho⟩

theorem convex_measure_prop_lem_20 {A : CommRingCat} (f : Spec A ⟶ G.X.left) (hf : ⊤ ≤ f ⁻¹ᵁ IsSchemesCurvesIffPred34 hψ o) :
    ∃ g : Spec A ⟶ Spec (.of (mvpolyPolyDef_1234 ρ o)), g ≫ matrixLinearDef_1256 ψ ho = f := by
  letI := schemesCurvesDef_536 f
  have hP := schemes_curves_prop_lem_790 (ψ := ψ) f (schemes_curves_prop_lem_136 f)
  obtain ⟨y, hy⟩ := (schemes_curves_iff_lem_248 hψ (wittCoeffDef_12 (ψ := ψ) f (schemes_curves_prop_lem_136 f)) o).1 (by rw [hP]; exact hf)
  exact ⟨_, (schemes_curves_eq_lem_1166 ho hψ hy).symm.trans hP⟩

theorem schemes_curves_le_of_scheme_lem_46 {Y : Scheme} (f : Y ⟶ (IsSchemesCurvesIffPred34 hψ o).toScheme) :
    ⊤ ≤ (f ≫ (IsSchemesCurvesIffPred34 hψ o).ι) ⁻¹ᵁ IsSchemesCurvesIffPred34 hψ o := by
  rw [Scheme.Hom.comp_preimage, Scheme.Opens.ι_preimage_self]
  exact le_rfl

def artin_galois_eq_lem_1790 {A : CommRingCat} (f : Spec A ⟶ (IsSchemesCurvesIffPred34 hψ o).toScheme) : Spec A ⟶ Spec (.of (mvpolyPolyDef_1234 ρ o)) :=
  (convex_measure_prop_lem_20 ho hψ (f ≫ (IsSchemesCurvesIffPred34 hψ o).ι) (schemes_curves_le_of_scheme_lem_46 hψ f)).choose

theorem schemes_curves_eq_of_scheme_lem_768 {A : CommRingCat} (f : Spec A ⟶ (IsSchemesCurvesIffPred34 hψ o).toScheme) :
    artin_galois_eq_lem_1790 ho hψ f ≫ matrixLinearDef_1256 ψ ho = f ≫ (IsSchemesCurvesIffPred34 hψ o).ι :=
  (convex_measure_prop_lem_20 ho hψ (f ≫ (IsSchemesCurvesIffPred34 hψ o).ι) (schemes_curves_le_of_scheme_lem_46 hψ f)).choose_spec

def schemeDef_58 : (IsSchemesCurvesIffPred34 hψ o).toScheme ⟶ Spec (.of (mvpolyPolyDef_1234 ρ o)) :=
  (IsSchemesCurvesIffPred34 hψ o).toScheme.affineCover.glueMorphisms 
    (fun i => artin_galois_eq_lem_1790 ho hψ ((IsSchemesCurvesIffPred34 hψ o).toScheme.affineCover.f i)) fun i k => by
    haveI := schemes_curves_le_lem_22 ho hψ
    refine (cancel_mono (matrixLinearDef_1256 ψ ho)).1 ((Category.assoc _ _ _).trans ?_)
    refine ((congrArg (pullback.fst _ _ ≫ ·) (schemes_curves_eq_of_scheme_lem_768 ho hψ _)).trans ?_).trans (Category.assoc _ _ _).symm
    refine (pullback.condition_assoc _).trans ?_
    exact (congrArg (pullback.snd _ _ ≫ ·) (schemes_curves_eq_of_scheme_lem_768 ho hψ _)).symm

theorem scheme_subset_lem : schemeDef_58 ho hψ ≫ matrixLinearDef_1256 ψ ho = (IsSchemesCurvesIffPred34 hψ o).ι :=
  Scheme.Cover.hom_ext (IsSchemesCurvesIffPred34 hψ o).toScheme.affineCover _ _ fun i =>
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ matrixLinearDef_1256 ψ ho) (Scheme.Cover.ι_glueMorphisms _ _ _ i)).trans
      (schemes_curves_eq_of_scheme_lem_768 ho hψ _))

theorem scheme_mem_lem_4 : Set.range (matrixLinearDef_1256 ψ ho) ⊆ Set.range (IsSchemesCurvesIffPred34 hψ o).ι := by
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨b, rfl⟩
  exact schemes_curves_exists_lem_170 ho hψ (show b ∈ ⊤ from trivial)

include ho in
theorem schemes_curves_eq_lem_162 : IsAffineOpen (IsSchemesCurvesIffPred34 hψ o) := by
  haveI := schemes_curves_le_lem_22 ho hψ
  let u := IsOpenImmersion.lift (IsSchemesCurvesIffPred34 hψ o).ι (matrixLinearDef_1256 ψ ho) (scheme_mem_lem_4 ho hψ)
  have hu : u ≫ (IsSchemesCurvesIffPred34 hψ o).ι = matrixLinearDef_1256 ψ ho := IsOpenImmersion.lift_fac _ _ _
  have h₁ : schemeDef_58 ho hψ ≫ u = 𝟙 _ := by
    rw [← cancel_mono (IsSchemesCurvesIffPred34 hψ o).ι, Category.assoc, hu, scheme_subset_lem, Category.id_comp]
  have h₂ : u ≫ schemeDef_58 ho hψ = 𝟙 _ := by
    rw [← cancel_mono (matrixLinearDef_1256 ψ ho), Category.assoc, scheme_subset_lem, hu, Category.id_comp]
  haveI : IsIso (schemeDef_58 ho hψ) := ⟨⟨u, h₁, h₂⟩⟩
  exact IsAffine.of_isIso (schemeDef_58 ho hψ)

end SchemesCurvesNs192

end

end AbelianSetting.SchemesCurvesNs232
