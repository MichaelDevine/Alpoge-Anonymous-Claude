import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart21
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeLe
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart7
import Reductions.SchemesCurves.IsOpenMapSchemesCurvesMem
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936CombinatoricsIdealIdeal14
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme92
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesTransportPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart27
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

private theorem irred_subset_lem {α : Type*}
    [TopologicalSpace α] (s : Set α) :
    s ∈ irreducibleComponents α ↔
      IsIrreducible s ∧ ∀ t : Set α, IsIrreducible t → s ⊆ t → t ⊆ s :=
  ⟨fun h => ⟨h.1, fun _ ht hst => h.2 ht hst⟩, fun h => ⟨h.1, fun t ht hst => h.2 t ht hst⟩⟩

private theorem irred_iff_of_closed_lem {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {f : α → β} (hf : Topology.IsClosedEmbedding f) {S : Set β}
    (hr : Set.range f = S) (C : Set β) :
    (IsIrreducible C ∧ C ⊆ S ∧ ∀ C' : Set β, IsIrreducible C' → C ⊆ C' → C' ⊆ S → C' = C)
      ↔ ∃ D ∈ irreducibleComponents α, f '' D = C := by
  constructor
  · rintro ⟨hirr, hsub, hmax⟩
    have h_mem_hyp_258 : C ⊆ Set.range f := by rw [hr]; exact hsub
    have h_step_hyp_6472 : f '' (f ⁻¹' C) = C := Set.image_preimage_eq_of_subset h_mem_hyp_258
    refine ⟨f ⁻¹' C, (irred_subset_lem _).mpr ⟨?_, ?_⟩, h_step_hyp_6472⟩
    · exact irred_prop_lem_18 hf.toIsEmbedding hirr h_mem_hyp_258
    · intro t ht h_step_hyp_24056 x hx
      have h_irred_hyp_36 : IsIrreducible (f '' t) := ht.image f hf.continuous.continuousOn
      have h_le_hyp_604 : C ⊆ f '' t := by
        rw [← h_step_hyp_6472]
        exact Set.image_mono h_step_hyp_24056
      have htS : f '' t ⊆ S := by
        rw [← hr]
        exact Set.image_subset_range _ _
      have heq : f '' t = C := hmax _ h_irred_hyp_36 h_le_hyp_604 htS
      have hmem : f x ∈ C := by
        rw [← heq]
        exact ⟨x, hx, rfl⟩
      exact hmem
  · rintro ⟨D, hD, rfl⟩
    obtain ⟨h_irred_hyp_2, h_eq_hyp_6300⟩ := (irred_subset_lem _).mp hD
    refine ⟨h_irred_hyp_2.image f hf.continuous.continuousOn, ?_, ?_⟩
    · rw [← hr]
      exact Set.image_subset_range _ _
    · intro C' hC' h_step_hyp_7400 hS'
      have h_subset_hyp_78 : C' ⊆ Set.range f := by rw [hr]; exact hS'
      have h_irred_hyp_82 : IsIrreducible (f ⁻¹' C') :=
        irred_prop_lem_18 hf.toIsEmbedding hC' h_subset_hyp_78
      have h_eq_hyp_594 : D ⊆ f ⁻¹' C' := fun x hx => h_step_hyp_7400 ⟨x, hx, rfl⟩
      have h1 : f ⁻¹' C' ⊆ D := h_eq_hyp_6300 _ h_irred_hyp_82 h_eq_hyp_594
      have h2 : f '' (f ⁻¹' C') = C' := Set.image_preimage_eq_of_subset h_subset_hyp_78
      apply Set.Subset.antisymm
      · rw [← h2]
        exact Set.image_mono h1
      · exact h_step_hyp_7400

theorem schemes_curves_iff_of_ideal_scheme_lem_2 {Y : Scheme.{u}}
    (L : List Y.IdealSheafData) (J : Finset (Fin L.length)) (C : Set ↥Y) :
    C ∈ mvpoly_poly_ideal_eq_lem_2 L J ↔
      ∃ D ∈ irreducibleComponents ↥(idealIdealDef_14 L J).subscheme,
        ⇑(idealIdealDef_14 L J).subschemeι '' D = C := by
  have h_eq_hyp_2418 : Topology.IsClosedEmbedding ⇑(idealIdealDef_14 L J).subschemeι :=
    Scheme.Hom.isClosedEmbedding (idealIdealDef_14 L J).subschemeι
  have hrange : Set.range ⇑(idealIdealDef_14 L J).subschemeι
      = (↑(idealIdealDef_14 L J).support : Set ↥Y) :=
    Scheme.IdealSheafData.range_subschemeι _
  exact irred_iff_of_closed_lem h_eq_hyp_2418 hrange C

theorem closed_prop_of_ideal_scheme_lem_8 {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (J : Finset (Fin L.length)) (C : Set ↥Y) (hC : C ∈ mvpoly_poly_ideal_eq_lem_2 L J) : IsClosed C := by
  obtain ⟨D, hD, rfl⟩ := (schemes_curves_iff_of_ideal_scheme_lem_2 L J C).mp hC
  exact (Scheme.Hom.isClosedEmbedding (idealIdealDef_14 L J).subschemeι).isClosedMap _
    (isClosed_of_mem_irreducibleComponents _ hD)

theorem schemes_curves_finite_lem_22 (T : SchemesCurvesNs932.{u}) (hT : T.CoreArithmeticModelNs)
    (J : Finset (Fin T.boundary.length)) : (mvpoly_poly_ideal_eq_lem_2 T.boundary J).Finite := by
  have := hT.schemes_curves_eq_lem_40
  have : TopologicalSpace.NoetherianSpace ↥(idealIdealDef_14 T.boundary J).subscheme := inferInstance
  have h : mvpoly_poly_ideal_eq_lem_2 T.boundary J =
      (fun D => ⇑(idealIdealDef_14 T.boundary J).subschemeι '' D) ''
        irreducibleComponents ↥(idealIdealDef_14 T.boundary J).subscheme := by
    ext C
    rw [schemes_curves_iff_of_ideal_scheme_lem_2]
    exact Iff.rfl
  rw [h]
  exact Set.Finite.image _ (TopologicalSpace.NoetherianSpace.finite_irreducibleComponents ..)

private theorem schemes_curves_mem_lem_92 (T : SchemesCurvesNs932.{u})
    (J : Finset (Fin T.boundary.length))
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth ((idealIdealDef_14 T.boundary J).subschemeι ≫ T.schemesCurvesDef_52)) :
    ∀ C₁ ∈ irreducibleComponents ↥(idealIdealDef_14 T.boundary J).subscheme,
      ∀ C₂ ∈ irreducibleComponents ↥(idealIdealDef_14 T.boundary J).subscheme,
        (C₁ ∩ C₂).Nonempty → C₁ = C₂ := by
  have := polynomial_rings_eq_of_mvpoly_poly_lem_560
  rintro C₁ h₁ C₂ h₂ ⟨x, hx₁, hx₂⟩
  exact schemes_curves_eq_of_scheme_lem_1096 _
    (fun z => schemes_curves_prop_of_scheme_lem_120 ((idealIdealDef_14 T.boundary J).subschemeι ≫ T.schemesCurvesDef_52) z)
    h₁ h₂ hx₁ hx₂

theorem disjoint_prop_lem_8 (T : SchemesCurvesNs932.{u})
    (J : Finset (Fin T.boundary.length))
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth ((idealIdealDef_14 T.boundary J).subschemeι ≫ T.schemesCurvesDef_52))
    (C C' : Set ↥T.scheme) (hC : C ∈ mvpoly_poly_ideal_eq_lem_2 T.boundary J)
    (hC' : C' ∈ mvpoly_poly_ideal_eq_lem_2 T.boundary J) (coeff_ne_zero_of_val_lem : C ≠ C') : Disjoint C C' := by
  obtain ⟨D, hD, rfl⟩ := (schemes_curves_iff_of_ideal_scheme_lem_2 _ _ _).mp hC
  obtain ⟨D', hD', rfl⟩ := (schemes_curves_iff_of_ideal_scheme_lem_2 _ _ _).mp hC'
  have hinj : Function.Injective ⇑(idealIdealDef_14 T.boundary J).subschemeι :=
    (Scheme.Hom.isClosedEmbedding (idealIdealDef_14 T.boundary J).subschemeι).injective
  rw [Set.disjoint_left]
  rintro x ⟨d, hd, rfl⟩ ⟨d', hd', he⟩
  have h_diff_on_diff_hyp_6 : d' = d := hinj he
  subst h_diff_on_diff_hyp_6
  have h_eq_hyp_594 : D = D' :=
    schemes_curves_mem_lem_92 T J polynomial_rings_eq_of_mvpoly_poly_lem_560 D hD D' hD' ⟨d', hd, hd'⟩
  exact coeff_ne_zero_of_val_lem (by rw [h_eq_hyp_594])

theorem schemes_curves_prop_lem_566 (T : SchemesCurvesNs932.{u}) (hT : T.CoreArithmeticModelNs)
    (J : Finset (Fin T.boundary.length))
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth ((idealIdealDef_14 T.boundary J).subschemeι ≫ T.schemesCurvesDef_52))
    (𝒞 : Set (Set ↥T.scheme)) (h𝒞 : 𝒞 ⊆ mvpoly_poly_ideal_eq_lem_2 T.boundary J) :
    IsOpen (⇑(idealIdealDef_14 T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞) := by
  have := hT.schemes_curves_eq_lem_40
  have : TopologicalSpace.NoetherianSpace ↥(idealIdealDef_14 T.boundary J).subscheme := inferInstance
  have hinj : Function.Injective ⇑(idealIdealDef_14 T.boundary J).subschemeι :=
    (Scheme.Hom.isClosedEmbedding (idealIdealDef_14 T.boundary J).subschemeι).injective
  have key : ⇑(idealIdealDef_14 T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞 =
      ⋃₀ {D : Set ↥(idealIdealDef_14 T.boundary J).subscheme |
        D ∈ irreducibleComponents ↥(idealIdealDef_14 T.boundary J).subscheme ∧
          ⇑(idealIdealDef_14 T.boundary J).subschemeι '' D ∈ 𝒞} := by
    apply Set.Subset.antisymm
    · rintro x hx
      obtain ⟨C, h_step_hyp_24974, hxC⟩ := hx
      obtain ⟨D, hD, rfl⟩ := (schemes_curves_iff_of_ideal_scheme_lem_2 _ _ _).mp (h𝒞 h_step_hyp_24974)
      obtain ⟨d, hd, hde⟩ := hxC
      have hdx : d = x := hinj hde
      subst hdx
      exact ⟨D, ⟨hD, h_step_hyp_24974⟩, hd⟩
    · rintro x ⟨D, ⟨hD, h_step_hyp_21768⟩, hxD⟩
      exact ⟨⇑(idealIdealDef_14 T.boundary J).subschemeι '' D, h_step_hyp_21768, ⟨x, hxD, rfl⟩⟩
  rw [key]
  exact schemes_curves_prop_lem_1514
    (schemes_curves_mem_lem_92 T J polynomial_rings_eq_of_mvpoly_poly_lem_560) (fun D hD => hD.1)

theorem supp_eq_lem_42 (T : SchemesCurvesNs932.{u}) (hT : T.CoreArithmeticModelNs)
    (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme))
    (h𝒞 : 𝒞 ⊆ mvpoly_poly_ideal_eq_lem_2 T.boundary J)
    (complex_analytic_eq_lem_858 : IsOpen (⇑(idealIdealDef_14 T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)) :
    (↑(idealIdealSchemeDef_28 T.boundary J 𝒞 complex_analytic_eq_lem_858).support : Set ↥T.scheme) = ⋃₀ 𝒞 := by
  have := hT.schemes_curves_eq_lem_40
  have : TopologicalSpace.NoetherianSpace ↥(idealIdealDef_14 T.boundary J).subscheme := inferInstance
  have hqc : QuasiCompact ((idealSchemeDef_34 T.boundary J 𝒞 complex_analytic_eq_lem_858).ι ≫
      (idealIdealDef_14 T.boundary J).subschemeι) := inferInstance
  have hsub : ⋃₀ 𝒞 ⊆ Set.range ⇑(idealIdealDef_14 T.boundary J).subschemeι := by
    rintro x ⟨C, hC, hxC⟩
    obtain ⟨D, hD, rfl⟩ := (schemes_curves_iff_of_ideal_scheme_lem_2 _ _ _).mp (h𝒞 hC)
    obtain ⟨d, hd, rfl⟩ := hxC
    exact ⟨d, rfl⟩
  have h0 : ⇑((idealSchemeDef_34 T.boundary J 𝒞 complex_analytic_eq_lem_858).ι ≫ (idealIdealDef_14 T.boundary J).subschemeι)
      = ⇑(idealIdealDef_14 T.boundary J).subschemeι ∘ ⇑(idealSchemeDef_34 T.boundary J 𝒞 complex_analytic_eq_lem_858).ι := rfl
  have norm_le_lem_480 : Set.range ⇑(idealSchemeDef_34 T.boundary J 𝒞 complex_analytic_eq_lem_858).ι
      = ⇑(idealIdealDef_14 T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞 :=
    Scheme.Opens.range_ι _
  have hrange : Set.range ⇑((idealSchemeDef_34 T.boundary J 𝒞 complex_analytic_eq_lem_858).ι ≫
      (idealIdealDef_14 T.boundary J).subschemeι) = ⋃₀ 𝒞 := by
    rw [h0, Set.range_comp, norm_le_lem_480]
    exact Set.image_preimage_eq_of_subset hsub
  have hfin : 𝒞.Finite := (schemes_curves_finite_lem_22 T hT J).subset h𝒞
  have hclosed : IsClosed (⋃₀ 𝒞) := by
    rw [Set.sUnion_eq_biUnion]
    exact hfin.isClosed_biUnion
      (fun C hC => closed_prop_of_ideal_scheme_lem_8 T.boundary J C (h𝒞 hC))
  have h1 : (↑(idealIdealSchemeDef_28 T.boundary J 𝒞 complex_analytic_eq_lem_858).support : Set ↥T.scheme)
      = closure (Set.range ⇑((idealSchemeDef_34 T.boundary J 𝒞 complex_analytic_eq_lem_858).ι ≫
          (idealIdealDef_14 T.boundary J).subschemeι)) :=
    Scheme.Hom.support_ker _
  rw [h1, hrange]
  exact hclosed.closure_eq

end SchemesCurvesNs936

end
