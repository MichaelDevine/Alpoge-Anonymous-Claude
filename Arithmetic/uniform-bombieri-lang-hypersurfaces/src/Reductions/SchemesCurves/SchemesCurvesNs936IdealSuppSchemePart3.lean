import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart30
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace SchemesCurvesNs936

namespace SchemesCurvesNs564

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
  [LocallyOfFiniteType f] {s : SchemesCurvesNs174 X}

private theorem ideal_supp_scheme_eq_lem_2 {Y : Scheme.{u}} (Z : Closeds ↥Y) :
    (Scheme.IdealSheafData.vanishingIdeal Z).support = Z := rfl

private theorem ideal_scheme_eq_lem_38 {Y T : Scheme.{u}} (g : T ⟶ Y)
    [IsOpenImmersion g] (Z : Closeds ↥Y) (W : Closeds ↥T)
    (hW : (W : Set ↥T) = g.base ⁻¹' (Z : Set ↥Y)) :
    (Scheme.IdealSheafData.vanishingIdeal Z).comap g
      = Scheme.IdealSheafData.vanishingIdeal W := by
  have h_integral_hyp_2 : ((Scheme.IdealSheafData.vanishingIdeal Z).comap g).radical
      = (Scheme.IdealSheafData.vanishingIdeal Z).comap g := by
    refine Scheme.IdealSheafData.ext (funext fun U => ?_)
    rw [Scheme.IdealSheafData.radical_ideal,
      Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
      Scheme.IdealSheafData.vanishingIdeal_ideal]
    exact ((PrimeSpectrum.isRadical_vanishingIdeal _).comap _).radical
  have hsupp : ((Scheme.IdealSheafData.vanishingIdeal Z).comap g).support = W := by
    rw [Scheme.IdealSheafData.support_comap, ideal_supp_scheme_eq_lem_2]
    exact TopologicalSpace.Closeds.ext hW.symm
  rw [← hsupp, Scheme.IdealSheafData.vanishingIdeal_support, h_integral_hyp_2]

private theorem schemes_curves_eq_lem_3342 {R S : Type u} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) (n : ℕ) (x : Fin n → R)
    (h : IsSchemesCurvesPropPred R n x) :
    IsSchemesCurvesPropPred S n (fun i => e (x i)) := by
  unfold IsSchemesCurvesPropPred at h ⊢
  obtain ⟨h1, h2⟩ := h
  constructor
  · have hmax : Ideal.comap (e : R →+* S) (IsLocalRing.maximalIdeal S)
        = IsLocalRing.maximalIdeal R :=
      IsLocalRing.eq_maximalIdeal
        (Ideal.comap_isMaximal_of_surjective (e : R →+* S) e.surjective)
    have hm : Ideal.map (e : R →+* S) (IsLocalRing.maximalIdeal R)
        = IsLocalRing.maximalIdeal S := by
      rw [← hmax]
      exact Ideal.map_comap_of_surjective (e : R →+* S) e.surjective _
    have h_step_hyp_6472 : Ideal.span (Set.range fun i => e (x i))
        = Ideal.map (e : R →+* S) (Ideal.span (Set.range x)) := by
      rw [Ideal.map_span]
      congr 1
      ext b
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨x i, ⟨i, rfl⟩, rfl⟩
      · rintro ⟨a, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, rfl⟩
    rw [h_step_hyp_6472, h1, hm]
  · rw [h2]
    exact ringKrullDim_eq_of_ringEquiv e

private theorem schemes_curves_prop_lem_538 {R S : Type u} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) (n : ℕ) (x : Fin n → R) (y : Fin n → S)
    (hxy : ∀ i, e (x i) = y i) (h : IsSchemesCurvesPropPred R n x) :
    IsSchemesCurvesPropPred S n y := by
  have hy : y = fun i => e (x i) := (funext fun i => hxy i).symm
  subst hy
  exact schemes_curves_eq_lem_3342 e n x h

private theorem surj_prop_lem_16 {A B : CommRingCat.{u}} (e : A ≅ B) :
    Function.Surjective (CommRingCat.Hom.hom e.inv) := by
  intro a
  refine ⟨(CommRingCat.Hom.hom e.hom) a, ?_⟩
  simp

private theorem schemes_curves_eq_of_scheme_lem_954 {T : Scheme.{u}} {U V : T.Opens}
    (h : Opposite.op U = Opposite.op V) (z : ↥T) (hz : z ∈ U) (hz' : z ∈ V) :
    T.presheaf.map (eqToHom h) ≫ T.presheaf.germ V z hz' = T.presheaf.germ U z hz := by
  have h' : U = V := congrArg Opposite.unop h
  subst h'
  simp

private theorem scheme_eq_lem_104 {Y T : Scheme.{u}} (g : T ⟶ Y) [IsOpenImmersion g]
    (U : T.Opens) (z : ↥T) (hz : z ∈ U) (h_ne_zero_hyp_186 : g.base z ∈ (g ''ᵁ U : Y.Opens)) :
    (Scheme.Hom.appIso g U).inv ≫ Y.presheaf.germ (g ''ᵁ U) (g.base z) h_ne_zero_hyp_186 ≫
        Scheme.Hom.stalkMap g z = T.presheaf.germ U z hz := by
  have h1 : Y.presheaf.germ (g ''ᵁ U) (g.base z) h_ne_zero_hyp_186 ≫ Scheme.Hom.stalkMap g z
      = Scheme.Hom.app g (g ''ᵁ U) ≫ T.presheaf.germ (g ⁻¹ᵁ (g ''ᵁ U)) z h_ne_zero_hyp_186 :=
    Scheme.Hom.germ_stalkMap g (g ''ᵁ U) z h_ne_zero_hyp_186
  rw [h1, ← Category.assoc]
  simp
  exact schemes_curves_eq_of_scheme_lem_954 _ z hz h_ne_zero_hyp_186

private theorem scheme_eq_lem_224 {Y T : Scheme.{u}} (g : T ⟶ Y) [IsOpenImmersion g]
    (U : T.Opens) (z : ↥T) (hz : z ∈ U) (h_ne_zero_hyp_186 : g.base z ∈ (g ''ᵁ U : Y.Opens))
    (a : Γ(T, U)) :
    (ConcreteCategory.hom (Scheme.Hom.stalkMap g z))
        ((ConcreteCategory.hom (Y.presheaf.germ (g ''ᵁ U) (g.base z) h_ne_zero_hyp_186))
          ((ConcreteCategory.hom (Scheme.Hom.appIso g U).inv) a))
      = (ConcreteCategory.hom (T.presheaf.germ U z hz)) a := by
  have h := congrArg (fun m : Γ(T, U) ⟶ T.presheaf.stalk z => (ConcreteCategory.hom m) a)
    (scheme_eq_lem_104 g U z hz h_ne_zero_hyp_186)
  simpa only [CommRingCat.comp_apply] using h

theorem schemes_curves_eq_lem_1436 (d : SchemesCurvesNs564 k f s) (i : d.cover.I₀)
    [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation (d.cover.f i ≫ f)] :
    (d.schemesCurvesDef_186 i).base ⁻¹'
        (s.schemesCurvesDef_12.base ⁻¹' ((schemeDef_152 f : Closeds ↥X) : Set ↥X))
      = (d.seq i).schemesCurvesDef_12.base ⁻¹'
        ((schemeDef_152 (d.cover.f i ≫ f) : Closeds ↥(d.cover.X i)) : Set ↥(d.cover.X i)) := by
  have hcomp := d.schemes_curves_eq_lem_678 i
  have polynomial_rings_eq_lem_5442 := d.schemes_curves_eq_lem_2230 i
  ext x
  simp only [Set.mem_preimage]
  have hx : s.schemesCurvesDef_12.base ((d.schemesCurvesDef_186 i).base x)
      = (d.cover.f i).base ((d.seq i).schemesCurvesDef_12.base x) := by
    have h := congrArg (fun g : (d.seq i).top ⟶ X => g.base x) hcomp
    simpa using h
  rw [hx, ← Set.mem_preimage, polynomial_rings_eq_lem_5442]

theorem schemes_curves_eq_lem_2836 (d : SchemesCurvesNs564 k f s) (i : d.cover.I₀)
    [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation (d.cover.f i ≫ f)] :
    (idealSchemeDef_26 s.schemesCurvesDef_12 (schemeDef_152 f)).comap (d.schemesCurvesDef_186 i)
      = idealSchemeDef_26 (d.seq i).schemesCurvesDef_12 (schemeDef_152 (d.cover.f i ≫ f)) := by
  have h1 := d.schemes_curves_eq_lem_1436 i
  unfold idealSchemeDef_26
  exact ideal_scheme_eq_lem_38 (d.schemesCurvesDef_186 i) _ _ h1.symm

private theorem schemes_curves_prop_of_ideal_scheme_lem_538 {Y : Scheme.{u}} (I : Y.IdealSheafData)
    (H : ∀ y : ↥Y, ∃ (T : Scheme.{u}) (g : T ⟶ Y) (_ : IsOpenImmersion g) (z : ↥T),
      g.base z = y ∧ SchemesCurvesNs636 (I.comap g)) : SchemesCurvesNs636 I := by
  intro y
  obtain ⟨T, g, hg, z, hzy, h_step_hyp_53164⟩ := H y
  subst hzy
  have := hg
  obtain ⟨hreg, U, h_mem_hyp_1992, n, F, J, coreArithmeticDef_1500, coreArithmeticDef_2274⟩ := h_step_hyp_53164 z
  have : IsRegularLocalRing ↑(T.presheaf.stalk z) := hreg
  obtain ⟨E, hE⟩ : ∃ E : (↑(Y.presheaf.stalk (g.base z)) : Type u) ≃+* ↑(T.presheaf.stalk z),
      ∀ x, E x = (ConcreteCategory.hom (Scheme.Hom.stalkMap g z)) x :=
    ⟨(asIso (Scheme.Hom.stalkMap g z)).commRingCatIsoToRingEquiv, fun _ => rfl⟩
  have h_ne_zero_hyp_186 : g.base z ∈ (g ''ᵁ (U : T.Opens) : Y.Opens) := ⟨z, h_mem_hyp_1992, rfl⟩
  have h_step_hyp_28078 : IsAffineOpen (g ''ᵁ (U : T.Opens)) :=
    (U.2 : IsAffineOpen (U : T.Opens)).image_of_isOpenImmersion g
  have hsurj : Function.Surjective
      (CommRingCat.Hom.hom (Scheme.Hom.appIso g (U : T.Opens)).inv) :=
    surj_prop_lem_16 (Scheme.Hom.appIso g (U : T.Opens))
  refine ⟨IsRegularLocalRing.of_ringEquiv E.symm,
    ⟨g ''ᵁ (U : T.Opens), h_step_hyp_28078⟩, h_ne_zero_hyp_186, n,
    fun i => (ConcreteCategory.hom (Scheme.Hom.appIso g (U : T.Opens)).inv) (F i), J, ?_, ?_⟩
  · refine schemes_curves_prop_lem_538 E.symm n _ _ ?_ coreArithmeticDef_1500
    intro i
    have h_step_hyp_46676 := scheme_eq_lem_224 g (U : T.Opens) z h_mem_hyp_1992 h_ne_zero_hyp_186 (F i)
    rw [← hE] at h_step_hyp_46676
    rw [← h_step_hyp_46676, E.symm_apply_apply]
  · have h1 := Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion I g U
    rw [coreArithmeticDef_2274] at h1
    have h2 : Ideal.map (CommRingCat.Hom.hom (Scheme.Hom.appIso g (U : T.Opens)).inv)
        (Ideal.span {∏ i ∈ J, F i})
        = Ideal.span {∏ i ∈ J,
            (CommRingCat.Hom.hom (Scheme.Hom.appIso g (U : T.Opens)).inv) (F i)} := by
      rw [Ideal.map_span, Set.image_singleton, map_prod]
    have h3 : Ideal.map (CommRingCat.Hom.hom (Scheme.Hom.appIso g (U : T.Opens)).inv)
        (Ideal.comap (CommRingCat.Hom.hom (Scheme.Hom.appIso g (U : T.Opens)).inv)
          (I.ideal ⟨g ''ᵁ (U : T.Opens), h_step_hyp_28078⟩))
        = I.ideal ⟨g ''ᵁ (U : T.Opens), h_step_hyp_28078⟩ :=
      Ideal.map_comap_of_surjective _ hsurj _
    exact (h3.symm.trans
      (congrArg (Ideal.map (CommRingCat.Hom.hom (Scheme.Hom.appIso g (U : T.Opens)).inv))
        h1.symm)).trans h2

theorem schemes_curves_prop_lem_798 (d : SchemesCurvesNs564 k f s) [LocallyOfFinitePresentation f] :
    SchemesCurvesNs636 (idealSchemeDef_26 s.schemesCurvesDef_12 (schemeDef_152 f)) := by
  refine schemes_curves_prop_of_ideal_scheme_lem_538 _ ?_
  intro y
  obtain ⟨i, z, hz⟩ := d.schemes_curves_exists_lem_124 y
  refine ⟨(d.seq i).top, d.schemesCurvesDef_186 i, inferInstance, z, hz, ?_⟩
  rw [d.schemes_curves_eq_lem_2836 i]
  exact (d.prop_fld_546 i).2.2.2.2.2

end SchemesCurvesNs564

end SchemesCurvesNs936
