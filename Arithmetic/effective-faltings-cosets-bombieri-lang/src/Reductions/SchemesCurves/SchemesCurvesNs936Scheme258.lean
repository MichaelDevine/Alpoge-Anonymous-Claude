import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme
import Reductions.SchemesCurves.OpensIndexedSchemesCurvesEq
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

def schemeDef_258 {X X' : Scheme.{u}} (f : X' ⟶ X) (S : TopologicalSpace.Closeds X) :
    TopologicalSpace.Closeds X' :=
  ⟨f.base ⁻¹' (S : Set X), S.isClosed.preimage f.continuous⟩

theorem schemes_curves_eq_of_scheme_lem_504 {X X' : Scheme.{u}} (f : X' ⟶ X) (S : TopologicalSpace.Closeds X) :
    (schemeDef_258 f S : Set X') = f.base ⁻¹' (S : Set X) := rfl

theorem ideal_scheme_eq_lem {X X' : Scheme.{u}} (f : X' ⟶ X)
    (S : TopologicalSpace.Closeds X) :
    idealSchemeDef_26 f S = Scheme.IdealSheafData.vanishingIdeal (schemeDef_258 f S) := rfl

private theorem ideal_supp_scheme_eq_lem_6 {X : Scheme.{u}} (Z : TopologicalSpace.Closeds X) :
    (Scheme.IdealSheafData.vanishingIdeal Z).support = Z := rfl

private theorem ideal_eq_of_bij_lem {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    (hφ : Function.Bijective φ) {I : Ideal R} (hI : I.radical = I) :
    (Ideal.map φ I).radical = Ideal.map φ I := by
  refine le_antisymm ?_ Ideal.le_radical
  intro y hy
  obtain ⟨m, hm⟩ := Ideal.mem_radical_iff.mp hy
  obtain ⟨z, rfl⟩ := hφ.2 y
  rw [← map_pow] at hm
  obtain ⟨w, hw, core_arithmetic_exists_lem_718⟩ := (Ideal.mem_map_iff_of_surjective φ hφ.2).mp hm
  have hz : z ^ m ∈ I := by
    have hwz : w = z ^ m := hφ.1 core_arithmetic_exists_lem_718
    rwa [hwz] at hw
  have hzI : z ∈ I := by
    rw [← hI]
    exact Ideal.mem_radical_iff.mpr ⟨m, hz⟩
  exact Ideal.mem_map_of_mem _ hzI

private theorem ideal_eq_lem_328 {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    (ψ : S →+* R) (hψφ : ∀ r, ψ (φ r) = r) (I : Ideal R) (b : S)
    (hb : Ideal.map φ I = Ideal.span {b}) : I = Ideal.span {ψ b} := by
  have h2 : Ideal.map ψ (Ideal.map φ I) = I := by
    rw [Ideal.map_map, show ψ.comp φ = RingHom.id R from RingHom.ext hψφ, Ideal.map_id]
  rw [← h2, hb, Ideal.map_span, Set.image_singleton]

private theorem schemes_curves_prop_lem_1298 {R S : Type u} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) (n : ℕ) (v : Fin n → R) (w : Fin n → S)
    (hvw : ∀ i, e (v i) = w i) (core_arithmetic_eq_lem_15176 : IsSchemesCurvesPropPred R n v) :
    IsSchemesCurvesPropPred S n w := by
  have h1 := core_arithmetic_eq_lem_15176.1
  have h2 := core_arithmetic_eq_lem_15176.2
  refine ⟨?_, ?_⟩
  · have hw : w = fun i => (e : R →+* S) (v i) := funext fun i => (hvw i).symm
    rw [hw, show (Set.range fun i => (e : R →+* S) (v i)) = (e : R →+* S) '' Set.range v from
      Set.range_comp _ _, ← Ideal.map_span, h1]
    exact IsLocalRing.map_ringEquiv_maximalIdeal e
  · rw [h2]
    exact ringKrullDim_eq_of_ringEquiv e

private theorem schemes_curves_prop_of_scheme_lem_626 {X Y : Scheme.{u}} (h : X ⟶ Y) [IsOpenImmersion h] (U : X.Opens)
    (e : U ≤ (TopologicalSpace.Opens.map h.base).obj (h ''ᵁ U)) :
    IsIso (h.appLE (h ''ᵁ U) U e) := by
  rw [show h.appLE (h ''ᵁ U) U e = (h.appIso U).hom from (Scheme.Hom.appIso_hom' h U).symm]
  infer_instance

private theorem scheme_eq_lem_202 {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) (V : X.Opens)
    (e : V ≤ (TopologicalSpace.Opens.map f.base).obj U) (x : X) (hx : x ∈ V)
    (hfx : f.base x ∈ U) (s : Γ(Y, U)) :
    f.stalkMap x (Y.presheaf.germ U (f.base x) hfx s)
      = X.presheaf.germ V x hx (f.appLE U V e s) := by
  have key : Y.presheaf.germ U (f.base x) hfx ≫ f.stalkMap x
      = f.app U ≫ X.presheaf.germ ((TopologicalSpace.Opens.map f.base).obj U) x hfx := by
    simp
  have core_arithmetic_eq_of_matrix_lem_356 : f.stalkMap x (Y.presheaf.germ U (f.base x) hfx s)
      = X.presheaf.germ ((TopologicalSpace.Opens.map f.base).obj U) x hfx (f.app U s) := by
    rw [← CommRingCat.comp_apply, key, CommRingCat.comp_apply]
  have h1 : f.appLE U V e s = X.presheaf.map (homOfLE e).op (f.app U s) := rfl
  rw [core_arithmetic_eq_of_matrix_lem_356, h1, TopCat.Presheaf.germ_res_apply]

private theorem schemes_curves_eq_of_ideal_scheme_lem_302 {X' Y' : Scheme.{u}} (h : X' ⟶ Y') [IsOpenImmersion h]
    (I : Y'.IdealSheafData) (hI : I.radical = I) (V : X'.affineOpens) :
    ((I.comap h).ideal V).radical = (I.comap h).ideal V := by
  have hU : IsAffineOpen (h ''ᵁ V.1) := V.2.image_of_isOpenImmersion h
  have he : V.1 ≤ (TopologicalSpace.Opens.map h.base).obj (h ''ᵁ V.1) :=
    le_of_eq (Scheme.Hom.preimage_image_eq h V.1).symm
  have : IsIso (h.appLE (h ''ᵁ V.1) V.1 he) := schemes_curves_prop_of_scheme_lem_626 h V.1 he
  rw [Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 I h ⟨h ''ᵁ V.1, hU⟩ V he]
  refine ideal_eq_of_bij_lem _
    (ConcreteCategory.bijective_of_isIso (h.appLE (h ''ᵁ V.1) V.1 he)) ?_
  rw [← Scheme.IdealSheafData.radical_ideal, hI]

theorem ideal_scheme_eq_lem_38 {X' Y' : Scheme.{u}} (h : X' ⟶ Y')
    [IsOpenImmersion h] (Z : TopologicalSpace.Closeds Y') :
    (Scheme.IdealSheafData.vanishingIdeal Z).comap h
      = Scheme.IdealSheafData.vanishingIdeal (schemeDef_258 h Z) := by
  have h_step_hyp_40510 : (Scheme.IdealSheafData.vanishingIdeal Z).radical
      = Scheme.IdealSheafData.vanishingIdeal Z := by
    rw [← Scheme.IdealSheafData.vanishingIdeal_support, ideal_supp_scheme_eq_lem_6]
  have h_integral_hyp_2 : ((Scheme.IdealSheafData.vanishingIdeal Z).comap h).radical
      = (Scheme.IdealSheafData.vanishingIdeal Z).comap h := by
    refine Scheme.IdealSheafData.ext (funext fun V => ?_)
    rw [Scheme.IdealSheafData.radical_ideal]
    exact schemes_curves_eq_of_ideal_scheme_lem_302 h _ h_step_hyp_40510 V
  have hsupp : ((Scheme.IdealSheafData.vanishingIdeal Z).comap h).support
      = schemeDef_258 h Z := by
    refine SetLike.ext fun x => ?_
    simp only [Scheme.IdealSheafData.supp_mem_of_ideal_lem_30]
    exact Iff.rfl
  calc (Scheme.IdealSheafData.vanishingIdeal Z).comap h
      = ((Scheme.IdealSheafData.vanishingIdeal Z).comap h).radical := h_integral_hyp_2.symm
    _ = Scheme.IdealSheafData.vanishingIdeal
          ((Scheme.IdealSheafData.vanishingIdeal Z).comap h).support := by
        rw [Scheme.IdealSheafData.vanishingIdeal_support]
    _ = Scheme.IdealSheafData.vanishingIdeal (schemeDef_258 h Z) := by rw [hsupp]

theorem ideal_scheme_eq_lem_32 {X' Y' : Scheme.{u}} (h : X' ⟶ Y')
    [IsOpenImmersion h] (Z : TopologicalSpace.Closeds Y') (Z' : TopologicalSpace.Closeds X')
    (hZ' : (Z' : Set X') = h.base ⁻¹' (Z : Set Y')) :
    (Scheme.IdealSheafData.vanishingIdeal Z).comap h
      = Scheme.IdealSheafData.vanishingIdeal Z' := by
  have h1 : schemeDef_258 h Z = Z' := SetLike.ext' (by rw [schemes_curves_eq_of_scheme_lem_504, hZ'])
  rw [ideal_scheme_eq_lem_38, h1]

theorem ideal_prod_exists_of_scheme_lem {X' Y' : Scheme.{u}} (h : X' ⟶ Y') [IsOpenImmersion h]
    (E : Y'.IdealSheafData) (hE : SchemesCurvesNs636 (E.comap h)) (x : X') :
    IsRegularLocalRing (Y'.presheaf.stalk (h.base x)) ∧
      ∃ (U : Y'.affineOpens) (hy : h.base x ∈ U.1) (n : ℕ) (f : Fin n → Γ(Y', U.1))
        (J : Finset (Fin n)),
        IsSchemesCurvesPropPred (Y'.presheaf.stalk (h.base x)) n
            (fun i => Y'.presheaf.germ U.1 (h.base x) hy (f i)) ∧
          E.ideal U = Ideal.span {∏ i ∈ J, f i} := by
  obtain ⟨hreg, U', hx, n, g, J, h_log_height_sum_hyp_8, h_ideal_norm_ideal_le_hyp_10⟩ := hE x
  have : IsRegularLocalRing (X'.presheaf.stalk x) := hreg
  have hU : IsAffineOpen (h ''ᵁ U'.1) := U'.2.image_of_isOpenImmersion h
  have he : U'.1 ≤ (TopologicalSpace.Opens.map h.base).obj (h ''ᵁ U'.1) :=
    le_of_eq (Scheme.Hom.preimage_image_eq h U'.1).symm
  have hy : h.base x ∈ h ''ᵁ U'.1 := ⟨x, hx, rfl⟩
  have : IsIso (h.appLE (h ''ᵁ U'.1) U'.1 he) := schemes_curves_prop_of_scheme_lem_626 h U'.1 he
  have : IsIso (h.stalkMap x) := inferInstance
  let ε : Γ(Y', h ''ᵁ U'.1) ≃+* Γ(X', U'.1) :=
    (asIso (h.appLE (h ''ᵁ U'.1) U'.1 he)).commRingCatIsoToRingEquiv
  let τ : Y'.presheaf.stalk (h.base x) ≃+* X'.presheaf.stalk x :=
    (asIso (h.stalkMap x)).commRingCatIsoToRingEquiv
  have h_step_hyp_46676 : ∀ i, τ (Y'.presheaf.germ (h ''ᵁ U'.1) (h.base x) hy (ε.symm (g i)))
      = X'.presheaf.germ U'.1 x hx (g i) := by
    intro i
    have h1 := scheme_eq_lem_202 h (h ''ᵁ U'.1) U'.1 he x hx hy (ε.symm (g i))
    have h2 : (h.appLE (h ''ᵁ U'.1) U'.1 he) (ε.symm (g i)) = g i := ε.apply_symm_apply (g i)
    rw [h2] at h1
    exact h1
  refine ⟨IsRegularLocalRing.of_ringEquiv τ.symm, ⟨h ''ᵁ U'.1, hU⟩, hy, n,
    fun i => ε.symm (g i), J, ?_, ?_⟩
  · refine schemes_curves_prop_lem_1298 τ.symm n
      (fun i => X'.presheaf.germ U'.1 x hx (g i))
      (fun i => Y'.presheaf.germ (h ''ᵁ U'.1) (h.base x) hy (ε.symm (g i))) ?_ h_log_height_sum_hyp_8
    intro i
    rw [← h_step_hyp_46676 i, τ.symm_apply_apply]
  · have mvpoly_poly_coeff_eq_lem_106 := Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 E h ⟨h ''ᵁ U'.1, hU⟩ U' he
    rw [h_ideal_norm_ideal_le_hyp_10] at mvpoly_poly_coeff_eq_lem_106
    have mvpoly_poly_tot_deg_le_lem_206 : (ε.symm : Γ(X', U'.1) →+* Γ(Y', h ''ᵁ U'.1)) (∏ i ∈ J, g i)
        = ∏ i ∈ J, ε.symm (g i) := map_prod _ _ _
    rw [ideal_eq_lem_328 ((h.appLE (h ''ᵁ U'.1) U'.1 he).hom)
      (ε.symm : Γ(X', U'.1) →+* Γ(Y', h ''ᵁ U'.1)) (fun r => ε.symm_apply_apply r)
      (E.ideal ⟨h ''ᵁ U'.1, hU⟩) (∏ i ∈ J, g i) mvpoly_poly_coeff_eq_lem_106.symm, mvpoly_poly_tot_deg_le_lem_206]

theorem ideal_scheme_eq_lem_74 {A B Z : Scheme.{u}} (g : A ⟶ B) (f : B ⟶ Z)
    (W : TopologicalSpace.Closeds Z) :
    idealSchemeDef_26 (g ≫ f) W
      = Scheme.IdealSheafData.vanishingIdeal (schemeDef_258 g (schemeDef_258 f W)) := by
  have h : schemeDef_258 (g ≫ f) W = schemeDef_258 g (schemeDef_258 f W) := by
    apply SetLike.ext'
    show (g ≫ f).base ⁻¹' (W : Set Z) = g.base ⁻¹' (f.base ⁻¹' (W : Set Z))
    ext p
    simp
  rw [ideal_scheme_eq_lem, h]

theorem schemes_curves_eq_of_scheme_lem_820 {A B Z : Scheme.{u}} (h : A ⟶ B)
    [IsOpenImmersion h] (f : B ⟶ Z) (W : TopologicalSpace.Closeds Z) :
    (idealSchemeDef_26 f W).comap h = idealSchemeDef_26 (h ≫ f) W := by
  rw [ideal_scheme_eq_lem, ideal_scheme_eq_lem_38,
    ideal_scheme_eq_lem_74]

theorem schemes_curves_eq_of_ideal_supp_lem_46 {T Y : Scheme.{u}} (f : T ⟶ Y)
    (W : TopologicalSpace.Closeds Y) (J : T.IdealSheafData)
    (matrix_eq_zero_lem_168 : (J.support : Set T) = f.base ⁻¹' (W : Set Y)) :
    idealSchemeDef_26 f W = J.radical := by
  have h : J.support = schemeDef_258 f W := SetLike.ext' matrix_eq_zero_lem_168
  rw [ideal_scheme_eq_lem, ← h,
    Scheme.IdealSheafData.vanishingIdeal_support]

theorem SchemesCurvesNs636.schemes_curves_prop_of_ideal_scheme_lem_66 {X : Scheme.{u}} (D : X.IdealSheafData) {ι : Type v}
    (Y : ι → Scheme.{u}) (p : ∀ i, Y i ⟶ X) (hp : ∀ i, IsOpenImmersion (p i))
    (hsurj : ∀ x : X, ∃ (i : ι) (y : Y i), (p i).base y = x)
    (hD : ∀ i, SchemesCurvesNs636 (D.comap (p i))) : SchemesCurvesNs636 D := by
  intro x
  obtain ⟨i, y, hy⟩ := hsurj x
  subst hy
  have := hp i
  exact ideal_prod_exists_of_scheme_lem (p i) D (hD i) y

theorem SchemesCurvesNs636.schemes_curves_prop_of_scheme_lem_424 {A B Z : Scheme.{u}} (g : (A ⨿ B) ⟶ Z)
    (W : TopologicalSpace.Closeds Z)
    (hA : SchemesCurvesNs636 (idealSchemeDef_26 ((coprod.inl : A ⟶ A ⨿ B) ≫ g) W))
    (hB : SchemesCurvesNs636 (idealSchemeDef_26 ((coprod.inr : B ⟶ A ⨿ B) ≫ g) W)) :
    SchemesCurvesNs636 (idealSchemeDef_26 g W) := by
  intro z
  by_cases hz : z ∈ Set.range ⇑(coprod.inl : A ⟶ A ⨿ B).base
  · obtain ⟨a, rfl⟩ := hz
    have h1 : (idealSchemeDef_26 g W).comap (coprod.inl : A ⟶ A ⨿ B)
        = idealSchemeDef_26 ((coprod.inl : A ⟶ A ⨿ B) ≫ g) W :=
      schemes_curves_eq_of_scheme_lem_820 _ g W
    refine ideal_prod_exists_of_scheme_lem (coprod.inl : A ⟶ A ⨿ B) (idealSchemeDef_26 g W) ?_ a
    rw [h1]
    exact hA
  · have hz' : z ∈ Set.range ⇑(coprod.inr : B ⟶ A ⨿ B).base := by
      rw [schemes_curves_eq_of_scheme_lem_150]
      exact hz
    obtain ⟨b, rfl⟩ := hz'
    have h1 : (idealSchemeDef_26 g W).comap (coprod.inr : B ⟶ A ⨿ B)
        = idealSchemeDef_26 ((coprod.inr : B ⟶ A ⨿ B) ≫ g) W :=
      schemes_curves_eq_of_scheme_lem_820 _ g W
    refine ideal_prod_exists_of_scheme_lem (coprod.inr : B ⟶ A ⨿ B) (idealSchemeDef_26 g W) ?_ b
    rw [h1]
    exact hB

end SchemesCurvesNs936
