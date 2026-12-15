import Proofs.SchemesCurves.SchemesCurvesNs640IdealExistsScheme
import Proofs.SchemesCurves.SchemesCurvesNs640SchemesCurvesEq

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Arithmetic2.Hyperbolic.SchemesCurvesNs640

variable {X X' : Scheme.{0}}

def idealIdealDef_8 (J : X.IdealSheafData) {A : Type} [CommRing A]
    (ι : Spec (CommRingCat.of A) ⟶ X) : Ideal A :=
  ((J.comap ι).ideal ⟨⊤, isAffineOpen_top _⟩).comap (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom

theorem schemes_curves_eq_of_ideal_lem_526 {R S : CommRingCat.{0}} (e : R ≅ S) (I : Ideal R) :
    I.comap e.inv.hom = I.map e.hom.hom :=
  Ideal.comap_symm (I := I) e.commRingCatIsoToRingEquiv

theorem schemes_curves_eq_of_ideal_lem_286 {R S : CommRingCat.{0}} (e : R ≅ S) (I : Ideal R) :
    (I.map e.hom.hom).map e.inv.hom = I := by
  rw [Ideal.map_map, ← CommRingCat.hom_comp, e.hom_inv_id, CommRingCat.hom_id, Ideal.map_id]

theorem schemes_curves_mem_lem_116 {R S : CommRingCat.{0}} (e : R ≅ S) {f : S}
    (hf : f ∈ nonZeroDivisors S) : e.inv.hom f ∈ nonZeroDivisors R := by
  rw [mem_nonZeroDivisors_iff_right] at hf ⊢
  intro x hx
  have h1 : e.hom.hom x * f = 0 := by
    have := congrArg e.hom.hom hx
    rwa [map_mul, map_zero, ← CommRingCat.comp_apply, e.inv_hom_id, CommRingCat.id_apply]
      at this
  have h2 := congrArg e.inv.hom (hf _ h1)
  rwa [← CommRingCat.comp_apply, e.hom_inv_id, CommRingCat.id_apply, map_zero] at h2

theorem schemes_curves_eq_of_scheme_lem_414 {Y Z : Scheme.{0}} {f g : Y ⟶ Z} (h : f = g) (U : Z.Opens)
    (V : Y.Opens) (e : V ≤ f ⁻¹ᵁ U) : f.appLE U V e = g.appLE U V (h ▸ e) := by
  subst h
  rfl

theorem schemes_curves_eq_of_ideal_lem_530 (J : X.IdealSheafData) {A B : Type} [CommRing A] [CommRing B]
    (ι : Spec (CommRingCat.of A) ⟶ X) (φ : A →+* B) :
    idealIdealDef_8 J (Spec.map (CommRingCat.ofHom φ) ≫ ι) = (idealIdealDef_8 J ι).map φ := by
  unfold idealIdealDef_8
  rw [Scheme.IdealSheafData.comap_comp,
    schemes_curves_eq_of_ideal_scheme_lem_14 (J.comap ι) (Spec.map (CommRingCat.ofHom φ)) ⟨⊤, isAffineOpen_top _⟩
      ⟨⊤, isAffineOpen_top _⟩ le_top,
    schemes_curves_eq_of_ideal_lem_526, schemes_curves_eq_of_ideal_lem_526, Ideal.map_map, Ideal.map_map]
  congr 1
  have h := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ)
  rw [← CommRingCat.hom_comp]
  change _ = ((Scheme.ΓSpecIso _).hom ≫ CommRingCat.ofHom φ).hom
  rw [← h]
  congr 2

theorem schemes_curves_prop_of_ideal_lem_218 (J : X.IdealSheafData) {B : Type} [CommRing B]
    (ι : Spec (CommRingCat.of B) ⟶ X) (f : B) (hf : f ∈ nonZeroDivisors B)
    (h : idealIdealDef_8 J ι = Ideal.span {f}) : SchemesCurvesNs936.SchemesCurvesNs714 (J.comap ι) := by
  refine schemes_curves_prop_of_ideal_scheme_lem_104 (J.comap ι) ((Scheme.ΓSpecIso _).inv.hom f)
    (schemes_curves_mem_lem_116 _ hf) ?_
  unfold idealIdealDef_8 at h
  rw [schemes_curves_eq_of_ideal_lem_526] at h
  rw [← schemes_curves_eq_of_ideal_lem_286 (Scheme.ΓSpecIso (CommRingCat.of B))
    ((J.comap ι).ideal ⟨⊤, isAffineOpen_top _⟩), h, Ideal.map_span, Set.image_singleton]

theorem schemes_curves_prop_of_ideal_lem_150 (J : X.IdealSheafData) {A B : Type} [CommRing A] [CommRing B]
    [IsDomain B] (ι : Spec (CommRingCat.of A) ⟶ X) {n : ℕ} (am : Fin n → A)
    (matrix_eq_zero_lem_168 : idealIdealDef_8 J ι = Ideal.span (Set.range am)) (φ : A →+* B) (l : Fin n)
    (hl : φ (am l) ≠ 0) (log_height_le_lem_26 : ∀ m, φ (am l) ∣ φ (am m)) :
    SchemesCurvesNs936.SchemesCurvesNs714 (J.comap (Spec.map (CommRingCat.ofHom φ) ≫ ι)) := by
  refine schemes_curves_prop_of_ideal_lem_218 J _ (φ (am l)) (mem_nonZeroDivisors_of_ne_zero hl) ?_
  rw [schemes_curves_eq_of_ideal_lem_530, matrix_eq_zero_lem_168, Ideal.map_span, ← Set.range_comp]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨m, rfl⟩
    exact Ideal.mem_span_singleton.mpr (log_height_le_lem_26 m)
  · rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.subset_span ⟨l, rfl⟩

def mvpolyPolyDef_1234 (π : X' ⟶ X) {A : Type} [CommRing A] (ι : Spec (CommRingCat.of A) ⟶ X)
    [IsOpenImmersion ι] (W : X'.Opens) (hW : W ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤)) :
    CommRingCat.of A ⟶ Γ(X', W) :=
  (Scheme.ΓSpecIso _).inv ≫ (ι.appIso ⊤).inv ≫ π.appLE (ι ''ᵁ ⊤) W hW

theorem schemes_curves_eq_of_ideal_lem_2 (J : X.IdealSheafData) (π : X' ⟶ X) {A : Type} [CommRing A]
    (ι : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion ι] (W : X'.affineOpens)
    (hW : W.1 ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤)) :
    (J.comap π).ideal W = (idealIdealDef_8 J ι).map (mvpolyPolyDef_1234 π ι W.1 hW).hom := by
  have hV : IsAffineOpen (ι ''ᵁ ⊤) := (isAffineOpen_top _).image_of_isOpenImmersion ι
  rw [schemes_curves_eq_of_ideal_scheme_lem_14 J π W ⟨ι ''ᵁ ⊤, hV⟩ hW]
  have h1 := J.ideal_comap_of_isOpenImmersion ι ⟨⊤, isAffineOpen_top _⟩
  rw [schemes_curves_eq_of_ideal_lem_526] at h1
  have h2 : J.ideal ⟨ι ''ᵁ ⊤, hV⟩ = (idealIdealDef_8 J ι).map
      ((Scheme.ΓSpecIso _).inv ≫ (ι.appIso ⊤).inv).hom := by
    rw [idealIdealDef_8, schemes_curves_eq_of_ideal_lem_526, CommRingCat.hom_comp, ← Ideal.map_map,
      schemes_curves_eq_of_ideal_lem_286, h1]
    exact (schemes_curves_eq_of_ideal_lem_286 _ _).symm
  rw [h2, Ideal.map_map, ← CommRingCat.hom_comp]
  rfl

theorem schemes_curves_eq_lem_2844 (π : X' ⟶ X) {A : Type} [CommRing A] (ι : Spec (CommRingCat.of A) ⟶ X)
    [IsOpenImmersion ι] (W : X'.Opens) (h_analytic_hyp_30 : IsAffineOpen W) (hW : W ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤)) :
    Spec.map (mvpolyPolyDef_1234 π ι W hW) ≫ ι = h_analytic_hyp_30.fromSpec ≫ π := by
  have hV : IsAffineOpen (ι ''ᵁ ⊤) := (isAffineOpen_top _).image_of_isOpenImmersion ι
  have e1 := IsAffineOpen.SpecMap_appLE_fromSpec π hV h_analytic_hyp_30 hW
  have e2 := IsAffineOpen.SpecMap_appLE_fromSpec ι hV (isAffineOpen_top _)
    (ι.preimage_image_eq ⊤).ge
  rw [← Scheme.Hom.appIso_hom', IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at e2
  rw [mvpolyPolyDef_1234, Spec.map_comp, Category.assoc, ← e2, Spec.map_comp, Category.assoc,
    ← Spec.map_comp_assoc (Scheme.Hom.appIso ι ⊤).hom, Iso.hom_inv_id, Spec.map_id,
    Category.id_comp]
  exact e1

theorem schemes_curves_eq_lem_3064 (π : X' ⟶ X) {A : Type} [CommRing A]
    (ι : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion ι] {W₁ W₂ : X'.Opens} (h : W₁ ≤ W₂)
    (hW₂ : W₂ ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤)) :
    mvpolyPolyDef_1234 π ι W₁ (h.trans hW₂) = mvpolyPolyDef_1234 π ι W₂ hW₂ ≫ X'.presheaf.map (homOfLE h).op := by
  simp [mvpolyPolyDef_1234]

theorem scheme_le_lem_2 (π : X' ⟶ X) {A A' : Type} [CommRing A] [CommRing A']
    (ι : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion ι] (φ : A →+* A')
    (ι' : Spec (CommRingCat.of A') ⟶ X') (hι' : ι' ≫ π = Spec.map (CommRingCat.ofHom φ) ≫ ι)
    (W : X'.Opens) (hW : W ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤)) :
    mvpolyPolyDef_1234 π ι W hW ≫ ι'.app W = CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso _).inv ≫
      (Spec (CommRingCat.of A')).presheaf.map (homOfLE (le_top : ι' ⁻¹ᵁ W ≤ ⊤)).op := by
  simp only [mvpolyPolyDef_1234, Category.assoc]
  rw [Scheme.Hom.app_eq_appLE ι', Scheme.Hom.appLE_comp_appLE, schemes_curves_eq_of_scheme_lem_414 hι',
    Scheme.Hom.comp_appLE, Scheme.Hom.appIso_inv_app_assoc]
  erw [Scheme.Hom.map_appLE]
  rw [Scheme.Hom.appLE]
  erw [← Scheme.ΓSpecIso_inv_naturality_assoc]
  rfl

end Arithmetic2.Hyperbolic.SchemesCurvesNs640
