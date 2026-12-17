import Proofs.Scheme.SchemeSheafIdealLe
import Proofs.Scheme.SchemeSheafIdeal4

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace aux_sym_5167.AuxNs5459.AuxNs4539

variable {X X' : Scheme.{0}}

def idealDef_17 (J : X.IdealSheafData) {A : Type} [CommRing A]
    (ι : Spec (CommRingCat.of A) ⟶ X) : Ideal A :=
  ((J.comap ι).ideal ⟨⊤, isAffineOpen_top _⟩).comap (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom

theorem comap_eq_of_ideal_lem_5 {R S : CommRingCat.{0}} (e : R ≅ S) (I : Ideal R) :
    I.comap e.inv.hom = I.map e.hom.hom :=
  Ideal.comap_symm (I := I) e.commRingCatIsoToRingEquiv

theorem eq_of_ideal_lem_57 {R S : CommRingCat.{0}} (e : R ≅ S) (I : Ideal R) :
    (I.map e.hom.hom).map e.inv.hom = I := by
  rw [Ideal.map_map, ← CommRingCat.hom_comp, e.hom_inv_id, CommRingCat.hom_id, Ideal.map_id]

theorem aux_mem_lem_626 {R S : CommRingCat.{0}} (e : R ≅ S) {f : S}
    (hf : f ∈ nonZeroDivisors S) : e.inv.hom f ∈ nonZeroDivisors R := by
  rw [mem_nonZeroDivisors_iff_right] at hf ⊢
  intro x hx
  have h1 : e.hom.hom x * f = 0 := by
    have := congrArg e.hom.hom hx
    rwa [map_mul, map_zero, ← CommRingCat.comp_apply, e.inv_hom_id, CommRingCat.id_apply]
      at this
  have h2 := congrArg e.inv.hom (hf _ h1)
  rwa [← CommRingCat.comp_apply, e.hom_inv_id, CommRingCat.id_apply, map_zero] at h2

theorem eq_of_scheme_lem_195 {Y Z : Scheme.{0}} {f g : Y ⟶ Z} (h : f = g) (U : Z.Opens)
    (V : Y.Opens) (e : V ≤ f ⁻¹ᵁ U) : f.appLE U V e = g.appLE U V (h ▸ e) := by
  subst h
  rfl

theorem scheme_eq_of_sheaf_ring_hom_lem (J : X.IdealSheafData) {A B : Type} [CommRing A] [CommRing B]
    (ι : Spec (CommRingCat.of A) ⟶ X) (φ : A →+* B) :
    idealDef_17 J (Spec.map (CommRingCat.ofHom φ) ≫ ι) = (idealDef_17 J ι).map φ := by
  unfold idealDef_17
  rw [Scheme.IdealSheafData.comap_comp,
    comap_eq_of_scheme_sheaf_lem_5 (J.comap ι) (Spec.map (CommRingCat.ofHom φ)) ⟨⊤, isAffineOpen_top _⟩
      ⟨⊤, isAffineOpen_top _⟩ le_top,
    comap_eq_of_ideal_lem_5, comap_eq_of_ideal_lem_5, Ideal.map_map, Ideal.map_map]
  congr 1
  have h := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ)
  rw [← CommRingCat.hom_comp]
  change _ = ((Scheme.ΓSpecIso _).hom ≫ CommRingCat.ofHom φ).hom
  rw [← h]
  congr 2

theorem comap_of_scheme_sheaf_lem_69 (J : X.IdealSheafData) {B : Type} [CommRing B]
    (ι : Spec (CommRingCat.of B) ⟶ X) (f : B) (hf : f ∈ nonZeroDivisors B)
    (h : idealDef_17 J ι = Ideal.span {f}) : AuxNs6572.AuxNs5008 (J.comap ι) := by
  refine of_scheme_sheaf_lem_52 (J.comap ι) ((Scheme.ΓSpecIso _).inv.hom f)
    (aux_mem_lem_626 _ hf) ?_
  unfold idealDef_17 at h
  rw [comap_eq_of_ideal_lem_5] at h
  rw [← eq_of_ideal_lem_57 (Scheme.ΓSpecIso (CommRingCat.of B))
    ((J.comap ι).ideal ⟨⊤, isAffineOpen_top _⟩), h, Ideal.map_span, Set.image_singleton]

theorem scheme_comap_of_sheaf_lem_8 (J : X.IdealSheafData) {A B : Type} [CommRing A] [CommRing B]
    [IsDomain B] (ι : Spec (CommRingCat.of A) ⟶ X) {n : ℕ} (am : Fin n → A)
    (aux_sym_5952 : idealDef_17 J ι = Ideal.span (Set.range am)) (φ : A →+* B) (l : Fin n)
    (hl : φ (am l) ≠ 0) (aux_sym_2075 : ∀ m, φ (am l) ∣ φ (am m)) :
    AuxNs6572.AuxNs5008 (J.comap (Spec.map (CommRingCat.ofHom φ) ≫ ι)) := by
  refine comap_of_scheme_sheaf_lem_69 J _ (φ (am l)) (mem_nonZeroDivisors_of_ne_zero hl) ?_
  rw [scheme_eq_of_sheaf_ring_hom_lem, aux_sym_5952, Ideal.map_span, ← Set.range_comp]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨m, rfl⟩
    exact Ideal.mem_span_singleton.mpr (aux_sym_2075 m)
  · rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.subset_span ⟨l, rfl⟩

def aux_sym_9361 (π : X' ⟶ X) {A : Type} [CommRing A] (ι : Spec (CommRingCat.of A) ⟶ X)
    [IsOpenImmersion ι] (W : X'.Opens) (hW : W ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤)) :
    CommRingCat.of A ⟶ Γ(X', W) :=
  (Scheme.ΓSpecIso _).inv ≫ (ι.appIso ⊤).inv ≫ π.appLE (ι ''ᵁ ⊤) W hW

theorem comap_eq_of_scheme_sheaf_lem_3 (J : X.IdealSheafData) (π : X' ⟶ X) {A : Type} [CommRing A]
    (ι : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion ι] (W : X'.affineOpens)
    (hW : W.1 ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤)) :
    (J.comap π).ideal W = (idealDef_17 J ι).map (aux_sym_9361 π ι W.1 hW).hom := by
  have hV : IsAffineOpen (ι ''ᵁ ⊤) := (isAffineOpen_top _).image_of_isOpenImmersion ι
  rw [comap_eq_of_scheme_sheaf_lem_5 J π W ⟨ι ''ᵁ ⊤, hV⟩ hW]
  have h1 := J.ideal_comap_of_isOpenImmersion ι ⟨⊤, isAffineOpen_top _⟩
  rw [comap_eq_of_ideal_lem_5] at h1
  have h2 : J.ideal ⟨ι ''ᵁ ⊤, hV⟩ = (idealDef_17 J ι).map
      ((Scheme.ΓSpecIso _).inv ≫ (ι.appIso ⊤).inv).hom := by
    rw [idealDef_17, comap_eq_of_ideal_lem_5, CommRingCat.hom_comp, ← Ideal.map_map,
      eq_of_ideal_lem_57, h1]
    exact (eq_of_ideal_lem_57 _ _).symm
  rw [h2, Ideal.map_map, ← CommRingCat.hom_comp]
  rfl

theorem scheme_eq_lem_69 (π : X' ⟶ X) {A : Type} [CommRing A] (ι : Spec (CommRingCat.of A) ⟶ X)
    [IsOpenImmersion ι] (W : X'.Opens) (h_step_42474 : IsAffineOpen W) (hW : W ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤)) :
    Spec.map (aux_sym_9361 π ι W hW) ≫ ι = h_step_42474.fromSpec ≫ π := by
  have hV : IsAffineOpen (ι ''ᵁ ⊤) := (isAffineOpen_top _).image_of_isOpenImmersion ι
  have e1 := IsAffineOpen.SpecMap_appLE_fromSpec π hV h_step_42474 hW
  have e2 := IsAffineOpen.SpecMap_appLE_fromSpec ι hV (isAffineOpen_top _)
    (ι.preimage_image_eq ⊤).ge
  rw [← Scheme.Hom.appIso_hom', IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at e2
  rw [aux_sym_9361, Spec.map_comp, Category.assoc, ← e2, Spec.map_comp, Category.assoc,
    ← Spec.map_comp_assoc (Scheme.Hom.appIso ι ⊤).hom, Iso.hom_inv_id, Spec.map_id,
    Category.id_comp]
  exact e1

theorem eq_of_scheme_lem_404 (π : X' ⟶ X) {A : Type} [CommRing A]
    (ι : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion ι] {W₁ W₂ : X'.Opens} (h : W₁ ≤ W₂)
    (hW₂ : W₂ ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤)) :
    aux_sym_9361 π ι W₁ (h.trans hW₂) = aux_sym_9361 π ι W₂ hW₂ ≫ X'.presheaf.map (homOfLE h).op := by
  simp [aux_sym_9361]

theorem scheme_le_of_ring_hom_lem (π : X' ⟶ X) {A A' : Type} [CommRing A] [CommRing A']
    (ι : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion ι] (φ : A →+* A')
    (ι' : Spec (CommRingCat.of A') ⟶ X') (hι' : ι' ≫ π = Spec.map (CommRingCat.ofHom φ) ≫ ι)
    (W : X'.Opens) (hW : W ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤)) :
    aux_sym_9361 π ι W hW ≫ ι'.app W = CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso _).inv ≫
      (Spec (CommRingCat.of A')).presheaf.map (homOfLE (le_top : ι' ⁻¹ᵁ W ≤ ⊤)).op := by
  simp only [aux_sym_9361, Category.assoc]
  rw [Scheme.Hom.app_eq_appLE ι', Scheme.Hom.appLE_comp_appLE, eq_of_scheme_lem_195 hι',
    Scheme.Hom.comp_appLE, Scheme.Hom.appIso_inv_app_assoc]
  erw [Scheme.Hom.map_appLE]
  rw [Scheme.Hom.appLE]
  erw [← Scheme.ΓSpecIso_inv_naturality_assoc]
  rfl

end aux_sym_5167.AuxNs5459.AuxNs4539
